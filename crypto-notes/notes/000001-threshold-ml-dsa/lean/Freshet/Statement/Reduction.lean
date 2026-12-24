import Freshet.Statement.Views
/-! # Freshet: the reduction from the views to the core

The reduction `toCore κ` turns an adversary of the views game (`Statement.Views`) into an adversary of the one-signer core
(`Statement.Core`) for the key `κ`. It plays the views game itself, with every key but `κ`, every lock and every vote,
and it keeps `G` as a table of its own that it fills as it is read. Only the honest lot of key `κ` is the core's.
* `H` goes to the core. The key `κ` is fixed by the core's `key`, and its nonces are shown by the core's `show` when the
  table of key `κ` is shown. The reduction draws the corrupt parties' shares of these lots itself, which are uniform
  whatever the lots hold.
* When the digest of a view of key `κ` becomes full, at the `D`-th honest notarize vote on it, the reduction binds the
  slot that the voter's table gives the view to the block's body by the core's `bind`, with the `w₁` of that table, and writes the salt that the core drew as the value of `G` at
  `(dig, φ)`, where `φ = Φ(0, Y)` is the key of the first lock for that digest. Before then `φ` was undetermined.
* When the digest of a view of another key becomes full, the reduction reads `G` at its salt point and `H` at the
  points of the salted message, as the core's `bind` does for key `κ`, so that all keys are treated alike.
* A finalize vote in a view of key `κ` that has not opened carries a uniform ciphertext. At the `D`-th honest finalize
  vote the reduction asks the core for the response `z`, computes each honest voter's share from `z` and the corrupt
  shares (`shareOf`), writes each pad `G(dig, i, Ψ(0, x_i))` as the ciphertext less the share, and forgets the
  ciphertexts. Later finalize votes
  in that view use the share and `G` as the game does.
* The reduction outputs the body of the block, the salt and the signature of the adversary's finalization.

The moves that do not touch the lots of key `κ` run the game's own step, with its calls of `H` and `G` passed on. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function

variable {St : Setting}

/-- The reduction's calls: a move of the core, a call of `G`, or a write of a value of `G`. -/
inductive Call (St : Setting)
  | core (m : Core.Move St.S.X St.S.Off) | g (z : GIn St) | write (z : GIn St) (v : z.Ans)
abbrev Call.Reply : Call St → Type | .core m => m.Reply | .g z => z.Ans | .write .. => Unit

/-- The game's calls of the oracles as the reduction's: `H` to the core, `G` to the reduction's table. -/
def ofPoint : (z : Point St) → Prog (Call St) Call.Reply z.Ans
  | .h x => call (Call.core (.hash x)) | .g z => call (Call.g z)
/-- `H` through the core. -/
def coreH (x : Bytes) : Prog (Call St) Call.Reply Out := call (Call.core (.hash x))
/-- `G` through the reduction's table. -/
def tabG (z : GIn St) : Prog (Call St) Call.Reply z.Ans := call (Call.g z)

/-- The coefficients of `Φ(0, Y)`, from its values at the points of the first `f + 1` parties. -/
def keyPoly (Φ : St.F → St.F → St.F) : Fin (St.f + 1) → St.F := fun τ =>
  if h : St.f + 1 ≤ St.N then
    (Lagrange.interpolate (univ : Finset (Fin (St.f + 1))) (fun j => St.x (Fin.castLE h j))
      (fun j => Φ 0 (St.x (Fin.castLE h j)))).coeff τ
  else 0

/-- The corrupt parties' shares of the response `X^g y + c X^r s`. -/
def coinsZ (k : Key St) (n : Nonce St) (c : Fin 256 → ℤ) : St.C → Share St :=
  fun j => rot n.g (n.coins j) + scale c (rot k.r (k.coins j))

/-- What the reduction keeps beside the game's state: for each opened view of key `κ` the response and challenge, and
the ciphertext that each honest party sent before its view opened. -/
structure Extra (St : Setting) where
  (opened : ℕ → Option (Vec 5 ℤ × (Fin 256 → ℤ))) (cts : Fin St.N → ℕ → Option (Share St))
def Extra.empty : Extra St := ⟨fun _ => none, fun _ _ => none⟩

/-- The honest parties that sent a notarize vote with digest `dig` in view `v`. -/
def notarizers (s : State St) (v : ℕ) (dig : Dig) : Finset (Fin St.N) :=
  univ.filter fun i => i ∉ St.C ∧ ∃ M c, s.v1 i v = some (M, dig, c)
/-- The honest parties that sent a finalize vote on `M` in view `v`. -/
def finalizers (s : State St) (v : ℕ) (M : Bytes) : Finset (Fin St.N) :=
  univ.filter fun i => i ∉ St.C ∧ s.v3 i v = some M

/-- A step of the game run by the reduction, with its calls passed on. -/
def lift {α : Type} (p : O St (α × State St)) (e : Extra St) : Prog (Call St) Call.Reply (α × (State St × Extra St)) :=
  (fun r => (r.1, (r.2, e))) <$> p.via ofPoint

variable (St)
/-- The reduction's step for the target key `κ`. -/
def redStep (a : Rho × Mat) (κ : ℕ) : (m : Move St) → State St × Extra St →
    Prog (Call St) Call.Reply (m.Reply × (State St × Extra St))
  | .key κ' r o, (s, e) => if κ' ≠ κ then lift (step St a (.key κ' r o) s) e else
      if κ < St.U ∧ s.keys κ = none then do
        let rep ← call (Call.core (Core.Move.key r o))
        match rep with
        | some t => do
          let coins ← sample (unif (St.C → Share St))
          pure (some (t, coins), ({ s with keys := update s.keys κ (some ⟨0, r, t, coins⟩) }, e))
        | none => pure (none, (s, e))
      else pure (none, (s, e))
  | .table κ' g, (s, e) => if κ' ≠ κ then lift (step St a (.table κ' g) s) e else
      if (s.keys κ).isSome ∧ ∀ n, s.nonces κ n = none then do
        let reps ← each St.L fun n => call (Call.core (Core.Move.show n (g n)))
        let coins ← sample (unif (Fin St.L → St.C → Share St))
        let xs := fun n => (reps n).getD (St.S.form 0)
        let ns : ℕ → Option (Nonce St) := fun n =>
          if h : n < St.L then some ⟨0, g ⟨n, h⟩, coins ⟨n, h⟩⟩ else none
        pure (some fun n => (xs n, coins n), ({ s with nonces := update s.nonces κ ns }, e))
      else pure (none, (s, e))
  | .notarize i v M, (s, e) => do
      let r ← lift (step St a (.notarize i v M) s) e
      match r.1, r.2.1.v1 i v, r.2.1.locks v, r.2.1.keys (v / St.L), r.2.1.tabs i (v / St.L) with
      | some _, some (_, dig, _), some P, some k, some (_, ent) =>
        match entAt ent v with
        | some (n, w1) =>
          if (notarizers r.2.1 v dig).card = St.D then do
            let α ← tabG (.mult dig)
            let φ := keyPoly (firstLock P α)
            if v / St.L = κ then do
              let rep ← call (Call.core (Core.Move.bind n (St.body M) w1))
              match rep with
              | some salt => do
                call (Call.write (.salt dig φ) salt)
                pure r
              | none => pure r
            else do
              let salt ← tabG (.salt dig φ)
              let mu ← digest coreH (PK.of a k.t) (Core.formatted salt (St.body M))
              let _ ← challengeOf coreH mu w1
              pure r
          else pure r
        | none => pure r
      | _, _, _, _, _ => pure r
  | .finalize i v M φ listed chks, (s, e) => if v / St.L ≠ κ then lift (step St a (.finalize i v M φ listed chks) s) e
    else match s.locks v, s.keys κ, s.tabs i κ with
    | some P, some k, some (tab, ent) =>
      match entAt ent v with
      | some (n, w1) =>
        match s.nonces κ n with
        | some nn => if i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none then do
            let dig ← tabG (.digest (List.ofFn tab ++ M))
            let ok ← (passes s v M dig φ listed chks).via ofPoint
            if ok then do
              let salt ← tabG (.salt dig φ)
              let mu ← digest coreH (PK.of a k.t) (Core.formatted salt (St.body M))
              let (_, c) ← challengeOf coreH mu w1
              let tags ← each St.N fun j => tabG (.tag dig true i j (P 3 (St.x j) (St.x i)))
              let check ← tabG (.key dig i (P 3 0 (St.x i)))
              let s' := { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) }
              match e.opened v with
              | some (z, c') => do
                let pad ← tabG (.pad dig i (P 3 0 (St.x i)))
                let share := shareOf (modq z) (coinsZ k nn c') i
                pure (some ⟨fun b => P 3 (St.x i) b, tags, check, share + pad⟩, (s', e))
              | none => do
                let ct ← sample (unif (Share St))
                let e' := { e with cts := update e.cts i (update (e.cts i) v (some ct)) }
                let vote : Vote3 St := ⟨fun b => P 3 (St.x i) b, tags, check, ct⟩
                if (finalizers s' v M).card = St.D then do
                  let rep ← call (Call.core (Core.Move.answer n))
                  match rep with
                  | some z => do
                    let _ ← each St.N fun j =>
                      match e'.cts j v with
                      | some cj => if j ∈ finalizers s' v M then
                          call (Call.write (.pad dig j (P 3 0 (St.x j))) (cj - shareOf (modq z) (coinsZ k nn c) j))
                        else pure ()
                      | none => pure ()
                    pure (some vote, (s', ⟨update e'.opened v (some (z, c)), fun j w => if w = v then none else e'.cts j w⟩))
                  | none => pure (some vote, (s', e'))
                else pure (some vote, (s', e'))
            else pure (none, (s, e))
          else pure (none, (s, e))
        | none => pure (none, (s, e))
      | none => pure (none, (s, e))
    | _, _, _ => pure (none, (s, e))
  | m, (s, e) => lift (step St a m s) e

/-- The reduction's table of `G`: a value is drawn when it is first read, and a write sets it. -/
def tabHost : (c : Call St) → ((z : GIn St) → Option z.Ans) →
    Prog (Core.Move St.S.X St.S.Off) Core.Move.Reply (c.Reply × ((z : GIn St) → Option z.Ans))
  | .core m, T => (·, T) <$> call m
  | .g z, T => match T z with
    | some v => pure (v, T)
    | none => do let v ← sample z.law; pure (v, update T z (some v))
  | .write z v, T => pure ((), update T z (some v))

variable {St}
/-- **The reduction to the core for key `κ`.** It runs the adversary on `redStep` over its table of `G`, and outputs the
body of the block, the salt and the signature of the adversary's finalization. -/
def toCore (κ : ℕ) (𝒜 : Adversary St) : Core.Adversary St.S := fun a => do
  let r ← ((𝒜 a).serve (redStep St a κ) (.empty, .empty)).serve (tabHost St) (fun _ => none)
  pure (St.body r.1.1.M, r.1.1.salt, r.1.1.sig)
end Freshet.Views
