import Rime.Model.Protocol
/-! # Rime: a session of the open form

The open form is a variant: responses go out in the clear, and a judge convicts no honest party when a session fails.
This module writes its session steps as one signer runs them. -/
open Common
noncomputable section
namespace Rime.Open
open Classical Finset Function Shared.Games Common
variable (ℓ : Line) (W : World ℓ.n)
def placeOf {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Place := ℓ.place #(S.filter (· < i))
def checkAt (P : Place) : Pair → Bool := keyCheck P.nb P.nom ℓ.tilt ℓ.off
abbrev setting : Setting where
  n := ℓ.n
  t := ℓ.t
  dist := ℓ.dist
  pairs := false
  weight i S C := if (S \ C).min = some i then 1 else 0
  check i S := checkAt ℓ (placeOf ℓ i S)
  redraw := checkAt ℓ (ℓ.place 0)
  W := W
abbrev Index := Fin (ℓ.K + 4)
abbrev Digests := Index ℓ → Dig × Dig
inductive Point
  | offer (gid : Dig) (i : Party (setting ℓ W)) (f : Seed) | ns (gid : Dig) (i : Party (setting ℓ W)) (k : Index ℓ) (x : Seed)
  | cs (gid : Dig) (i : Party (setting ℓ W)) (k : Index ℓ) (x : Seed) | handle (list : Digests ℓ)
  | tau (gid : Dig) (i : Party (setting ℓ W)) (u : Dig) (salt : Key) (S : SignerSet (setting ℓ W)) | nonce (tau : Dig) (k : Index ℓ)
  | cm (gid : Dig) (i : Party (setting ℓ W)) (S : SignerSet (setting ℓ W)) (sd : Seed)
  | ct (gid : Dig) (mu : Bytes) (S : SignerSet (setting ℓ W)) (pick : Key) (cms : S.1 → Dig) (padded : Fin ℓ.K → Wrap ℓ.t)
  | floor (ct : Dig) (i : Party (setting ℓ W)) (k : Index ℓ)
variable {ℓ W}
abbrev Point.Ans : Point ℓ W → Type
  | ns .. => Dig × Key × Dig | cs .. => Dig × B 8 | nonce .. => Key × Dig | cm .. => Dig × (Index ℓ → Wrap ℓ.t)
  | floor .. => B 8 | offer .. | handle _ | tau .. | ct .. => Dig
def Point.law : (x : Point ℓ W) → PMF x.Ans
  | ns .. | cs .. | nonce .. | cm .. | floor .. | offer .. | handle _ | tau .. | ct .. => unif _
inductive Req (ℓ : Line) (W : World ℓ.n)
  | offer | commit (u : Dig) (salt : Key) (S : SignerSet (setting ℓ W))
  | reveal (u : Dig) (pick : Key) (cms : Fin ℓ.n → Dig) (padded : Fin ℓ.K → Wrap ℓ.t) (ctx M : Bytes)
  | sign (u : Dig) (sd : Fin ℓ.n → Seed) (sig : Fin ℓ.n → W.identity.Sig)
inductive Outcome | idle | answer (z : Vec 5 ℤ) | excuse (cs : Seed) | mark
abbrev Req.Rep : Req ℓ W → Type
  | offer => Dig | commit .. => Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig | reveal .. => Seed × List Seed × W.identity.Sig
  | sign .. => Fin ℓ.K → Outcome
structure Token (ℓ : Line) (W : World ℓ.n) where (f : Seed) (u : Dig) (salt : Key) (S : SignerSet (setting ℓ W))
structure Content (ℓ : Line) where (mu : Bytes) (pick : Key) (ct : Dig) (cms : Fin ℓ.n → Dig) (sealed : Fin ℓ.K → Wrap ℓ.t)
structure Link (ℓ : Line) (W : World ℓ.n) where (offer : Option (Seed × Dig)) (other : Option (Token ℓ W × Option (Content ℓ)))
abbrev Z (ℓ : Line) (W : World ℓ.n) := Prog (Ask (setting ℓ W) (Point ℓ W)) (Ask.Reply Point.Ans)
def H (x : Point ℓ W) : Z ℓ W x.Ans := call (Ask.h x)
def fips (y : Bytes) : Z ℓ W Out := call (Ask.f y)
def own (u : Use) : Z ℓ W u.Ans := call (Ask.own u)
variable (g : Group (setting ℓ W)) (a : Share (setting ℓ W))

def seeds (f : Seed) : Z ℓ W (Index ℓ → Seed × Seed) := do
  let s ← own (.seeds (← H (.offer g.gid a.i f))); pure fun k => s (.ofNat _ k)
def opened (s : Index ℓ → Seed × Seed) : Z ℓ W (Index ℓ → (Dig × Key × Dig) × Dig × B 8) :=
  each _ fun k => do pure (← H (.ns g.gid a.i k (s k).1), ← H (.cs g.gid a.i k (s k).2))
def digests (c : Index ℓ → (Dig × Key × Dig) × Dig × B 8) : Digests ℓ := fun k => ((c k).1.1, (c k).2.1)
def offer : Z ℓ W (Seed × Dig) := do
  let f ← sample (unif Seed); pure (f, ← H (.handle (digests (← opened g a (← seeds g a f)))))
def nonceOf (P : Place) (x : Key × Dig) : Option Pair := gaussianSample (32 * P.V, 1) (P.V, 1) (W.prf.use x.1 (.nonce x.2))
structure Values (ℓ : Line) where
  (tau : Dig) (seed : Index ℓ → Seed × Seed) (cell : Index ℓ → (Dig × Key × Dig) × Dig × B 8)
  (nonce : Index ℓ → Option Pair) (dv : Option Pair) (sd : Seed) (cm : Dig) (pad : Index ℓ → Wrap ℓ.t)
def values (k : Token ℓ W) : Z ℓ W (Values ℓ) := do
  let seed ← seeds g a k.f; let cell ← opened g a seed; let tau ← H (.tau g.gid a.i k.u k.salt k.S)
  let m ← each _ fun j => H (.nonce tau j)
  let dv := gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) (← own (.dither tau)); let sd ← own (.sd tau)
  let (cm, pad) ← H (.cm g.gid a.i k.S sd)
  pure ⟨tau, seed, cell, fun j => nonceOf (W := W) (placeOf ℓ a.i k.S.1) (xor (cell j).1.2.1 (m j).1, xor (cell j).1.2.2 (m j).2),
    dv, sd, cm, pad⟩
def Values.high (v : Values ℓ) (A : Mat) (k : Index ℓ) : High := encodeHigh (Common.image A ((v.nonce k).getD 0))
def signed (gid : Dig) (i : ℕ) (ct : Dig) : Bytes := gid.bytes ++ [.ofNat 256 i, .ofNat 256 (i / 256)] ++ ct.bytes
def rowImage (i : Party (setting ℓ W)) (S : SignerSet (setting ℓ W)) : Vec 6 Fq := ∑ C : PieceSet (setting ℓ W), (setting ℓ W).weight i S.1 C.1 • g.img C
def picks {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (c : Content ℓ) (pad : Index ℓ → Wrap ℓ.t) :
    Prog Q R (Fin ℓ.K → Option Pick) :=
  each _ fun m => steer hash g.A g.key ℓ.hidden c.mu (dec ℓ.t (c.sealed m - pad (live ℓ.K c.pick m)))
def points (pick : Key) (p : Fin ℓ.K → Option Pick) : List (ℕ × Bytes) := (List.finRange ℓ.K).filterMap fun m =>
  (p m).bind fun x => if x.ctilde = List.replicate 48 0 then none else some (live ℓ.K pick m, x.point)
def outcome (S : SignerSet (setting ℓ W)) (v : Values ℓ) (k : Index ℓ) (c : Challenge) (U R : ℕ) : Outcome × Vec 6 ℤ :=
  let P := placeOf ℓ a.i S.1; let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0
  let z := x.1 + scale c N.1
  let res := centred (g.A.app (modq z) - scale c (rowImage g a.i S) - decodeHigh (v.high g.A k))
  match floorRule P c N x (dither (v.dv.getD 0) k) U R with
  | .accept => (if short P z res then .answer z else .mark, res)
  | .excuse => (.excuse (v.seed k).2, 0)
  | .mark => (.mark, 0)

def step (room : Room) : (x : Req ℓ W) → Link ℓ W → Z ℓ W (Option x.Rep × Link ℓ W × List (Note (setting ℓ W)))
  | .offer, s => if s.offer = none ∧ room.offer then do
      let o ← offer g a; pure (some o.2, { s with offer := o }, [.offer])
    else pure (none, s, [])
  | .commit u salt S, s => match s.offer with
    | some (f, u') => if u' = u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit then do
        let v ← values g a ⟨f, u, salt, S⟩
        if (∀ k, (v.nonce k).isSome) ∧ v.dv.isSome then do
          let o ← offer g a
          pure (some (v.cm, fun k => (v.high g.A k).wrap + v.pad k, digests v.cell, o.2),
            ⟨o, some (⟨f, u, salt, S⟩, none)⟩, [.offer, .commit])
        else pure (none, { s with offer := none }, [.commit])
      else pure (none, s, [])
    | none => pure (none, s, [])
  | .reveal u pick cms padded ctx M, s => match s.other with
    | some (k, none) => if k.u = u ∧ ctx.length < 256 then do
        let v ← values g a k; let gone := (none, { s with other := none }, [])
        if cms a.i = v.cm then do
          let mu ← digest fips g.pk (format ctx M); let ct ← H (.ct g.gid mu k.S pick (cms ·) padded)
          if room.bind ct then do
            let rnd ← own (.rnd v.tau)
            pure ((W.identity.sign (W.identity.gen a.ks).2 (ascii "rime/open-65/session") (signed g.gid (number a.i) ct) rnd).elim gone fun sig =>
              (some (v.sd, ((List.finRange _).filter (· ∈ audited ℓ.K pick)).map fun j => (v.seed j).1, sig),
                { s with other := some (k, some ⟨mu, pick, ct, cms, padded⟩) }, [.bind k.S ct (format ctx M)]))
          else pure gone
        else pure gone
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .sign u sd sig, s => match s.other with
    | some (k, some c) => if k.u = u then do
        let s' := { s with other := none }
        let o ← each ℓ.n fun j => if j ∈ k.S.1 then H (.cm g.gid j k.S (sd j)) else pure (c.cms j, 0)
        if (∀ j, (o j).1 = c.cms j) ∧ ∀ j ∈ k.S.1.erase a.i, ∃ v ∈ g.vs j,
            W.identity.verify v (ascii "rime/open-65/session") (signed g.gid (number j) c.ct) (sig j) then do
          let p ← picks g fips c (∑ j, (o j).2); let note := [Note.answer c.ct (points c.pick p)]
          let v ← values g a k; let R ← own (.coins v.tau)
          let r ← each ℓ.K fun m => (p m).elim (pure (.idle, 0)) fun x => do
            let j := live ℓ.K c.pick m
            pure (outcome g a k.S v j x.c (le (xor (v.cell j).2.2 (← H (.floor c.ct a.i j)))) (le (R (.ofNat _ j))))
          let answers := (List.finRange ℓ.K).filterMap fun m => match p m, r m with
            | some x, (.answer z, res) => some (x.c, z, res) | _, _ => none
          pure (if (∃ m, (p m).isSome) ∧ sumTest (placeOf ℓ a.i k.S.1) answers then some fun m => (r m).1 else none, s', note)
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
/-- A challenge input counts as released in the open form if every honest signer revealed on a session for this message,
and the Sign of one honest signer passed its checks on seeds and signatures with this input for a live attempt. The
input counts whether or not that signer then accepted the attempt, so this notion is weaker than that of the masked
form. -/
def Given (l : List (Party (setting ℓ W) × Note (setting ℓ W))) (msg x : Bytes) : Prop := ∃ (S : SignerSet (setting ℓ W)) (ct : Dig) (k : ℕ),
  (∀ j ∈ S.1, Honest j → (j, .bind S ct msg) ∈ l) ∧ ∃ i ∈ S.1, ∃ pts, (i, .answer ct pts) ∈ l ∧ (k, x) ∈ pts
variable (ℓ W)
abbrev signer : Signer (setting ℓ W) := ⟨Point ℓ W, Point.Ans, Point.law, Req ℓ W, Req.Rep, Link ℓ W, ⟨none, none⟩, step, Given⟩
end Rime.Open
