import Rime.Proof.Box.Ideal
open Common
noncomputable section
namespace Rime.Core
open Classical Finset Function Shared.Games Common
open Rime.Constants (Table wide xiLaw)
/-- The rate p_pass: 1 if no piece is drawn again, and otherwise the probability that one draw gives a piece that passes
the key check. -/
def passRate (G : Setting) : ℝ :=
  if G.t < G.n ∨ ∀ x, G.redraw x then 1 else (Constants.chance (tryLaw G) fun x => ∃ E ∈ x, G.redraw (scaled E)).toReal
def count (G : Setting) : PMF (Fin 64) := (given (pieceLaw G (List.finRange 64)) (·.isSome)).map fun x => (x.map (·.1)).getD 0
structure Start where (rho : Key) (A : Mat) (g : Table) (r : Fin 64) (s : Pair)
def startLaw (G : Setting) (exact : Bool) : PMF Start := do
  let (rho, A, g) ← unif (Key × Mat × Table); let r ← count G
  pure ⟨rho, A, g, r, ← if exact then G.dist.exact else G.dist.given⟩
def Cover.puts {K : ℕ} (s : Cover) (y : Fin K → Fin 8 → Bytes) (o : Fin K → Fin 8 → Out) : Cover :=
  (List.finRange K).foldl (fun s k => s.put (y k) (some <| o k ·) fun _ => True) s
def cellsAt (A : Mat) (t : Rounding) (hidden : ℕ) (off : t.Off) (w : Vec 6 Fq) : Cells := cells A hidden (t.sum off w)
def pickOn (g : Table) (hidden : ℕ) (key : Vec 6 Fq) (mu : Dig) (C : Cells) (o : Fin 8 → Out) : Option Pick :=
  let c (j : Fin 8) := sampleInBall (g (B.take 48 (o j))); (choose hidden key C c).map (pickAt mu C o c)
inductive Stage | early | exact | fresh | ideal deriving DecidableEq

namespace Single
variable (ℓ : Line) (W : World ℓ.n) (mark : Place → ℝ)
structure Bound (ℓ : Line) where (mu : Dig) (out : Fin ℓ.K → Option (Pick × Tries.Result)) (signed : Bool)
structure State (ℓ : Line) where
  (k : Start) (asked : Bool) (key : Option (Vec 6 Fq)) (rows : List (ℕ × Pair)) (lost : Bool) (bound : List (Bound ℓ)) (set : Cover)
def Fate.result : Fate → Tries.Result | .accept Z => .accept Z.1 | .excuse U => .excuse U | .mark => .mark
def nonces (exact : Bool) (P : Place) (pick : Key) : PMF (Fin ℓ.K → Pair × ℤ × B 8 × B 8) :=
  if exact then each ℓ.K fun _ => do pure (← wide 1 P.V 0, ← xiLaw, ← unif (B 8), ← unif (B 8)) else do
    let x ← each ℓ.K fun _ => sampLaw (32 * P.V, 1) (P.V, 1); let dv ← sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)
    let u ← unif (Fin ℓ.K → B 8 × B 8); pure fun k => (x k, dither dv (live ℓ.K pick k), u k)
def draws (st : Stage) (k : Start) (key : Vec 6 Fq) (P : Place) (s : Pair) (mu : Dig) (pick : Key) (off : Fin ℓ.K → Wrap ℓ.t) :
    Common.P (Fin ℓ.K → Vec 6 Fq × (Fin 8 → Out) × Option (Pick × Tries.Result)) :=
  let C (m : Fin ℓ.K) := cellsAt k.A (.carry ℓ.t) ℓ.hidden (off m)
  if st = .ideal then sample (each ℓ.K fun m => do
    let w ← unif (Vec 6 Fq); let o ← unif (Fin 8 → Out)
    (pickOn k.g ℓ.hidden key mu (C m w) o).elim (pure (w, o, none)) fun p =>
      (fun r => (w, o, some (p, Fate.result r))) <$> idealStep P (mark P) k.A (w + scale p.c (Common.image k.A s)))
  else do
    let x ← sample (nonces ℓ (st ≠ .early) P pick); let w (m : Fin ℓ.K) := Common.image k.A (x m).1
    let o ← if st = .fresh then sample (unif _) else each ℓ.K fun m => each 8 fun j => call (points mu (C m (w m)) j)
    pure fun m => (w m, o m, (pickOn k.g ℓ.hidden key mu (C m (w m)) (o m)).map fun p =>
      (p, Tries.result P p.c (scaled s) (x m).1 (x m).2.1 (x m).2.2.1 (x m).2.2.2))
variable {ℓ}
def answer (st : Stage) : (x : Tries.Call ℓ) → State ℓ → P (x.Reply × State ℓ)
  | .f y, s => (·, s) <$> read s.k.g s.set y
  | .tries, s => pure (if s.asked then none else some s.k.r, { s with asked := true })
  | .deal rest, s => pure <| if s.asked ∧ s.key = none then
      (some (Common.image s.k.A s.k.s), { s with key := some (Common.image s.k.A s.k.s + rest) }) else (none, s)
  | .load j e, s => pure <| if s.key.isSome then
      if Open.checkAt ℓ (ℓ.place j) (scaled (s.k.s + e)) then (true, { s with rows := s.rows ++ [(j, e)] }) else (false, { s with lost := true })
    else (false, s)
  | .bind r mu pick off, s => match s.key, s.rows[r]? with
    | some t, some (j, e) => if ¬ s.lost ∧ s.bound.length < W.qS then
        (fun d => (some fun m => encodeHigh (d m).1, { s with
          bound := s.bound ++ [⟨mu, fun m => (d m).2.2, false⟩]
          set := if st = .fresh ∨ st = .ideal then
            s.set.puts (fun m => points mu (cellsAt s.k.A (.carry ℓ.t) ℓ.hidden (off m) (d m).1)) fun m => (d m).2.1 else s.set }))
          <$> draws ℓ mark st s.k t (ℓ.place j) (s.k.s + e) mu pick off
      else pure (none, s)
    | _, _ => pure (none, s)
  | .sign m, s => pure <| match s.bound[m]? with
    | some b => if b.signed then (none, s) else (some b.out, { s with bound := s.bound.set m { b with signed := true } })
    | none => (none, s)
def Wins (weak : Bool) (s : State ℓ) (x : Bytes) : Prop := ∀ b ∈ s.bound,
  if weak then x.take 64 ≠ b.mu.bytes else b.signed → ∀ k, ∀ p ∈ b.out k, p.1.point = x → p.1.ctilde = List.replicate 48 0
variable (ℓ)
def stage (φ : Figures) (st : Stage) (guard weak : Bool) : Game (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (do
    let k ← sample (startLaw (Open.setting ℓ W) (st ≠ .early))
    pure ((k.rho, k.A), (⟨k, false, none, [], guard && decide (¬ (φ.Good k.A ∧ φ.Even k.g)), [], fun _ => none⟩ : State ℓ)))
    (answer W mark st) fun o s => s.key.elim (pure false) fun t =>
      (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Wins weak s x)) <$> pointOf (read s.k.g s.set) ⟨s.k.rho, s.k.A, high t⟩ o.1 o.2
def frame (least : ℝ) (tries : ℕ) : Frame := ⟨.carry ℓ.t, ℓ.hidden, W.qS * ℓ.K, tries, ℓ.dist, {V | ∃ j, (ℓ.place j).V = V}, least⟩
structure Relay (ℓ : Line) where
  (A : Mat) (r : Fin 64) (asked dealt : Bool) (rows : List (ℕ × Pair)) (bound : List ((Fin ℓ.K → Option Pick × Fate) × Bool))
def toIdeal : Layer (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) (Key × Mat) (Call.Reply (t := .carry ℓ.t)) (Bytes × Bytes) where
  σ := Relay ℓ
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := do pure (i, ⟨i.2, ← sample (count (Open.setting ℓ W)), false, false, [], []⟩)
  host
    | .f y, s => (·, s) <$> call (Sum.inl (Call.f y))
    | .tries, s => pure (if s.asked then none else some s.r, { s with asked := true })
    | .deal rest, s => if s.asked then (·, { s with dealt := true }) <$> call (Sum.inl (Call.deal rest)) else pure (none, s)
    | .load j e, s => pure (if s.dealt then (true, { s with rows := s.rows ++ [(j, e)] }) else (false, s))
    | .bind r mu _ off, s => match s.rows[r]? with
      | some (j, e) => if s.bound.length < W.qS then do
          let P := ℓ.place j
          let d ← each ℓ.K fun m => call (Sum.inl (Call.draw ⟨mu, off m, 1, P.V, 1, placeM P, 0, Common.image s.A e, 0⟩))
          let no ← sample (each ℓ.K fun _ => declined P (mark P))
          pure (some fun m => ((d m).map (·.1)).getD 0, { s with bound := s.bound ++ [(fun m => ((d m).bind (·.2), no m), false)] })
        else pure (none, s)
      | none => pure (none, s)
    | .sign n, s => match s.bound[n]? with
      | some (b, false) => do
        let c ← each ℓ.K fun m => call (Sum.inl (Call.peek (n * ℓ.K + m) 0))
        pure (some fun m => (b m).1.map fun p => (p, Fate.result ((((c m).bind (·.2)).map .accept).getD (b m).2)),
          { s with bound := s.bound.set n (b, true) })
      | _ => pure (none, s)
  last o _ := pure o
abbrev Caller (ℓ : Line) := Key × Mat → Prog (Tries.Call ℓ) Tries.Call.Reply (Bytes × Bytes)
def Each (claim : ∀ (ℓ : Line) (_ : World ℓ.n) (_ : Figures) (_dither _least : ℝ) (_ : Place → ℝ) (_ : Caller ℓ) (_weak : Bool), Prop) :
    Prop := ∀ ℓ W φ dither least mark B weak, φ.HoldsOpen ℓ dither least mark → claim ℓ W φ dither least mark B weak
def lamS (φ : Figures) (dither : ℝ) : ℝ := W.qS * (ℓ.K * φ.nonce + dither) + φ.piece
def lam (φ : Figures) : ℝ := W.qS * ℓ.K * (φ.mean + φ.fF + φ.a * Real.log φ.e)

def Early : Prop := Each fun ℓ W φ _ _ mark B weak =>
  (triesOpen ℓ W weak).chance B ≤ 1 / passRate (Open.setting ℓ W) * (stage ℓ W mark φ .early false weak).chance B
def Guards : Prop := Each fun ℓ W φ _ _ mark B weak =>
  (stage ℓ W mark φ .early false weak).chance B ≤ (stage ℓ W mark φ .early true weak).chance B + φ.dA + φ.dE
def Samples : Prop := Each fun ℓ W φ dither _ mark B weak => (stage ℓ W mark φ .early true weak).chance B ≤
  Real.exp (lamS ℓ W φ dither) * (stage ℓ W mark φ .exact true weak).chance B ^ (1 - 1 / 16384 : ℝ)
def Freshens : Prop := Each fun ℓ W φ _ _ mark B weak => ∀ v : Gains, v.Bounds Tries.Call.isOra B → let m := W.qS * ℓ.K
  Near ((stage ℓ W mark φ .exact true weak).chance B) ((stage ℓ W mark φ .fresh true weak).chance B)
    (v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) (v.freshE 1 (8 * m + 8) m (φ.e * φ.cell))
def Rejects : Prop := Each fun ℓ W φ _ _ mark B weak => (stage ℓ W mark φ .fresh true weak).chance B ≤
  Real.exp (lam ℓ W φ / φ.a) * (stage ℓ W mark φ .ideal true weak).chance B ^ (1 - 1 / φ.a)
def Joins : Prop := Each fun ℓ W φ _ least mark B weak => (∀ tries, (stage ℓ W mark φ .ideal true weak).chance B ≤
    (ideal (frame ℓ W least tries) φ true true .plain (.claim weak)).chance ((toIdeal ℓ W mark).run B)) ∧
  ∀ v : Gains, v.Bounds Tries.Call.isOra B → v.Bounds Call.isOra ((toIdeal ℓ W mark).run B)
def bound (φ : Figures) (dither least : ℝ) (tries : ℕ) (v : Gains) (B : Caller ℓ) (weak : Bool) : ℝ :=
  let m := W.qS * ℓ.K; let ε := φ.e * φ.cell
  1 / passRate (Open.setting ℓ W) * (φ.dA + φ.dE + Real.exp (lamS ℓ W φ dither) *
    ((√(Real.exp (lam ℓ W φ / φ.a) * endBound (frame ℓ W least tries) φ v ((toIdeal ℓ W mark).run B) weak ^ (1 - 1 / φ.a)
      + v.freshE 1 (8 * m + 8) m ε) + v.freshX 1 (8 * m + 8) m ε) ^ 2) ^ (1 - 1 / 16384 : ℝ))
def BoundOpen : Prop := Each fun ℓ W φ dither least mark B weak => ∀ (tries : ℕ) (v : Gains), 1 ≤ tries →
  v.Bounds Tries.Call.isOra B → (triesOpen ℓ W weak).chance B ≤ bound ℓ W mark φ dither least tries v B weak
end Single
end Rime.Core
