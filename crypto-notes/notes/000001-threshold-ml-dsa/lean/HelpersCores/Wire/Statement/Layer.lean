import Common.Channels.Statement.Pads
import Common.Tools.OracleTable
/-! # A layer of rows, padded messages and seeds

This file names no signature scheme. All values lie in one finite group `U`. A *row* has a uniform stream for each of its honest *holders*. For a plain row, its sender shows an input less
the sum of the streams. For a *secret* row, the sum of the streams is a seed, which a call of the oracle `G` can name (`peek`). A holder may show its stream (`part`). Under a *label* each
honest *member* sends once its input, plus images of its streams of the rows that the label reads, plus its pad (`Common.Channels.Pads`). A label holds the digest, so members on
another digest use another label. Inputs may read a lasting key `κ`, which is drawn at the start.

The host `sim` has no key and reads no input. Its values are uniform, but for the last message under a label and the last part of a row, where it reads a *claim* of the caller. The
real host ignores claims. A call does not *fit* if its claim is untrue under some key, if a sum with no claim is easy to guess or lies under no seed, if a last message or part comes before its rows or after
its seed has opened, or if it is a call on the wrong kind of row. -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.Channels

variable (Id U ρ Λ : Type) [AddCommGroup U]
structure Shape where
  (holders : ρ → Finset Id) (secret : ρ → Prop)
  /-- The part of a seed that a call must name. -/
  test : ρ → U →+ U
  members : Λ → Finset Id
  /-- The plain rows that a label reads, each with its map, and at most one secret row, which it reads as it is. -/
  (reads : Λ → List (ρ × (U →+ U))) (lead : Λ → Option ρ)
variable (K : Type)
inductive Op
  | row (r : ρ) (y : K → U) | send (j : Id) (l : Λ) (x : K → U) (claim : Option U) | part (r : ρ) (j : Id) (claim : U) | peek (r : ρ) (γ : U)
variable {Id U ρ Λ K}
abbrev Op.Reply : Op Id U ρ Λ K → Type | peek .. => Prop | _ => U
def Op.isPeek : Op Id U ρ Λ K → Bool | peek .. => true | _ => false
/-- One instance of a host for each index. -/
def family {ι Q σ : Type} {R : Q → Type} (h : ι → (x : Q) → σ → PMF (R x × σ)) (y : ι × Q) (s : ι → σ) : PMF (R y.2 × (ι → σ)) :=
  (h y.1 y.2 (s y.1)).map fun r => (r.1, update s y.1 r.2)

variable [LinearOrder Id] [Fintype Id] [Fintype U] (S : Shape Id U ρ Λ)
namespace Shape
structure Ok (ε : ℝ) : Prop where
  held : ∀ r, (S.holders r).Nonempty
  reads : ∀ l, ∀ y ∈ S.reads l, S.holders y.1 ⊆ S.members l
  lead : ∀ l, ∀ r ∈ S.lead l, S.holders r ⊆ S.members l ∧ S.secret r
  large : ∀ r γ, S.secret r → (unif U).map (S.test r) γ ≤ .ofReal ε

/-! ## The real layer -/
variable (Id U ρ Λ) in
/-- Code that reads streams and calls pads. -/
abbrev Ground := Prog (ρ ⊕ Λ × Pads.Call Id U) (Two (fun _ => Id → U) fun _ => U)
def stream (r : ρ) : Ground Id U ρ Λ (Id → U) := call (R := Two (fun _ => Id → U) fun _ => U) (.inl r)
def pad (l : Λ) (x : Pads.Call Id U) : Ground Id U ρ Λ U := call (R := Two (fun _ => Id → U) fun _ => U) (.inr (l, x))
def own (r : ρ) (ω : Id → U) (j : Id) : U := if j ∈ S.holders r then ω j else 0
def total (r : ρ) (ω : Id → U) : U := ∑ j ∈ S.holders r, ω j
/-- All rows of a label with their maps. -/
def rows (l : Λ) : List (ρ × (U →+ U)) := S.reads l ++ (S.lead l).toList.map (·, .id U)
/-- The images of the streams of `j`. -/
def gather (j : Id) : List (ρ × (U →+ U)) → Ground Id U ρ Λ U
  | [] => pure 0
  | y :: l => do let ω ← stream y.1; pure (y.2 (S.own y.1 ω j) + (← gather j l))
/-- One call under the key `κ`. The state holds the rows that have shown. A repeat gives the same value. -/
def code (κ : K) : (x : Op Id U ρ Λ K) → (ρ → Option U) → Ground Id U ρ Λ (x.Reply × (ρ → Option U))
  | .row r y, R => (R r).elim ((fun ω => (y κ - S.total r ω, update R r (some (y κ - S.total r ω)))) <$> stream r) fun o => pure (o, R)
  | .send j l x _, R => do let _ ← pad l (.fix j (x κ + (← S.gather j (S.rows l)))); (·, R) <$> pad l (.reveal j)
  | .part r j _, R => (fun ω => (S.own r ω j, R)) <$> stream r
  | .peek r γ, R => (fun ω => (S.test r (S.total r ω) = γ, R)) <$> stream r
/-- Streams are drawn at their first use, beside one instance of the pads for each label. -/
def ground {σ : Type} (pads : Finset Id → Pads.Call Id U → σ → PMF (U × σ)) :
    (x : ρ ⊕ Λ × Pads.Call Id U) → (ρ → Option (Id → U)) × (Λ → σ) → PMF (Two (fun _ => Id → U) (fun _ => U) x × (ρ → Option (Id → U)) × (Λ → σ))
  | .inl r, s => (ro (fun _ => unif (Id → U)) r s.1).map fun o => (o.1, o.2, s.2)
  | .inr y, s => (family (fun l => pads (S.members l)) y s.2).map fun o => (o.1, s.1, o.2)
/-- The chance that `P` returns true beside the real layer, for a key from `μ`. -/
def real (μ : PMF K) (P : Prog (Op Id U ρ Λ K) Op.Reply Prop) : ℝ := (mean μ fun κ => mean (lawWith (S.ground Pads.real) (P.serve (S.code κ) fun _ => none)
  (fun _ => none, fun _ => (fun _ => none, fun _ => none))) fun r => ind r.1.1).toReal

/-! ## The layer with no key -/
variable (Id U ρ Λ) in
/-- All values that have shown. `seeds` holds a seed once it follows from them, and `some none` if it opened under a sum that is hard to guess. -/
structure Shown where
  rows : ρ → Option U := fun _ => none
  (sent : Λ → Id → Option U := fun _ _ => none) (parts : ρ → Id → Option U := fun _ _ => none)
  seeds : ρ → Option (Option U) := fun _ => none
/-- All of `H` but `j` have shown their values, with this sum. -/
def Last (f : Id → Option U) (H : Finset Id) (j : Id) : Prop := ∀ i ∈ H.erase j, f i ≠ none
def others (f : Id → Option U) (H : Finset Id) (j : Id) : U := ∑ i ∈ H.erase j, (f i).getD 0
/-- The images of the rows under a label, and the messages of the other members. -/
def known (s : Shown Id U ρ Λ) (l : Λ) (j : Id) : U := ((S.reads l).map fun y => y.2 ((s.rows y.1).getD 0)).sum + others (s.sent l) (S.members l) j
def sim : (x : Op Id U ρ Λ K) → Shown Id U ρ Λ → PMF (x.Reply × Shown Id U ρ Λ)
  | .row r _, s => (s.rows r).elim ((unif U).map fun o => (o, { s with rows := update s.rows r (some o) })) fun o => .pure (o, s)
  | .send j l _ T, s => if j ∉ S.members l ∨ s.sent l j ≠ none then .pure ((s.sent l j).getD 0, s) else
      let put (o : U) : Shown Id U ρ Λ := { s with sent := update s.sent l (update (s.sent l) j (some o)) }
      if Last (s.sent l) (S.members l) j then (S.lead l).elim (.pure (T.getD 0 - S.known s l j, put (T.getD 0 - S.known s l j))) fun r =>
        (unif U).map fun o => (o, { put o with seeds := update s.seeds r (some (T.map (o + S.known s l j - ·))) })
      else (unif U).map fun o => (o, put o)
  | .part r j T, s => if j ∉ S.holders r ∨ s.parts r j ≠ none then .pure ((s.parts r j).getD 0, s) else
      let put (o : U) : Shown Id U ρ Λ := { s with parts := update s.parts r (update (s.parts r) j (some o)) }
      let rest := others (s.parts r) (S.holders r) j
      if Last (s.parts r) (S.holders r) j then
        if S.secret r then (s.seeds r).elim ((unif U).map fun o => (o, { put o with seeds := update s.seeds r (some (some (o + rest))) }))
          fun v => .pure (v.getD 0 - rest, put (v.getD 0 - rest))
        else .pure (T - (s.rows r).getD 0 - rest, put (T - (s.rows r).getD 0 - rest))
      else (unif U).map fun o => (o, put o)
  | .peek r γ, s => .pure (∃ v, s.seeds r = some (some v) ∧ S.test r v = γ, s)

variable (Id U ρ Λ K) in
/-- The inputs of the first calls, and whether some call did not fit. -/
structure Inputs where (rows : ρ → K → U := 0) (sent : Λ → Id → K → U := 0) (unfit : Prop := False)
/-- The sum of all inputs under a label, where `j` sends `x`. -/
def sum (g : Inputs Id U ρ Λ K) (l : Λ) (j : Id) (x : K → U) (κ : K) : U :=
  x κ + ∑ i ∈ (S.members l).erase j, g.sent l i κ + ((S.reads l).map fun y => y.2 (g.rows y.1 κ)).sum
def Fits (μ : PMF K) (ε : ℝ) (s : Shown Id U ρ Λ) (g : Inputs Id U ρ Λ K) : Op Id U ρ Λ K → Prop
  | .row r _ => ¬ S.secret r
  | .send j l x T => j ∈ S.members l → s.sent l j = none → Last (s.sent l) (S.members l) j →
      (∀ y ∈ S.reads l, s.rows y.1 ≠ none) ∧ (∀ r ∈ S.lead l, s.seeds r = none) ∧
      T.elim (∃ r ∈ S.lead l, ∀ γ, μ.map (fun κ => S.test r (S.sum g l j x κ)) γ ≤ .ofReal ε) fun v => ∀ κ, S.sum g l j x κ = v
  | .part r j T => j ∈ S.holders r → s.parts r j = none → Last (s.parts r) (S.holders r) j →
      if S.secret r then s.seeds r ≠ some none else s.rows r ≠ none ∧ ∀ κ, g.rows r κ = T
  | .peek r _ => S.secret r
def note (s : Shown Id U ρ Λ) (g : Inputs Id U ρ Λ K) : Op Id U ρ Λ K → Inputs Id U ρ Λ K
  | .row r y => if s.rows r = none then { g with rows := update g.rows r y } else g
  | .send j l x _ => if s.sent l j = none then { g with sent := update g.sent l (update (g.sent l) j x) } else g
  | _ => g
/-- The host `sim` with a record of the inputs. -/
def late (μ : PMF K) (ε : ℝ) (x : Op Id U ρ Λ K) (s : Shown Id U ρ Λ × Inputs Id U ρ Λ K) : PMF (x.Reply × Shown Id U ρ Λ × Inputs Id U ρ Λ K) :=
  (S.sim x s.1).map fun r => (r.1, r.2, { note s.1 s.2 x with unfit := s.2.unfit ∨ ¬ S.Fits μ ε s.1 s.2 x })
end Shape

/-- **The layer holds** (steps 3 and 4 of the proof in proofs/stored-value-cores.md, section 5, for any values). A caller with at most `Q_g` calls of `G` wins
beside the real layer at most as often as it wins or makes a call that
does not fit beside the layer with no key, plus `Q_g ε`. -/
def LayerHolds : Prop := ∀ (Id U ρ Λ K : Type) [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U] (S : Shape Id U ρ Λ) (μ : PMF K) (ε : ℝ)
  (P : Prog (Op Id U ρ Λ K) Op.Reply Prop) (Qg : ℕ), 0 ≤ ε → S.Ok ε → P.Calls Op.isPeek Qg →
  S.real μ P ≤ (mean (lawWith (S.late μ ε) P ({}, {})) fun r => ind (r.1 ∨ r.2.2.unfit)).toReal + Qg * ε
end HelpersCores.Wire
