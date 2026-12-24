import Graupel.Keygen.Links.Statement.Cut
import MoulinUnaided.Proof.Active.EnginePlan
/-! # The three games for sides that are cut by session

These are the games of MoulinUnaided.Proof.Active.EnginePlan, where a side names its session and the start holds the fixed matrices. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.BySession
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
export Graupel.Keygen.Links.Cut (Session session opened Sides Cutter Marks marking game chance Guard Guard.alone afresh guard padded guarded Asks)
export Graupel.Keygen.Program.Fixed (desk openParts compileParts)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

def floor (k : K.σ) : Floor K Γ := (desk L s.W, (⟨[], [], 0⟩, k), .init _, fun _ _ => none)
abbrev Padded (F : Face G) (Γ : Suite G) := ((Move F Γ ⊕ Small Γ) ⊕ Sides G) ⊕ Read G
abbrev Padded.Ans : Padded F Γ → Type := Two (Two (Asking F Γ) fun _ => Unit) fun _ => Wide.Ans Γ
/-- The adversary with its layer of pads, on a host `h` over the oracles that `ora` reaches. It wins if the later game says so and `ok` holds. -/
def play {Q σ : Type} {R : Q → Type} (ora : (y : K.Z) → Prog Q R (K.V y))
    (h : Crs G → (x : Padded F Γ) → σ → Prog Q R (x.Ans × σ)) (start : Crs G → K.σ → σ) (last : σ → K.σ) (ok : σ → Prop)
    (A : Cutter F Γ α) : Prog Q R Prop := do
  let s ← constants
  let y ← K.init.via ora
  let r ← (Prod.fst <$> (A (y.1, s)).serve (padded Φ) (.init, ⊥)).serve (h s) (start s y.2)
  (fun v => v = true ∧ ok r.2) <$> (K.last r.1 (last r.2)).via ora
def _root_.Graupel.Keygen.Links.Cut.Marks.mark (T : Marks G) (i : Option (Party G)) (h : Session G) : Marks G :=
  { T with read := fun j k => T.read j k ∨ i = some j ∧ k = h }
def _root_.Graupel.Keygen.Links.Cut.Marks.more (T : Marks G) (p : Sides G) : Marks G := ⟨T.cut ⊔ p, T.read, T.late ∨ ∃ i h, p i h ∧ T.read i h⟩
def primOne : (y : K.Z ⊕ Prim Γ) → Named Γ × Marks G → One K Γ (Two K.V (Prim.Ans Γ) y × Named Γ × Marks G)
  | .inl y, u => .ask (.inl y) fun r => .ret (r, u)
  | .inr x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> (keyed x u.1).serve (fun y T =>
      .ask (.inr (x.reader.filter (T.cut · (session (.inl y.2))), .inl y.2)) fun r => .ret (r.1, T.mark x.reader (session (.inl y.2)))) u.2
def hostOne : (x : Padded F Γ) → Floor K Γ × Named Γ × Marks G → One K Γ (x.Ans × Floor K Γ × Named Γ × Marks G)
  | .inl (.inl x), u => (fun r => (r.1.1, r.1.2, r.2)) <$> (core ρ L s K x u.1).serve (primOne K) u.2
  | .inl (.inr p), u => pure ((), u.1, u.2.1, u.2.2.more p)
  | .inr y, u => .ask (.inr y) fun r => .ret (r, u)
def gameOne (A : Cutter F Γ α) : One K Γ Prop := play Φ K (fun y => .ask (.inl y) .ret) (fun s => hostOne ρ L s K)
  (fun s k => (floor L s K k, fun _ _ _ => default, ⟨⊥, ⊥, False⟩)) (·.1.2.1.2) (¬ ·.2.2.late) A
def readBy (i : Option (Party G)) (y : Handle G × In G) (u : Marks G × Own Γ) : Probing K Γ ((Γ.Tag × Dealt) × Marks G × Own Γ) :=
  (i.filter (u.1.cut · (session (.inl y.2)))).elim (.ask (.inl (.inr y)) fun r => .ret (r, u.1.mark i (session (.inl y.2)), u.2)) fun j =>
    (fun r => (r.1, u.1.mark i (session (.inl y.2)), r.2)) <$> lookup u.2 (j, y.2)
def readAll (x : Prim Γ) (u : Named Γ × Marks G × Own Γ) : Probing K Γ (x.Ans × Named Γ × Marks G × Own Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (keyed x u.1).serve (readBy K x.reader) u.2
def primTwo : (y : K.Z ⊕ Prim Γ) → Named Γ × Marks G × Own Γ → Probing K Γ (Two K.V (Prim.Ans Γ) y × Named Γ × Marks G × Own Γ)
  | .inl y, u => .ask (.inl (.inl y)) fun r => .ret (r, u)
  | .inr (.test e j i d x t), u => let y : In G := .inl (e, j, i, between j i d, x)
      if j ∉ G.C ∧ j ≠ i ∧ u.2.1.cut i (session (.inl y)) then .ask (.inr ((i, y), t)) fun r => .ret (r, u.1, u.2.1.mark i (session (.inl y)), u.2.2)
      else readAll K (.test e j i d x t) u
  | .inr x, u => readAll K x u
abbrev StTwo (Γ : Suite G) := Pads Γ × Floor K Γ × Named Γ × Marks G × Own Γ
def hostTwo : (x : Padded F Γ) → StTwo K Γ → Probing K Γ (x.Ans × StTwo K Γ)
  | .inl (.inl x), u => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (core ρ L s K x u.2.1).serve (primTwo K) u.2.2
  | .inl (.inr p), u => pure ((), u.1, u.2.1, u.2.2.1, u.2.2.2.1.more p, u.2.2.2.2)
  | .inr y, u => (fun r => (r.1, r.2, u.2)) <$> lookup u.1 y
def gameTwo (A : Cutter F Γ α) : Probing K Γ Prop := play Φ K (fun y => .ask (.inl (.inl y)) .ret) (fun s => hostTwo ρ L s K)
  (fun s k => (fun _ => none, floor L s K k, fun _ _ _ => default, ⟨⊥, ⊥, False⟩, fun _ => none)) (·.2.1.2.1.2) (¬ ·.2.2.2.1.late) A
abbrev StThree (Γ : Suite G) := Pads Γ × Guard G × Floor K Γ × Named Γ
def hostThree : (x : Padded F Γ) → StThree K Γ → Open K Γ (x.Ans × StThree K Γ)
  | .inl x, u => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (guard x u.2.1).serve (plainMove ρ L s K) u.2.2
  | .inr y, u => (fun r => (r.1, r.2, u.2)) <$> lookup u.1 y
def gameThree (A : Cutter F Γ α) : Open K Γ Prop := play Φ K (fun y => .ask (.inl y) .ret) (fun s => hostThree ρ L s K)
  (fun s k => (fun _ => none, ⟨⊥, [], fun _ => none, fun _ => False⟩, floor L s K k, fun _ _ _ => default)) (·.2.2.1.2.1.2) (fun _ => True) A
end MoulinUnaided.EngineWire.Apart.BySession
