import Graupel.Keygen.Program.Statement.Fixed
import Graupel.Keygen.Program.Proof.Wire.Real
import Graupel.Keygen.Program.Proof.Wire.Ideal
/-! # The middle step from the new start

This is the one step that reads the start. Its invariant asks that the rows of slot 0 hold the matrices that the start names. -/
noncomputable section
namespace Graupel.Keygen.Program.Fixed
open Classical Finset Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face Rules Crs Tossed nth)
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {Γ : Suite G} (ρ : Rules G) (L : Limits)

/-- The adversary behind the channel code, from the new start. -/
def wired {F : Face G} (A : MoulinUnaided.EngineWire.Attacker F Γ α) (x : F.I × Crs G) : MoulinUnaided.EngineWire.Code F Γ α :=
  Prod.fst <$> (A x).serve (wire L x.2.W) (desk L x.2.W)
/-- Points differ within a committee, so the row of a party in slot 0 holds the matrix at its point. -/
theorem seeded_rows (hG : G.Ok) (c : Matrices) (h a m) (e : (desk (G := G) L fun j => nth c (G.point j - 1)).seeded (h, a) = some m)
    (j) (hj : j ∈ G.on h) : fixedRows L G c (row a j) = some (nth m (G.point j - 1)) := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  have p := hG.1
  have x : ∃ i ∈ G.on L.first, G.point i = G.point j - 1 + 1 := ⟨j, hj, by grind⟩
  have marked : j ∈ G.C ↔ Marked L G (G.point j - 1) := ⟨fun c => ⟨j, mem_inter.2 ⟨hj, c⟩, rfl⟩, fun ⟨i, hi, _⟩ =>
    point_inj hG (mem_inter.1 hi).1 hj (by grind) ▸ (mem_inter.1 hi).2⟩
  refine (if_pos ⟨rfl, marked⟩).trans (congrArg some (.symm ((dif_pos (by grind)).trans ((dif_pos x).trans ?_))))
  exact congrArg (nth c) (Nat.sub_eq_of_eq_add x.choose_spec.2)
theorem middle (K : Rest G α) {A : MoulinUnaided.EngineWire.Attacker K.face Γ α} {n q} (hG : G.Ok) (hρ : ρ.Ok) (hK : Blind K) (hA : Bounded A n q) :
    (Env.random K.ν).Pr (midGame ρ (K.after ρ.lay) (wired L A)) ≤ (Env.random K.ν).Pr (hybGame ρ L (K.after ρ.lay) (wired L A)) := by
  unfold midGame constants
  erw [LawfulMonad.bind_assoc]
  refine Cp.pr (V := K.V) ((Cp.refl _).bind ?_) _
  rintro s₀ _ rfl
  refine Cp.same _ fun c _ => ?_
  let s : Crs G := { s₀ with W := fun j => nth c (G.point j - 1) }
  let f (r : K.I × K.σ) := (r.1, r.2, ([] : Tossed G))
  refine Cp.bind (Cp.map (f := f) (f' := f) (Rel₂ := fun a b => a = b ∧ a.2.2 = []) ((Cp.refl K.init).mono ?_)) ?_
  · rintro r _ rfl; exact ⟨rfl, rfl⟩
  rintro ⟨i, k, _⟩ _ ⟨rfl, rfl⟩
  let u : St K Γ := ⟨0, fun _ => none, ⟨[], [], [], []⟩, fun _ => none, .init _, fixedRows L G c, fun _ _ _ => default, k, [], []⟩
  have no {β : Type} {y : β} {P : Prop} (h : none = some y) : P := nomatch h
  have := tri_all (s := s) (L := L) hG hρ hK shapes nevers plants (fun _ _ _ _ _ => rfl) (A (i, s)) n (desk L s.W) u (hA.messages _)
    ⟨nofun, fun _ _ => rfl, nofun, nofun, fun _ _ _ _ _ h => absurd rfl h, nofun, nofun, fun _ _ _ => no, fun _ _ _ _ _ => no, nofun,
      seeded_rows L hG c, fun a z h => absurd (if_neg fun e => z e.1) h⟩ (by simpa [u] using hA.tosses)
  refine Cp.bind (Tri.map (Q := fun a b _ => a = b) (this.mono fun _ _ _ h => congrArg _ h)) ?_
  rintro ⟨a, _⟩ ⟨_, _⟩ ⟨u', rfl, rfl, rfl⟩
  exact Cp.refl _
end Graupel.Keygen.Program.Fixed
