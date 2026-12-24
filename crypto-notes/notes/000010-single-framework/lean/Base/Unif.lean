import Base.Arith
import Base.Prog

namespace Unif
open Arith

/-- Uniform on a finite type. -/
noncomputable def unifT (α : Type) [FinT α] : Skel.Dist α := Skel.Dist.unif (univ α)

end Unif

namespace Unif
open Arith Skel Skel.Dist Classical

theorem lsum_ind {α : Type} (l : List α) (p : α → Prop) :
    Skel.lsum l (fun a => ind (decide (p a))) = (l.countP fun a => decide (p a) : Nat) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Skel.lsum_cons, ih, List.countP_cons]
    by_cases h : p a <;> simp [h, Rat.add_comm]
theorem unifT_E {α : Type} [FinT α] (g : α → Rat) : (unifT α).E g = Skel.lsum (univ α) g / (card α : Nat) := by
  unfold unifT card; rw [E_unif]; grind
theorem unifT_Pr {α : Type} [FinT α] (p : α → Prop) : (unifT α).Pr (fun a => decide (p a)) = (cnt p : Nat) / (card α : Nat) := by
  unfold Pr; rw [unifT_E, lsum_ind]; rfl
theorem unifT_mass (α : Type) [FinT α] [h : Nonempty α] : (unifT α).mass = 1 :=
  mass_unif fun e => by obtain ⟨a⟩ := h; have := mem_univ a; rw [e] at this; cases this

end Unif

namespace Unif
open Arith Classical

theorem lsum_perm' {α : Type} {l m : List α} (h : l.Perm m) (g : α → Rat) : Skel.lsum l g = Skel.lsum m g := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [Skel.lsum_cons, ih]
  | swap x y l => simp only [Skel.lsum_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem unifT_bij {α β : Type} [FinT α] [FinT β] (f : α → β) (g : β → α) (h1 : ∀ a, g (f a) = a) (h2 : ∀ b, f (g b) = b)
    (G : β → Rat) : (unifT α).E (fun a => G (f a)) = (unifT β).E G := by
  rw [unifT_E, unifT_E, card_eq_of_inv f g h1 h2, ← Skel.lsum_map (univ α) f G]
  congr 1
  refine lsum_perm' ((List.perm_ext_iff_of_nodup ?_ nodup_univ).2 fun b => ⟨fun _ => mem_univ b, fun _ => ?_⟩) G
  · exact nodup_map_of_injOn f nodup_univ fun a _ b _ e => by rw [← h1 a, e, h1]
  · exact List.mem_map.2 ⟨g b, mem_univ _, h2 b⟩

end Unif

namespace Unif
open Skel Skel.Dist Classical

theorem map_mass {γ δ : Type} (d : Dist γ) (f : γ → δ) : (d.map f).mass = d.mass := by simp [mass]

end Unif

namespace Comp.Mac
open Skel Unif Arith Classical

theorem unif_point {γ : Type} [FinT γ] (a : γ) : (unifT γ).E (fun x => ind (decide (x = a))) = 1 / ((card γ : Nat) : Rat) := by
  have := Unif.unifT_Pr (fun x : γ => x = a)
  rw [cnt_eq_one] at this
  exact this

end Comp.Mac
