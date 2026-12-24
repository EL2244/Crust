import MoulinHelped.Adaptive.Proof.WrapTop
import MoulinHelped.Adaptive.Proof.WrapLinks
import MoulinHelped.Adaptive.Proof.WrapKitsReal
import MoulinHelped.Adaptive.Proof.WrapBothPlan
/-! # One static adversary for both inequalities -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open scoped ENNReal
variable {G : Setup} {α τ : Type} {K : Kit G τ} {g : Oracles} {C : Finset (Party G)}

/-- The output of the static adversary. -/
def told' (C : Finset (Party G)) (z : Stand G) (o : α) : Option (α × List (Party G)) :=
  if z.fallen = C ∧ z.Capped then some (o, z.s.runs.map (·.party)) else none
theorem told'_veil (z : Stand G) (o : α) : told' C (veil C z) o = told' C z o := by
  have e : (veil C z).s.runs.map (·.party) = z.s.runs.map (·.party) := by
    simp only [veil, veilS, List.map_map, comp_def, veilO_who]
  rw [told', told', e]
  exact if_congr (and_congr Iff.rfl (capped_veil z)) rfl rfl
theorem Far.mirror {s : State G} {l o} {h : Held G} (far : Far K C s l o h) : Mirror C s h.s :=
  ⟨far.runs, far.tags, far.stored, far.fast.marks, fun c a hc ha => by
    rw [← far.fast.waits c a hc ha, num, handle, ← List.map_take, List.countP_map]; rfl, far.sessions⟩
theorem fallsOn_eq (S : Set (realKit G g) g C) (pay : α → State G → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) : fallsOn g C pay A =
    val (flagged ((realKit G g).lazy g C)) (fun o z => if z.2 = false then (if z.1.1.fallen = C ∧ z.1.1.Capped then pay o z.1.1.s else 0) else 0) A
      ((.init, ()), false) := by
  let p (o : α) (z : Stand G × Unit) : ℝ≥0∞ := if z.1.fallen = C ∧ z.1.Capped then pay o z.1.s else 0
  have h0 (o z) (e : p o z ≠ 0) : z.1.fallen = C := (by_contra fun c => e (if_neg c) : z.1.fallen = C ∧ z.1.Capped).1
  refine Eq.trans ?_ ((eager_eq_host p h0 (fun _ _ _ _ => rfl) A ()).trans (host_eq_lazy S p h0 (fun o z w t e => ?_) A ()))
  · simp only [fallsOn, realHost_eq g C, ite_and, p]
  · exact if_congr (and_congr Iff.rfl (capped_congr e)) rfl rfl
end MoulinHelped.Adaptive.Wrap
namespace MoulinHelped.Adaptive
open Classical Wrap
theorem wrapsBoth : WrapsBoth := fun G α g C A fit bears => by
  let _ := Bad.of C
  have S : Wrap.Set (realKit G g) g C := ⟨fit, bears, realKit_fine g C⟩
  refine ⟨wrapWith g C (told' C) none A ⟨.init, []⟩, fun pay pay' => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · refine (fallsOn_eq S pay A).trans_le ((lazy_le_static S (told' C) none (fun o z => if z.1.fallen = C ∧ z.1.Capped then pay o z.1.s else 0) (fun o y => heldOf g pay' o y.1) A trivial
      (fun o z e => by_contra fun c => e (if_neg c)) fun o z h sane far lost => ?_).trans_eq (held_worth g C (heldOf g pay') _))
    rw [told'_veil, told']
    split_ifs with c
    · exact (h1 o z.1 h.s sane c.1 far.mirror).trans_eq (if_neg (by simp [lost])).symm
    · exact zero_le
  · refine (held_worth g C (heldOf g pay') _).symm.trans_le ((static_le_lazy S (told' C) none (fun o z => if z.1.fallen = C ∧ z.1.Capped then pay o z.1.s else 0) (fun o y => heldOf g pay' o y.1) A trivial
      (fun y => ite_self _) (fun o y e => if_pos e) fun o z h sane far lost => ?_).trans_eq (fallsOn_eq S pay A).symm)
    rw [told'_veil, told']
    split_ifs with c
    · exact (if_neg (by simp [lost])).trans_le (h1 o z.1 h.s sane c.1 far.mirror)
    · exact (ite_self _).le
end MoulinHelped.Adaptive
