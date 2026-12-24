import MoulinUnaided.Carries.Witness.EngineParty
import MoulinUnaided.Proof.EngineWitness.OwnShape
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Mine
open Classical Finset
open Moulin.Engine.Sound (in_pos)
variable {G : Setup} {D : Scene G} {j : Party G} {τ : Tape G} {γ : O}
attribute [local irreducible] cen pos upload onCo strand low Moulin.Engine.fold lift uncell poly

variable (h : τ.Sized j)
include h
theorem in_sentC (hr : D.s.Rings) (hγ : In 128 γ) (f : Moulin.Engine.Field G) : In f.stride (τ.sentC D j γ f) := by
  have h16 : 16 ∣ 16384 := by norm_num
  have h128 : 128 ∣ 16384 := by norm_num
  rcases f with ((⟨i, e⟩ | g | _ | g | r | c) | k | r | r | g | p | l | x)
  · exact in_first h hr (.ua i e)
  · exact in_first h hr (.ub g)
  · exact In_one_all _
  · exact in_first h hr (.cb g)
  · exact In_one_all _
  · exact in_pos h128 _ ((In_Ξ D ..).add h128 (h.gm c).1)
  · exact In_one_all _
  · exact In_one_all _
  · exact In_one_all _
  · refine in_pos h128 _ (((in_hide (fun p => (h.w p).1) g).add h128 ?_).add h128 (In_zero h128))
    refine Fin.addCases (m := 6) (n := 36) (motive := fun g => In 128 (Fin.append (six τ.x.ym) τ.x.gm g)) (fun a => ?_) (fun a => ?_) g
    · rw [Fin.append_left]; exact In_six _ _
    · rw [Fin.append_right]; exact (h.gm a).1
  · exact In_one_all _
  · rcases l with (⟨i, e⟩ | g | _ | g | r | c)
    exacts [in_tau h hr (.ua i e) _, in_tau h hr (.ub g) _, In_one_all _, in_tau h hr (.cb g) _, In_one_all _,
      in_tau h hr (.cl c) _]
  · rcases x with (_ | _ | _ | ⟨i, e⟩ | g | r)
    exacts [In_one_all _, In_one_all _, In_one_all _,
      (h.mw (.rk i e)).1.add h16 ((hγ.mono h128 (show 16 ∣ 128 by norm_num)).mul h16 (h.w (.rk i e)).1), In_zero h128, In_one_all _]
theorem sent_apartC {i : Party G} (hi : i ≠ j) (f : Moulin.Engine.Field G) (hf : f.Of i) : τ.sentC D j γ f = 0 := by
  have ha := h.apart i hi
  rcases f with ((⟨i', e⟩ | g | _ | g | r | c) | k | r | r | g | p | (⟨i', e⟩ | g | _ | g | r | c) |
    (_ | _ | _ | ⟨i', e⟩ | g | r)) <;> try exact hf.elim
  all_goals obtain rfl : i' = i := hf
  · show pos Q0 (∑ e', D.s.Ae e e' * τ.x.w (.rk i' e') + τ.x.e (.ua i' e) + 0) = 0
    simp only [fun n => (ha n).1, (ha e).2.1, mul_zero, sum_const_zero, add_zero, pos_zero]
  · show pos _ (∑ e', D.s.Ae e e' * τ.mw (.rk i' e') + τ.me (.ua i' e)) = 0
    simp only [fun n => (ha n).2.2.1, (ha e).2.2.2, mul_zero, sum_const_zero, add_zero, pos_zero]
  · show τ.mw (.rk i' e) + γ * τ.x.w (.rk i' e) = 0
    rw [(ha e).1, (ha e).2.2.1, mul_zero, add_zero]
theorem shapedC (hr : D.s.Rings) (hγ : In 128 γ) : Shaped j (τ.sentC D j γ) :=
  fun f => ⟨in_sentC h hr hγ f, fun _ hi => sent_apartC h hi f⟩
end MoulinUnaided.Engine.Witness.Mine
