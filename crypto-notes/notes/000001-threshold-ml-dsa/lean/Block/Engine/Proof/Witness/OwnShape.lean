import Block.Engine.Proof.FactsMaps
import Block.Engine.Proof.Witness.OwnItems
import MoulinUnaided.Proof.EngineWitness.OwnShape
open MoulinBlock.Engine
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (In_low In_one_all In_six In_strand In_zero)
export MoulinUnaided.Engine (Witness.Mine.pos_zero Witness.Mine.stride_dvd)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Mine
open Classical Finset
open Moulin.Engine.Sound (in_pos)
variable {G : Setup} {D : Scene G} {j : Party G} {τ : Tape G} {γ : O}
attribute [local irreducible] cen pos upload onCo strand low Moulin.Engine.fold lift uncell poly

theorem in_plain (hr : D.s.Rings) {w : Moulin.Engine.Part G → O} (hw : ∀ p, In p.stride (w p)) (l : Relation G) :
    In l.stride (D.plain w l) := by
  have h16 : 16 ∣ 16384 := by norm_num
  have h128 : 128 ∣ 16384 := by norm_num
  rcases l with (⟨i, e⟩ | g | _ | g | r | c)
  · exact In_sum h16 _ _ fun e' _ => (hr.1 e e').mul h16 (hw (.rk i e'))
  · exact (In_sum h16 _ _ fun i _ => In_sum h16 _ _ fun e _ => (hr.2 i g e).mul h16 (hw (.rk i e))).add h16
      ((In_strand h16 _ _).smul h16 _)
  · exact In_one_all _
  · exact (In_low _ _).add h128 ((hw (.cn g)).smul h128 _)
  · exact In_one_all _
  · exact In_zero h128
theorem in_hide {w : Moulin.Engine.Part G → O} (hw : ∀ p, In p.stride (w p)) (g : Fin 42) : In 128 (D.hide w g) :=
  (In_low _ _).add (by norm_num) (hw (.cn g))
theorem in_map (hr : D.s.Rings) {w : Moulin.Engine.Part G → O} (hw : ∀ p, In p.stride (w p)) (l : Relation G) : In l.stride (D.map w l) := by
  rcases l with (⟨i, e⟩ | g | _ | g | r | c)
  exacts [in_plain hr hw _, in_plain hr hw _, in_plain hr hw _, in_plain hr hw _, in_plain hr hw _,
    (In_Ξ D ..).sub (stride_dvd (.cl c)) (in_hide hw _)]
variable (h : τ.Sized j)
include h
theorem in_mask (p : Moulin.Engine.Part G) : In p.stride (τ.mask p) := by
  rcases p with (_ | _ | _ | ⟨i, e⟩ | g | r)
  exacts [In_one_all _, In_one_all _, In_one_all _, (h.mw _).1, (h.mw _).1, In_one_all _]
theorem in_noise (l : Relation G) : In l.stride (τ.noise l) := by
  rcases l with (⟨i, e⟩ | g | _ | g | r | c)
  exacts [(h.me _).1, (h.me _).1, In_one_all _, (h.me _).1, In_one_all _, (h.me _).1]
theorem in_first (hr : D.s.Rings) (l : Relation G) : In l.stride (pos Q0 (D.plain τ.x.w l + τ.x.e l + 0)) :=
  in_pos (stride_dvd l) _ (((in_plain hr (fun p => (h.w p).1) l).add (stride_dvd l) (h.e l).1).add (stride_dvd l)
    (In_zero (stride_dvd l)))
theorem in_tau (hr : D.s.Rings) (l : Relation G) (N : ℕ) : In l.stride (pos N (D.map τ.mask l + τ.noise l)) :=
  in_pos (stride_dvd l) _ ((in_map hr (in_mask h) l).add (stride_dvd l) (in_noise h l))
theorem in_sent (hr : D.s.Rings) (hγ : In 128 γ) (f : MoulinBlock.Engine.Field G) : In f.stride (τ.sent D j γ f) := by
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
theorem sent_apart {i : Party G} (hi : i ≠ j) (f : MoulinBlock.Engine.Field G) (hf : f.Of i) : τ.sent D j γ f = 0 := by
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
theorem shaped (hr : D.s.Rings) (hγ : In 128 γ) : Shaped j (τ.sent D j γ) :=
  fun f => ⟨in_sent h hr hγ f, fun _ hi => sent_apart h hi f⟩
end MoulinBlock.Engine.Witness.Mine
