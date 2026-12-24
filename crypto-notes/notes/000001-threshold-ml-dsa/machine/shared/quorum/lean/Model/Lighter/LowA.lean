import Model.Lighter.StPool
import Model.Lighter.StPlant
import Model.Lighter.StKeep
import Model.Lighter.StHide
import Model.Lighter.StLow
import Model.Lighter.StUniq
import Model.Lighter.StBudget
import Model.Lighter.Apart
import Model.Lighter.GaFlat
import Model.Lighter.GaPlant
import Model.Lighter.GaRec
import Model.Lighter.GaComp
import Model.Lighter.GaSim
/-! The hops in a row, for one key and one matrix. -/
set_option exponentiation.threshold 5000
set_option maxHeartbeats 40000
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
attribute [local irreducible] unifNat draws prodF sumTo unif
namespace Sp
theorem a1 {a b c d e u x : Rat} (h1 : a ≤ b) (h2 : b ≤ c + u) (h3 : c ≤ d + u) (h4 : d ≤ e) (h5 : 0 ≤ x) : a ≤ e + (u + u + x) := by grind
theorem a2 {a e u x : Rat} (h1 : a ≤ 1) (h2 : 0 ≤ e) (h3 : 0 ≤ u) (h4 : 1 ≤ x) : a ≤ e + (u + u + x) := by grind
theorem a3 {a b : Rat} (h : 0 ≤ a) : 1 ≤ a + 1 ∧ (0 ≤ b → 1 ≤ 1 + b) := ⟨by grind, fun _ => by grind⟩
theorem a4 {a b u v : Rat} (h1 : a ≤ u) (h2 : b ≤ v) : a + b ≤ u + v := by grind
noncomputable def low (K : Layer) (sb : Ball) (A : Mat) (k : Key) (ζ : Int) (T : Prog Call Ans Sol) : Rat :=
  (T.run (K.step sb A k) ⟨[], [], 0, []⟩).E fun r => K.finS sb A k ζ r.1 r.2
theorem low_eq (ζ : Int) (T : AdvS) (xa : Rho → Mat) : low K sb (xa (K.rho k.sd)) k ζ (K.toLow T xa sb) =
    (unif (MM.univ Y)).E fun y => K.winLow sb (xa (K.rho k.sd)) k y ζ (T xa sb) := by
  simp only [low, toLow, run, step, if_true, E_bind, E_pure, E_run_map, winLow, keyAns']
noncomputable def bad (K : Layer) (A : Mat) : Rat := ind (decide (¬ K.Uniq A)) +
  ind (decide (∃ w ν ν', ν < 2 ^ 15 ∧ ν' < 2 ^ 15 ∧ ν ≠ ν' ∧ ∀ n, n < K.d2 → K.cand A w ν n = K.cand A w ν' n))
theorem bad_nonneg : 0 ≤ bad K A := Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
theorem bad_le (hF : K.Full) (hL : K.toLevel.Ok) : K.matLaw.E (bad K) ≤ 1 / 2 ^ 2800 + 1 / 2 ^ 4500 := by
  have a := uniq_rare hL hF.1
  have b := apart K hL hF.1
  unfold bad
  rw [E_add]
  exact a4 a b
theorem at_key (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (ζ : Int) {T : AdvS} {q Q : Nat} (hq : q ≤ 2 ^ 255) (hQ : Q ≤ 2 ^ 61) (xa : Rho → Mat)
    (h1 : Budget CallS.isHash (T xa sb) q) (h2 : Budget CallS.isSample (T xa sb) Q) :
    K.winS0 sb (xa (K.rho k.sd)) k ζ (T xa sb) ≤ low K sb (xa (K.rho k.sd)) k ζ (K.toLow T xa sb) + (Lighter.lossH q + Lighter.lossH q + bad K (xa (K.rho k.sd))) := by
  have c0 : (0 : Rat) ≤ Lighter.lossH q := Lighter.lossH_nn q
  have l0 : 0 ≤ low K sb (xa (K.rho k.sd)) k ζ (K.toLow T xa sb) := E_nonneg _ fun _ => (K.fin_test _ _ _ _ _ _ _).1
  have w1 : K.winS0 sb (xa (K.rho k.sd)) k ζ (T xa sb) ≤ 1 := E_test_le_one _ fun _ => K.fin_test _ _ _ _ _ _ _
  have b0 := bad_nonneg (K := K) (A := xa (K.rho k.sd))
  by_cases hU : K.Uniq (xa (K.rho k.sd))
  · by_cases hA : K.Apart (xa (K.rho k.sd))
    · have a := hop_pool (K := K) (sb := sb) (A := xa (K.rho k.sd)) (k := k) ζ (T xa sb)
      have b := hop_fresh (sb := sb) (k := k) hK hF hL hU hA ζ hq hQ h1 h2
      have c := hop_hide (K := K) (sb := sb) (A := xa (K.rho k.sd)) (k := k) ζ hq h1
      have d := E_mono (unif (MM.univ Y)) fun y => hop_low (sb := sb) (k := k) hK hF hL hA y ζ (T xa sb)
      rw [hop_keep] at b
      rw [← low_eq] at d
      exact a1 a b c d b0
    · have : 1 ≤ bad K (xa (K.rho k.sd)) := by
        unfold bad
        rw [decide_eq_true (p := ∃ w ν ν', _) (Classical.byContradiction fun g => hA fun w ν ν' a b c =>
          Classical.byContradiction fun e => g ⟨w, ν, ν', a, b, e, c⟩), ind_true]
        exact (a3 (b := 0) (ind_nonneg _)).1
      exact a2 w1 l0 c0 this
  · have : 1 ≤ bad K (xa (K.rho k.sd)) := by
      unfold bad
      rw [decide_eq_true hU, ind_true]
      exact (a3 Rat.le_refl).2 (ind_nonneg _)
    exact a2 w1 l0 c0 this
theorem num2 {q : Nat} : (Lighter.lossH q + Lighter.lossH q + (1 / 2 ^ 2800 + 1 / 2 ^ 4500) : Rat) ≤ 1 / 2 ^ 300 + 2 * overH q :=
  two_lossH q (by decide +kernel)
end Sp

theorem winOf_test {P : Type} (sb : Ball) (A : Mat) (ζ : Int) (t : Vq) (d : P) (st : Step (Flat P) Call Ans) (T : Prog Call Ans Sol) :
    0 ≤ K.winOf sb A ζ t d st T ∧ K.winOf sb A ζ t d st T ≤ 1 :=
  ⟨E_nonneg _ fun _ => (K.fin_test sb A ζ t _ _ _).1, E_le_const _ (by decide) fun _ _ => (K.fin_test sb A ζ t _ _ _).2⟩
/-- The program without phases. -/
noncomputable def lowP (K : Layer) (sb : Ball) (A : Mat) (T : Prog CallS AnsS Sol) : Prog Call Ans Sol := K.toLow (fun _ _ => T) (fun _ => A) sb
theorem winS0_le_one (ζ : Int) (T : Prog CallS AnsS Sol) : K.winS0 sb A k ζ T ≤ 1 := E_test_le_one _ fun _ => K.fin_test _ _ _ _ _ _ _
/-- The success of the simulation. -/
noncomputable def winSim (K : Layer) (sb : Ball) (A : Mat) (H : Sims) (ζ : Int) (t : Vq) (sd : Nat → Nat) (T : Prog Call Ans Sol) : Rat :=
  ((((T.via (K.serve sb A sd (fun _ => 0) (K.simLaws sb A H t)) (.init .done)).map Prod.fst).bind
    fun x => K.check ζ sb A (fun i => t i + x.sh i) x).out sysH).Pr id
theorem C_nonneg {H : Ana} (hH : H.Holds K) (Q : Nat) : 0 ≤ H.C Q := by
  obtain ⟨_, p1, p2, p3, p4, _, p6, p7⟩ := hH.pos
  have o : ∀ {x : Rat}, 1 ≤ x → 0 ≤ x := Rat.le_trans (by decide)
  exact Rat.mul_nonneg (Rat.mul_nonneg (o p6) (o p7)) (Rat.pow_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (Rat.pow_nonneg (o p3))) (o p2)))
end Lighter.Layer
