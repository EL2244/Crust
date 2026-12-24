import Model.Lighter.StDef
import Model.Lighter.GaMass
import Model.PF.FilterB
/-! The hidden start of the strings μ is not met. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
namespace Hide
theorem ar {a b c x y e η : Rat} (h1 : a ≤ b + (x * e + η)) (h2 : b ≤ c + y * e) : a ≤ c + ((x + y) * e + η) := by grind
theorem lift {β : Type} (d : Dist β) {f g : β → Rat} {c : Rat} (hc : 0 ≤ c) (h : ∀ x, d.Supp x → f x ≤ g x + c) : d.E f ≤ d.E g + c := by
  refine Rat.le_trans (E_mono_supp h) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const d hc fun _ _ => Rat.le_refl)
theorem hidden {Q B α σ W : Type} {D : Dist W} (c : Q → Nat) (bad : W → Q → Prop) {st : Step σ Q B} {st' : W → Step σ Q B}
    (h : ∀ y s q, st' y s q = if bad y q then .zero else st s q) {ε η : Rat} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hb : ∀ q, D.E (fun y => ind (decide (bad y q))) ≤ (c q : Rat) * ε) {g : α × σ → Rat} {g' : W → α × σ → Rat} (ht : ∀ y, Test (g' y))
    (hg : ∀ r, g r ≤ D.E (fun y => g' y r) + η) (T : Prog Q B α) (n : Nat) (hT : Budget c T n) (s : σ) :
    (T.run st s).E g ≤ D.E (fun y => (T.run (st' y) s).E (g' y)) + ((n : Rat) * ε + η) := by
  have pos : ∀ m : Nat, 0 ≤ (m : Rat) * ε + η := fun m => Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hε) hη
  induction T generalizing n s with
  | ret x =>
    simp only [run, E_pure]
    have := hg (x, s)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hε
    grind
  | ask q k ih =>
    simp only [run, E_bind]
    have e : (n : Rat) = ((n - c q : Nat) : Rat) + (c q : Rat) := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel hT.1]
    rw [e]
    refine ar (lift _ (pos _) fun r _ => ih r.1 _ (hT.2 r.1) r.2) ?_
    rw [E_comm]
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (hb q))
    rw [← E_add]
    refine E_mono _ fun y => ?_
    rw [h]
    by_cases b : bad y q
    · simp only [b, if_true, E_zero_dist, decide_true, ind_true, Rat.zero_add]
      exact E_test_le_one _ fun r => ⟨E_test_nonneg _ (ht y), E_test_le_one _ (ht y)⟩
    · simp only [b, if_false, decide_false, ind_false, Rat.add_zero]
      exact Rat.le_refl
  | coin d k ih =>
    simp only [run, E_bind]
    rw [E_comm]
    exact lift _ (pos n) fun b hb' => ih b n (hT b hb') s
theorem same {y y' : Y} (h1 : (bytesOf y).take 55 = (bytesOf y').take 55) (h2 : ∀ i : Fin 9, y ⟨55 + i, by omega⟩ = y' ⟨55 + i, by omega⟩) : y = y' := by
  funext i
  by_cases c : i.val < 55
  · have a := PF.bytesOf_getD y i.isLt
    have b := PF.bytesOf_getD y' i.isLt
    have e := congrArg (fun l : List Nat => l.getD i.val 0) h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, c, if_true] at e a b
    exact Fin.ext (by rw [← a, ← b]; exact e)
  · have := h2 ⟨i.val - 55, by omega⟩
    have e : (⟨55 + (i.val - 55), by omega⟩ : Fin 64) = i := Fin.ext (by show 55 + (i.val - 55) = i.val; omega)
    simpa only [e] using this
theorem num : ((256 ^ 9 : Nat) : Rat) / ((256 ^ 64 : Nat) : Rat) ≤ 1 / 2 ^ 440 := by decide +kernel
theorem rare (x : Bytes) : (unif (MM.univ Y)).E (fun y => ind (decide (Pre55 y x))) ≤ 1 / 2 ^ 440 := by
  have c : MM.card Y = 256 ^ 64 := by rw [MM.card_fun, MM.card_fin, MM.card_fin]
  have c' : MM.card (Fin 9 → Fin 256) = 256 ^ 9 := by rw [MM.card_fun, MM.card_fin, MM.card_fin]
  have a : MM.cnt (fun y : Y => Pre55 y x) ≤ 256 ^ 9 := by
    have := MM.cnt_le_of_inj (p := fun y : Y => Pre55 y x) (q := fun _ : Fin 9 → Fin 256 => True) (fun y i => y ⟨55 + i, by omega⟩)
      (fun _ _ => trivial) fun a b ha hb e => same (ha.symm.trans hb) fun i => congrFun e i
    rwa [MM.cnt_true, c'] at this
  have p := PF.Pr_unifT (fun y : Y => Pre55 y x)
  refine Rat.le_trans (le_of_eq' p) (Rat.le_trans ?_ num)
  rw [c, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 a) (inv_nonneg' Rat.natCast_nonneg)
def Bad (y : Y) (q : CallS) : Prop := ∃ x, q = .base (.hash x) ∧ Pre55 y x
theorem step_eq (y : Y) (σ : PS Got Ph) (q : CallS) : K.stepK sb A k (some y) σ q = if Bad y q then .zero else K.stepK sb A k none σ q := by
  cases q with
  | base c => cases c <;> simp [stepK, Bad]
  | _ => simp [stepK, Bad]
theorem p440 : (0 : Rat) ≤ 1 / 2 ^ 440 := by decide +kernel
theorem bad_le (q : CallS) : (unif (MM.univ Y)).E (fun y => ind (decide (Bad y q))) ≤ (q.isHash : Rat) * (1 / 2 ^ 440) := by
  by_cases h : ∃ x, q = .base (.hash x)
  · obtain ⟨x, rfl⟩ := h
    show _ ≤ ((1 : Nat) : Rat) * _
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    refine Rat.le_trans (le_of_eq' (E_congr _ fun y => ?_)) (rare x)
    congr 1
    simp [Bad]
  · refine E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg p440) fun y _ => ?_
    rw [decide_eq_false fun ⟨x, e, _⟩ => h ⟨x, e⟩]
    exact Rat.mul_nonneg Rat.natCast_nonneg p440
theorem fin_le {v : Rat} (hv : 0 ≤ v ∧ v ≤ 1) (x : Bytes) :
    v ≤ (unif (MM.univ Y)).E (fun y => if ∃ y', some y = some y' ∧ Pre55 y' x then 0 else v) + 1 / 2 ^ 440 := by
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (rare x))
  rw [← E_add]
  refine Rat.le_trans (le_of_eq' (PF.E_one (PF.unifT_mass (α := Y)) v).symm) (E_mono _ fun y => ?_)
  by_cases b : Pre55 y x
  · rw [if_pos ⟨y, rfl, b⟩, decide_eq_true b, ind_true, Rat.zero_add]; exact hv.2
  · rw [if_neg (fun ⟨_, e, g⟩ => b (Option.some.inj e ▸ g)), decide_eq_false b, ind_false, Rat.add_zero]; exact Rat.le_refl
theorem total0 : ((2 ^ 129 : Nat) : Rat) * (1 / 2 ^ 440) + 1 / 2 ^ 440 ≤ 1 / 2 ^ 310 := by decide +kernel
theorem ar' {a b c e t q Q : Rat} (h : a ≤ b + (q * e + e)) (h1 : q * e ≤ Q * e) (h2 : Q * e + e ≤ t) (h3 : b = c) : a ≤ c + t := by grind
theorem ft (ζ : Int) (x : Sol) (σ : St) : 0 ≤ K.finS sb A k ζ x σ ∧ K.finS sb A k ζ x σ ≤ 1 := K.fin_test sb A ζ _ _ _ _
theorem test_end (ζ : Int) (y : Y) : Test fun r : Sol × PS Got Ph =>
    if ∃ y', some y = some y' ∧ Pre55 y' (bytesOf r.1.μ) then 0 else K.finS sb A k ζ r.1 r.2.low := fun r => by
  by_cases c : ∃ y', some y = some y' ∧ Pre55 y' (bytesOf r.1.μ)
  · simp only [c, if_true]; exact ⟨Rat.le_refl, by decide⟩
  · simp only [c, if_false]; exact ft ζ _ _
theorem whole (ζ : Int) {T : Prog CallS AnsS Sol} {q : Nat} (h1 : Prog.Budget CallS.isHash T q) :
    K.winK sb A k none ζ T ≤ (Dist.unif (MM.univ Y)).E (fun y => K.winK sb A k (some y) ζ T) + ((q : Rat) * (1 / 2 ^ 440) + 1 / 2 ^ 440) :=
  hidden CallS.isHash Bad step_eq p440 p440 bad_le (test_end ζ) (fun r => by
    rw [if_neg fun ⟨_, e, _⟩ => by cases e]
    exact fin_le (ft ζ _ _) _) T q h1 .init
end Hide
theorem hop_hide (ζ : Int) {T : Prog CallS AnsS Sol} {q : Nat} (hq : q ≤ 2 ^ 129) (h1 : Prog.Budget CallS.isHash T q) :
    K.winK sb A k none ζ T ≤ (Dist.unif (MM.univ Y)).E (fun y => K.winK sb A k (some y) ζ T) + 1 / 2 ^ 310 := by
  have h := Hide.whole (K := K) (sb := sb) (A := A) (k := k) ζ h1
  exact Hide.ar' h (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hq) Hide.p440) Hide.total0 rfl
end Lighter.Layer
