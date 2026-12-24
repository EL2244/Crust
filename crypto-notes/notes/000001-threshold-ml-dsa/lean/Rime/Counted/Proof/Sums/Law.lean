import Rime.Counted.Proof.Base
import Rime.Counted.Proof.Library.Programs.KeyCoin
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option maxRecDepth 8000
namespace Rime.Counted.Fix
open Classical Finset Shared.Games Shared.GamesRime Cost.Val Common
open Cost.Data (code)
open Rime.Counted.Library.Programs.Key (cut_size flip_made)
open Rime.Constants (coin)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ℝ≥0∞} {v : Val} {c : Code} {m n : ℕ} {x : Caps} {φ : Fees}

theorem eq_coin (l : PMF Bool) : l = coin (l true).toReal :=
  Key.bool_ext (by rw [Key.coin_true (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (l.coe_le_one true)),
    ENNReal.ofReal_toReal (l.apply_ne_top _)])
theorem bool_made (l : PMF Bool) : Made 2400 fun c => ∀ (E : Library) [Dice E] (δ : ℝ≥0∞), 1 / 2 ^ 1000 ≤ δ →
    ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, _root_.Cost.Ex E δ J v (sample l) (sized 2) c 13200 := by
  have h1 : (l true).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (l.coe_le_one true)
  have s := cut_size h1
  refine ⟨.comp flip_made.code (.num (Key.cut (l true).toReal)), fun E _ δ hδ Q R J v => ?_, ?_⟩
  · have := (flip_made.spec E δ hδ Q R J _ _ ENNReal.toReal_nonneg h1 ⟨rfl, s⟩).after (v := v) (c' := .num (Key.cut (l true).toReal)) rfl
    rw [← eq_coin l] at this
    exact this.mono (fun _ _ => id) (by omega)
  · have : flip_made.code.size ≤ 1200 := Sized.out
    simp only [Code.size]; omega

section
variable (l : PMF (Fin (n + 1)))
def floors (m : ℕ) : ℕ := ∑ j : Fin (n + 1) with j.val < m, Key.cut (l j).toReal
def marks : List ℕ := (List.range n).map fun j => floors l (j + 1)
def point (u : ℕ) : Fin (n + 1) := ⟨(marks l).countP fun t => decide (t ≤ u),
  Nat.lt_succ_of_le (List.countP_le_length.trans (by simp [marks]))⟩
def law : PMF (Fin (n + 1)) := (unif (Fin (2 ^ 1100))).map fun u : Fin (2 ^ 1100) => point l u
theorem floors_mono {a b : ℕ} (h : a ≤ b) : floors l a ≤ floors l b :=
  sum_le_sum_of_subset fun j => by simp only [mem_filter, mem_univ, true_and]; omega
theorem floors_succ (i : Fin (n + 1)) : floors l (i + 1) = floors l i + Key.cut (l i).toReal := by
  rw [floors, floors, show filter (fun j : Fin (n + 1) => j.val < i + 1) univ = insert i (filter (fun j : Fin (n + 1) => j.val < i) univ) by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega, sum_insert (by simp), add_comm]
theorem floors_le (m : ℕ) : floors l m ≤ 2 ^ 1100 := by
  have h : ∑ j, (l j).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun j _ => l.apply_ne_top j, ← tsum_fintype (L := .unconditional _), l.tsum_coe, ENNReal.toReal_one]
  have : (floors l m : ℝ) ≤ (2 ^ 1100 : ℕ) := calc
    (floors l m : ℝ) ≤ ∑ j, (Key.cut (l j).toReal : ℝ) := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.2 (sum_le_sum_of_subset (filter_subset _ _))
    _ ≤ ∑ j, (l j).toReal * (2 ^ 1100 : ℕ) := sum_le_sum fun j _ => Nat.floor_le (by positivity)
    _ = _ := by rw [← sum_mul, h, one_mul]
  exact_mod_cast this
theorem count_lt (i : ℕ) : ∀ n, (List.range n).countP (fun j => decide (j < i)) = min i n
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.countP_append, count_lt i n]; by_cases h : n < i <;> simp [h] <;> omega
theorem point_at (i : Fin (n + 1)) {k : ℕ} (h : k < Key.cut (l i).toReal) : point l (floors l i + k) = i := by
  refine Fin.ext ?_
  change (marks l).countP _ = _
  rw [marks, List.countP_map, List.countP_congr (l := List.range n) (p := _ ∘ _) (q := fun j => decide (j < i.val)), count_lt, min_eq_left (Nat.le_of_lt_succ i.isLt)]
  intro j _
  simp only [Function.comp, decide_eq_true_eq]
  refine ⟨fun g => by_contra fun e => ?_, fun g => (floors_mono l g).trans (Nat.le_add_right ..)⟩
  have := floors_mono l (show i + 1 ≤ j + 1 by omega); rw [floors_succ] at this; omega
theorem mass (i : Fin (n + 1)) : l i ≤ (law l) i + ((2 ^ 1100 : ℕ) : ℝ≥0∞)⁻¹ := by
  have fit (k : Fin (Key.cut (l i).toReal)) : floors l i + k < 2 ^ 1100 := by
    have := floors_le l (i + 1); rw [floors_succ] at this; omega
  have card : Key.cut (l i).toReal ≤ #{u : Fin (2 ^ 1100) | i = point l u} := by
    simpa using card_le_card_of_injOn (s := univ) (t := {u : Fin (2 ^ 1100) | i = point l u}) (fun k => ⟨_, fit k⟩)
      (fun k _ => by simpa using (point_at l i k.isLt).symm) fun a _ b _ e => Fin.ext (by simpa using e)
  have P : (0 : ℝ) < (2 ^ 1100 : ℕ) := by positivity
  rw [law, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← add_one_mul, ← ENNReal.ofReal_toReal (l.apply_ne_top i)]
  refine (ENNReal.ofReal_le_ofReal ((le_div_iff₀ P).2 (Nat.lt_floor_add_one _).le)).trans ?_
  rw [ENNReal.ofReal_div_of_pos P, ENNReal.ofReal_natCast, ← Nat.cast_add_one, ENNReal.ofReal_natCast, Nat.cast_add_one, div_eq_mul_inv]
  gcongr
  exact card.trans (le_of_eq (by congr))
theorem point_near (hn : n < 64) (hδ : 1 / 2 ^ 1000 ≤ δ) (s : Set (Fin (n + 1))) : l.toOuterMeasure s ≤
    (law l).toOuterMeasure s + δ * (1 : ℕ) := by
  simp only [PMF.toOuterMeasure_apply_fintype]
  refine (sum_le_sum (g := fun i => s.indicator (law l) i + ((2 ^ 1100 : ℕ) : ℝ≥0∞)⁻¹) fun i _ => ?_).trans ?_
  · by_cases h : i ∈ s
    · simp only [Set.indicator_of_mem h]; exact mass l i
    · simp [h]
  · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one]
    refine add_le_add_right (le_trans ?_ hδ) _
    rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (Nat.mul_le_mul_right _ (show n + 1 ≤ 64 by omega)).trans (by norm_num)
end
theorem count_made : Made 1300 fun c => ∀ (E : Library) [Dice E] (δ : ℝ≥0∞) (T : List ℕ) w, many (sized 1102) 63 T w →
    ∀ n (f : Fin (2 ^ 1100) → Fin n), (∀ u, (f u).val = T.countP fun t => decide (t ≤ u.val)) →
    _root_.Cost.Ex E δ noCalls w (f <$> sample (unif _)) (sized 8) c 150000 := by
  apply Exists.intro; refine ⟨fun E _ δ T w hw n f hf => ?_, ?_⟩
  · have : Has _ _ w := ⟨hw⟩
    exact Ex.mono (Ex.map (s := fun _ => sized 8) (r' := sized 8) (e := ⟨rfl⟩) (h := inferInstance) (h' := fun z =>
      (inferInstance : Ev E (pair w z.w) (T.countP fun t => decide (t ≤ z.a.val)) _ _ _).as fun _ ⟨g, g'⟩ =>
        ⟨by rw [g, ← hf]; rfl, by rw [g]; exact Nat.succ_le_succ ((Nat.size_le_size g').trans (by decide))⟩)) (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem fin_made (hn : n < 64) (l : PMF (Fin (n + 1))) : Made 71000 fun c => ∀ (E : Library) [Dice E] (δ : ℝ≥0∞), 1 / 2 ^ 1000 ≤ δ →
    ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, _root_.Cost.Ex E δ J v (sample l) (sized 8) c 450000 := by
  have hm : many (sized 1102) 63 (marks l) (code (marks l)) := (many_code fun t ht => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    have := Nat.size_le_size (floors_le l (j + 1)); rw [Nat.size_pow] at this
    exact ⟨rfl, Nat.succ_le_succ this⟩).le (by simp [marks]; omega)
  have s : (code (marks l)).size ≤ 63 * 1103 + 1 := (code_of_many hm).2.trans (by have := hm.1; omega)
  refine ⟨.comp count_made.code (quote (code (marks l))), fun E _ δ hδ Q R J v => ?_, ?_⟩
  · have H : _root_.Cost.Ex E δ noCalls (code (marks l)) ((fun u : Fin (2 ^ 1100) => point l u) <$> sample (unif _)) (sized 8) count_made.code 150000 :=
      count_made.spec E δ _ _ hm _ _ fun _ => rfl
    exact ((H.after (run_quote E v _)).stand (K := 1) (point_near l hn hδ)).mono (fun _ _ => id) (by omega)
  · have : count_made.code.size ≤ 1300 := Sized.out
    have := size_quote (code (marks l))
    simp only [Code.size]; omega

def known (l : PMF Bool) : PMF Bool := l
section
variable [Dice E] [g : Gauss E x δ φ]
instance exKnown {l : PMF Bool} : _root_.Cost.Ex E δ J v (sample (known l)) (sized 2) (bool_made l).code 13200 :=
  (bool_made l).spec E δ g.slack Q R J v
instance exCoin {ρ : Rime.Row} : _root_.Cost.Ex E δ J v (sample (coin (1 / Rime.Core.rowM ρ))) (sized 2) (bool_made (coin (1 / Rime.Core.rowM ρ))).code 13200 :=
  (bool_made _).spec E δ g.slack Q R J v
instance exCount {G : Rime.Setting} : _root_.Cost.Ex E δ J v (sample (Rime.Core.count G)) (sized 8)
    (fin_made (n := 63) (by decide) (Rime.Core.count G)).code 450000 :=
  (fin_made (by decide) _).spec E δ g.slack Q R J v
end
theorem through {l : PMF α} {f : α → β} (hf : Function.Surjective f) {γ : Type} {k : α → Prog Q R γ} {k' : β → Prog Q R γ}
    (e : ∀ a, k a = k' (f a)) {r : _root_.Cost.Rep γ} (h : _root_.Cost.Ex E δ J v (sample (l.map f) >>= k') r c n) : _root_.Cost.Ex E δ J v (sample l >>= k) r c n :=
  h.alike (Alike.map l f fun a _ => show Alike (k a) (k' (f a)) from e a ▸ .refl _)
    (.right fun b => let ⟨a, ha⟩ := hf b; .left a (show Covers (k a) (k' b) from ha ▸ e a ▸ .refl _))
theorem voided [Inhabited α] {l : PMF (Option α)} {γ : Type} {p p' : Prog Q R γ} {r : _root_.Cost.Rep γ}
    (h : _root_.Cost.Ex E δ J v (sample (known (l.map Option.isSome)) >>= fun b => if b then p' else p) r c n) :
    _root_.Cost.Ex E δ J v (sample l >>= fun o => o.elim p fun _ => p') r c n :=
  through (fun | true => ⟨some default, rfl⟩ | false => ⟨none, rfl⟩) (fun | none => rfl | some _ => rfl) h
end Rime.Counted.Fix
