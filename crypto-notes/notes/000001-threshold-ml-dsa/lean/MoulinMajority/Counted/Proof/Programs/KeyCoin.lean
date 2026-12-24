import Moulin.Counted.BoxGiven
import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.BoxNonce
import MoulinMajority.Counted.Proof.Programs.KeyTwin
open Cost Moulin Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Key
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs.Box
open Cost.Data (code)
open Shared.Gauss.Numbers (coin)
variable {Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c : Code} {a m : ℕ} {p q : ℝ}

theorem coin_near (h0 : 0 ≤ q) (h1 : q ≤ p) (h2 : p ≤ 1) {e : ℝ} (he : p ≤ q + e) (s : Set Bool) :
    (coin p).toOuterMeasure s ≤ (coin q).toOuterMeasure s + .ofReal e := by
  simp only [PMF.toOuterMeasure_apply_fintype, Fintype.sum_bool, Set.indicator, coin_true h2, coin_true (h1.trans h2),
    coin_false h0 (h1.trans h2), coin_false (h0.trans h1) h2]
  split_ifs
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add h0 (by linarith)]
    exact le_add_right (ENNReal.ofReal_le_ofReal (by linarith))
  · simp only [add_zero]; exact (ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le
  · simp only [zero_add]; exact le_add_right (ENNReal.ofReal_le_ofReal (by linarith))
  · simp
theorem coin_below {N F : ℕ} [NeZero N] (h : F ≤ N) : (unif (Fin N)).map (fun u => decide (u.val < F)) = coin (F / N) := by
  have p : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine bool_ext ?_
  rw [coin_true ((div_le_one p).2 (by exact_mod_cast h)), PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [show filter (fun u : Fin N => true = decide (u.val < F)) univ = filter (fun u : Fin N => u.val < F) univ by simp,
    Fin.card_filter_val_lt, min_eq_right h, ENNReal.ofReal_div_of_pos p, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rfl
def cut (p : ℝ) : ℕ := ⌊p * (2 ^ 1100 : ℕ)⌋₊
theorem cut_le (h : p ≤ 1) : cut p ≤ 2 ^ 1100 := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) h)
theorem cut_size (h : p ≤ 1) : (cut p).size + 1 ≤ 1102 := by
  have := Nat.size_le_size (cut_le h); rw [Nat.size_pow] at this; omega
theorem cut_near (hδ : 1 / 2 ^ 1000 ≤ δ) (h0 : 0 ≤ p) (h : p ≤ 1) (s : Set Bool) : (coin p).toOuterMeasure s ≤
    ((unif (Fin (2 ^ 1100))).map fun u => decide (u.val < cut p)).toOuterMeasure s + δ * (1 : ℕ) := by
  have P : (0 : ℝ) < (2 ^ 1100 : ℕ) := by positivity
  rw [coin_below (cut_le h)]
  refine (coin_near (e := 1 / (2 ^ 1100 : ℕ)) (by positivity) ((div_le_iff₀ P).2 (Nat.floor_le (by positivity))) h ?_ s).trans
    (add_le_add_right ?_ _)
  · rw [← add_div, le_div_iff₀ P]; exact (Nat.lt_floor_add_one _).le
  · rw [Nat.cast_one, mul_one, ENNReal.ofReal_div_of_pos P, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    refine le_trans (ENNReal.div_le_div_left ?_ _) hδ
    rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
theorem flip_made : Made 1200 fun c => ∀ (E : Library) [Dice E] (δ : ENNReal), 1 / 2 ^ 1000 ≤ δ → ∀ (Q : Type) (R : Q → Type) (J : Port Q R)
    (p : ℝ) w, 0 ≤ p → p ≤ 1 → sized 1102 (cut p) w → _root_.Cost.Ex E δ J w (sample (coin p)) (sized 2) c 12000 := by
  apply Exists.intro; refine ⟨fun E _ δ hδ Q R J p w h0 h1 hw => ?_, ?_⟩
  · have : Has _ _ w := ⟨hw⟩
    have H : _root_.Cost.Ex E δ noCalls' w ((fun u : Fin (2 ^ 1100) => decide (u.val < cut p)) <$> sample (unif _)) _ _ _ := inferInstance
    exact (H.stand' (K := 1) (cut_near hδ h0 h1)).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
class Gap (δ : ENNReal) : Prop where out : 1 / 2 ^ 1000 ≤ δ
class Chance (p : ℝ) : Prop where out : 0 ≤ p ∧ p ≤ 1
instance {i : ℕ} : Chance (chance i) := ⟨chance_nonneg i, chance_le i⟩
instance {k : Proof.Class} : Chance (factor k.row) := ⟨factor_nonneg _, factor_le (by cases k <;> decide)⟩
instance exCoin [Dice E] [s : Gap δ] [g : Chance p] [h : Ev E v (cut p) (sized 1102) c m] :
    _root_.Cost.Ex E δ J v (sample (coin p)) (sized 2) (.comp flip_made.code c) (m + 12000 + 1) :=
  Ex.from h fun w => flip_made.spec E δ s.out Q R J p w g.out.1 g.out.2
theorem cuts_made : Made (2 ^ 16) fun c => ∀ E w, Ev E w (fun i : Fin 44 => cut (chance i)) (table (sized 1102)) c (2 ^ 16) := by
  have s : (code fun i : Fin 44 => cut (chance i)).size ≤ 44 * 1103 + 1 := by
    change (code (List.ofFn fun i : Fin 44 => cut (chance i))).size ≤ _
    simpa using (code_of_many (many_code (l := List.ofFn fun i : Fin 44 => cut (chance i)) (r := sized 1102)
      fun x hx => ⟨rfl, by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact cut_size (chance_le i)⟩)).2
  have : Sized (quote (code fun i : Fin 44 => cut (chance i))) (44 * 1103 + 1) := ⟨(size_quote _).trans_le s⟩
  apply Exists.intro; refine ⟨fun E w => ?_, ?_⟩
  · have h : Ev E w (fun i : Fin 44 => cut (chance i)) (listed (sized 1102)) (quote (code fun i : Fin 44 => cut (chance i)))
        (44 * 1103 + 1) := ⟨_, _, run_quote E w _, ⟨_, code_listed _, fun i => ⟨rfl, cut_size (chance_le i)⟩⟩, s⟩
    exact (h.load fun z => ev_id z.ok).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evCut {i : Fin 44} [h : Ev E v i (sized a) c m] :
    Ev E v (cut (chance i)) (sized 1102) (ap .get cuts_made.code c) (2 ^ 16 + m + 1 + 2 * a + 1) :=
  (cuts_made.spec E v).op .get h fun _ _ hu hu' => ⟨hu'.1 ▸ hu i, Nat.mul_le_mul_left 2 hu'.2⟩
theorem factor_made : Made 2300 fun c => ∀ E (r : Row) w, row r w → Ev E w (cut (factor r)) (sized 1102) c 1200 := by
  have s (k : Proof.Class) := cut_size (inferInstance : Chance (factor k.row)).out.2
  refine ⟨_, fun E r w h => (rowField (fun r => cut (factor r)) (b := 1101) (ev_id h) fun k => Nat.size_le.1 (by have := s k; omega)).le (by omega), ?_⟩
  have := s .c32; have := s .c128
  simp only [Code.size]; omega
instance evFactor {r : Row} [h : Ev E v r row c m] : Ev E v (cut (factor r)) (sized 1102) (.comp factor_made.code c) (m + 1200 + 1) :=
  h.comp (factor_made.spec E r)
theorem good_made : Made 4000 fun c => ∀ E (x : Row × Fp × (Fin 44 → Bool)) w, _root_.Cost.both row (_root_.Cost.both fp flags) x w →
    Ev E w (Good x.1 x.2.1 (number x.2.2)) (sized 2) c (2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E x w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    exact Ev.le (Ev.once (x := (x.1, x.2.1, x.1.wlo + number x.2.2)) (f := fun y => y.2.2 < Moulin.P ∧ Accepts y.1 y.2.1 (y.2.1 - (y.2.2 : ℕ)))
      (by unfold number; infer_instance) fun z =>
      Ev.once (x := (z.a.1, z.a.2.1, z.a.2.2, 2 ^ 37 * ((z.a.2.1 - (z.a.2.2 : ℕ)).val / 2 ^ 37)))
      (f := fun y => y.2.2.1 < Moulin.P ∧ y.1.wlo ≤ (y.2.1 - (min (y.2.2.2 + 2 ^ 37) Moulin.P - 1 : ℕ)).val ∧
        (y.2.1 - (min (y.2.2.2 + 2 ^ 37) Moulin.P - 1 : ℕ)).val ≤ (y.2.1 - (y.2.2.2 : ℕ)).val ∧ (y.2.1 - (y.2.2.2 : ℕ)).val < y.1.whi)
      inferInstance fun _ => inferInstance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evGood {r gv} {b : Fin 44 → Bool} {ρ} [h : Ev E v (r, gv, b) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both row (_root_.Cost.both fp flags))] :
    Ev E v (Good r gv (number b)) (sized 2) (.comp good_made.code c) (m + 2 ^ 20 + 1) := h.useAs' s (good_made.spec E (r, gv, b))
theorem coin_made : Made (2 ^ 17) fun c => ∀ (E : Library) [Dice E] (δ : ENNReal) [Gap δ] (Q : Type) (R : Q → Type) (J : Port Q R)
    (x : Row × Fp) w, _root_.Cost.both row fp x w → _root_.Cost.Ex E δ J w (sample (coin (rate x.1 x.2))) (sized 2) c (2 ^ 23) := by
  apply Exists.intro; refine ⟨fun E _ δ _ Q R J x w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    obtain ⟨k, e, -⟩ := h.1
    have : Chance (factor x.1) := e ▸ inferInstance
    rw [show coin (rate x.1 x.2) = twin x.1 x.2 from e ▸ coin_twin k x.2, twin]
    exact Ex.mono inferInstance (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) exRate [Dice E] [Gap δ] {r gv ρ} [h : Ev E v (r, gv) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both row fp)] :
    _root_.Cost.Ex E δ J v (sample (coin (rate r gv))) (sized 2) (.comp coin_made.code c) (m + 2 ^ 23 + 1) :=
  Ex.from h fun w p => coin_made.spec E δ Q R J (r, gv) w (s.out _ _ p)
end MoulinMajority.Counted.Programs.Key
