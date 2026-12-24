import Cost.Proof.StepCase
import Moulin.Counted.BoxAnnex
import Moulin.Counted.PhiKept
import Moulin.Proof.Chain.Seed
import MoulinMajority.Counted.Proof.Programs.BackCode
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost Moulin MoulinMajority.Counted.Programs.Back
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option exponentiation.threshold 8000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.KeyOnly
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Shared.Gauss (Key)
open Moulin.Proof.Seed (number number_lt eq_of mod_of_bytes)
open MoulinMajority.Counted.Programs.Back (below)
open scoped ENNReal

def powers : ℕ := ∑ j ∈ range 12, Moulin.P ^ j * 2 ^ (600 * j)
def power (j : ℕ) : ℕ := powers / 2 ^ (lit 600 * j) % 2 ^ 600
theorem power_eq : ∀ j : Fin 12, power j.val = Moulin.P ^ j.val := by decide +kernel
def count (r : ℕ) : ℕ := (lit (Moulin.P ^ 10 - 1) - r) / 2 ^ 256 + lit 1
def whole (r x : ℕ) : ℕ := r + lit (2 ^ 256) * (x % count r) + lit (Moulin.P ^ 10) * (x / count r)
def digitsOf (W : ℕ) : Omega := fun j => ((W / power j.val : ℕ) : Fp)
theorem sum_digits (b W : ℕ) : ∀ n, ∑ j : Fin n, W / b ^ j.val % b * b ^ j.val = W % b ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ, ← sum_digits b W n]
    simp only [Fin.val_castSucc, Fin.val_last]; ring
theorem val_digit (W : ℕ) (j : Fin 12) : (digitsOf W j).val = W / Moulin.P ^ j.val % Moulin.P := by rw [digitsOf, power_eq, ZMod.val_natCast]
theorem number_digits (W : ℕ) : number (digitsOf W) = W % Moulin.P ^ 10 := by
  rw [number, ← sum_digits]; exact sum_congr rfl fun j _ => by rw [val_digit]; rfl
variable {r x : ℕ}
theorem low_lt (hr : r < 2 ^ 256) {u : ℕ} (hu : u < count r) : r + 2 ^ 256 * u < Moulin.P ^ 10 := by
  have big : 2 ^ 256 ≤ Moulin.P ^ 10 := by decide +kernel
  have : u ≤ (Moulin.P ^ 10 - 1 - r) / 2 ^ 256 := Nat.lt_succ_iff.1 hu
  have := (Nat.le_div_iff_mul_le (by positivity)).1 this
  generalize Moulin.P ^ 10 = T at *; generalize 2 ^ 256 = S at *
  rw [Nat.mul_comm]; omega
theorem count_pos (r : ℕ) : 0 < count r := Nat.succ_pos _
theorem number_whole (hr : r < 2 ^ 256) : number (digitsOf (whole r x)) = r + 2 ^ 256 * (x % count r) := by
  rw [number_digits, whole]
  exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt (low_lt hr (Nat.mod_lt _ (count_pos r))))
theorem top_whole (hr : r < 2 ^ 256) : whole r x / Moulin.P ^ 10 = x / count r := by
  rw [whole]
  exact (Nat.add_mul_div_left _ _ (by decide +kernel)).trans (by
    change (r + 2 ^ 256 * (x % count r)) / Moulin.P ^ 10 + _ = _
    rw [Nat.div_eq_of_lt (low_lt hr (Nat.mod_lt _ (count_pos r))), Nat.zero_add])
theorem ten (hr : r < 2 ^ 256) : (digitsOf (whole r x) 10).val = x / count r % Moulin.P := by
  rw [val_digit]; exact congrArg (· % Moulin.P) (top_whole hr)
theorem eleven (hr : r < 2 ^ 256) : (digitsOf (whole r x) 11).val = x / count r / Moulin.P % Moulin.P := by
  rw [val_digit, ← top_whole hr, Nat.div_div_eq_div_mul, ← pow_succ]; rfl
theorem byte_low (r u : ℕ) {i : ℕ} (hi : i < 32) : (r + 2 ^ 256 * u) / 256 ^ i % 256 = r / 256 ^ i % 256 := by
  obtain ⟨d, e⟩ : ∃ d, 32 = i + (d + 1) := ⟨31 - i, by omega⟩
  rw [show 2 ^ 256 = 256 ^ 32 by norm_num, e, pow_add, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_comm (256 ^ d),
    mul_assoc, Nat.add_mul_mod_self_left]
def low (rho : Key) : ℕ := _root_.Cost.body (List.ofFn rho)
theorem low_lt' (rho : Key) : low rho < 2 ^ 256 := by
  have := body_lt (List.ofFn rho); rwa [List.length_ofFn] at this
theorem low_byte (rho : Key) (i : Fin 32) : low rho / 256 ^ i.val % 256 = (rho i).val := by
  have := body_getD (List.ofFn rho) i
  rw [low]; refine Eq.trans ?_ (this.trans ?_)
  · rw [pow_mul]; rfl
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
theorem rho_iff (ω : Omega) (rho : Key) : rhoOf ω = rho ↔ ∀ i : Fin 32, number ω / 256 ^ i.val % 256 = (rho i).val :=
  ⟨fun h i => congrArg Fin.val (congrFun h i), fun h => funext fun i => Fin.ext (h i)⟩
theorem rho_whole (rho : Key) (x : ℕ) : rhoOf (digitsOf (whole (low rho) x)) = rho :=
  (rho_iff _ _).2 fun i => by rw [number_whole (low_lt' rho), byte_low _ _ i.isLt, low_byte]
theorem whole_inj (hr : r < 2 ^ 256) {x y : ℕ} (hx : x < count r * lit (Moulin.P * Moulin.P)) (hy : y < count r * lit (Moulin.P * Moulin.P))
    (e : digitsOf (whole r x) = digitsOf (whole r y)) : x = y := by
  have a := (number_whole (x := x) hr).symm.trans ((congrArg number e).trans (number_whole hr))
  have b := (ten (x := x) hr).symm.trans ((congrArg (fun ω : Omega => (ω 10).val) e).trans (ten hr))
  have c := (eleven (x := x) hr).symm.trans ((congrArg (fun ω : Omega => (ω 11).val) e).trans (eleven hr))
  have s {z : ℕ} (h : z < count r * (Moulin.P * Moulin.P)) : z / count r / Moulin.P < Moulin.P :=
    Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul h)
  rw [Nat.mod_eq_of_lt (s hx), Nat.mod_eq_of_lt (s hy)] at c
  have d : x / count r = y / count r := by rw [← Nat.div_add_mod (x / count r) Moulin.P, b, c, Nat.div_add_mod]
  have a' : x % count r = y % count r := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel a)
  rw [← Nat.div_add_mod x (count r), d, a', Nat.div_add_mod]
theorem whole_onto {ω : Omega} {rho : Key} (h : rhoOf ω = rho) :
    ∃ x < count (low rho) * lit (Moulin.P * Moulin.P), digitsOf (whole (low rho) x) = ω := by
  have hr := low_lt' rho
  have m : number ω % 256 ^ 32 = low rho := (mod_of_bytes 32 fun i hi => ((rho_iff _ _).1 h ⟨i, hi⟩).trans (low_byte rho ⟨i, hi⟩).symm).trans
    (Nat.mod_eq_of_lt (by rwa [show 256 ^ 32 = 2 ^ 256 by norm_num]))
  rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at m
  have n := Nat.div_add_mod (number ω) (2 ^ 256)
  have u : number ω / 2 ^ 256 < count (low rho) := by
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    have := number_lt ω
    change _ ≤ Moulin.P ^ 10 - 1 - _
    rw [Nat.mul_comm]; generalize Moulin.P ^ 10 = T at *; omega
  have p10 := ZMod.val_lt (ω 10); have p11 := ZMod.val_lt (ω 11)
  have v : (ω 10).val + Moulin.P * (ω 11).val < Moulin.P * Moulin.P := by nlinarith
  have c0 := count_pos (low rho)
  have e1 : (number ω / 2 ^ 256 + count (low rho) * ((ω 10).val + Moulin.P * (ω 11).val)) % count (low rho) = number ω / 2 ^ 256 :=
    (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt u)
  have e2 : (number ω / 2 ^ 256 + count (low rho) * ((ω 10).val + Moulin.P * (ω 11).val)) / count (low rho) = (ω 10).val + Moulin.P * (ω 11).val := by
    rw [Nat.add_mul_div_left _ _ c0, Nat.div_eq_of_lt u, Nat.zero_add]
  refine ⟨number ω / 2 ^ 256 + count (low rho) * ((ω 10).val + Moulin.P * (ω 11).val), ?_, eq_of ((rho_whole ..).trans h.symm) ?_ ?_ ?_⟩
  · change _ < _ * (Moulin.P * Moulin.P); nlinarith
  · rw [number_whole hr, e1, ← m, Nat.add_comm, n]
  · refine ZMod.val_injective _ ?_
    rw [ten hr, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p10]
  · refine ZMod.val_injective _ ?_
    rw [eleven hr, e2, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt p10), Nat.div_eq_of_lt p10, Nat.zero_add, Nat.mod_eq_of_lt p11]

theorem given_below {A : Type} [Fintype A] [Nonempty A] (p : A → Prop) {n : ℕ} (hn : n ≠ 0) (e : ℕ → A)
    (inj : ∀ x < n, ∀ y < n, e x = e y → x = y) (into : ∀ x < n, p (e x)) (onto : ∀ a, p a → ∃ x < n, e x = a) :
    given (unif A) p = (Back.below n).map e := by
  have ne : ∃ x ∈ {x | p x}, x ∈ (unif A).support := ⟨e 0, into 0 (Nat.pos_of_ne_zero hn), PMF.mem_support_uniformOfFintype _⟩
  have c : #{x | p x} = n := by
    rw [← card_range n]
    exact (card_bij (fun x _ => e x) (fun x h => mem_filter.2 ⟨mem_univ _, into x (mem_range.1 h)⟩)
      (fun x h y h' => inj x (mem_range.1 h) y (mem_range.1 h')) fun a h =>
        let ⟨x, l, u⟩ := onto a (mem_filter.1 h).2; ⟨x, mem_range.2 l, u⟩).symm
  have tot : ∑' x, {x | p x}.indicator (unif A) x = n * (Fintype.card A : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, ← c, ← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun x _ => by simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply]
  ext a
  rw [given, dif_pos ne, PMF.filter_apply, tot]
  by_cases h : p a
  · obtain ⟨x, l, rfl⟩ := onto a h
    rw [Back.below_map hn e _ {x} fun u => ⟨fun t => mem_singleton.2 (inj u t.1 x l t.2.symm), fun t => by rw [mem_singleton.1 t]; exact ⟨l, rfl⟩⟩,
      Set.indicator_of_mem (show e x ∈ {x | p x} from h), PMF.uniformOfFintype_apply, card_singleton, Nat.cast_one, one_mul,
      ENNReal.mul_inv (.inl (by exact_mod_cast hn)) (.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_left_comm,
      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
  · rw [Back.below_map hn e _ ∅ fun u => ⟨fun t => (h (by rw [t.2]; exact into u t.1)).elim, fun t => (notMem_empty _ t).elim⟩,
      Set.indicator_of_notMem (show a ∉ {x | p x} from h), zero_mul, card_empty, Nat.cast_zero, zero_mul]
theorem given_rho (rho : Key) : given (unif Omega) (rhoOf · = rho) =
    (Back.below (count (low rho) * lit (Moulin.P * Moulin.P))).map fun x => digitsOf (whole (low rho) x) :=
  given_below _ (Nat.mul_ne_zero (count_pos _).ne' (by decide +kernel)) _ (fun _ hx _ hy => whole_inj (low_lt' rho) hx hy)
    (fun x _ => rho_whole rho x) fun _ => whole_onto
theorem digits_made : Made (2 ^ 14) fun c => ∀ E (W : ℕ) w, sized 2000 W w → Ev E w (digitsOf W) (table fp) c (2 ^ 29) := by
  apply Exists.intro
  refine ⟨fun E W w h => ?_, ?_⟩
  · have : Has _ W w := ⟨h⟩
    have H : Ev E w (fun j : Fin 12 => ((W / (lit powers / 2 ^ (lit 600 * j.val) % 2 ^ 600) : ℕ) : Fp)) (table (sized _)) _ _ := inferInstance
    exact (H.as fun _ g i => sized_le (by decide +kernel) (g i)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem split_made : Made (2 ^ 14 + 2 ^ 12) fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) (y : ℕ × ℕ) u,
    _root_.Cost.both (sized 258) (sized 500) y u → _root_.Cost.Ex E δ J u (sample ((Back.below (y.2 * lit (Moulin.P * Moulin.P))).map fun x =>
      digitsOf (y.1 + lit (2 ^ 256) * (x % y.2) + lit (Moulin.P ^ 10) * (x / y.2)))) (table fp) c (2 ^ 29 + 2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun E _ δ Q R J y u g => ?_, ?_⟩
  · have : Has _ y u := ⟨g⟩
    have D : _root_.Cost.Ex E δ J u (sample (Back.below (y.2 * lit (Moulin.P * Moulin.P)))) (sized _) _ _ := inferInstance
    have D' : _root_.Cost.Ex E δ J u (sample (Back.below (y.2 * lit (Moulin.P * Moulin.P)))) (sized 600) _ _ := D.mono (fun _ _ => sized_le (by decide +kernel)) le_rfl
    have W (z : Held (sized 600 : _root_.Cost.Rep ℕ)) : Ev E (pair u z.w) (y.1 + lit (2 ^ 256) * (z.a % y.2) + lit (Moulin.P ^ 10) * (z.a / y.2)) (sized _) _ _ :=
      inferInstance
    have V (z : Held (sized 600 : _root_.Cost.Rep ℕ)) : Ev E (pair u z.w) (digitsOf (y.1 + lit (2 ^ 256) * (z.a % y.2) + lit (Moulin.P ^ 10) * (z.a / y.2)))
        (table fp) _ _ := ((W z).as (r' := sized 2000) fun _ => sized_le (by decide +kernel)).comp fun _ g => digits_made.spec E _ _ g
    exact ((D'.mapThrough' (f := fun x => digitsOf (y.1 + lit (2 ^ 256) * (x % y.2) + lit (Moulin.P ^ 10) * (x / y.2))) V).alike (alike_map ..)).mono
      (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem coins_made : Made (2 ^ 15) fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) (rho : Key) w, sized 258 rho w →
    _root_.Cost.Ex E δ J w (sample (given (unif Omega) (rhoOf · = rho))) (table fp) c (2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun E _ δ Q R J rho w h => ?_, ?_⟩
  · have L : Ev E w (low rho) (sized 258) _ _ := Ev.body (y := List.ofFn rho) (c := .id) (m := 1) ⟨w, 1, rfl, h, le_rfl⟩
    have C : Ev E w (low rho, count (low rho)) (_root_.Cost.both (sized 258) (sized 500)) _ _ := L.once (f := fun r => (r, count r)) fun z =>
      (inferInstance : Ev E _ (z.a, (lit (Moulin.P ^ 10 - 1) - z.a) / 2 ^ 256 + lit 1) (_root_.Cost.both (sized _) (sized _)) _ _).as fun _ g =>
        ⟨g.1, sized_le (by decide +kernel) g.2⟩
    rw [given_rho]
    exact (Ex.from C fun u g => split_made.spec E δ Q R J (low rho, count (low rho)) u g).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.KeyOnly
