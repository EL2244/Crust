import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Tokens
import Sylvanite.Proof.Impl.Tokens.DeskFeeds
/-! What the claims on tokens give at the size of a deployment: a year of 2^20 stores at the default limit of failures, 2^48 steps and 2^64 hash calls. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Witness.Year
open Claim
open Final Final.Model Impl Impl.Tok Tok Tok.Desk Tok.Ind

def year (start : ℕ) : Gate.Limits := ⟨2 ^ 20, 8, start, 381, 3600⟩

theorem part' {a b c d : ℕ} (h : a * c ≤ d * b) (hb : b ≠ 0) (hc : c ≠ 0) : (a : ℝ≥0∞) / b ≤ d / c := by
  rw [ENNReal.div_le_iff (by exact_mod_cast hb) (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc)) (.inl (by simp))]
  exact_mod_cast h
theorem part {a b c : ℕ} (h : a * c ≤ b) (hc : c ≠ 0) : (a : ℝ≥0∞) / b ≤ 1 / c := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by simpa [hc] using h
    simp
  exact_mod_cast part' (d := 1) (by simpa using h) hb.ne' hc

theorem client_small {x : Numbers} (b : 93 ≤ x.b) {q} (hq : q ≤ 2 ^ 48) : x.client q (2 ^ 89) ≤ 3 / 2 ^ 45 := by
  have a₁ : (q : ℝ≥0∞) / 2 ^ x.b ≤ 1 / 2 ^ 45 := by
    exact_mod_cast part (a := q) (b := 2 ^ x.b) (c := 2 ^ 45) ((Nat.mul_le_mul_right _ hq).trans (Nat.pow_le_pow_right (n := 2) (by decide) b)) (by decide)
  have a₂ : (4 * (2 ^ 89 : ℕ) : ℝ≥0∞) / 2 ^ 202 ≤ 1 / 2 ^ 45 := by exact_mod_cast part (a := 4 * 2 ^ 89) (b := 2 ^ 202) (c := 2 ^ 45) (by decide) (by decide)
  have a₃ : ((2 ^ 89 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 440 ≤ 1 / 2 ^ 45 := by
    exact_mod_cast part (a := (2 ^ 89) ^ 2) (b := 2 ^ 440) (c := 2 ^ 45) (by decide +kernel) (by decide)
  refine (add_le_add (add_le_add a₁ a₂) a₃).trans_eq ?_
  rw [← ENNReal.add_div, ← ENNReal.add_div]; norm_num

theorem numbers {s : SuiteId} {k} (h : IsType s.row.C.id k) : 93 ≤ s.row.plain.b ∧ 39 ≤ s.row.plain.e := by
  cases s
  · exact nomatch (show none = some k from h)
  all_goals decide

/-- The terms of the bounds, in units of 2^-11. -/
theorem terms {x : Numbers} (b : 93 ≤ x.b) (e : 39 ≤ x.e) : ((2 ^ 20 * 8 * 381 : ℕ) : ℝ≥0∞) / 2 ^ x.e ≤ 12 / 2048 ∧
    (∀ q ≤ 2 ^ 48, 4 * x.client q (2 ^ 89) ≤ 1 / 2048) ∧ ∀ u : ℕ, u ≤ 2 ^ 20 + 1 → ∀ n ≤ 2 ^ 79,
      (u : ℝ≥0∞) * ((n : ℕ) / 2 ^ 256 + (2 ^ 48 : ℕ) / 2 ^ 448) ≤ 2 / 2048 := by
  refine ⟨?_, fun q hq => (mul_le_mul_right (client_small b hq) _).trans ?_, fun u hu n hn => ?_⟩
  · exact_mod_cast part' (a := 2 ^ 20 * 8 * 381) (b := 2 ^ x.e) (c := 2048) (d := 12)
      (le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n := 2) (by decide) e))) (by simp) (by decide)
  · rw [← mul_div_assoc]; exact_mod_cast part (a := 12) (b := 2 ^ 45) (c := 2048) (by decide) (by decide)
  · rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, show (2 : ℝ≥0∞) / 2048 = 1 / 2048 + 1 / 2048 by rw [← ENNReal.add_div]; norm_num]
    refine add_le_add ?_ ?_
    · exact_mod_cast part (a := u * n) (b := 2 ^ 256) (c := 2048) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hn)).trans (by decide +kernel)) (by decide)
    · exact_mod_cast part (a := u * 2 ^ 48) (b := 2 ^ 448) (c := 2048) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)).trans (by decide +kernel)) (by decide)

/-- The order of two like tokens is told with advantage at most 1/64. -/
theorem tok_year (s : SuiteId) (k) (t : IsType s.row.C.id k) (claim : Ships s.row.D s.row.rust.id k s.row.plain)
    (h : ∀ O, Hashing O) (own : ℕ → Fin (2 ^ 20)) (start A)
    (a : Model.Hashes A (2 ^ 64)) (b : Calls A (·.1.steps) (2 ^ 48)) (c : Calls A (·.1.shows) (2 ^ 48)) :
    let game := fun b => mean fun O => letI := h O
      Engine.hosted (Leak := Option Bool) (M := Slices.rom.slice O) (year start) 300 Impl.Scheme.plain s.row.rust.id own k b A true
    gap (game false) (game true) ≤ 1 / 64 := by
  obtain ⟨x, y, z⟩ := terms (numbers t).1 (numbers t).2
  refine (claim.clients h _ own (year start) 300 A _ _ _ (2 ^ 89) (show 3600 ≤ 3600 from le_rfl) le_rfl a b c
    (show _ + 2 ^ 20 * 8 * 381 ≤ _ by decide)).2.trans ?_
  refine (mul_le_mul_right (add_le_add (add_le_add x ((mul_le_mul_left (show (3 : ℝ≥0∞) ≤ 4 by norm_num) _).trans (y _ le_rfl)))
    (z _ (by simp) _ (by decide))) _).trans ?_
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← mul_div_assoc]
  exact_mod_cast part (a := 30) (b := 2048) (c := 64) (by decide) (by decide)

/-- With published lists of a week, clocks up to 3000 seconds apart and a publisher an hour ahead, the token client is within 1/128
of the ideal client, and an exchange of names is told with advantage at most 1/64. -/
theorem desk_year (s : SuiteId) (k) (t : IsType s.row.C.id k) (claim : TokensInd s.row.D s.row.rust.id k s.row.plain)
    (h : ∀ O, Hashing O) (start) :
    let φ := published 604800#u64 (typ k) 3000 3600
    let ok := fun c : accept.Config => c.window = 604800#u64
    let real := fun A => mean fun O => letI := h O; deskIn (N := Slices.rom.slice O) s.row.rust.id k φ (year start) 3000 86400 ok A true
    let fits := fun A : Game Rom _ Bool => Impl.Tok.Sized cost (year start) 1 (2 ^ 14) A (2 ^ 64, 2 ^ 48, 2 ^ 89)
    (∀ A, fits A → gap (real A) (deskIdealIn s.row.D s.row.rust.id k φ (year start) 3000 86400 ok A true) ≤ 1 / 128) ∧
    ∀ A, let world := fun b => exchanged (M := Rom) _ 3000 86400 b A
      (∀ b, fits (world b)) → gap (real (world false)) (real (world true)) ≤ 1 / 64 := by
  intro φ ok real fits
  obtain ⟨x, y, z⟩ := terms (numbers t).1 (numbers t).2
  have c := (published_sound 604800#u64 3000 3600 86400 k ok le_rfl (fun _ => id) (by decide) (by decide)).1
  have u := claim h _ φ (year start) 3000 86400 ok _ _ rfl c
  have e : (1 : ℝ≥0∞) / 128 = 12 / 2048 + 1 / 2048 + 1 / 2048 + 2 / 2048 := by
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]
    exact le_antisymm (by exact_mod_cast part' (a := 1) (b := 128) (c := 2048) (d := 16) (by decide) (by decide) (by decide))
      (by exact_mod_cast part (a := 16) (b := 2048) (c := 128) (by decide) (by decide))
  refine ⟨fun A a => (u.obs A _ a).trans ?_, fun A a => (u.swap A _ a).trans (le_trans (b := 2 * (1 / 128)) (mul_le_mul_right ?_ _) ?_)⟩
  rotate_right
  · rw [← mul_div_assoc]; exact_mod_cast part (a := 2) (b := 128) (c := 64) (by decide) (by decide)
  all_goals
    exact (add_le_add (add_le_add (add_le_add x (y _ le_rfl)) ((le_mul_of_one_le_left' (by norm_num)).trans (y 0 (by simp))))
      (le_of_eq_of_le (by simp [year]; norm_num) (z (2 ^ 20 + 1) le_rfl (2 ^ 64 + 2 ^ 30 * 2 ^ 48 + 2 ^ 48) (by decide)))).trans_eq e.symm

end Sylvanite.Witness.Year
