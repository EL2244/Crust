import Refine.Pingo.Proof.Rows
import Refine.Pingo.Proof.Entries.Loops
import Pingo.Squares.Main
/-! # Honest entries are far below 2^126 -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Pv
open Squares Finset

theorem isqrt_small {n B : ℤ} (hB : 0 ≤ B) (h : n ≤ B ^ 2) : 0 ≤ isqrt n ∧ isqrt n ≤ B := by
  refine ⟨Int.sqrt_nonneg _, ?_⟩
  have e : (Nat.sqrt n.toNat) ^ 2 ≤ n.toNat := Nat.sqrt_le' _
  have : ((Nat.sqrt n.toNat : ℕ) : ℤ) ^ 2 ≤ B ^ 2 := by
    have : (n.toNat : ℤ) ≤ B ^ 2 := by have := sq_nonneg B; omega
    exact le_trans (by exact_mod_cast e) this
  exact le_of_sq_le_sq' this hB
where le_of_sq_le_sq' {a b : ℤ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2
theorem scan_small (n : ℤ) (b J : ℕ) {B : ℤ} (hB : 0 ≤ B) (h : n ≤ B ^ 2) (i) : |scan n b J i| ≤ B := by
  let G (s : State) := ∀ i, s.out i ^ 2 ≤ B ^ 2
  have step (y : ℤ) (w : Walker) (g : G w.state) : G (Walker.step y (n - y ^ 2) w).state := by
    unfold Walker.step
    dsimp only [G]
    split_ifs with c <;> try exact g
    all_goals
      intro i
      have := sq_nonneg y; have := sq_nonneg w.u; have := sq_nonneg w.v; have := c.1
      fin_cases i <;> simp <;> omega
  have walks (y : ℤ) (k : ℕ) (w : Walker) (g : G w.state) : G ((Walker.step y (n - y ^ 2))^[k] w).state := by
    induction k generalizing w with
    | zero => exact g
    | succ k ih => exact ih _ (step y w g)
  have all (l : List ℕ) (s : State) (g : G s) :
      G (l.foldl (fun s j => walk (first n j) (n - first n j ^ 2) (length b j) s) s) := by
    induction l generalizing s with
    | nil => exact g
    | cons j l ih => exact ih _ (walks _ _ ⟨s, 0, _⟩ g)
  exact abs_le_of_sq_le_sq' (all _ ⟨false, 0⟩ (fun i => by simpa using sq_nonneg B) i) hB |> abs_le.2
theorem start_le (l : ℕ) : Scores.start l ≤ 2 ^ 32 := by
  unfold Scores.start; rw [List.getD_eq_getElem?_getD]
  rcases h : _[l]? with _ | v
  · simp
  · exact (by decide : ∀ v ∈ _, v ≤ 2 ^ 32) v (List.mem_of_getElem? h)
theorem ends_le (l : ℕ) : Scores.ends l ≤ 2 ^ 17 := by
  unfold Scores.ends; rw [List.getD_eq_getElem?_getD]
  rcases h : _[l]? with _ | v
  · simp
  · exact (by decide : ∀ v ∈ _, v ≤ 2 ^ 17) v (List.mem_of_getElem? h)

theorem later_free {d r} (hr : OnRow d r) {P : Relation.Public} {x : Secrets} (hx : x.Honest r P)
    (ha : ∀ t, |x.a t| ≤ 2 ^ 14) (hm : ∀ i j, |P.matrix i j| < 2 ^ 25) (hn : |x.n| < 2 ^ 40) (hs : ∀ l, 0 ≤ x.sums l ∧ x.sums l < 2 ^ 16)
    (e : Relation.Later) (he : (∀ j, e ≠ .root1 j) ∧ e ≠ .y1 ∧ e ≠ .y2 ∧ e ≠ .z) : |x.later r P e| ≤ 2 ^ (if e = .gap then 120 else 100) := by
  have b1 : (r.Bt : ℤ) < 2 ^ 19 := by exact_mod_cast hr.bounds.Bt.2
  have b0 : (0 : ℤ) ≤ r.Bt := by positivity
  have t1 : (r.theta : ℤ) < 2 ^ 64 := by exact_mod_cast hr.bounds.half.2
  have t0 : (0 : ℤ) ≤ r.theta := by positivity
  have s0 : 0 ≤ ∑ k, x.kc P k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have bb : (r.Bt : ℤ) ^ 2 ≤ (2 ^ 19) ^ 2 := by gcongr
  have r0 : 0 ≤ x.room r P := sub_nonneg.2 hx.room
  have r1 : x.room r P ≤ (2 ^ 19) ^ 2 := by unfold Secrets.room; omega
  obtain ⟨p0, p1⟩ : 0 ≤ x.pad r P ∧ x.pad r P ≤ 2 ^ 19 := isqrt_small (by norm_num) r1
  have pp : x.pad r P ^ 2 ≤ (2 ^ 19) ^ 2 := by gcongr
  have q0 : 0 ≤ x.radius := le_trans (by positivity) hx.radius.1
  have e1 : (Scores.ends (x.shell P) : ℤ) ≤ 2 ^ 17 := by exact_mod_cast ends_le _
  have q1 := hx.radius.2
  have prod : |x.product r P| ≤ 2 ^ 85 := by
    have key (i) : |x.key r P i| ≤ 2 ^ 19 := by
      unfold Secrets.key
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last, abs_le]; omega
      · rw [Fin.snoc_castSucc]
        exact abs_le.2 (abs_le_of_sq_le_sq' ((single_le_sum (fun k _ => sq_nonneg (x.kc P k)) (mem_univ k)).trans (hx.room.trans bb)) (by norm_num))
    have row (i) : |∑ t, P.matrix i t * x.a t| ≤ 257 * (2 ^ 25 * 2 ^ 14) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 25 * 2 ^ 14) fun t _ => ?_).trans (by simp))
      rw [abs_mul]; exact mul_le_mul (hm i t).le (ha t) (abs_nonneg _) (by norm_num)
    show |∑ i, x.key r P i * ∑ t, P.matrix i t * x.a t| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 19 * (257 * (2 ^ 25 * 2 ^ 14))) fun i _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_mul (key i) (row i) (abs_nonneg _) (by norm_num)
  have big : (0 : ℤ) ≤ 2 ^ 100 := by norm_num
  split_ifs with eg
  · subst eg
    have h : (r.half : ℤ) < 2 ^ 64 := by exact_mod_cast hr.bounds.half.1
    have := abs_le.1 (En.mul_abs (show |x.radius| ≤ 2 ^ 17 by rw [abs_le]; omega) prod)
    have := abs_lt.1 hn
    show |2 ^ 63 * x.n + r.half + x.radius * x.product r P| ≤ _; rw [abs_le]; omega
  cases e with
  | wrap => have := hx.u; have := hx.shift; show |(x.u + P.shift) / 2 ^ 32| ≤ _; rw [abs_le]; omega
  | shell l => show |if _ then (1 : ℤ) else 0| ≤ _; split <;> norm_num
  | radius => show |x.radius| ≤ _; rw [abs_le]; omega
  | pad => show |x.pad r P| ≤ _; rw [abs_le]; omega
  | product => exact prod.trans (by norm_num)
  | gap => exact (eg rfl).elim
  | half l => have := hs l; show |x.sums l / 2| ≤ _; rw [abs_le]; omega
  | carry =>
    have m : 0 ≤ x.mask ∧ x.mask ≤ 13 * 2 ^ 13 := by
      refine ⟨sum_nonneg fun l _ => mul_nonneg (by positivity) (Int.emod_nonneg _ (by norm_num)),
        (sum_le_card_nsmul _ _ (2 ^ 13) fun l _ => ?_).trans (by simp)⟩
      have : (2 : ℤ) ^ l.val ≤ 2 ^ 13 := pow_le_pow_right₀ (by norm_num) l.2.le
      rcases Int.emod_two_eq_zero_or_one (x.sums l) with e | e <;> rw [e] <;> omega
    have : (P.sent.val : ℤ) < 2 ^ 13 := by exact_mod_cast ZMod.val_lt P.sent
    have := abs_lt.1 hn
    show |(P.sent.val + x.mask - x.n) / 2 ^ 13| ≤ _; rw [abs_le]; omega
  | root1 j => exact (he.1 j rfl).elim
  | root3 j =>
    have k0 : 0 ≤ x.rank P := Int.emod_nonneg _ (by norm_num [Scores.ranks])
    have k1 : x.rank P < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num [Scores.ranks])
    have st : (Scores.start (x.shell P) : ℤ) ≤ 2 ^ 32 := by exact_mod_cast start_le _
    have n1 : 4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1 ≤ (2 ^ 90) ^ 2 := by nlinarith
    show |four _ j| ≤ _
    generalize 4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1 = n at n1
    refine Fin.cases ?_ (fun j => ?_) j
    · have := isqrt_small (by norm_num) n1
      show |isqrt n - isqrt n % 2| ≤ _; rw [abs_le]; omega
    · exact scan_small _ _ _ big (by have := sq_nonneg (evenRoot n); omega) j
  | root4 j => exact scan_small _ _ _ big (by nlinarith) j
  | root5 j => exact scan_small _ _ _ big (by have := sq_nonneg (x.pad r P); omega) j
  | root6 j => exact scan_small _ _ _ big (by omega) j
  | y1 => exact (he.2.1 rfl).elim
  | y2 => exact (he.2.2.1 rfl).elim
  | z => exact (he.2.2.2 rfl).elim
theorem later_small {d r} (hr : OnRow d r) {P : Relation.Public} {x : Secrets} (hx : x.Honest r P) (hp : x.Passes r P)
    (ha : ∀ t, |x.a t| ≤ 2 ^ 14) (hm : ∀ i j, |P.matrix i j| < 2 ^ 25) (hn : |x.n| < 2 ^ 40) (hs : ∀ l, 0 ≤ x.sums l ∧ x.sums l < 2 ^ 16)
    (e : Relation.Later) : |x.later r P e| ≤ 2 ^ 100 := by
  have t1 : (r.theta : ℤ) < 2 ^ 64 := by exact_mod_cast hr.bounds.half.2
  have t0 : (0 : ℤ) ≤ r.theta := by positivity
  have g := abs_le.1 hp.2.2
  have x0 : 0 ≤ (r.theta : ℤ) ^ 2 - x.gap r P ^ 2 := sub_nonneg.2 (sq_le_sq' g.1 g.2)
  have x1 : (r.theta : ℤ) ^ 2 - x.gap r P ^ 2 ≤ (2 ^ 64) ^ 2 := by
    have : (r.theta : ℤ) ^ 2 ≤ (2 ^ 64) ^ 2 := by gcongr
    have := sq_nonneg (x.gap r P); omega
  obtain ⟨y0, y1⟩ := isqrt_small (by norm_num) x1
  obtain ⟨z0, z1⟩ := isqrt_small (n := (r.theta : ℤ) ^ 2 - x.gap r P ^ 2 - isqrt ((r.theta : ℤ) ^ 2 - x.gap r P ^ 2) ^ 2) (B := 2 ^ 64) (by norm_num)
    (by have := sq_nonneg (isqrt ((r.theta : ℤ) ^ 2 - x.gap r P ^ 2)); omega)
  cases e with
  | root1 j => exact scan_small _ _ _ (by norm_num) (by have := hp.2.1; omega) j
  | y1 => show |isqrt _| ≤ _; rw [abs_le]; omega
  | y2 => show |isqrt _| ≤ _; rw [abs_le]; omega
  | z =>
    obtain ⟨-, -, -, -, h1, h2⟩ := restSmall _ x0
    have : (rest ((r.theta : ℤ) ^ 2 - x.gap r P ^ 2)).2.1 ≤ 2 ^ 64 := z1
    show |(rest _).2.2| ≤ _; rw [abs_le]; omega
  | gap => show |x.gap r P| ≤ _; rw [abs_le]; omega
  | _ => exact (later_free hr hx ha hm hn hs _ (by simp)).trans (by rw [if_neg (by rintro ⟨⟩)])
end Pv

end Refine.Pingo
