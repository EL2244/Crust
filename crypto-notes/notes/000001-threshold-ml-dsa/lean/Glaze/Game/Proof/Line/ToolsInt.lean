import Glaze.Game.Proof.Line.ToolsRun
/-! # More operations on integers, found by instance search

The instances act where this namespace is open. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Ops
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Nilas (lib)
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' c'' : Cost.Code} {a b k m m' m'' n N : ℕ} {r : Rep α}
open Cost.Leak (held_lt)
variable {x y : ℤ} {s : ℕ}

scoped instance [Fixed a] [Fixed b] : Fixed (a - b) := ⟨⟩
theorem int_size' (h : int a x w) : x.natAbs.size + 3 ≤ a := by have := (size_int x).1; have := h.1 ▸ h.2; omega

/-! ## Shifts of natural numbers -/
scoped instance (priority := 1050) [h : Ev E v s (sized a) c m] [h' : Ev E v k (sized b) c' m'] :
    Ev E v (s / 2 ^ k) (sized a) (ap .shr c c') (m + m' + 1 + (a + b) + 1) := h.shr h'
scoped instance (priority := 1150) [Fixed k] [h : Ev E v s (sized a) c m] :
    Ev E v (s / 2 ^ k) (sized (a - k + 1)) (ap .shr c (.num k)) (m + wd k + 1 + (a + wd k) + 1) :=
  (h.shr evFixed).tight (Nat.succ_le_succ (Nat.size_le.2 (Nat.div_lt_of_lt_mul (by
    rw [← pow_add]; exact (lt_pow h.bound).trans_le (Nat.pow_le_pow_right two_pos (by omega))))))
scoped instance (priority := 1050) [h : Ev E v s (sized a) c m] [h' : Up E v k N c' m'] :
    Ev E v (s * 2 ^ k) (sized (a + N)) (ap .shl c c') (m + m' + 1 + (a + wd N + N) + 1) := h.shl (h'.ev.as fun _ => upto_sized) h'.ev.most
scoped instance (priority := 1150) [Fixed k] [h : Ev E v s (sized a) c m] :
    Ev E v (s * 2 ^ k) (sized (a + k)) (ap .shl c (.num k)) (m + wd k + 1 + (a + wd k + k) + 1) := h.shl evFixed le_rfl
scoped instance (priority := 1050) [h : Ev E v s (sized a) c m] [h' : Ev E v k (sized b) c' m'] :
    Ev E v (s % 2 ^ k) (sized a) (ap .low c c') (m + m' + 1 + (a + b) + 1) := h.low h'
scoped instance (priority := 1150) [Fixed k] [h : Ev E v s (sized a) c m] :
    Ev E v (s % 2 ^ k) (sized (k + 1)) (ap .low c (.num k)) (m + wd k + 1 + (a + wd k) + 1) :=
  (h.low evFixed).tight (held_lt (Nat.mod_lt _ (by positivity))).2
/-- A power of two is made by a shift, so that it is short as code. -/
scoped instance (priority := 1150) [Fixed k] : Ev E v (2 ^ k : ℕ) (sized (k + 2)) (ap .shl (.num 1) (.num k)) (k + 2 * wd k + 6) :=
  (((ev_num 1 2).shl evFixed le_rfl).as fun _ u => by rwa [one_mul, add_comm] at u).le (by omega)
theorem four_pow (k : ℕ) : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
theorem four_pow' (k : ℕ) : (4 : ℤ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
scoped instance (priority := 1150) [h : Ev E v (2 ^ (2 * k) : ℕ) (sized a) c m] : Ev E v (4 ^ k : ℕ) (sized a) c m := four_pow k ▸ h
scoped instance (priority := 1150) [h : Ev E v (s * 2 ^ (2 * k)) (sized a) c m] : Ev E v (s * 4 ^ k) (sized a) c m := four_pow k ▸ h

/-! ## Shifts of integers -/
theorem shr_eq (x : ℤ) (k : ℕ) : Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k) = x / 2 ^ k := by
  have := ediv_nat x (2 ^ k)
  rw [Nat.cast_pow, Nat.cast_ofNat] at this; rw [← this]
  split_ifs with e
  · rw [← Nat.add_div_right _ (by positivity), show x.natAbs - 1 + 2 ^ k = x.natAbs + 2 ^ k - 1 from (Nat.sub_add_comm (by omega)).symm]
  · rfl
theorem shr_size (h : int a x w) (k : ℕ) : (code (x / 2 ^ k)).size ≤ min (a + 1) (a - k + 5) := by
  have s := int_size' h
  refine le_min (by have := size_int (x / 2 ^ k); have := Nat.size_le_size (Int.natAbs_ediv_le_natAbs x (2 ^ k)); omega)
    (Leak.fits (Leak.abs_div_le (by positivity) ?_))
  rw [← pow_add]; exact (Leak.abs_lt_of (a := a) (sized_le (by omega) h)).le.trans (pow_le_pow_right₀ one_le_two (by omega))
theorem shr_made : Cost.Made 80 fun g => ∀ a b E (x : ℤ) (k : ℕ) u w, int a x u → sized b k w →
    Ev E (.pair u w) (x / 2 ^ k) (int (min (a + 1) (a - k + 5))) g (3 * a + b + 60) :=
  ⟨_, fun a b E x k u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ k w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k)) _ _ _)
    rw [shr_eq] at h
    exact (h.tight (shr_size p k)).le (by omega), Sized.out.trans (by decide +kernel)⟩
scoped instance (priority := 1250) [h : Ev E v x (sized a) c m] [h' : Ev E v k (sized b) c' m'] :
    Ev E v (x / 2 ^ k) (sized (a + 1)) (.comp shr_made.code (.pair c c')) (m + m' + 1 + (3 * a + b + 60) + 1) :=
  (h.via h' (shr_made.spec a b E x k)).as fun _ => sized_le (min_le_left ..)
scoped instance (priority := 1300) [Fixed k] [h : Ev E v x (sized a) c m] :
    Ev E v (x / 2 ^ k) (sized (a - k + 5)) (.comp shr_made.code (.pair c (.num k))) (m + wd k + 1 + (3 * a + wd k + 60) + 1) :=
  (h.via evFixed (shr_made.spec a _ E x k)).as fun _ => sized_le (min_le_right ..)
theorem shl_made : Cost.Made 40 fun g => ∀ a b N E (x : ℤ) (k : ℕ) u w, int a x u → sized b k w → k ≤ N →
    Ev E (.pair u w) (x * 2 ^ k) (int (a + N)) g (a + b + N + 30) :=
  ⟨_, fun a b N E x k u w p p' hk => by
    have : Has _ x u := ⟨p⟩
    have := (inferInstance : Ev E (.pair u w) x.natAbs (sized _) _ _).shl (ev_snd p') hk
    have h := (inferInstance : Ev E (.pair u w) (Cost.signed (x < 0) (x.natAbs * 2 ^ k)) _ _ _)
    rw [show Cost.signed (x < 0) (x.natAbs * 2 ^ k) = x * 2 ^ k by
      unfold Cost.signed; push_cast; split_ifs with e; exacts [by rw [abs_of_neg e]; ring, by rw [abs_of_nonneg (not_lt.1 e)]]] at h
    refine (h.tight ?_).le (by omega)
    have s := p.1 ▸ p.2
    have : (x * 2 ^ k).natAbs.size ≤ x.natAbs.size + k := Nat.size_le.2 (by
      rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity))
    have e : x * 2 ^ k < 0 ↔ x < 0 := by
      have : (0 : ℤ) < 2 ^ k := by positivity
      exact ⟨fun g => by by_contra e; nlinarith, fun g => mul_neg_of_neg_of_pos g this⟩
    simp only [code, Val.size, e] at s ⊢; omega, Sized.out.trans (by decide +kernel)⟩
scoped instance (priority := 1250) [h : Ev E v x (sized a) c m] [h' : Up E v k N c' m'] :
    Ev E v (x * 2 ^ k) (sized (a + N)) (.comp shl_made.code (.pair c c')) (m + m' + 1 + (a + wd N + N + 30) + 1) :=
  h.via (h'.ev.as fun _ => upto_sized) fun u w p p' => shl_made.spec a _ N E x k u w p p' h'.ev.most
scoped instance (priority := 1300) [Fixed k] [h : Ev E v x (sized a) c m] :
    Ev E v (x * 2 ^ k) (sized (a + k)) (.comp shl_made.code (.pair c (.num k))) (m + wd k + 1 + (a + wd k + k + 30) + 1) :=
  h.via evFixed fun u w p p' => shl_made.spec a _ k E x k u w p p' le_rfl
scoped instance (priority := 1300) [h : Ev E v (x * 2 ^ k) (sized a) c m] : Ev E v (2 ^ k * x) (sized a) c m := mul_comm x _ ▸ h
scoped instance (priority := 1300) [h : Ev E v ((2 ^ k : ℕ) : ℤ) (sized a) c m] : Ev E v ((2 : ℤ) ^ k) (sized a) c m := by rwa [Nat.cast_pow, Nat.cast_ofNat] at h
scoped instance (priority := 1300) [h : Ev E v ((2 : ℤ) ^ (2 * k)) (sized a) c m] : Ev E v ((4 : ℤ) ^ k) (sized a) c m := four_pow' k ▸ h
scoped instance (priority := 1300) [h : Ev E v (x * 2 ^ (2 * k)) (sized a) c m] : Ev E v (x * 4 ^ k) (sized a) c m := four_pow' k ▸ h
scoped instance (priority := 1300) [h : Ev E v (x / 2 ^ (2 * k)) (sized a) c m] : Ev E v (x / 4 ^ k) (sized a) c m := four_pow' k ▸ h

/-! ## Roots -/
theorem sqrt_made : Cost.Made 450 fun c => ∀ E (s a : ℕ) w, sized a s w → Ev E w s.sqrt (sized (a / 2 + 1)) c (a * (10 * a + 510) + 1100) := by
  apply Exists.intro
  refine ⟨fun E s a w p => ?_, ?_⟩
  · have l := (sized_num.1 p).2
    have B := (ev_id (E := E) p).bits
    have H := (inferInstance : Ev E w ((s.size + 1) / 2 ^ 1) (sized _) _ _)
    rw [pow_one] at H
    have := Ladder.wd_le a
    refine (H.via (g := root_any.code) (k := a * (10 * a + 500) + 1000) (ev_id p) fun u u' q q' => ?_).le (by
      rw [wd_eq 1, Nat.size_one, show a * (10 * a + 510) = a * (10 * a + 500) + 10 * a by ring]; omega)
    rw [q.1]
    refine (root_any.spec E ((s.size + 1) / 2) s u' ⟨q'.1, q'.1 ▸ (by change s.size + 1 ≤ _; omega)⟩).mono (fun _ => sized_le (by omega)) ?_
    have : 2 * ((s.size + 1) / 2) ≤ a := by omega
    generalize (s.size + 1) / 2 = j at this ⊢
    nlinarith [Nat.mul_le_mul this this]
  · exact Sized.out.trans (by decide +kernel)
scoped instance [h : Ev E v s (sized a) c m] : Ev E v s.sqrt (sized (a / 2 + 1)) (.comp sqrt_made.code c) (m + (a * (10 * a + 510) + 1100) + 1) :=
  h.comp (sqrt_made.spec E s a)
scoped instance [h : Ev E v ((x.toNat.sqrt : ℕ) : ℤ) (sized a) c m] : Ev E v x.sqrt (sized a) c m := h

/-! ## Sign, quotient toward zero, logarithm, max and min -/
scoped instance [h : Ev E v x (sized a) c m] : Ev E v x.sign (sized 5) (.comp (.pair .fst (.ite .snd (.num 1) (.num 0))) c) (m + 6 + 1) :=
  h.comp fun u p => by
    rw [p.1]
    rcases lt_trichotomy x 0 with e | rfl | e
    · rw [Int.sign_eq_neg_one_of_neg e]
      exact ⟨.pair (num 1) (num 1), 6, by simp only [code, if_pos e]; rw [run, run_then (y := num 1) rfl (by simp [Val.snd]; omega) rfl]; rfl, ⟨rfl, by decide⟩, le_rfl⟩
    · exact ⟨.pair (num 0) (num 0), 5, by rw [run, run_else (y := num 0) rfl rfl]; rfl, ⟨rfl, by decide⟩, by decide⟩
    · rw [Int.sign_eq_one_of_pos e]
      exact ⟨.pair (num 0) (num 1), 6, by simp only [code, if_neg e.not_gt]; rw [run, run_then (y := num 1) rfl (by simp [Val.snd]; omega) rfl]; rfl, ⟨rfl, by decide⟩, le_rfl⟩
theorem tdiv_made : Cost.Made 70 (Binary Int.tdiv (fun a _ => a + 1) fun a b => a * b + 60) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (Cost.signed (Odds x y) (x.natAbs / y.natAbs)) _ _ _)
    rw [show Cost.signed (Odds x y) (x.natAbs / y.natAbs) = x.tdiv y by
      obtain ⟨s, rfl | rfl⟩ := x.eq_nat_or_neg <;> obtain ⟨t, rfl | rfl⟩ := y.eq_nat_or_neg <;>
        rcases Nat.eq_zero_or_pos s with rfl | hs <;> rcases Nat.eq_zero_or_pos t with rfl | ht <;> simp [Cost.signed, Odds, Int.tdiv_eq_ediv_of_nonneg, *]] at h
    have := size_int x; have := size_int (x.tdiv y); have := p.1 ▸ p.2
    have := Nat.size_le_size (Int.natAbs_tdiv_le_natAbs x y)
    exact (h.tight (by beta_reduce; omega)).le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
scoped instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x.tdiv y) (sized (a + 1)) (.comp tdiv_made.code (.pair c c')) (m + m' + 1 + (a * b + 60) + 1) := h.via h' (tdiv_made.spec a b E x y)
theorem log_eq (s : ℕ) : Nat.log 2 s = s.size - 1 := by rw [Ladder.size_log]; split_ifs with e <;> simp [e]
scoped instance [h : Ev E v s (sized a) c m] : Ev E v s.size (sized (wd a)) (ap .bits c (.num 0)) (m + 1 + 1 + a + 1) := h.bits
scoped instance (priority := 900) [h : Ev E v s (sized a) c m] : Ev E v s.size (upto a) (ap .bits c (.num 0)) (m + 1 + 1 + a + 1) :=
  h.bits.upto (Nat.le_of_succ_le h.bound)
scoped instance {r} [h : Ev E v (s.size - 1) r c m] : Ev E v (Nat.log 2 s) r c m := log_eq s ▸ h
scoped instance {r} [h : Ev E v (Nat.log 2 s) r c m] : Ev E v s.log2 r c m := Nat.log2_eq_log_two ▸ h
theorem greater_made : Cost.Made 100 (Binary max max fun a b => 4 * (a + b) + 100) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (if y < x then x else y) _ _ _)
    rw [show (if y < x then x else y) = max x y by split_ifs <;> omega] at h
    exact h.le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
theorem lesser_made : Cost.Made 100 (Binary min max fun a b => 4 * (a + b) + 100) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (if x < y then x else y) _ _ _)
    rw [show (if x < y then x else y) = min x y by split_ifs <;> omega] at h
    exact h.le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
scoped instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (max x y) (sized (max a b)) (.comp greater_made.code (.pair c c')) (m + m' + 1 + (4 * (a + b) + 100) + 1) := h.via h' (greater_made.spec a b E x y)
scoped instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (min x y) (sized (max a b)) (.comp lesser_made.code (.pair c c')) (m + m' + 1 + (4 * (a + b) + 100) + 1) := h.via h' (lesser_made.spec a b E x y)

/-! ## Sums of products, and products -/
theorem dot_made (hn : n < 2 ^ 10) : Cost.Made 350 fun g => ∀ a b E (x y : Fin n → ℤ) u w, table (int a) x u → table (int b) y w →
    Ev E (.pair u w) (∑ i, x i * y i) (int (a + b + 13)) g (n * (a * b + 24 * (a + b) + 500) + 30) := by
  have : Fixed n := ⟨⟩
  have s : n.size ≤ 10 := Nat.size_le.2 hn
  apply Exists.intro
  refine ⟨fun a b E x y u w p p' => ?_, ?_⟩
  · have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    refine (evSumInt (hn := ⟨evFixedUpto⟩) (h := fun i => inferInstance)).mono (fun _ => sized_le (by rw [wd_eq]; omega)) ?_
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n (show _ ≤ a * b + 24 * (a + b) + 500 by
      simp only [wd_eq]; omega)) _) _) _).trans (by rw [wd_eq]; omega)
  · exact Sized.out.trans (by generalize n.size = j at s ⊢; norm_num [Ladder.size_log]; omega)
theorem size_prod {f : ℕ → ℕ} (h : ∀ j < k, (f j).size < b) : (∏ j ∈ Finset.range k, f j).size ≤ k * b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih fun j e => h j (by omega); have := h k (by omega); have := size_mul (∏ j ∈ Finset.range k, f j) (f k)
    rw [Finset.prod_range_succ, Nat.succ_mul]; omega
scoped instance evProd {f : Fin n → ℕ} [hn : Up E v n N c' m'] [h : ∀ i : Cost.Held (sized (wd N) : Cost.Rep (Fin n)), Ev E (.pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (∏ i, f i) (sized (N * b + 2)) (upToBy c' (.num 1) (.comp (.op .mul) (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (N * b + 2) * b + 1 + 2 * N.size + 17) + 2 + m' + 9) :=
  have part (i) (l : i ≤ n) : (∏ j ∈ Finset.range i, wide_tight f 1 j).size + 1 ≤ N * b + 2 := by
    have := size_prod (k := i) (b := b) (f := wide_tight f 1) fun j e => by rw [wide_lt (e.trans_le l)]; exact (h (index ⟨j, e.trans_le l⟩ hn.ev.most)).bound
    have := Nat.mul_le_mul_right b (l.trans hn.ev.most); omega
  Ev.gather (fun i s => s = num (∏ j ∈ Finset.range i, wide_tight f 1 j)) hn.ev h (ev_num 1 2) (fun _ u => u.1) (fun i l s t u p => by
    obtain ⟨rfl, q⟩ := (sized_num (x := f ⟨i, l⟩)).1 p; subst u
    exact ⟨_, _, rfl, by rw [Finset.prod_range_succ, wide_lt l]; rfl, Nat.mul_le_mul (part i l.le) q⟩)
    fun s u => have e : ∏ j ∈ Finset.range n, wide_tight f 1 j = ∏ i, f i := by rw [Finset.prod_range]; exact Finset.prod_congr rfl fun i _ => wide_lt i.isLt
      sized_num.2 ⟨by rw [u, e], e ▸ part n le_rfl⟩

/-! ## From codes to tables -/
/-- From a code of at most b bits, c writes what r holds. The class Encodes goes the other way. -/
class Loads [Data α] (r : Cost.Rep α) (b : ℕ) (c : outParam Cost.Code) (n : outParam ℕ) : Prop where
  out : ∀ E x w, sized b x w → Ev E w x r c n
section
variable [Data α] [Data β] {r' : Cost.Rep β}
theorem _root_.Cost.Ev.loaded {x : α} (h : Ev E v x (sized b) c m) [s : Loads r b c' m'] : Ev E v x r (.comp c' c) (m + m' + 1) := h.comp (s.out E x)
scoped instance : Loads (sized b : Cost.Rep α) b .id 1 := ⟨fun _ _ _ p => ev_id p⟩
scoped instance (priority := 900) [s : Small α a] : Loads (sized a : Cost.Rep α) b .id 1 := ⟨fun _ x _ p => ev_id ⟨p.1, p.1 ▸ s.out x⟩⟩
scoped instance [s : Loads r b c m] [s' : Loads r' b c' m'] : Loads (both r r') b (.pair (.comp c .fst) (.comp c' .snd)) (1 + m + 1 + (1 + m' + 1) + 1) :=
  ⟨fun E x w p => by
    have l : (code x.1).size + (code x.2).size + 1 ≤ b := by have := p.2; rwa [p.1] at this
    exact Short.ev_both (Ev.loaded (⟨_, _, rfl, ⟨by rw [p.1]; rfl, by rw [p.1]; exact le_trans (by change (code x.1).size ≤ _; omega) l⟩, le_rfl⟩ : Ev E w x.1 (sized b) .fst 1))
      (Ev.loaded (⟨_, _, rfl, ⟨by rw [p.1]; rfl, by rw [p.1]; exact le_trans (by change (code x.2).size ≤ _; omega) l⟩, le_rfl⟩ : Ev E w x.2 (sized b) .snd 1))⟩
scoped instance [s : Loads r b c m] : Loads (maybe r) b (onSome .id (.num 0) (.pair (.num 1) (.comp c .snd))) (1 + max 1 (1 + m + 1 + 3) + 11) :=
  ⟨fun E x w p => Ev.caseOption id (ev_id (Sub.out (r' := maybe (sized b)) _ _ p)) ⟨_, _, rfl, rfl, le_rfl⟩ fun z =>
    have := (ev_snd (E := E) (v := w) z.ok).loaded (r := r); (inferInstance : Ev E _ (some z.a) (maybe r) _ _)⟩
scoped instance [Fixed n] [s : Loads r b c m] : Loads (table r : Cost.Rep (Fin n → α)) b (.comp .snd (upToBy (.num n) (.pair .id (.num 0)) (loadRound c)))
    (n * (m + 2 * n.size + 23 + 2 * n.size + 17) + (1 + 1 + 1) + wd n + 9 + 1 + 1) :=
  ⟨fun E f w p => ((ev_id p).as fun _ g => listed_of_code (r := sized b) g fun _ e => ⟨rfl, e⟩).load (hn := ⟨evFixedUpto⟩) fun z => s.out E _ _ z.ok⟩
end

end Glaze.Game.Line.Ops
