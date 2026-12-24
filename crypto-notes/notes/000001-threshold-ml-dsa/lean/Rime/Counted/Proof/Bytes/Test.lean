import Rime.Counted.Proof.Bytes.Sort
import Rime.Counted.Proof.Library.BytesPack
open Cost
noncomputable section
set_option maxRecDepth 20000
set_option exponentiation.threshold 4000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Strings
open Classical Finset Function Cost.Val
open Rime
open Common (Bytes)
open Cost.Data (code)
variable {x : Caps} {E : Library} {v : Val} {n b k : ℕ}

theorem Made.when {H : Prop} {s : ℕ} {P : Code → Prop} (h : H → Made s P) (hs : 1 ≤ s := by decide) : Made s fun c => H → P c := by
  by_cases e : H
  · obtain ⟨c, a, l⟩ := h e; exact ⟨c, fun _ => a, l⟩
  · exact ⟨.id, fun u => absurd u e, hs⟩
theorem Made.imp {s s' : ℕ} {P P' : Code → Prop} (h : Made s P) (e : ∀ c, P c → P' c) (l : s ≤ s' := by decide) : Made s' P' :=
  let ⟨c, a, u⟩ := h; ⟨c, e c a, u.trans l⟩
class Known (n : ℕ) (b : outParam ℕ) : Prop where out : n.size + 1 ≤ b
def konst (n : ℕ) : Code := .num n
instance (priority := 2000) [h : Known n b] : Ev E v n (sized b) (konst n) b := ev_num n b h.out
instance [h : Known n b] : Sized (konst n) b := ⟨h.out⟩
theorem Known.of (k : ℕ) (h : n < 2 ^ k) : Known n (k + 1) := ⟨Nat.succ_le_succ (Nat.size_le.2 h)⟩
instance {s : String} : Known (spell s) (8 * s.length + 1) := .of _ (ascii_len s ▸ body_lt _)
theorem mask_lt {n m : ℕ} (h : n ≤ 5) : setMask n m < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun i hi => by
  by_contra e
  obtain ⟨S, u⟩ := (mask_iff (n := n) (m := m) (j := i)).1 (by simpa [Nat.testBit_eq_decide_div_mod_eq] using e)
  have := (setNo_lt S.1).trans_le (Nat.pow_le_pow_right two_pos h); omega

def underCode : ℕ → Code
  | 0 => .ite (ap .sub (.num 8380417) .id) (.num 1) (.num 0)
  | k + 1 => .ite (.comp (underCode k) (ap .low .id (.num (23 * 2 ^ k)))) (.comp (underCode k) (ap .shr .id (.num (23 * 2 ^ k)))) (.num 0)
def underSize : ℕ → ℕ | 0 => 32 | k + 1 => 2 * underSize k + 2 * (23 * 2 ^ k).size + 16
def underSteps : ℕ → ℕ | 0 => 80 | k + 1 => 2 * underSteps k + 92 * 2 ^ k + 4 * (23 * 2 ^ k).size + 17
theorem under_size : ∀ k, (underCode k).size ≤ underSize k
  | 0 => by decide | k + 1 => by have := under_size k; simp only [underCode, underSize, Code.size, Nat.size_zero]; omega
theorem under_ev : ∀ k p, p < 2 ^ (23 * 2 ^ k) → Ev E (num p) (under23 k p) (sized 2) (underCode k) (underSteps k)
  | 0, p, h => by
    have P : Ev E (num p) p (sized 24) .id 1 := ⟨_, _, rfl, sized_num.2 ⟨rfl, size_lt.2 h⟩, le_rfl⟩
    have Q := ev_num (E := E) (v := num p) 8380417 24
    exact ((inferInstance : Ev E (num p) (p < 8380417) _ _ _).test (by rw [under23, Nat.mod_eq_of_lt (show p < 2 ^ 23 from h)])).le (by decide)
  | k + 1, p, h => by
    have P : Ev E (num p) p (sized (46 * 2 ^ k + 1)) .id 1 := ⟨_, _, rfl, sized_num.2 ⟨rfl, size_lt.2 (by rwa [pow_succ 2 k, ← mul_assoc, mul_right_comm] at h)⟩, le_rfl⟩
    have K := ev_num (E := E) (v := num p) (23 * 2 ^ k) _ le_rfl
    have a := (P.low K).comp (e' := under23 k (p % 2 ^ (23 * 2 ^ k))) fun w u => by
      rw [(sized_num.1 u).1]; exact under_ev k _ (Nat.mod_lt _ (by positivity))
    have b := (P.shr K).comp (e' := under23 k (p / 2 ^ (23 * 2 ^ k))) fun w u => by
      rw [(sized_num.1 u).1]; exact under_ev k _ (Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← two_mul, ← mul_assoc, mul_comm 2, mul_assoc, ← pow_succ']))
    exact (a.andThen fun _ => b).le (by simp only [underSteps]; omega)
def underOver : ℕ → ℕ | 0 => 80 | k + 1 => 2 * underOver k + 4 * (23 * 2 ^ k).size + 17
theorem under_fit : ∀ k s p, s ≤ 23 * 2 ^ k → p < 2 ^ s → Ev E (num p) (under23 k p) (sized 2) (underCode k) (underOver k + 2 * k * s)
  | 0, s, p, e, h => (under_ev 0 p (h.trans_le (Nat.pow_le_pow_right two_pos e))).le (Nat.le_add_right ..)
  | k + 1, s, p, e, h => by
    have P : Ev E (num p) p (sized (s + 1)) .id 1 := ⟨_, _, rfl, sized_num.2 ⟨rfl, size_lt.2 h⟩, le_rfl⟩
    have K := ev_num (E := E) (v := num p) (23 * 2 ^ k) _ le_rfl
    have a := (P.low K).comp (e' := under23 k (p % 2 ^ (23 * 2 ^ k))) fun w u => by
      rw [(sized_num.1 u).1]
      refine under_fit k (min s (23 * 2 ^ k)) _ (min_le_right ..) ?_
      rcases le_total s (23 * 2 ^ k) with l | l
      exacts [by rw [min_eq_left l]; exact (Nat.mod_le ..).trans_lt h, by rw [min_eq_right l]; exact Nat.mod_lt _ (by positivity)]
    have b := (P.shr K).comp (e' := under23 k (p / 2 ^ (23 * 2 ^ k))) fun w u => by
      rw [(sized_num.1 u).1]
      exact under_fit k (s - 23 * 2 ^ k) _ (by omega) (Nat.div_lt_of_lt_mul
        (h.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))))
    have sum : 2 * k * min s (23 * 2 ^ k) + 2 * k * (s - 23 * 2 ^ k) = 2 * k * s := by rw [← mul_add]; congr 1; omega
    exact (a.andThen fun _ => b).le (by rw [underOver, mul_add 2 k 1, add_mul]; omega)
instance : Sized (underCode 14) 1000000 := ⟨(under_size 14).trans (by decide +kernel)⟩

def typedIn (x : Caps) (s n h r₁ r₂ r₃ : ℕ) : Prop := 64 ≤ n ∧ slice s 26 38 = 0 ∧ (h = spell "rime/keygen/description" ∨ h = spell "rime/keygen/sub" ∨
  n < 2 ^ 64 ∧ ((∃ f ∈ forms x n, h = spell f.1 ∧ laidOut s n 64 f.2) ∨ h = spell "rime/keygen/view" ∧ slice s 64 8 = 64 ∧ slice s 136 8 = 2 ∧
      slice s 146 8 % 2 ^ 6 = 0 ∧ 162 + slice s 146 8 ≤ n ∧ r₁ = n - (162 + slice s 146 8) ∨
    h = spell "rime/masked-65/session" ∧ slice s 64 8 = 64 ∧ slice s 136 8 = n - (144 + ctTail x) ∧ 144 + ctTail x ≤ n ∧
      laidOut r₂ (ctTail x) 0 [aSet x x.ρ.t, free (64 * x.ρ.t), free (192 * bits 1 * x.ρ.K)] ∨
    h = spell "rime/keygen/public" ∧ n = pubStart x + pubImages x ∧ slice s 64 8 = n - 72 ∧ under23 14 r₃))
theorem typed_in (y : Bytes) : let p := pack y; let s := p % 2 ^ 2048; let n := y.length - (y.length - 2 ^ 64)
    typed x y ↔ typedIn x s n (s % 2 ^ 208) (slice p (154 + (n - (n - slice s 146 8))) 8) (slice p (n - ctTail x) 400)
      (slice p (pubStart x) (pubImages x)) := by
  intro p s n
  rw [typed, typedAt, typedIn, ownAt, show s % 2 ^ 208 = pack y % 2 ^ 208 from Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  by_cases l : y.length < 2 ^ 64
  · rw [show n = y.length by omega, viewAt, slice_shift, add_comm _ 154,
      and_iff_right_of_imp (a := _ ≠ 0) fun u => pack_ge (by have := u.2.2.2.1; omega),
      and_iff_right_of_imp (a := _ ≠ 0) fun u => pack_ge (by have := u.2.1; omega)]
    rfl
  · simp only [l, show ¬ n < 2 ^ 64 by omega, false_and, show 64 ≤ y.length by omega, show 64 ≤ n by omega]; rfl
structure Knows (x : Caps) : Prop where
  (n : Known x.ρ.n 4) (t : Known x.ρ.t 4) (K : Known x.ρ.K 9) (mask : ∀ m, Known (setMask x.ρ.n m) 33) (tail : Known (ctTail x) 20)
  (wraps : Known (192 * bits 1 * x.ρ.K) 20) (start : Known (pubStart x) 12) (images : Known (pubImages x) 17)
theorem knows (h : x.ρ ∈ Rime.rows) : Knows x := by
  have := row_small h; have := parts_le h
  have w : 192 * bits 1 * x.ρ.K ≤ 192 * 10 * 244 := Nat.mul_le_mul (by decide) (by omega)
  have : x.ρ.n * (x.ρ.n + 1) ≤ 5 * 6 := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨.of 3 (by omega), .of 3 (by omega), .of 8 (by omega), fun _ => .of 32 (mask_lt (by omega)), .of 19 (by unfold ctTail; omega),
    .of 19 (by omega), .of 11 (by rw [pubStart, mul_assoc]; omega), .of 16 (by unfold pubImages; omega)⟩
def nearIn (x : Caps) (s n h r₁ r₂ : ℕ) : Prop := 64 ≤ n ∧ slice s 26 38 = 0 ∧ (h = spell "rime/keygen/description" ∨ h = spell "rime/keygen/sub" ∨
  n < 2 ^ 64 ∧ ((∃ f ∈ forms x n, h = spell f.1 ∧ laidOut s n 64 f.2) ∨ h = spell "rime/keygen/view" ∧ slice s 64 8 = 64 ∧ slice s 136 8 = 2 ∧
      slice s 146 8 % 2 ^ 6 = 0 ∧ 162 + slice s 146 8 ≤ n ∧ r₁ = n - (162 + slice s 146 8) ∨
    h = spell "rime/masked-65/session" ∧ slice s 64 8 = 64 ∧ slice s 136 8 = n - (144 + ctTail x) ∧ 144 + ctTail x ≤ n ∧
      laidOut r₂ (ctTail x) 0 [aSet x x.ρ.t, free (64 * x.ρ.t), free (192 * bits 1 * x.ρ.K)]))
def pubHead (x : Caps) (s n h : ℕ) : Prop := n = pubStart x + pubImages x ∧ 64 ≤ n ∧ slice s 26 38 = 0 ∧ n < 2 ^ 64 ∧
  h = spell "rime/keygen/public" ∧ slice s 64 8 = n - 72
theorem typedIn_iff {s n h r₁ r₂ r₃ : ℕ} : typedIn x s n h r₁ r₂ r₃ ↔ nearIn x s n h r₁ r₂ ∨ pubHead x s n h ∧ under23 14 r₃ := by
  unfold typedIn nearIn pubHead
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c | c | ⟨l, c | c | c | ⟨c, d, e, f⟩⟩⟩
    exacts [.inl ⟨a, b, .inl c⟩, .inl ⟨a, b, .inr (.inl c)⟩, .inl ⟨a, b, .inr (.inr ⟨l, .inl c⟩)⟩,
      .inl ⟨a, b, .inr (.inr ⟨l, .inr (.inl c)⟩)⟩, .inl ⟨a, b, .inr (.inr ⟨l, .inr (.inr c)⟩)⟩, .inr ⟨⟨d, a, b, l, c, e⟩, f⟩]
  · rintro (⟨a, b, c | c | ⟨l, c | c | c⟩⟩ | ⟨⟨d, a, b, l, c, e⟩, f⟩)
    exacts [⟨a, b, .inl c⟩, ⟨a, b, .inr (.inl c)⟩, ⟨a, b, .inr (.inr ⟨l, .inl c⟩)⟩, ⟨a, b, .inr (.inr ⟨l, .inr (.inl c)⟩)⟩,
      ⟨a, b, .inr (.inr ⟨l, .inr (.inr (.inl c))⟩)⟩, ⟨a, b, .inr (.inr ⟨l, .inr (.inr (.inr ⟨c, d, e, f⟩))⟩)⟩]
theorem parts_ge (h : x.ρ ∈ Rime.rows) : 2 ≤ (pieceSets x.G).length :=
  (by decide +kernel : ∀ ρ ∈ Rime.rows, 2 ≤ (sets ρ.n (ρ.t - 1)).length) _ h
theorem nearIn_made (h : x.ρ ∈ Rime.rows) : Made 100000 fun c => ∀ E (z : ℕ × ℕ × ℕ × ℕ × ℕ) w,
    both (sized 2049) (both (sized 66) (both (sized 209) (both (sized 65) (sized 3201)))) z w →
    Ev E w (nearIn x z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (sized 2) c 630000 := by
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := knows h
  apply Exists.intro; refine ⟨fun E z w u => ?_, ?_⟩
  · have : Has _ z w := ⟨u⟩
    simp only [nearIn, forms, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false, laidOut, free, spelt, aSet,
      aParty, aTry, entryLen, slice, true_and, Nat.reduceAdd, Nat.reduceMul, show "nonce".length = 5 from rfl, show "role".length = 4 from rfl,
      show "kem".length = 3 from rfl, show "sig".length = 3 from rfl, show "m".length = 1 from rfl, show "coin".length = 4 from rfl,
      show "root".length = 4 from rfl, show "seed".length = 4 from rfl, show "opening".length = 7 from rfl]
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem slice_ev {p a m s t : ℕ} {c c' : Code} {j j' : ℕ} [Fixed m] (h : Ev E v p (sized s) c j) (h' : Ev E v a (sized t) c' j') :
    Ev E v (slice p a m) (sized (8 * m + 1)) (ap .low (ap .shr c (ap .shl c' (.num 3))) (.num (8 * m))) (j + j' + 2 * s + 2 * t + 2 * wd (8 * m) + 20) := by
  have a₁ := h.shr (h'.shl (ev_num 3 3) le_rfl)
  exact ((inferInstance : Ev E v (p / 2 ^ (a * 2 ^ 3) % 2 ^ (8 * m)) _ _ _).as fun _ u => by rwa [slice, mul_comm 8 a]).le (by omega)
theorem sub_ev {x y s t : ℕ} {c c' : Code} {j j' : ℕ} (h : Ev E v x (sized s) c j) (h' : Ev E v y (sized t) c' j') :
    Ev E v (x - y) (sized s) (ap .sub c c') (j + j' + 1 + (s + t) + 1) := inferInstance
theorem or_ev {p p' : Prop} {s t : ℕ} {c c' : Code} {j j' : ℕ} (h : Ev E v p (sized s) c j) (h' : Ev E v p' (sized t) c' j') :
    Ev E v (p ∨ p') (sized 2) (.ite c (.num 1) c') (j + max 2 j' + 1) := inferInstance
theorem wd_small (a : ℕ) : wd a ≤ a / 16 + 8 := by
  have := Nat.lt_two_pow_self (n := a / 16)
  rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by rw [pow_add]; omega))
theorem window_made : Made 120 fun c => ∀ E a (y : Bytes) w, sized a y w →
    Ev E w (pack y % 2 ^ 2048, y.length - (y.length - 2 ^ 64)) (both (sized 2049) (sized 66)) c (2 * a + a / 2 + 300) := by
  apply Exists.intro; refine ⟨fun E a y w u => ?_, ?_⟩
  · have Y := ev_id (E := E) u
    have S : Ev E w (pack y % 2 ^ 2048) (sized 2049) _ _ :=
      (Y.pack.low (ev_num 2048 13)).as fun _ t => sized_num.2 ⟨t.1, size_lt.2 (Nat.mod_lt _ (by positivity))⟩
    have N : Ev E w (y.length - (y.length - 2 ^ 64)) (sized 66) _ _ :=
      (inferInstance : Ev E w y.length (sized (wd a)) _ _).comp fun _ t =>
        (sub_ev (ev_id t) (sub_ev (ev_id t) (ev_num (2 ^ 64) 66 (by decide +kernel)))).as fun _ t =>
          sized_num.2 ⟨t.1, size_lt.2 (by omega)⟩
    have := wd_small a
    exact ((S.two N).as fun _ ⟨_, _, e, s, n⟩ => e ▸ ⟨s, n⟩).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem typed_at (h : x.ρ ∈ Rime.rows) : Made 1101000 fun c => ∀ E a (y : Bytes) w, sized a y w →
    Ev E w (typed x y) (sized 2) c (700000 + 66 * a) := by
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := knows h
  have := parts_le h
  apply Exists.intro; refine ⟨fun E a y w u => ?_, ?_⟩
  · have B := (window_made.spec E a y w u).keep (y := (typed x y)) fun t ht => by
      generalize hs : pack y % 2 ^ 2048 = s at ht
      generalize hn : y.length - (y.length - 2 ^ 64) = n at ht
      have S : Ev E (pair w t) s (sized 2049) (.comp .fst .snd) 3 := ⟨_, _, rfl, ht.1, le_rfl⟩
      have N : Ev E (pair w t) n (sized 66) (.comp .snd .snd) 3 := ⟨_, _, rfl, ht.2, le_rfl⟩
      have P : Ev E (pair w t) (pack y) (sized a) .fst 1 := ⟨_, _, rfl, u, le_rfl⟩
      have R₁ := slice_ev (m := 8) P (inferInstance : Ev E (pair w t) (154 + (n - (n - s / 2 ^ 1168 % 2 ^ 64))) (sized _) _ _)
      have R₂ := slice_ev (m := 400) P (inferInstance : Ev E (pair w t) (n - ctTail x) (sized _) _ _)
      have H : Ev E (pair w t) (s % 2 ^ 208) (sized 209) _ _ := inferInstance
      have A := (inferInstance : Ev E (pair w t) (s, n, s % 2 ^ 208, slice (pack y) (154 + (n - (n - s / 2 ^ 1168 % 2 ^ 64))) 8,
        slice (pack y) (n - ctTail x) 400) _ _ _).comp fun _ r => (nearIn_made h).spec E _ _ r
      have G := (inferInstance : Ev E (pair w t) (n = pubStart x + pubImages x ∧ 64 ≤ n ∧ s / 2 ^ 208 % 2 ^ 304 = 0 ∧ n < 2 ^ 64 ∧
        s % 2 ^ 208 = spell "rime/keygen/public" ∧ s / 2 ^ 512 % 2 ^ 64 = n - 72) (sized _) _ _).test (p' := pubHead x s n (s % 2 ^ 208)) .rfl
      have U := G.andThen (m' := 58 * a) fun g => (((P.shr (inferInstance : Ev E (pair w t) (8 * pubStart x) (sized _) _ _)).low
          (inferInstance : Ev E (pair w t) (8 * pubImages x) (sized _) _ _)).comp (e' := under23 14 (slice (pack y) (pubStart x) (pubImages x)))
            fun _ r => (sized_num.1 r).1 ▸ under_fit 14 (8 * pubImages x) _ (by unfold pubImages; omega) slice_lt).le (by
          have l := (sized_pack.1 u).2
          have e := g.1
          have := parts_ge h
          have o : underOver 14 ≤ 1990000 := by decide +kernel
          unfold pubStart pubImages at *
          simp only [wd_eq]; simp +ground only; omega)
      exact (or_ev A U).test
        (by have := typed_in (x := x) y; simp only [hs, hn] at this; exact typedIn_iff.symm.trans this.symm)
    exact B.le (by simp only [wd_eq]; simp +ground only; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem rooted_at (h : x.ρ ∈ Rime.rows) : Made 2000 fun c => ∀ E a (y : Bytes) w, sized a y w →
    Ev E w (rooted x y) (sized 2) c (40000 + 3 * a) := by
  obtain ⟨k₁, -⟩ := knows h
  have : Known (paramsHead x) 33 := .of 32 (body_lt _)
  apply Exists.intro; refine ⟨fun E a y w u => ?_, ?_⟩
  · have B := (window_made.spec E a y w u).once (f := fun z => rootedAt x z.1 z.2 (z.1 % 2 ^ 208)) fun z => by
      simp only [rootedAt, paramsAt, slice, Nat.reduceMul]; infer_instance
    refine (B.test ?_).le (by simp only [wd_eq]; simp +ground only; omega)
    have := (row_small h).1
    have := slice_lt (p := pack y % 2 ^ 2048) (a := 76) (m := 1)
    rw [rooted, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
    by_cases l : y.length < 2 ^ 64
    · rw [show y.length - (y.length - 2 ^ 64) = y.length by omega]
    · simp only [rootedAt, paramsAt, show ¬ y.length = 77 + slice (pack y % 2 ^ 2048) 76 1 + 2592 * x.ρ.n by omega,
        show ¬ y.length - (y.length - 2 ^ 64) = 77 + slice (pack y % 2 ^ 2048) 76 1 + 2592 * x.ρ.n by omega, and_false,
        show 64 ≤ y.length by omega, show 64 ≤ y.length - (y.length - 2 ^ 64) by omega]
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Strings
