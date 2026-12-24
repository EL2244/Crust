import MoulinMajority.Counted.Proof.Programs.ByteWord
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
set_option exponentiation.threshold 1100
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n x y N W : ℕ}

theorem le_eq {y : Bytes} (h : y.length = n) (e : lo x (8 * n) = integer y) : le n x = y :=
  Inj.out (α := Bytes) (congrArg num (show _root_.Cost.pack _ = _root_.Cost.pack _ by rw [pack_le, pack_eq, h, ← integer_eq, ← e, one_mul]; rfl))
theorem dig_lo {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, lo (f i) w = lo (g i) w) : dig w n f = dig w n g :=
  sum_congr rfl fun i e => by rw [h i (mem_range.1 e)]
theorem dig_self (w x : ℕ) : ∀ n, dig w n (fun i => hi x (w * i)) = lo x (w * n)
  | 0 => by simp [dig, lo, Nat.mod_one]
  | n + 1 => by rw [dig_succ, dig_self w x n, Nat.mul_succ]; simp only [lo, hi, up]; rw [pow_add, Nat.mod_mul, mul_comm (2 ^ _)]
theorem dig_bytesAt (s : Stream) (i a : ℕ) : ∀ n, dig (8 * a) n (fun k => bytesAt s (i + a * k) a) = bytesAt s i (a * n)
  | 0 => rfl
  | n + 1 => by rw [dig_succ, dig_bytesAt s i a n, Nat.mul_succ, bytesAt_add, lo_of_lt (bytesAt_lt ..), mul_assoc]

attribute [local irreducible] dig blk window bytesAt
theorem zero_made : Made 700 fun g => ∀ E v, Ev E v (0 : Stream) stream g (2 ^ 30) := by
  apply Exists.intro; refine ⟨fun E v => ?_, ?_⟩
  · refine (ev_lower_fits (f := fun _ => (List.replicate 64 0 : Bytes)) (r := sized 514) (N := 2 ^ 19) (n := 2 ^ 19) evFixedUpto
      fun _ _ => ev_word (k := 64) _ (by simp)).mono (r' := fun _ => stream 0) (n := 2 ^ 30) (fun t p => ⟨p.2.trans (by decide), fun j l => ?_⟩) (by decide +kernel) |>.as fun _ => id
    rw [show (0 : Stream).read (64 * j) 64 = List.replicate 64 0 by simp [Stream.read, nth]]; exact (p.1 j l).1
  · exact Sized.out.trans (by decide +kernel)

theorem read_eq (s : Stream) (i : ℕ) (h : n ≤ 192) : s.read i n = le n (dig 512 3 fun k => window s (i + 64 * k)) := by
  refine (le_eq (read_length ..) ?_).symm
  rw [dig_lo (g := fun k => bytesAt s (i + 64 * k) 64) fun k _ => (lo_window (n := 64) s _ le_rfl).trans (lo_of_lt (bytesAt_lt ..)).symm]
  exact (congrArg (lo · _) (dig_bytesAt s i 64 3)).trans ((lo_bytesAt s i h).trans (by rw [bytesAt]))
theorem read_made : Made 400 fun g => ∀ E N (s : Stream) (i n : ℕ) u w x, N ≤ 192 → stream s u → sized 64 i w → upto N n x →
    Ev E (pair u (pair w x)) (s.read i n) (sized (8 * N + 2)) g (2 ^ 16) := by
  apply Exists.intro; refine ⟨fun E N s i n u w x l h h' h'' => (?_ : ∀ z : Held (_root_.Cost.both stream (_root_.Cost.both (sized 64) (upto N))),
    Ev E z.w (z.a.1.read z.a.2.1 z.a.2.2) (sized (8 * N + 2)) _ (2 ^ 16)) ⟨(s, i, n), pair u (pair w x), h, h', h''⟩, ?_⟩
  · intro z
    rw [read_eq _ _ (z.ok.2.2.2.trans l)]
    have D : Ev E z.w (dig 512 3 fun k => window z.a.1 (z.a.2.1 + 64 * k)) (sized 1537) _ 40000 :=
      Ev.le inferInstance (by decide +kernel)
    exact Ev.le inferInstance (by omega)
  · exact Sized.out.trans (by decide +kernel)

theorem integer_xor (f g : ℕ → Fin 256) : ∀ l : List ℕ, integer (l.map fun n => f n ^^^ g n) = integer (l.map f) ^^^ integer (l.map g)
  | [] => by simp [integer]
  | n :: l => by
    have ih := integer_xor f g l
    simp only [integer, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]; generalize List.foldr _ 0 (l.map f) = X; generalize List.foldr _ 0 (l.map g) = Y
    have h1 := (f n).isLt; have h2 := (g n).isLt
    have e1 := @Nat.xor_mod_two_pow ((f n).val + 256 * X) ((g n).val + 256 * Y) 8
    have e2 := @Nat.xor_div_two_pow ((f n).val + 256 * X) ((g n).val + 256 * Y) 8
    rw [show ((f n).val + 256 * X) % 2 ^ 8 = f n by omega, show ((g n).val + 256 * Y) % 2 ^ 8 = g n by omega] at e1
    rw [show ((f n).val + 256 * X) / 2 ^ 8 = X by omega, show ((g n).val + 256 * Y) / 2 ^ 8 = Y by omega] at e2
    rw [@Fin.xor_val_of_two_pow 8 (f n) (g n), ← e1, ← e2]; omega
theorem blk_lt (s : Stream) (j : ℕ) : blk s j < 2 ^ 512 := by rw [blk]; exact bytesAt_lt s _ 64
@[irreducible] def xorBits (x y : ℕ) : ℕ := dig 1 512 fun k => hi x k + hi y k
theorem xor_eq (s t : Stream) : xor64 s t = le 64 (xorBits (blk s 0) (blk t 0)) := by
  refine (le_eq (by simp [xor64]) ?_).symm
  rw [xorBits, dig_lo (g := fun k => hi (blk s 0 ^^^ blk t 0) (1 * k)) fun k _ => by
    simp only [lo, hi, one_mul, pow_one, Nat.xor_div_two_pow, Nat.xor_mod_two_eq], dig_self, xor64, integer_xor]
  simp only [lo, Nat.mod_mod, one_mul]
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (blk_lt s 0) (blk_lt t 0))]
  simp [blk, bytesAt, Stream.read]

instance [h : Ev E v (lo (hi x k) 1 = 1) (sized a) c m] : Ev E v (x.testBit k) (sized 2) c m :=
  h.bool (by simp [Nat.testBit_eq_decide_div_mod_eq, lo, hi])
theorem nth_val (s : Stream) (i : ℕ) : (nth s i).val = bytesAt s i 1 := by simp [bytesAt, Stream.read, integer]
theorem rows_zero (s : Stream) (i K n : ℕ) : rowsOf s i K 0 n = (window s (i + hi n 3)).testBit (lo n 3) := by
  rw [rowsOf, nth_val, ← lo_window _ _ (by decide), lo, Nat.testBit_mod_two_pow]
  simp [hi, lo, show n % 8 < 8 by omega]
theorem rows_made : Made 600 fun g => ∀ E (s : Stream) (i K : ℕ) u w x, stream s u → upto (2 ^ 28) i w → upto 32 K x →
    Ev E (pair u (pair w x)) (rowsOf s i K) rows g (2 ^ 42) := by
  apply Exists.intro; refine ⟨fun E s i K u w x h h' h'' => (?_ : ∀ z : Held (_root_.Cost.both stream (_root_.Cost.both (upto (2 ^ 28)) (upto 32))),
    Ev E z.w (rowsOf z.a.1 z.a.2.1 z.a.2.2) rows _ (2 ^ 42)) ⟨(s, i, K), pair u (pair w x), h, h', h''⟩, ?_⟩
  · intro z
    have A : Ev E z.w (2816 * z.a.2.2) (sized _) _ _ := inferInstance
    have T := fun h0 => ev_table_fits (E := E) (v := z.w) (f := rowsOf z.a.1 z.a.2.1 z.a.2.2 0) (r := sized 2) (N := 2 ^ 28) (n := 2 ^ 28)
      evFixedUpto (fun n _ => by rw [rows_zero]; infer_instance) h0
    obtain ⟨⟨s, i, K⟩, w, h, h', h''⟩ := z
    have far : ∀ n, 2 ^ 28 ≤ n → rowsOf s i K 0 n = false := fun n l => by
      rw [rowsOf, nth_val, bytesAt_far s (by omega)]; simp
    refine (A.two (T fun n l => by rw [far n l]; exact ⟨rfl, by decide⟩)).le (n := 2 ^ 42) (by decide +kernel) |>.as fun _ ⟨a, t, e, p, p'⟩ => ?_
    have : K ≤ 32 := h''.2
    have := p'.2; have := p.2
    refine e ▸ ⟨by simp only [Val.size]; revert this; rw [show wd 2816 + wd 32 = 20 by decide +kernel]; omega, 2816 * K, by omega, p.1, p'.1, far, fun g n => ?_⟩
    simp only [rowsOf, mul_zero, zero_add]; congr 1; rw [mul_assoc]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte
