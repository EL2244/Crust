import Cost.Proof.Switch
import MoulinMajority.Counted.Proof.Forgery.PackCut
import MoulinMajority.Counted.Proof.Programs.ByteWord
import MoulinMajority.Proof.ByteFill
open Cost MoulinMajority.Counted.Forgery
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Programs.Byte.Fill
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Byte.Fill (idx)
variable {E : Library} {v : Val} {c c' d : Code} {a b i j k m m' n w x N W : ℕ}
theorem word_eq (w : ℕ) (s : Stream) (i : ℕ) : Byte.Fill.word w s i = bytesAt s (w * i) w := rfl
attribute [local irreducible] dig blk window bytesAt

def group (W : ℕ) (s : Stream) (c : ℕ) : ℕ := bytesAt s (W * c) W
abbrev groups : Cost.Rep (ℕ → ℕ) := lower 524424 (sized 385)
theorem fixed (l : W ≤ N) (v : Val) : Ev E v W (upto N) (.num W) (wd N) :=
  ⟨_, _, rfl, ⟨rfl, l⟩, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size l)⟩
theorem fixed_size (l : W ≤ N) : Sized (.num W) (wd N) := ⟨wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size l)⟩
theorem groups_made (l : W ≤ 48) : Made 400 fun g => ∀ E (s : Stream) u, stream s u → Ev E u (group W s) groups g 3520000000 := by
  have := fixed_size l
  apply Exists.intro; refine ⟨fun E s u h => ?_, ?_⟩
  · have : Has stream s u := ⟨h⟩
    have := fixed (E := E) l
    exact (ev_lower (N := 524424) evFixedUpto fun i _ => by
      rw [group, ← lo_window _ _ (l.trans (by decide))]; exact inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def wordOf (W : ℕ) (Z : ℕ → ℕ) (i : ℕ) : ℕ := lo (hi (Z (hi i 3)) (W * lo i 3)) W
theorem wordOf_group (s : Stream) (i : ℕ) : wordOf (8 * w) (group (8 * w) s) i = bytesAt s (w * i) w := by
  have l : i % 8 + 1 ≤ 8 := by omega
  have := Nat.mul_le_mul_left w l
  have e : w * i = 8 * w * (i / 8) + w * (i % 8) := by conv_lhs => rw [← Nat.div_add_mod i 8]
                                                       ring
  rw [wordOf, group, show hi i 3 = i / 8 from rfl, show lo i 3 = i % 8 from rfl, mul_assoc 8 w (i % 8), e]
  conv_lhs => rw [show bytesAt s (8 * w * (i / 8)) (8 * w) = bytesAt s (8 * w * (i / 8)) (w * (i % 8) + (8 * w - w * (i % 8))) by
    congr 1; rw [Nat.mul_succ] at this; omega]
  rw [hi_bytesAt, lo_bytesAt _ _ (by rw [Nat.mul_succ] at this; omega)]
theorem word_made (l : W ≤ 48) : Made 120 fun g => ∀ E Z i u x, groups Z u → upto 4195391 i x →
    Ev E (pair u x) (wordOf W Z i) (sized 49) g 1000 := by
  have := fixed_size l
  apply Exists.intro; refine ⟨fun E Z i u x h h' => ?_, ?_⟩
  · have : Has _ Z u := ⟨h⟩; have : Has _ i x := ⟨h'⟩
    have := fixed (E := E) l
    have A := ev_at (E := E) (v := pair u x) (f := Z) (x := hi i 3) inferInstance inferInstance (by have := h'.2; unfold hi; omega)
    have B := (inferInstance : Ev E (pair u x) (lo i 3) _ _ _).upto (N := 7) (by have := lo_lt i 3; omega)
    unfold wordOf
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_word (l : W ≤ 48) {Z : ℕ → ℕ} (h : Ev E v Z groups c m) (h' : Ev E v i (upto N) c' m') (e : N ≤ 4195391 := by decide) :
    Ev E v (wordOf W Z i) (sized 49) (.comp (word_made l).code (.pair c c')) (m + m' + 1 + 1000 + 1) :=
  h.via h' fun u x g g' => (word_made l).spec E Z i u x g ⟨g'.1, g'.2.trans e⟩

theorem digit_dig (f : ℕ → ℕ) (h : j < n) : lo (hi (dig W n f) (W * j)) W = lo (f j) W := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
  have := dig_lt W f j
  rw [add_assoc, dig_add, add_comm n, dig_add, show dig W 1 (fun i => f (j + i)) = lo (f j) W by simp [dig, up], hi, up,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt this, zero_add, mul_one, lo, up, Nat.add_mul_mod_self_right, lo, Nat.mod_mod]
theorem size_dig (W n : ℕ) (f : ℕ → ℕ) : (dig W n f).size ≤ W * n := Nat.size_le.2 (dig_lt ..)
theorem dig_zero {f : ℕ → ℕ} (h : ∀ i < n, f i = 0) : dig W n f = 0 := by
  rw [dig]; exact sum_eq_zero fun i e => by simp [h i (mem_range.1 e), up, lo]
theorem integer_range (f : ℕ → Fin 256) : ∀ n, integer ((List.range n).map f) = dig 8 n fun i => f i
  | 0 => by simp [dig, integer]
  | n + 1 => by
    rw [List.range_succ, List.map_append, integer_append, integer_range f n, dig_succ, lo_of_lt (f n).isLt]; simp [integer]

def flag (N m bits i x : ℕ) : ℕ := if i < N ∧ m ≤ lo x bits then 1 else 0
theorem flag_far {bits : ℕ} (h : N ≤ i) : flag N m bits i x = 0 := if_neg (by omega)
theorem flags_eq (N m bits w k : ℕ) (s : Stream) : integer ((List.range N).map fun i => if i ∈ idx N m bits w s then 0 else 1) =
    dig 8 (N + k) fun i => flag N m bits i (bytesAt s (w * i) w) := by
  rw [integer_range, dig_add, dig_zero (n := k) fun i _ => flag_far (by omega), up, zero_mul, add_zero]
  refine dig_congr fun i e => ?_
  simp only [Byte.Fill.mem_idx, word_eq, flag, lo, e, true_and]
  split_ifs <;> first | rfl | omega
theorem slice_dig (f : ℕ → ℕ) (h : j < n) : Route.slice (dig W (b * n) f) (W * b) j = dig W b fun t => f (b * j + t) := by
  rw [dig_mul, Route.slice, mul_comm j]
  exact (digit_dig _ h).trans (lo_of_lt (dig_lt ..))
theorem flags_made {bits : ℕ} (l : W ≤ 48) (l' : bits ≤ 44) (l'' : m ≤ 2 ^ 44) : Made 1500 fun g => ∀ E Z u, groups Z u →
    Ev E u (dig 8 (65 * 2 ^ 16) fun i => flag 4195328 m bits i (wordOf W Z i)) (sized (520 * 2 ^ 16 + 1)) g 16600000000 := by
  have := fixed_size l'; have := fixed_size l''
  apply Exists.intro; refine ⟨fun E Z u h => ?_, ?_⟩
  · have : Has _ Z u := ⟨h⟩
    have := fixed (E := E) l'; have := fixed (E := E) l''
    have T := ev_lower (E := E) (v := u) (N := 2 ^ 16) (r := sized 522)
      (f := fun j => (dig 8 65 fun t => flag 4195328 m bits (65 * j + t) (wordOf W Z (65 * j + t))) + 1 * 2 ^ 520) evFixedUpto fun j _ => by
      have A : Ev E (pair u j.w) (dig 8 65 fun t => flag 4195328 m bits (65 * j.a + t) (wordOf W Z (65 * j.a + t))) (sized 521) _ _ :=
        (inferInstance : Ev E _ (j.a < 64544) _ _ _).branch (fun _ => test_zero) (fun e =>
          have J : Has (upto 64543) j.a j.w := ⟨j.ok.1, by omega⟩
          ev_dig (W := 8) (N := 65) evFixedUpto evFixedUpto fun t => by
            have I : Ev E (pair (pair u j.w) t.w) (65 * j.a + t.a) (upto (65 * 64543 + 65)) _ _ := Ev.want
            have := ev_word l (Z := Z) inferInstance I
            unfold flag; infer_instance) (c'' := .num 0) (m'' := 1) fun e =>
          ⟨_, _, rfl, by rw [dig_zero fun i _ => flag_far (by omega)]; exact ⟨rfl, by decide⟩, le_rfl⟩
      have B := (ev_num (E := E) (v := pair u j.w) 1 2).shl (ev_num 520 11) le_rfl
      exact (inferInstance : Ev E _ (_ + 1 * 2 ^ 520) _ _ _).tight (size_lt.2 (by
        have := dig_lt 8 (fun t => flag 4195328 m bits (65 * j.a + t) (wordOf W Z (65 * j.a + t))) 65; omega))
    refine (T.comp fun t p => Route.pack_ev (L := 16) (b := 520) (by decide) (by decide) ((size_dig ..).trans (by decide)) fun j e => ?_).le ?_
    · rw [show 520 = 8 * 65 from rfl, slice_dig _ e]; exact (p j e).1
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def wide (h : Bool) : ℕ := if h then 24 else 48
def bits (h : Bool) : ℕ := if h then 23 else 44
theorem wide_le (h : Bool) : wide h ≤ 48 := by cases h <;> decide
theorem bits_le (h : Bool) : bits h ≤ 44 := by cases h <;> decide
theorem modulus_le (h : Bool) : modulus h ≤ 2 ^ 44 := by cases h <;> decide +kernel
theorem bits_eq (h : Bool) : (modulus h).log2 + 1 = bits h := by cases h <;> decide +kernel
theorem wide_eq (h : Bool) : 8 * ((bits h + 7) / 8) = wide h := by cases h <;> decide
theorem refused_eq (s : Stream) (h : Bool) : integer (s.refused (modulus h)) =
    dig 8 (65 * 2 ^ 16) fun i => flag 4195328 (modulus h) (bits h) i (wordOf (wide h) (group (wide h) s) i) := by
  rw [Byte.refused_places, Byte.places, bits_eq, flags_eq _ _ _ _ 64512, ← wide_eq]
  simp only [wordOf_group]
  rfl
theorem ev_cap {y : Bytes} (h : Ev E v (integer y) (sized a) c m) (l : y.length = n) (e : (8 * n).size < 27) (e' : 8 * n + 2 ≤ b) :
    Ev E v y (sized b) (ap .add c (ap .shl (.num 1) (.num (8 * n)))) (m + a + 16 * n + 70) := by
  have B := (ev_num (E := E) (v := v) 1 2).shl (ev_num (8 * n) 27 e) le_rfl
  refine ((inferInstance : Ev E v (integer y + 1 * 2 ^ (8 * n)) _ _ _).as fun _ q => (sized_pack (y := y)).2 ⟨?_, by omega⟩).le (by omega)
  rw [q.1, pack_eq, ← integer_eq, one_mul, l]; rfl
theorem refusedAt_made (h : Bool) : Made 2000 fun g => ∀ E (s : Stream) u, stream s u →
    Ev E u (s.refused (modulus h)) (sized (2 ^ 26)) g 20300000000 := by
  apply Exists.intro; refine ⟨fun E s u p => ?_, ?_⟩
  · have A := ((groups_made (wide_le h)).spec E s u p).comp ((flags_made (wide_le h) (bits_le h) (modulus_le h)).spec E _)
    rw [← refused_eq] at A
    exact (ev_cap (n := 4195328) A (Byte.refused_length (modulus h) s) (by decide +kernel) (by decide)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte.Fill
namespace MoulinMajority.Counted.Programs
open MoulinMajority Cost.Val
open Cost.Data (code)
theorem refused_made : Made 4100 fun g => ∀ E (s : Stream) (h : Bool) u w, stream s u → sized 2 h w →
    Ev E (pair u w) (s.refused (modulus h)) (sized (2 ^ 26)) g 20300000100 :=
  ⟨Cost.pick .snd [.comp (Byte.Fill.refusedAt_made false).code .fst, .comp (Byte.Fill.refusedAt_made true).code .fst] 0, fun E s h u w p q => by
    obtain ⟨rfl, -⟩ := q
    cases h
    · exact (Ev.pick (k := 0) rfl rfl (evAfter ((Byte.Fill.refusedAt_made false).spec E s u p) (k := 1) rfl)).le (by decide)
    · exact (Ev.pick (k := 1) rfl rfl (evAfter ((Byte.Fill.refusedAt_made true).spec E s u p) (k := 1) rfl)).le (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_refused {E v c c' m m' a} {s : Stream} {h : Bool} (p : Ev E v s stream c m) (q : Ev E v h (sized a) c' m') :
    Ev E v (s.refused (modulus h)) (sized (2 ^ 26)) (.comp refused_made.code (.pair c c')) (m + m' + 1 + 20300000100 + 1) :=
  p.via q fun u w g g' => refused_made.spec E s h u w g ⟨g'.1, g'.1 ▸ Small.out h⟩
end MoulinMajority.Counted.Programs
