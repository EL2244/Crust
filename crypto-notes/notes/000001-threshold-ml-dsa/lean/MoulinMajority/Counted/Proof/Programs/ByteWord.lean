import MoulinMajority.Counted.Proof.Programs.AlgTab
import MoulinMajority.Counted.Proof.Programs.ByteRep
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
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n x y N W : ℕ}

theorem wds : wd 1 = 2 ∧ wd 2 = 3 ∧ wd 3 = 3 ∧ wd 6 = 4 ∧ wd 7 = 4 ∧ wd 8 = 5 ∧ wd 23 = 6 ∧ wd 44 = 7 ∧ wd 64 = 8 ∧ wd 128 = 9 ∧
    wd 255 = 9 ∧ wd 256 = 10 ∧ wd 512 = 11 ∧ wd 1024 = 12 := by decide +kernel
def lo (x y : ℕ) : ℕ := x % 2 ^ y
def hi (x y : ℕ) : ℕ := x / 2 ^ y
def up (x y : ℕ) : ℕ := x * 2 ^ y
theorem lo_lt (x y : ℕ) : lo x y < 2 ^ y := Nat.mod_lt _ (by positivity)
theorem Up.sized (h : Up E v y N c m) : Ev E v y (Cost.sized (wd N)) c m := h.ev.as fun _ => upto_sized
instance [h : Ev E v x (sized a) c m] [h' : Up E v y N c' m'] :
    Ev E v (lo x y) (sized (N + 1)) (ap .low c c') (m + m' + 1 + (a + wd N) + 1) :=
  (h.low (Up.sized h')).tight (size_lt.2 ((lo_lt x y).trans_le (Nat.pow_le_pow_right two_pos h'.ev.most)))
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (hi x y) (sized a) (ap .shr c c') (m + m' + 1 + (a + b) + 1) := h.shr h'
instance [h : Ev E v x (sized a) c m] [h' : Up E v y N c' m'] :
    Ev E v (up x y) (sized (a + N)) (ap .shl c c') (m + m' + 1 + (a + wd N + N) + 1) := h.shl (Up.sized h') h'.ev.most
instance (priority := 900) {N' : ℕ} [h : Ev E v x (upto N) c m] [h' : Ev E v y (upto N') c' m'] :
    Ev E v (x * y) (upto (N * N')) (ap .mul c c') (m + m' + 1 + wd N * wd N' + 1) :=
  have := h.as (r' := sized (wd N)) (e' := x) fun _ => upto_sized
  have := h'.as (r' := sized (wd N')) (e' := y) fun _ => upto_sized
  Ev.upto (b := wd N + wd N') inferInstance (Nat.mul_le_mul h.most h'.most)

def dig (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, up (lo (f i) w) (w * i)
theorem dig_succ (w n : ℕ) (f : ℕ → ℕ) : dig w (n + 1) f = dig w n f + up (lo (f n) w) (w * n) := sum_range_succ ..
theorem dig_lt (w : ℕ) (f : ℕ → ℕ) : ∀ n, dig w n f < 2 ^ (w * n)
  | 0 => by simp [dig]
  | n + 1 => by
    have := dig_lt w f n; have := Nat.mul_le_mul_right (2 ^ (w * n)) (Nat.succ_le_of_lt (lo_lt (f n) w))
    rw [dig_succ, up, Nat.mul_succ, pow_add, mul_comm (2 ^ (w * n))]; rw [Nat.succ_mul] at this; omega
theorem lo_of_lt (h : x < 2 ^ y) : lo x y = x := Nat.mod_eq_of_lt h
theorem dig_add (w a : ℕ) (f : ℕ → ℕ) : ∀ b, dig w (a + b) f = dig w a f + up (dig w b fun i => f (a + i)) (w * a)
  | 0 => by simp [dig, up]
  | b + 1 => by rw [← add_assoc, dig_succ, dig_add w a f b, dig_succ]; simp only [up]; ring
theorem dig_mul (w b : ℕ) (f : ℕ → ℕ) : ∀ a, dig w (b * a) f = dig (w * b) a fun i => dig w b fun j => f (b * i + j)
  | 0 => by simp [dig]
  | a + 1 => by rw [Nat.mul_succ, dig_add, dig_mul w b f a, dig_succ, lo_of_lt (dig_lt ..), mul_assoc]
theorem dig_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : dig w n f = dig w n g :=
  sum_congr rfl fun i e => by rw [h i (mem_range.1 e)]
theorem ev_dig {f : ℕ → ℕ} {w : ℕ} (hn : Ev E v n (upto N) d j) (hw : Ev E v w (upto W) c' m')
    (h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) (sized b) c m) :
    Ev E v (dig w n f) (sized (W * N + 1)) (upToBy d (.num 0) (ap .add .snd (.comp (ap .shl (ap .low c (.comp c' .fst))
      (ap .mul (.comp c' .fst) .snd)) .fst)))
      (N * (m + 2 * m' + b + 3 * (W * N) + 2 * W + wd W + wd W * wd N + wd (W * N) + 2 * N.size + 40) + j + 10) :=
  (ev_loop (f := fun i => dig w i f) (m' := 1) (fun x u => u = num x ∧ x < 2 ^ (W * N)) hn ⟨_, _, rfl, ⟨rfl, by positivity⟩, le_rfl⟩
    (m := m + 2 * m' + b + 3 * (W * N) + 2 * W + wd W + wd W * wd N + wd (W * N) + 23) fun i l u p => by
      have h1 := h i
      have h2 : Ev E (pair v i.w) w (upto W) (.comp c' .fst) (1 + m' + 1) := hw.inRound
      have h3 : Ev E (pair v i.w) i.a (upto N) .snd 1 := ev_snd i.ok
      have h4 := (inferInstance : Ev E (pair v i.w) (up (lo (f i.a) w) (w * i.a)) _ _ _).inRound (s := u)
      have h5 : Ev E (pair (pair v i.w) u) (dig w i.a f) (sized (W * N + 1)) .snd 1 := ev_snd (sized_num.2 ⟨p.1, size_lt.2 p.2⟩)
      refine ((inferInstance : Ev E _ (dig w i.a f + up (lo (f i.a) w) (w * i.a)) _ _ _).as fun _ t => ⟨?_, ?_⟩).le (by omega)
      · rw [t.1, dig_succ]; rfl
      · exact (dig_lt ..).trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hw.most (l.trans_le hn.most)))).mono
    (fun _ p => sized_num.2 ⟨p.1, size_lt.2 p.2⟩) (by ring_nf; omega)
instance {f : ℕ → ℕ} {w : ℕ} [hn : Up E v n N d j] [hw : Up E v w W c' m']
    [h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (dig w n f) (sized (W * N + 1)) (upToBy d (.num 0) (ap .add .snd (.comp (ap .shl (ap .low c (.comp c' .fst))
      (ap .mul (.comp c' .fst) .snd)) .fst)))
      (N * (m + 2 * m' + b + 3 * (W * N) + 2 * W + wd W + wd W * wd N + wd (W * N) + 2 * N.size + 40) + j + 10) :=
  ev_dig hn.ev hw.ev h

def bytesAt (s : Stream) (i n : ℕ) : ℕ := integer (s.read i n)
theorem read_length (s : Stream) (i n : ℕ) : (s.read i n).length = n := by simp [Stream.read]
theorem integer_lt (y : Bytes) : integer y < 2 ^ (8 * y.length) := integer_eq y ▸ body_lt y
theorem integer_append (x y : Bytes) : integer (x ++ y) = integer x + up (integer y) (8 * x.length) := by
  simp [integer_eq, Cost.body, Nat.ofDigits_append, pow8, up, mul_comm]
theorem read_add (s : Stream) (i a b : ℕ) : s.read i (a + b) = s.read i a ++ s.read (i + a) b := by
  simp [Stream.read, List.range_add, add_assoc]
theorem bytesAt_lt (s : Stream) (i n : ℕ) : bytesAt s i n < 2 ^ (8 * n) := by simpa [read_length, bytesAt] using integer_lt (s.read i n)
theorem bytesAt_add (s : Stream) (i a b : ℕ) : bytesAt s i (a + b) = bytesAt s i a + up (bytesAt s (i + a) b) (8 * a) := by
  rw [bytesAt, read_add, integer_append, read_length]; rfl
theorem lo_bytesAt (s : Stream) (i : ℕ) (h : a ≤ n) : lo (bytesAt s i n) (8 * a) = bytesAt s i a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bytesAt_add, lo, up, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (bytesAt_lt ..)]
theorem hi_bytesAt (s : Stream) (i a b : ℕ) : hi (bytesAt s i (a + b)) (8 * a) = bytesAt s (i + a) b := by
  rw [bytesAt_add, hi, up, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (bytesAt_lt ..), zero_add]
theorem bytesAt_far (s : Stream) {i : ℕ} (h : 2 ^ 25 ≤ i) : ∀ n, bytesAt s i n = 0
  | 0 => rfl
  | n + 1 => by
    rw [bytesAt_add, bytesAt_far s h n]; simp [bytesAt, Stream.read, integer, up, nth, show ¬ i + n < 33554432 by omega]
def blk (s : Stream) (j : ℕ) : ℕ := bytesAt s (64 * j) 64
theorem block_made : Made 64 fun g => ∀ E a (s : Stream) (j : ℕ) u w, stream s u → sized a j w →
    Ev E (pair u w) (blk s j) (sized 513) g (3 * a + 600) := by
  apply Exists.intro; refine ⟨fun E a s j u w h h' => ?_, ?_⟩
  · have J : Ev E (pair u w) j (sized a) .snd 1 := ev_snd h'
    refine ((inferInstance : Ev E _ (j < lit (2 ^ 19)) _ _ _).branch (fun _ => test_zero) (fun l => ?_)
      (m' := 2 * a + 550) (m'' := 1) (c' := ap .low (ap .get .fst .snd) (.num 512)) (c'' := .num 0) fun l => ⟨_, _, rfl, ?_, le_rfl⟩).le ?_
    · have T : Ev E (pair u w) (Cost.pack (s.read (64 * j) 64)) (sized 514) (ap .get .fst .snd) (1 + 1 + 1 + 2 * a + 1) :=
        Ev.op (x := ()) (r := fun _ t => t = u) .get ⟨_, 1, rfl, rfl, le_rfl⟩ J fun _ _ e e' => by
          subst e; rw [e'.1]
          exact ⟨sized_num.2 ⟨h.2 j l, by rw [size_pack, read_length]⟩, Nat.mul_le_mul_left 2 (e'.1 ▸ e'.2)⟩
      refine ((T.low (ev_num 512 11)).as fun _ t => sized_num.2 ⟨?_, size_lt.2 (bytesAt_lt s _ 64)⟩).le (by omega)
      rw [t.1, bytesAt, integer_eq, ← pack_low, read_length]; rfl
    · show sized 513 (blk s j) (num 0)
      rw [blk, bytesAt_far s (by simp only [lit] at l; omega)]; exact ⟨rfl, by decide⟩
    · rw [show wd (2 ^ 19) = 21 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
instance {s : Stream} [h : Ev E v s stream c m] [h' : Ev E v j (sized a) c' m'] :
    Ev E v (blk s j) (sized 513) (.comp block_made.code (.pair c c')) (m + m' + 1 + (3 * a + 600) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ block_made.spec E a s j u w g g'
def window (s : Stream) (i : ℕ) : ℕ := hi (blk s (hi i 6) + up (blk s (hi i 6 + 1)) 512) (up (lo i 6) 3)
theorem lo_window (s : Stream) (i : ℕ) (h : n ≤ 64) : lo (window s i) (8 * n) = bytesAt s i n := by
  have e : i = 64 * (i / 64) + i % 64 := by omega
  have := bytesAt_add s (64 * (i / 64)) 64 64
  rw [window, show up (lo i 6) 3 = 8 * (i % 64) by simp [up, lo, mul_comm], show hi i 6 = i / 64 from rfl, blk, blk, Nat.mul_succ, ← this,
    show 64 + 64 = i % 64 + (128 - i % 64) by omega, hi_bytesAt, ← e, lo_bytesAt _ _ (by omega)]
theorem window_made : Made 200 fun g => ∀ E a (s : Stream) (i : ℕ) u w, stream s u → sized a i w →
    Ev E (pair u w) (window s i) (sized 1027) g (12 * a + 5000) := by
  apply Exists.intro; refine ⟨fun E a s i u w h h' => ?_, ?_⟩
  · have : Has stream s u := ⟨h⟩; have : Has (sized a) i w := ⟨h'⟩
    refine Ev.mono (r := sized _) (by unfold window; infer_instance) (fun _ => sized_le (by decide +kernel)) ?_
    simp only [wds]; omega
  · exact Sized.out.trans (by decide +kernel)
instance {s : Stream} [h : Ev E v s stream c m] [h' : Ev E v j (sized a) c' m'] :
    Ev E v (window s j) (sized 1027) (.comp window_made.code (.pair c c')) (m + m' + 1 + (12 * a + 5000) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ window_made.spec E a s j u w g g'
end MoulinMajority.Counted.Programs.Byte
