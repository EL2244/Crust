import Small.Bridge.Rel
/-! Memory and ranges: arrays of the small machine against the memory of the model. -/
namespace Small.Bridge
open Isa Isa.Core

theorem size_wr (m : Array Nat) (a v : Nat) : (wr m a v).size = m.size := Array.size_setIfInBounds
theorem rd_wr (m : Array Nat) (a v b : Nat) : rd (wr m a v) b = if b = a ∧ a < m.size then v else rd m b := by
  unfold rd wr
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : a = b
  · subst h; by_cases k : a < m.size <;> simp [k]
  · simp [h, Ne.symm h]
theorem size_store (v n : Nat) : ∀ (m : Array Nat) (a : Nat), (store m a v n).size = m.size := by
  induction n generalizing v with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun m a => by rw [store, ih, size_wr]
theorem rd_store (n : Nat) : ∀ (m : Array Nat) (a v b : Nat), a + n ≤ m.size →
    rd (store m a v n) b = if a ≤ b ∧ b < a + n then v / 256 ^ (b - a) % 256 else rd m b := by
  induction n with
  | zero => intro m a v b _; rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro m a v b h
    rw [store, ih _ _ _ _ (by rw [size_wr]; omega), rd_wr]
    by_cases e : b = a
    · subst e; rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos (by omega)]; simp
    · by_cases k : a + 1 ≤ b ∧ b < a + 1 + n
      · rw [if_pos k, if_pos (by omega), Nat.div_div_eq_div_mul, show b - a = b - (a + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      · rw [if_neg k, if_neg (fun z => e z.1), if_neg (by omega)]
theorem load_lt (m : Array Nat) (n : Nat) : ∀ a, load m a n < 2 ^ (8 * n) := by
  induction n with
  | zero => intro _; exact Nat.one_pos
  | succ n ih =>
    intro a
    have := ih (a + 1)
    rw [load, Nat.mul_succ, Nat.pow_add]; omega
theorem load_add (m : Array Nat) (n k : Nat) : ∀ a, load m a (n + k) = load m a n + 2 ^ (8 * n) * load m (a + n) k := by
  induction n with
  | zero => intro a; simp [load]
  | succ n ih =>
    intro a
    rw [Nat.succ_add, load, ih, load, Nat.mul_succ, Nat.pow_add, show a + 1 + n = a + (n + 1) by omega, Nat.mul_add, Nat.add_assoc,
      ← Nat.mul_assoc, Nat.mul_comm 256 (2 ^ _)]

/-- The memory part of Rel. -/
def Holds (m : Array Nat) (μ : Mem) : Prop := ∀ a < m.size, rd m a % 256 = (μ (.ofNat 64 a)).toNat
theorem Rel.holds {V s σ} (h : Rel V s σ) : Holds s.mem σ.mem := h.mem
variable {m : Array Nat} {μ : Mem}
theorem Holds.load (h : Holds m μ) (n : Nat) : ∀ a, a + n ≤ m.size → load m a n = μ.readNat (.ofNat 64 a) n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a k
    rw [Small.load, Mem.readNat, h a (by omega), ih _ (by omega), BitVec.ofNat_add]; rfl
theorem ofNat_self (p : W) : BitVec.ofNat 64 p.toNat = p := by simp
/-- A load of at most 8 bytes. -/
theorem Holds.word (h : Holds m μ) {p : W} {n : Nat} (hn : n ≤ 8) (k : p.toNat + n ≤ m.size) : (μ.word p n 0).toNat = Small.load m p.toNat n := by
  have e := h.load n _ k
  have l := load_lt m n p.toNat
  rw [ofNat_self] at e
  have : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Mem.word, Nat.mul_zero, Nat.sub_zero, Nat.min_eq_right hn, BitVec.add_zero, ← e, BitVec.toNat_ofNat]
  omega
/-- A load of 16 bytes. -/
theorem Holds.word16 (h : Holds m μ) {p : W} (k : p.toNat + 16 ≤ m.size) :
    (μ.word p 16 0).toNat + 2 ^ 64 * (μ.word p 16 1).toNat = Small.load m p.toNat 16 := by
  have e := h.load 8 p.toNat (by omega)
  have e' := h.load 8 (p.toNat + 8) (by omega)
  have l := load_lt m 8 p.toNat
  have l' := load_lt m 8 (p.toNat + 8)
  rw [ofNat_self] at e
  rw [BitVec.ofNat_add, ofNat_self] at e'
  rw [load_add m 8 8]
  simp only [Mem.word, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, Nat.mul_one, Nat.reduceSub, show min 8 16 = 8 from rfl, Nat.min_self,
    ← e, ← e', BitVec.toNat_ofNat, Nat.reduceMul] at *
  rw [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt l']
theorem Holds.store (h : Holds m μ) (hs : m.size < 2 ^ 64) {p : W} {n v : Nat} {ws : List W} (k : p.toNat + n ≤ m.size)
    (b : ∀ j < n, (byteOf ws j).toNat = v / 256 ^ j % 256) : Holds (store m p.toNat v n) (μ.write p n ws) := by
  intro a ha
  rw [size_store] at ha
  have lp := p.isLt
  have d : (BitVec.ofNat 64 a - p).toNat = (2 ^ 64 - p.toNat + a) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  rw [rd_store _ _ _ _ _ k, Mem.write, d]
  by_cases c : p.toNat ≤ a ∧ a < p.toNat + n
  · have : (2 ^ 64 - p.toNat + a) % 2 ^ 64 = a - p.toNat := by omega
    rw [if_pos c, this, if_pos (by omega), b _ (by omega), Nat.mod_mod]
  · rw [if_neg c, if_neg (by omega)]; exact h a ha
theorem byte_mod {x y n j : Nat} (e : x % 2 ^ (8 * n) = y % 2 ^ (8 * n)) (h : j < n) : x / 256 ^ j % 256 = y / 256 ^ j % 256 := by
  have f (z : Nat) : z / 256 ^ j % 256 = z % 2 ^ (8 * n) / 256 ^ j % 256 := by
    have : 2 ^ (8 * n) = 256 ^ j * (256 * 256 ^ (n - j - 1)) := by
      rw [Nat.pow_mul, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rw [f x, f y, e]
/-- A store of the low n bytes of one word. -/
theorem Holds.store8 (h : Holds m μ) (hs : m.size < 2 ^ 64) {p x : W} {n v : Nat} (hn : n ≤ 8) (k : p.toNat + n ≤ m.size)
    (e : x.toNat % 2 ^ (8 * n) = v % 2 ^ (8 * n)) : Holds (Small.store m p.toNat v n) (μ.write p n [x]) :=
  h.store hs k fun j hj => by
    rw [← byte_mod e hj, byteOf, Nat.div_eq_of_lt (show j < 8 by omega), Nat.mod_eq_of_lt (show j < 8 by omega), BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.pow_mul]; rfl
/-- A store of two words. -/
theorem Holds.store16 (h : Holds m μ) (hs : m.size < 2 ^ 64) {p x y : W} {v : Nat} (k : p.toNat + 16 ≤ m.size)
    (e : v = x.toNat + 2 ^ 64 * y.toNat) : Holds (Small.store m p.toNat v 16) (μ.write p 16 [x, y]) :=
  h.store hs k fun j hj => by
    have lx := x.isLt
    rw [byteOf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    by_cases c : j < 8
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
      exact byte_mod (n := 8) (by show x.toNat % _ = _; omega) c
    · rw [show j / 8 = 1 by omega, show j % 8 = j - 8 by omega, show 256 ^ j = 2 ^ 64 * 256 ^ (j - 8) by
        rw [show 2 ^ 64 = 256 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul, show v / 2 ^ 64 = y.toNat by omega]
      rfl

/-! Ranges -/
variable {R : Rights} {N a n : Nat}
theorem inside_end {l : List (Nat × Nat)} (h : inside l a n = true) (w : ∀ r ∈ l, r.1 + r.2 ≤ N) : a + n ≤ N := by
  obtain ⟨r, k, z⟩ := List.any_eq_true.1 h
  have := w r k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at z; omega
theorem inside_one {r : Nat × Nat} : inside [r] a n = true ↔ r.1 ≤ a ∧ a + n ≤ r.1 + r.2 := by simp [inside]
theorem Within.read (w : Within R N) (h : inside (R.read ++ R.write) a n = true) : a + n ≤ N :=
  inside_end h fun r k => w r (List.mem_cons_of_mem _ k)
theorem Within.write (w : Within R N) (h : inside R.write a n = true) : a + n ≤ N :=
  inside_end h fun r k => w r (List.mem_cons_of_mem _ (List.mem_append_right _ k))
theorem Within.stack (w : Within R N) (h : inside [R.stack] a n = true) : a + n ≤ N :=
  inside_end h fun r k => w r (List.mem_singleton.1 k ▸ List.mem_cons_self)

/-! What the rights allow. Up is Moves for an operation other than push and call. -/
def Up (R : Rights) (a b : Nat) : Prop := a = b ∨ a < b ∧ b ≤ R.stack.1 + R.stack.2
theorem up_of {o : Mop} {b : Nat} (k : (o matches .push .. | .call ..) = false) (h : Moves R o a b) : Up R a b :=
  h.imp_right fun z => z.resolve_left fun e => Bool.false_ne_true (k.symm.trans e)
theorem Moves.up {o : Mop} {b : Nat} (h : Moves R o a b) (k : ∀ x y z, o ≠ .push x y z := by exact nofun)
    (c : ∀ x y, o ≠ .call x y := by exact nofun) : Up R a b :=
  up_of (by cases o <;> first | rfl | exact absurd rfl (k _ _ _) | exact absurd rfl (c _ _)) h
variable {b : Nat} {ip x : W} {st : Bool} {l : List W}
theorem allow_none (h : Up R a b) : R.allow a b ⟨ip, x, 0, st, l⟩ = true := by
  unfold Machine.Rights.allow Up at *; simp only []; rw [if_neg (by omega)]; simp; omega
theorem allow_load (h : Up R a b) (i : inside (R.read ++ R.write) x.toNat n = true) : R.allow a b ⟨ip, x, n, false, l⟩ = true := by
  unfold Machine.Rights.allow Up at *; simp only []; rw [if_neg (by omega)]; simp [i]; omega
theorem allow_store (h : Up R a b) (i : inside R.write x.toNat n = true) : R.allow a b ⟨ip, x, n, true, l⟩ = true := by
  unfold Machine.Rights.allow Up at *; simp only []; rw [if_neg (by omega)]; simp [i]; omega
theorem allow_push {k : Nat} (e : x.toNat = a - k) (hk : k ≤ a) (h0 : 0 < k) (hn : 8 ≤ n ∧ n ≤ k ∧ k ≤ 16) (i : inside [R.stack] (a - k) k = true) :
    R.allow a (a - k) ⟨ip, x, n, true, l⟩ = true := by
  unfold Machine.Rights.allow; simp only []; rw [if_pos (by omega), show a - (a - k) = k by omega]; simp [i, e, hn]
theorem allow_pop {k : Nat} (e : x.toNat = a) (hn : n ≤ 8 ∧ n ≤ k) (i : inside [R.stack] a k = true) :
    R.allow a (a + k) ⟨ip, x, n, false, l⟩ = true := by
  have := inside_one.1 i
  unfold Machine.Rights.allow; simp only []; rw [if_neg (by omega), show a + k - a = k by omega]; simp [i, e, hn]; omega

/-! What no operation changes -/
structure Frame (s t : State) : Prop where
  mem : t.mem.size = s.mem.size
  r : t.r.size = s.r.size
  done : t.done = s.done
  ghost : t.ghost = s.ghost
theorem Frame.set (s : State) (d v : Nat) : Frame s (s.set d v) := ⟨rfl, size_wr .., rfl, rfl⟩
theorem pushed_frame {s t : State} {sp k v n : Nat} {o} (h : pushed R s sp k v n = some (t, o)) : Frame s t := by
  unfold pushed at h; dsimp only at h; split at h <;> cases h
  exact ⟨size_store .., size_wr .., rfl, rfl⟩
theorem popped_frame {s t : State} {sp k v : Nat} {o} (h : popped R s sp k = some (v, t, o)) : Frame s t := by
  unfold popped at h; dsimp only at h; split at h <;> cases h
  exact .set ..
theorem run_frame {o : Mop} {s t : State} {f w} (h : o.run R s f = some (t, w)) : Frame s t := by
  have two (a b c d) : (wr (wr s.r a b) c d).size = s.r.size := by rw [size_wr, size_wr]
  have one (a b g) : Frame s { s.set a b with flag := g } := ⟨rfl, size_wr .., rfl, rfl⟩
  have ip {u : State} (k : Frame s u) (a) : Frame s { u with ip := a } := ⟨k.1, k.2, k.3, k.4⟩
  unfold Mop.run at h
  split at h
  all_goals try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq, Prod.exists, reduceCtorEq,
    Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at h
  case h_20 sp _ =>
    obtain ⟨_, _, -, h⟩ := h
    cases sp
    · cases h; exact ip (.set ..) _
    · obtain ⟨_, e, h⟩ := Option.bind_eq_some_iff.1 h
      cases h; exact ip (pushed_frame e) _
  case h_17 => obtain ⟨_, _, -, rfl, -⟩ := h; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals first
    | exact pushed_frame h
    | (obtain ⟨_, _, _, e, rfl, -⟩ := h; have k := popped_frame e; first | exact ip k _ | exact ⟨k.1, (size_wr ..).trans k.2, k.3, k.4⟩)
    | ((first | obtain ⟨rfl, -⟩ := h | obtain ⟨-, rfl, -⟩ := h | obtain ⟨_, _, -, rfl, -⟩ := h | obtain ⟨_, _, -, -, rfl, -⟩ := h
              | obtain ⟨_, _, -, _, _, -, _, _, -, rfl, -⟩ := h)
       first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, size_wr .., rfl, rfl⟩ | exact ⟨rfl, two .., rfl, rfl⟩ | exact ⟨size_store .., rfl, rfl, rfl⟩)

end Small.Bridge
