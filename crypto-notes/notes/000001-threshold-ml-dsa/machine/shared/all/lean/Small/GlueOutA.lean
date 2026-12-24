import Small.GlueEntry
/-! The end of the entry: the wipes of workspace, sec and pub. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m m1 : State} {Q : State → Prop}
theorem out_lea (hN : Covers c N) {d v : Nat} {a : Adr} (hd : d ≠ c.T.sp ∧ d < 32) (ha : a.at m = v)
    (h : ∀ m' : State, m'.mem = m.mem → m'.flag = m.flag → (∀ r, m'.reg r = if r = d then v else m.reg r) → Q m') :
    Tri c N m0 [(.op (.lea d a), [])] m Q := by
  subst ha
  exact Tri.set hN (f := m.flag) (fun _ => rfl) ⟨hd.1, by omega⟩ (by rw [if_pos hd.2]; exact Nat.mod_lt _ (by decide)) h
theorem out_at_sum {a b : Nat} : Adr.at m ⟨a, some b, 0, 0⟩ = (m.reg a + m.reg b) % 2 ^ 64 := by simp [Adr.at]
theorem out_at_at0 {a k : Nat} : Adr.at m (at0 a k) = (m.reg a + k) % 2 ^ 64 := by simp [Adr.at, at0]

/-- What the end of the entry needs of a target. -/
structure Tame (T : Target) : Prop where
  sp : T.sp < 32 ∧ T.sp ≠ 0 ∧ T.sp ≠ 1 ∧ T.sp ≠ 2 ∧ T.sp ≠ 6 ∧ T.sp ≠ 7 ∧ T.sp ≠ 8 ∧ T.sp ≠ 30
  pace : pace T = 8 ∨ pace T = 16
  saved : (saved T).reverse.Nodup ∧ (∀ r ∈ (saved T).reverse, r ≠ T.sp ∧ r < 32) ∧ (saved T).length ≤ 16 ∧
    (T.pushes = false → 30 ∈ saved T)
  free : (∀ r ∈ T.free, r ≠ T.sp ∧ r < 64) ∧ T.free.length ≤ 64 ∧ ∀ r ∈ [0, 1, 2, 6, 7, 8, 32], r ∈ T.free ∧ r ∉ Small.saved T
  args : 6 ≤ T.args.length
theorem Two.tame {T : Target} (h : Two T) : Tame T := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem out_range (hN : Covers c N) (hL : Lay c m0.size) (hT : Tame c.T) {p n : Nat}
    (hr : m.reg 6 = p ∧ m.reg 7 = n ∧ m.reg 0 = 0 ∧ m.reg 32 = 0) (hw : inside c.rights.write p n = true)
    (h : ∀ m' : State, But [1, 6, 7] p (p + n) m m' → m'.reg 1 = p + n → (∀ x, p ≤ x → x < p + n → rd m'.mem x = 0) → Q m') :
    Tri c N m0 (range0 p n) m Q := by
  have b := hL.write hw
  have z := hL.size
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, -⟩ := hT.sp
  obtain ⟨r6, r7, r0, r32⟩ := hr
  refine .cons (out_lea hN (v := p + n) ⟨s2.symm, by decide⟩ (by rw [out_at_sum, r6, r7]; omega) fun m1 a1 _ e1 => ?_)
  refine .cons (Tri.set hN (d := 7) (v := (m1.reg 7 % 2 ^ 64) >>> 4) (f := none) (fun _ => rfl) ⟨s5.symm, by decide⟩
    (by rw [if_pos (by decide), Nat.shiftRight_eq_div_pow]; omega) fun m2 a2 _ e2 => ?_)
  refine .cons (Tri.set hN (d := 7) (v := (m2.reg 7 % 2 ^ 64) <<< 4 % 2 ^ 64) (f := none) (fun _ => rfl) ⟨s5.symm, by decide⟩
    (by rw [if_pos (by decide)]; omega) fun m3 a3 _ e3 => ?_)
  have k6 : m3.reg 6 = p := by simp [e3, e2, e1, r6]
  have k7 : m3.reg 7 = n / 16 * 16 := by
    simp only [e3, e2, e1, r7, if_true, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, if_neg (show ¬7 = 1 by decide)]; omega
  refine .cons (out_lea hN (v := p + n / 16 * 16) ⟨s5.symm, by decide⟩ (by rw [out_at_sum, k6, k7]; omega) fun m4 a4 _ e4 => ?_)
  have e : ∀ r, r ≠ 1 → r ≠ 7 → m4.reg r = m.reg r := fun r x y => by simp [e4, e3, e2, e1, x, y]
  have a : m4.mem = m.mem := by rw [a4, a3, a2, a1]
  refine .cons (Tri.wipe hN hL ⟨by decide, by decide, by omega, by omega⟩ ⟨by decide, by decide, by decide, by decide, s4.symm⟩
    ⟨by rw [e 6 (by decide) (by decide), r6], by simp [e4], by rw [e 32 (by decide) (by decide), r32]⟩
    (inside_sub hw (Nat.le_refl _) (by omega)) fun m5 b5 k5 z5 => ?_)
  have k1 : m5.reg 1 = p + n := by rw [b5.reg 1 (by decide)]; simp [e4, e3, e2, e1]
  refine Tri.wipe hN hL ⟨by decide, by decide, by omega, by omega⟩ ⟨by decide, by decide, by decide, by decide, s4.symm⟩
    ⟨k5, k1, by rw [b5.reg 0 (by decide), e 0 (by decide) (by decide), r0]⟩
    (inside_sub hw (by omega) (by omega)) fun m6 b6 _ z6 => h m6 ⟨fun r x => ?_, fun x y => ?_⟩ ?_ fun x y y' => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at x
    rw [b6.reg r (by simp [x]), b5.reg r (by simp [x]), e r x.1 x.2.2]
  · rw [b6.mem x (by omega), b5.mem x (by omega), a]
  · rw [b6.reg 1 (by decide), k1]
  · by_cases k : x < p + n / 16 * 16
    · rw [b6.mem x (by omega), z5 x y k]
    · exact z6 x (by omega) y'

/-- Workspace, pub and sec, and the words that were pushed last. -/
structure Geo (c : Call) (W pub np sec ns : Nat) (m : State) : Prop where
  write : c.rights.write = [(c.P.work, W), (pub, np), (sec, ns)]
  apart : apart (c.P.work, W) (pub, np) ∧ apart (c.P.work, W) (sec, ns) ∧ apart (pub, np) (sec, ns)
  low : c.rights.stack.1 ≤ c.low ∧ c.low + pace c.T * ((saved c.T).length + 5) = c.top
  words : load m.mem c.low 8 = c.P.work ∧ load m.mem (c.low + pace c.T) 8 = ns ∧ load m.mem (c.low + 2 * pace c.T) 8 = sec ∧
    load m.mem (c.low + 3 * pace c.T) 8 = np ∧ load m.mem (c.low + 4 * pace c.T) 8 = pub
/-- After k pops: other registers and the stack are as in m. -/
structure Popped (c : Call) (k : Nat) (m m' : State) : Prop where
  sp : m'.reg c.T.sp = c.low + k * pace c.T
  reg : ∀ r, r ∉ [0, 1, 2, 6, 7, 8, 32] → r ≠ c.T.sp → m'.reg r = m.reg r
  mem : ∀ x, c.rights.stack.1 ≤ x → x < c.top + c.over → rd m'.mem x = rd m.mem x
def Blank (m : State) (a n : Nat) : Prop := ∀ x, a ≤ x → x < a + n → rd m.mem x = 0

variable {W pub np sec ns : Nat}
theorem Popped.load {k a : Nat} (h : Popped c k m m1) (g : Geo c W pub np sec ns m) (a1 : c.low ≤ a) (a2 : a + 8 ≤ c.top + c.over) :
    load m1.mem a 8 = load m.mem a 8 :=
  load_same fun i x y => by rw [h.mem i (by have := g.low.1; omega) (by omega)]
theorem off_stack (hL : Lay c m0.size) {a n x : Nat} (hw : inside c.rights.write a n = true) (x1 : c.rights.stack.1 ≤ x)
    (x2 : x < c.top + c.over) : ¬(a ≤ x ∧ x < a + n) := fun k => hL.st x1 x2 (inside_right (inside_sub hw k.1 (by omega)))

def outA (T : Target) (w w' sp work : Nat) : List (Pat × List Nat) :=
  pops T [6] sp ++ [(.op (.lea 7 (at0 6 w)), []), (.op (.lea 7 (at0 7 w')), []), (.clear 32, []), (.clear 0, []),
    (.wipe 16 6 7 32, [work, work + (w + w')])]
/-- Length and address of an array are popped. -/
theorem out_pop (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) (g : Geo c W pub np sec ns m) {k : Nat} (hk : k ≤ 3)
    (hm : Popped c k m m1) (h : ∀ m', m'.mem = m1.mem → Popped c (k + 2) m m' → (∀ r, r ∉ [c.T.sp, 7, 6] → m'.reg r = m1.reg r) →
      m'.reg 7 = load m.mem (c.low + k * pace c.T) 8 → m'.reg 6 = load m.mem (c.low + (k + 1) * pace c.T) 8 → Q m') :
    Tri c N m0 (pops c.T [7, 6] (c.low + k * pace c.T)) m1 Q := by
  have t := hT.tame
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, -⟩ := t.sp
  have lo := g.low
  refine Tri.pops hN hL hT [7, 6] hm.sp ⟨by simp, by simp [s4.symm, s5.symm]⟩ ⟨by omega, by
    rcases t.pace with e | e <;> simp only [e, List.length_cons, List.length_nil] at * <;> omega⟩ fun m2 a2 _ b2 k2 j2 =>
    h m2 a2 ⟨by rw [k2, Nat.add_mul]; simp only [List.length_cons, List.length_nil]; omega, fun r x y => ?_, fun x y y' => ?_⟩ b2.reg ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at x
    rw [b2.reg r (by simp [x, y]), hm.reg r (by simp [x]) y]
  · rw [a2, hm.mem x y y']
  · rw [j2 0 7 rfl, Nat.mul_zero, Nat.add_zero, hm.load g (by omega) (by rcases t.pace with e | e <;> simp only [e] at * <;> omega)]
  · rw [j2 1 6 rfl, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.add_assoc,
      hm.load g (by omega) (by rcases t.pace with e | e <;> simp only [e] at * <;> omega)]
end Small
