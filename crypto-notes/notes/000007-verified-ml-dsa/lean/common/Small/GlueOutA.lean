import Small.GlueEntry
/-! The end of the entry: the wipe of the workspace. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m m1 : State} {Q : State → Prop}
theorem out_lea (hN : Covers c N) {d v : Nat} {a : Adr} (hd : d ≠ c.T.sp ∧ d < 32) (ha : a.at m = v)
    (h : ∀ m' : State, m'.mem = m.mem → m'.flag = m.flag → (∀ r, m'.reg r = if r = d then v else m.reg r) → Q m') :
    Tri c N m0 [(.op (.lea d a), [])] m Q := by
  subst ha
  exact Tri.set hN (f := m.flag) (fun _ => rfl) ⟨hd.1, by omega⟩ (by rw [if_pos hd.2]; exact Nat.mod_lt _ (by decide)) h
theorem out_at_at0 {a k : Nat} : Adr.at m (at0 a k) = (m.reg a + k) % 2 ^ 64 := by simp [Adr.at, at0]

/-- What the end of the entry needs of a target. -/
structure Tame (T : Target) : Prop where
  sp : T.sp < 32 ∧ T.sp ≠ 0 ∧ T.sp ≠ 6 ∧ T.sp ≠ 7 ∧ T.sp ≠ 30
  pace : pace T = 8 ∨ pace T = 16
  saved : (saved T).reverse.Nodup ∧ (∀ r ∈ (saved T).reverse, r ≠ T.sp ∧ r < 32) ∧ (saved T).length ≤ 16 ∧
    (T.pushes = false → 30 ∈ saved T)
  free : (∀ r ∈ T.free, r ≠ T.sp ∧ r < 64) ∧ T.free.length ≤ 64 ∧ ∀ r ∈ [0, 6, 7, 32], r ∈ T.free ∧ r ∉ Small.saved T
  args : 2 ≤ T.args.length
theorem Two.tame {T : Target} (h : Two T) : Tame T := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The workspace, and its address as the word that was pushed last. -/
structure Geo (c : Call) (W : Nat) (m : State) : Prop where
  write : c.rights.write = [(c.P.work, W)]
  low : c.rights.stack.1 ≤ c.low ∧ c.low + pace c.T * ((saved c.T).length + 1) = c.top
  word : load m.mem c.low 8 = c.P.work
/-- After this word is popped: other registers and the stack are as in m. -/
structure Popped (c : Call) (m m' : State) : Prop where
  sp : m'.reg c.T.sp = c.low + pace c.T
  reg : ∀ r, r ∉ [6, 7, 32] → r ≠ c.T.sp → m'.reg r = m.reg r
  mem : ∀ x, c.rights.stack.1 ≤ x → x < c.top + c.over → rd m'.mem x = rd m.mem x
def Blank (m : State) (a n : Nat) : Prop := ∀ x, a ≤ x → x < a + n → rd m.mem x = 0

variable {W : Nat}
theorem Popped.load {a : Nat} (h : Popped c m m1) (g : Geo c W m) (a1 : c.low ≤ a) (a2 : a + 8 ≤ c.top + c.over) :
    load m1.mem a 8 = load m.mem a 8 :=
  load_same fun i x y => by rw [h.mem i (by have := g.low.1; omega) (by omega)]
theorem off_stack (hL : Lay c m0.size) {a n x : Nat} (hw : inside c.rights.write a n = true) (x1 : c.rights.stack.1 ≤ x)
    (x2 : x < c.top + c.over) : ¬(a ≤ x ∧ x < a + n) := fun k => hL.st x1 x2 (inside_right (inside_sub hw k.1 (by omega)))

def outA (T : Target) (w w' sp work : Nat) : List (Pat × List Nat) :=
  pops T [6] sp ++ [(.op (.lea 7 (at0 6 w)), []), (.op (.lea 7 (at0 7 w')), []), (.clear 32, []),
    (.wipe 16 6 7 32, [work, work + (w + w')])]
theorem out_a (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {w w' : Nat} (g : Geo c (w + w') m)
    (hw : (w + w') % 16 = 0) (sp : m.reg c.T.sp = c.low)
    (h : ∀ m', Popped c m m' → Blank m' c.P.work (w + w') → Q m') :
    Tri c N m0 (outA c.T w w' c.low c.P.work) m Q := by
  have t := hT.tame
  obtain ⟨s0, s1, s4, s5, -⟩ := t.sp
  have i : inside c.rights.write c.P.work (w + w') = true := inside_self (r := (_, _)) (by simp [g.write])
  have b := hL.write i
  have z := hL.size
  have lo := g.low
  refine .append (Tri.pops hN hL hT [6] sp ⟨by simp, by simp [s4.symm]⟩ ⟨lo.1, by
    rcases t.pace with e | e <;> simp only [e, List.length_cons, List.length_nil] at * <;> omega⟩ fun m1 a1 _ b1 k1 j1 => ?_)
  have k6 : m1.reg 6 = c.P.work := by simpa [g.word] using j1 0 6 rfl
  refine .cons (out_lea hN (v := c.P.work + w) ⟨s5.symm, by decide⟩ (by rw [out_at_at0, k6]; omega) fun m2 a2 _ e2 => ?_)
  refine .cons (out_lea hN (v := c.P.work + (w + w')) ⟨s5.symm, by decide⟩ (by rw [out_at_at0, e2, if_pos rfl]; omega) fun m3 a3 _ e3 => ?_)
  refine Tri.append (ps := wipes [32]) (Tri.wipes hN _ (by simp; omega) fun m4 a4 e4 => ?_)
  refine Tri.wipe hN hL ⟨by decide, by decide, by omega, by omega⟩ ⟨by decide, by decide, by decide, by decide, s4.symm⟩
    ⟨by simp [e4, e3, e2, k6], by simp [e4, e3], by simp [e4]⟩ (by rwa [Nat.add_sub_cancel_left]) fun m5 b5 _ z5 =>
    h m5 ⟨?_, fun r x y => ?_, fun x y y' => ?_⟩ z5
  · rw [b5.reg _ (by simp [s4]), e4, if_neg (by simp; omega), e3, if_neg s5, e2, if_neg s5, k1]; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at x
    rw [b5.reg _ (by simp [x]), e4, if_neg (by simp [x]), e3, if_neg (by simp [x]), e2, if_neg (by simp [x]), b1.reg r (by simp [x, y])]
  · rw [b5.mem x (off_stack hL i y y'), a4, a3, a2, a1]

end Small
