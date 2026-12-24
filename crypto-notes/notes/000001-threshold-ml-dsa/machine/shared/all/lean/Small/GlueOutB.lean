import Small.GlueOutA
/-! The end of the entry: registers and stack. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {c : Call} {N : Next} {m0 : Array Nat} {m m1 : State} {Q : State → Prop}
theorem out_raise (hN : Covers c N) (hL : Lay c m0.size) (hT : Tame c.T) {k : Nat} (hk : m.reg c.T.sp + k ≤ c.top + c.over)
    (h : ∀ m' : State, m'.mem = m.mem → (∀ r, m'.reg r = if r = c.T.sp then m.reg c.T.sp + k else m.reg r) → Q m') :
    Tri c N m0 [(.op (.lea c.T.sp (at0 c.T.sp k)), [])] m Q := .good fun g => by
  have s := hT.sp.1
  have z := hL.size
  have y := hL.stack.2
  have e := fun r => reg_put (m := m) (d := c.T.sp) (v := m.reg c.T.sp + k) (r := r) g.regs.1 (by omega)
  have a : Adr.at m (at0 c.T.sp k) = m.reg c.T.sp + k := by rw [out_at_at0]; omega
  refine Tri.op (t := m.set c.T.sp (m.reg c.T.sp + k)) hN (fun x => by rw [← a]; rfl) (by rw [e, if_pos rfl]; omega)
    ⟨g.regs.put (by rw [if_pos s]; omega), g.size, g.fixed⟩ rfl fun m' j => h m' j.2.1 fun r => (j.reg r).trans (e r)

def outD (T : Target) (b sp : Nat) : List (Pat × List Nat) :=
  pops T (saved T).reverse (sp + 5 * pace T) ++ (wipes (T.free.filter fun r => !(saved T).contains r) ++
  [(.op (.get 4 7 (.imm b)), []), (.burn T.sp (pace T) (if T.pushes then 0 else 32) 7, [sp + pace T * (stored T).length, b]),
   (.op (.lea T.sp (at0 T.sp (pace T * b / 4096 * 4096))), []), (.op (.lea T.sp (at0 T.sp (pace T * b % 4096))), []),
   (.op (.cmp 0 (.imm 0)), [])])
theorem length_stored (T : Target) : (stored T).length = (saved T).length + 5 := by simp [stored]
theorem out_d (hN : Covers c N) (hL : Lay c m0.size) (hT : Two c.T) {W pub np sec ns b : Nat} (g : Geo c W pub np sec ns m)
    (hm : Popped c 5 m m1) (hs : Saved c m) (hb : 0 < b ∧ b < 2 ^ 32 ∧ c.rights.stack.1 + pace c.T * b = c.top)
    (h : ∀ m' : State, m'.flag = some (0, 0) → (∀ r, m'.reg r = if r = c.T.sp then c.top else if r ∈ saved c.T then rd c.P.regs r
        else if r ∈ c.T.free then 0 else m.reg r) → Blank m' c.rights.stack.1 (pace c.T * b) →
      (∀ x, ¬(c.rights.stack.1 ≤ x ∧ x < c.top) → rd m'.mem x = rd m1.mem x) → Q m') :
    Tri c N m0 (outD c.T b c.low) m1 Q := by
  have t := hT.tame
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, -⟩ := t.sp
  have lo := g.low
  have top : c.low + 5 * pace c.T + pace c.T * (saved c.T).reverse.length = c.top := by
    rw [List.length_reverse, ← lo.2, Nat.mul_add]; omega
  refine .append (Tri.pops hN hL hT _ hm.sp ⟨t.saved.1, t.saved.2.1⟩ ⟨by omega, by omega⟩ fun m2 a2 _ b2 k2 j2 => ?_)
  rw [top] at k2
  have v2 : ∀ r ∈ saved c.T, m2.reg r = rd c.P.regs r := fun r hr => by
    obtain ⟨i, e⟩ := List.getElem?_of_mem hr
    have l : i < (saved c.T).length := (List.getElem?_eq_some_iff.1 e).1
    rw [j2 ((saved c.T).length - 1 - i) r (by rw [List.getElem?_reverse (by omega), ← e]; congr 1; omega),
      ← hs.1 i r (by rw [stored, List.getElem?_append_left l, e]),
      show c.low + 5 * pace c.T + pace c.T * ((saved c.T).length - 1 - i) = c.top - pace c.T * (i + 1) by
        rcases t.pace with e | e <;> simp only [e] at * <;> omega]
    exact hm.load g (by rcases t.pace with e | e <;> simp only [e] at * <;> omega)
      (by rcases t.pace with e | e <;> simp only [e] at * <;> omega)
  refine .append (Tri.wipes hN _ (fun r hr => t.free.1 r (List.mem_filter.1 hr).1) fun m3 a3 e3 => ?_)
  have e3' : ∀ r, r ≠ c.T.sp → m3.reg r = if r ∈ saved c.T then rd c.P.regs r else if r ∈ c.T.free then 0 else m.reg r := fun r y => by
    rw [e3]
    by_cases p : r ∈ saved c.T
    · rw [if_neg (by simp [p]), if_pos p, v2 r p]
    · by_cases q : r ∈ c.T.free
      · rw [if_pos (by simp [p, q]), if_neg p, if_pos q]
      · rw [if_neg (by simp [q]), if_neg p, if_neg q, b2.reg r (by simp [y, p]), hm.reg r (fun k => q (t.free.2.2 r k).1) y]
  have zero : ∀ r ∈ [0, 1, 2, 6, 7, 8, 32], m3.reg r = 0 := fun r k => by
    obtain ⟨p, q⟩ := t.free.2.2 r k
    rw [e3' r (t.free.1 r p).1, if_neg q, if_pos p]
  have k3 : m3.reg c.T.sp = c.top := by rw [e3, if_neg fun k => (t.free.1 _ (List.mem_filter.1 k).1).1 rfl, k2]
  refine .cons (Tri.set hN (d := 7) (v := b % 2 ^ 32) (f := m3.flag) (fun _ => rfl) ⟨s5.symm, by decide⟩
    (by rw [if_pos (by decide)]; omega) fun m4 a4 _ e4 => ?_)
  rw [length_stored, lo.2]
  refine .cons (Tri.burn hN hL hT (by rw [e4, if_neg s5, k3]) ⟨by rw [e4, if_pos rfl]; omega, by rw [e4, if_neg (by decide), zero 0 (by simp)],
    by rw [e4, if_neg (by decide), zero 32 (by simp)]⟩ ⟨hb.1, by omega, by omega⟩ fun m5 b5 k5 r7 z5 => ?_)
  have q := Nat.div_add_mod (pace c.T * b) 4096
  refine .cons (out_raise hN hL t (by omega) fun m6 a6 e6 => ?_)
  refine .cons (out_raise hN hL t (by rw [e6, if_pos rfl]; omega) fun m7 a7 e7 => ?_)
  have e7' : ∀ r, r ≠ c.T.sp → m7.reg r = m3.reg r := fun r y => by
    rw [e7, if_neg y, e6, if_neg y]
    by_cases p : r = 7
    · rw [p, r7, zero 7 (by simp)]
    · rw [b5.reg r (by simp [y, p]), e4, if_neg p]
  refine Tri.cmp hN (by decide) fun m8 a8 f8 e8 => h m8 (by rw [f8, e7' 0 s1.symm, zero 0 (by simp)]) (fun r => ?_)
    (fun x y y' => by rw [a8, a7, a6, z5 x (by omega) (by omega)]) fun x y => by rw [a8, a7, a6, b5.mem x (by omega), a4, a3, a2]
  rw [e8]
  split
  · rename_i y; rw [y, e7, if_pos rfl, e6, if_pos rfl]; omega
  · rename_i y; rw [e7' r y, e3' r y]

end Small
