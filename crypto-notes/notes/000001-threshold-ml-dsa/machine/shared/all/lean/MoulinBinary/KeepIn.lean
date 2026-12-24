import MoulinBinary.Glue
import Small.GlueIn
/-! The first part of an entry that keeps its store. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- As Gated. -/
structure KeepEntryInfo (c : Call) (m0 : Array Nat) (w w' : Nat) (i : Info) (L : Ops) : Prop where
  two : Two c.T
  is_ : isKeep c.T (c.args.length - c.T.args.length) w w' (burnt c.T c.I.stack) i.at_ c.entry L = true
  chain : Chain c m0 c.entry L
  place : i.at_ ≤ c.I.bytes.length
  args : 13 ≤ c.args.length ∧ c.args.length ≤ 14 ∧
    c.args.take 6 = [c.P.io, c.P.work, c.P.arr.getD 0 0, c.lens.getD 0 0, c.P.arr.getD 1 0, c.lens.getD 1 0]
  work : c.work = w + w' ∧ (w + w') % 16 = 0 ∧ w + w' < 2 ^ 32 ∧ 128 ≤ i.room ∧ i.room ≤ w + w'
  stack : pace c.T * (stored c.T).length + over c.T + i.deep ≤ c.I.stack ∧ c.I.stack % 16 = 0 ∧ 512 ≤ c.I.stack ∧ c.I.stack < 2 ^ 19
variable {c : Call} {N : Next} {s0 : State} {ins : List Bytes} {w w' : Nat} {i : Info} {L : Ops}

/-- Up to the first instruction of the body. -/
theorem keep_in (hR : c.Ready s0 ins) (hN : Covers c N) (h : KeepEntryInfo c s0.mem w w' i L) (q : Fn) :
    ∃ n m, n ≤ 100 ∧ Steps N n s0 ((shows c.P.code (entryIn c.T (c.args.length - c.T.args.length) (rd c.P.regs) c.top c.P.work) c.entry L ++
        [(c.P.code + (entryMid c.T (c.args.length - c.T.args.length) c.entry L).1) ::
          if c.T.pushes then [c.low - 8, c.P.code + c.after L] else []]).map .leak) m ∧
      Enters c s0.mem i c.P.work (c.low - over c.T) (c.P.code + c.after L) (c.P.io :: c.args.drop 2) (c.first q s0.mem) m ∧ Saved c m := by
  have hL := hR.lay
  have V := h.two.conv
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := V.regs
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := V.first
  obtain ⟨l1, l2, l3⟩ := V.len
  obtain ⟨p1, p2⟩ := V.pace
  obtain ⟨g1, g2, g3⟩ := h.args
  obtain ⟨w1, w2, w3, w4, w5⟩ := h.work
  obtain ⟨k1, k2, k3, k4⟩ := h.stack
  obtain ⟨s1, s2, s3⟩ := hR.stack
  have ov : over c.T = c.over := rfl
  have lo : c.low + pace c.T * (stored c.T).length = c.top := by unfold Call.low; omega
  have lo' : c.top - pace c.T * (stored c.T).length = c.low := rfl
  have sb : c.rights.stack.1 = c.top - c.I.stack := rfl
  have top : s0.reg c.T.sp = c.top := hR.regs.2.2.2 _ (.inl r8)
  have av : ∀ j r, c.T.args[j]? = some r → s0.reg r = c.args.getD j 0 := fun j r e => by
    have := congrArg (·[j]?) hR.regs.2.2.1
    have lt := (List.getElem?_eq_some_iff.1 e).1
    simp only [List.getElem?_map, e, Option.map_some, List.getElem?_take, lt, if_true] at this
    rw [List.getD_eq_getElem?_getD, ← this]; rfl
  let val := fun n => (c.P.io :: c.args.drop 2).getD n 0
  have vs : ∀ n, val (n + 1) = c.args.getD (n + 2) 0 := fun n => by
    simp only [val, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_drop, Nat.add_comm 2]
  -- the place of the call
  have is := h.is_
  unfold isKeep at is
  split at is
  case h_2 => cases is
  rename_i pc sp off n l e
  simp only [Bool.and_eq_true, beq_iff_eq] at is
  obtain ⟨⟨rfl, tg⟩, -⟩ := is
  have mid : entryMid c.T (c.args.length - c.T.args.length) c.entry L = (pc, n, l) := by
    unfold entryMid; rw [show (entry c.T _ 0 0 0).1 = (keeper c.T _ w w' (burnt c.T c.I.stack)).1 from rfl, e]
  have aft : c.after L = pc + n := by unfold Call.after; rw [mid]
  rw [aft, mid]
  have tri : Tri c N s0.mem (entryIn c.T (c.args.length - c.T.args.length) (rd c.P.regs) c.top c.P.work) s0 fun m => ∃ M,
      Filled c s0 M val (c.args.length - 1) m ∧ (∀ x, ¬(c.low ≤ x ∧ x < c.top) → rd M x = rd s0.mem x) ∧
        ∀ j r, (stored c.T)[j]? = some r → load M (c.top - pace c.T * (j + 1)) 8 = rd c.P.regs r := by
    unfold entryIn
    rw [List.cons_append, List.cons_append, List.cons_append, List.append_assoc, List.append_assoc]
    refine Tri.cons (Tri.nop hN hL fun m1 i1 => Tri.append ?_)
    refine Tri.pushes hN hL h.two _ _ ((i1.reg _).trans top)
      (fun r hr => have ⟨a, b, d⟩ := V.stored r hr; ⟨a, b, (i1.reg r).trans (hR.regs.2.2.2 r d)⟩) (by omega) fun m2 b2 _ sp2 sv => ?_
    have e2 : ∀ r, r ≠ c.T.sp → m2.reg r = s0.reg r := fun r a => (b2.reg r (by simpa using a)).trans (i1.reg r)
    have a1 : m2.reg (arg c.T 1) = c.P.work := by rw [e2 _ f5, av 1 _ f7]; rfl
    rw [List.cons_append, List.cons_append, List.nil_append]
    refine .good fun g2' => Tri.cons (Tri.set hN (d := c.T.fp) (v := c.P.work) (f := m2.flag) (fun x => ?_) ⟨r1, by omega⟩ ?_ fun m3 e3 _ er => ?_)
    · have := g2'.regs.2 (arg c.T 1)
      rw [if_pos f4] at this
      have z : State.reg { m2 with ip := x } (arg c.T 1) = c.P.work := a1
      simp only [Mop.run, Src.val, Option.bind_eq_bind, Option.bind_some, Option.pure_def, z]
      rw [Nat.mod_eq_of_lt (a1 ▸ this)]; rfl
    · have := g2'.regs.2 (arg c.T 1)
      rw [if_pos f4, a1] at this
      rw [if_pos r2]; exact this
    have i3 : Filled c s0 m2.mem val 0 m3 := ⟨by rw [er, if_pos rfl], by rw [er, if_neg r1.symm, sp2, lo'],
      fun r a b _ => by rw [er, if_neg a, e2 r b], fun x _ => by rw [e3], nofun⟩
    refine Tri.cons (Tri.slot hN hL (by omega) i3 (by decide) (off := 0) rfl ⟨f1, by rw [er, if_neg f2, e2 _ f3, av 0 _ f6]; rfl⟩
      fun m4 i4 => Tri.append ?_)
    refine (Tri.slots hN hL (by omega) _ 0 m4 i4 (by rw [List.length_drop]; omega) fun j r e => ?_).mono fun m5 _ i5 => ?_
    · obtain ⟨a, b, d, z⟩ := V.rest r (List.mem_of_getElem? e)
      rw [List.getElem?_drop] at e
      exact ⟨a, b, d, z, by rw [av _ _ e, show 0 + 1 + j = j + 1 by omega, vs, Nat.add_comm]⟩
    rw [List.length_drop, show 0 + 1 + (c.T.args.length - 2) = c.T.args.length - 1 by omega] at i5
    refine (Tri.spill hN hL (by omega) ⟨r6, r7⟩ (by omega) i5 _ (by omega) fun j hj => ⟨?_, ?_⟩).mono fun m6 _ i6 =>
      ⟨m2.mem, by rwa [show c.T.args.length - 1 + (c.args.length - c.T.args.length) = c.args.length - 1 by omega] at i6,
        fun x hx => by rw [b2.mem x hx, i1.2.1], sv⟩
    · exact inside_iff.2 ⟨(c.top + c.over, 8 * (c.args.length - c.T.args.length)), by simp [Call.rights], by simp only; omega,
        by simp only; omega⟩
    · have := congrArg (·[j]?) s3
      simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, List.getElem?_drop] at this
      rw [show c.T.args.length - 1 + j = (c.T.args.length - 2 + j) + 1 by omega, vs, List.getD_eq_getElem?_getD,
        show c.T.args.length - 2 + j + 2 = c.T.args.length + j by omega, ← this]
      rfl
  obtain ⟨n1, m, c1, c2, c3, c4, c5, c6, M, iv, hM, sv⟩ := tri c.entry L pc _ (by rw [entryIn_fst]; exact e) h.chain hR.start.1
    ⟨⟨hR.regs.1, hR.regs.2.1⟩, rfl, fun _ _ => rfl⟩
  obtain ⟨t, t1, t2, t3, t4, t5, t6, t7, t8⟩ := call_once hN hL ⟨r3, r4⟩ c4.1 tg h.place c5 c3 iv.sp (by omega)
  have f := c4.1.fit
  have cl := code_le hL
  have wk : ∀ x, c.P.work ≤ x → x < c.P.work + 128 → ¬(c.rights.stack.1 ≤ x ∧ x < c.top + c.over) := fun x a b d =>
    hL.st d.1 d.2 (inside_right (inside_work a (by omega)))
  have up : ∀ x, c.low ≤ x → x < c.top + c.over → rd t.mem x = rd M x := fun x a b => by
    rw [t8 x (by omega), iv.mem x fun d => wk x d.1 d.2 (by omega)]
  refine ⟨n1 + 1, t, by rw [entryIn_cost] at c1; omega, (c2.trans t1).cast rfl (by rw [List.map_append]; rfl),
    ⟨t2, ⟨t3.regs, (t6 _ r1 fun _ => r5).trans iv.fp, t5⟩, fun r a b d => ?_, ⟨t7, by omega⟩, ?_, ⟨Nat.le_refl _, by omega⟩,
      ⟨by omega, by omega, by omega, fun z => by rw [z] at p2; simp only [reduceCtorEq, false_and, and_false, false_or] at p2; omega⟩,
      rfl, fun r hr => .inl hr, ⟨t3.size.symm, by rw [t4, c6, hR.start.2.1]; rfl, fun a ha => ?_⟩, t3.size, t3.fixed⟩,
    fun j r e => ?_, fun z => ?_⟩
  · rw [List.mem_append, not_or] at a
    rw [t6 r b fun z y => a.1 (y ▸ r10 z), iv.reg r d b fun y => a.1 (y ▸ r9)]
    exact hR.regs.2.2.2 r (.inl a.1)
  · have ln : (c.P.io :: c.args.drop 2).length = c.args.length - 1 := by rw [List.length_cons, List.length_drop]; omega
    refine List.ext_getElem (by simp) fun j a b => ?_
    have gv : (c.P.io :: c.args.drop 2)[j] = val j := by
      simp only [val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, Option.getD_some]
    rw [List.getElem_map, List.getElem_range, gv]
    rw [ln] at a
    rw [← iv.slot j a]
    exact load_same fun x y z => by
      have := wk x (by omega) (by omega)
      rw [t8 x (by omega)]
  · have ha : inside (c.rights.read ++ c.rights.write.drop 1) a 1 = true := ha
    have n1 : ¬(c.rights.stack.1 ≤ a ∧ a < c.top + c.over) := fun d => hL.st d.1 d.2
      (inside_mono ha fun r hr => List.mem_append.2 ((List.mem_append.1 hr).imp id mem_drop_write))
    have n2 : ¬(c.P.work ≤ a ∧ a < c.P.work + 128) := fun d => by
      rw [inside_append, Bool.or_eq_true] at ha
      exact ha.elim (fun y => hL.rw y (inside_work d.1 (by omega))) (hL.wk d.1 (by omega))
    show rd s0.mem a % 256 = _
    rw [t8 a (by omega), iv.mem a n2, hM a (by omega)]
  · have := Nat.mul_le_mul_left (pace c.T) (show j + 1 ≤ _ from (List.getElem?_eq_some_iff.1 e).1)
    have := Nat.mul_le_mul_left (pace c.T) (show 1 ≤ j + 1 by omega)
    rw [← sv j r e]
    exact load_same fun x a b => by rw [up x (by omega) (by omega)]
  · have b := hR.back
    rw [if_pos z] at b
    have : c.over = 8 := by simp [Call.over, z]
    rw [← b]
    exact load_same fun x a d => by rw [up x (by omega) (by omega), hM x (by omega)]

end Small
