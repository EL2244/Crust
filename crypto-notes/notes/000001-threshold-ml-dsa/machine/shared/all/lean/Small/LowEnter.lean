import Small.LowEnterB
/-! The start and the end of a frame. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

/-- After the first instruction of a function, the relation holds for its body; at its end, the memory of the caller is back. -/
theorem enter_sound (hG : G.Ok) {top : Bool} {g : Head} {body : Stmt} {y : Ctx} {n : Nat} {ps : List Nat} {d : Dyn} {bl vs rs m} {s : Ir.St}
    {enter} (hf : frameOf G.C top g body = some (y, n, ps)) (ht : d.fp + y.frame ≤ G.top)
    (hd : d.base = G.E.base ∧ d.io = G.E.io ∧ d.durable = G.E.durable) (hm : Mem G bl m s d.fp) (ha : Args g bl vs rs d.ad m)
    (hv : s.var = Ir.bind ps (G.E.io :: vs ++ passed (d.ad.zip (rs.map (·.len))) g.params))
    (hl : top = true → ∀ a < g.params.length, d.lens.getD a 0 = (Places.at rs a).len) :
    y.h = g ∧ y.top = top ∧ ps.length = (G.E.io :: vs ++ passed (d.ad.zip (rs.map (·.len))) g.params).length ∧
    ∃ s1 bl', exec G.E enter d.fp y.frame (if y.scr < y.frame then .zero y.scr (y.frame - y.scr) else .skip) s = some ([], false, s1) ∧
      s1.done = s.done ∧ Rel G y n (d.enter d.fp y d.ad) bl' (inner g rs m) (entered g vs m) s1 ∧
      (scalars body = true → Scratch y (d.enter d.fp y d.ad) bl' s1) ∧
      ∀ m' s', Mem G bl' m' s' (d.fp + y.frame) → s'.write = s1.write → Framed G bl' d.fp s1 s' →
        Mem G bl (left m m') { s' with write := s.write } d.fp ∧ Framed G bl d.fp s s' := by
  simp only [frameOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨gap, -, rfl, rfl, rfl⟩ := hf
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := params_ok d.fp ha hv
  obtain ⟨l1, l2, l3, l4⟩ := ha.len
  generalize ho : (gap + if scalars body = true then 16 else 0) = off at *
  have og : gap ≤ off := by omega
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := local_spec d.fp g.locals off
  generalize paramAcc g.params (1 + g.vars.length) = pa at *
  generalize localAcc g.locals off = la at *
  generalize locBlks d.fp g.locals off = B at *
  obtain ⟨pc, pv, n⟩ := pa
  obtain ⟨ls, size⟩ := la
  dsimp only at *
  obtain ⟨s1, e1, z, v1, d1⟩ : ∃ s1, exec G.E enter d.fp size (if gap < size then .zero gap (size - gap) else .skip) s = some ([], false, s1) ∧
      Zeroed s s1 (d.fp + gap) (d.fp + size) ∧ s1.var = s.var ∧ s1.done = s.done := by
    by_cases k : gap < size
    · rw [if_pos k]
      refine ⟨{ s with mem := zeroed s.mem (d.fp + gap) (size - gap), write := (d.fp + gap, size - gap) :: s.write }, by rw [Ir.exec],
        ⟨size_zeroed, rfl, fun a p => ?_, fun a p q => ?_, fun r p => ?_, fun r p => List.mem_cons_of_mem _ p, fun _ => ?_⟩, rfl, rfl⟩
      · exact rd_zeroed.trans (if_neg (by omega))
      · exact rd_zeroed.trans (if_pos (by omega))
      · rw [show d.fp + size - (d.fp + gap) = size - gap by omega]; exact (List.mem_cons.1 p).symm
      · rw [show d.fp + size - (d.fp + gap) = size - gap by omega]; exact List.mem_cons_self
    · rw [if_neg k]
      exact ⟨s, exec_skip, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => by omega, fun _ p => .inl p, fun _ p => p, fun _ => by omega⟩, rfl, rfl⟩
  have hr : ∀ b ∈ B, d.fp + gap ≤ b.a ∧ b.a + b.size * nb b.w ≤ d.fp + size ∧ b.a < d.fp + size := fun b hb => by have := q5 b hb; omega
  have m1 := hm.push hG z vs (by omega) (by omega) ht q2 (fun k b e => by
    have l : k < g.locals.length := q2 ▸ (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨o, -, e'⟩ := q4 k _ (List.getElem?_eq_getElem l)
    rw [e] at e'; cases e'; exact ⟨_, List.getElem?_eq_getElem l, rfl⟩) hr q6
  refine ⟨rfl, rfl, p1, s1, bl ++ B, e1, d1, ⟨hd, m1, ⟨v1 ▸ p5, Nat.one_pos⟩, ⟨p2, p4⟩, v1 ▸ p6, fun a c hc => ?_, ha.alias, fun tp a k => ?_⟩,
    fun sc => ⟨?_, ?_, fun b hb => ?_⟩, fun m' s' x1 _ x3 => hm.pop z (by omega) ht hr x1 x3⟩
  · simp only [Ctx.acc, Dyn.enter, Ctx.other] at hc ⊢
    have dr : (pc ++ ls).drop d.ad.length = ls := by rw [show d.ad.length = pc.length by omega, List.drop_left]
    rw [dr]
    have len : (inner g rs m).length = rs.length + g.locals.length := by simp [inner, fresh]
    by_cases k : a < pc.length
    · rw [List.getElem?_append_left k] at hc
      obtain ⟨r, x1, x2, x3, x4⟩ := p7 a c hc
      have ea : (d.ad ++ ls.map (d.fp + ·.disp)).getD a 0 = d.ad.getD a 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show a < d.ad.length by omega)]
      rw [ea, at_old x1]
      refine ⟨⟨v1 ▸ x2.at_, ?_, x2.low⟩, by omega, (ha.lies a r x1).append.weaken fun w => ?_, fun y p => ⟨x2.low.1 y p, .inr (x3 y p)⟩,
        fun y p => ⟨by have := x2.low.2; rwa [p] at this, .inr (x4 y p)⟩⟩
      · rw [← x2.len]; cases c.len <;> simp only [Opd.val, v1]
      · simpa [Head.writable, show ¬g.params.length ≤ a by omega] using w
    · obtain ⟨j, rfl⟩ : ∃ j, a = rs.length + j := ⟨a - rs.length, by omega⟩
      rw [List.getElem?_append_right (by omega), show rs.length + j - pc.length = j by omega] at hc
      have l : j < g.locals.length := q1 ▸ (List.getElem?_eq_some_iff.1 hc).1
      obtain ⟨o, x1, x2⟩ := q4 j _ (List.getElem?_eq_getElem l)
      rw [hc] at x1; cases x1
      have ea : (d.ad ++ ls.map (d.fp + ·.disp)).getD (rs.length + j) 0 = d.fp + o := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show rs.length + j - d.ad.length = j by omega,
          List.getElem?_map, hc]; rfl
      have ew : (g.arr (rs.length + j)).w = g.locals[j].w := by
        rw [Head.arr, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show rs.length + j - g.params.length = j by omega,
          List.getElem?_eq_getElem l]; rfl
      rw [ea, at_new (List.getElem?_eq_getElem l), ew]
      refine ⟨⟨rfl, rfl, nofun, trivial⟩, by omega, ⟨⟨d.fp + o, g.locals[j].w, g.locals[j].size.getD 0, true⟩, ?_, rfl, ?_, Nat.le_of_eq (Nat.zero_add _), fun _ => rfl⟩, nofun, nofun⟩
      · rw [List.getElem?_append_right (by have := hm.len; dsimp only; omega), ← hm.len, Nat.add_sub_cancel_left]; exact x2
      · simp only [Nat.zero_shiftLeft, Nat.add_zero]
  · obtain ⟨r, x1⟩ : ∃ r, rs[a]? = some r := ⟨_, List.getElem?_eq_getElem (show a < rs.length from l3 ▸ k)⟩
    rw [at_old x1]
    have := hl tp a k
    rwa [Places.at, List.getD_eq_getElem?_getD (l := rs), x1] at this
  · rw [if_pos sc] at ho
    exact inside_iff.2 ⟨_, z.here (by omega), Nat.le_refl _, by simp only [Dyn.enter]; omega⟩
  · rw [if_pos sc] at ho
    show gap + 16 ≤ size
    omega
  · rw [if_pos sc] at ho
    refine apart_of_points fun u y1 y2 y3 y4 => ?_
    simp only [Blk.range, Dyn.enter] at y1 y2 y3 y4
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨j, e⟩ := List.getElem?_of_mem hb
      obtain ⟨x1, x2, -⟩ := hm.blk j b e
      exact hm.free hG x2.1 y1 (x1 ▸ y2) (by omega)
    · have := q5 b hb; omega
/-- What a callee with lanes reads. -/
theorem enter_view (hG : G.Ok) {g : Head} {gap frame : Nat} {d : Dyn} {bl vs rs m} {s : Ir.St} (hl : g.locals = [])
    (hm : Mem G bl m s d.fp) (ha : Args g bl vs rs d.ad m)
    (hv : s.var = Ir.bind (List.range (1 + g.nargs) ++ (paramAcc g.params (1 + g.vars.length)).2.1)
      (G.E.io :: vs ++ passed (d.ad.zip (rs.map (·.len))) g.params)) :
    (List.range (1 + g.nargs) ++ (paramAcc g.params (1 + g.vars.length)).2.1).length =
      (G.E.io :: vs ++ passed (d.ad.zip (rs.map (·.len))) g.params).length ∧ (entered g vs m).vars.size = g.vars.length ∧
    View ⟨g, 1, (paramAcc g.params (1 + g.vars.length)).1, gap, frame, false⟩ (paramAcc g.params (1 + g.vars.length)).2.2 d
      (fun _ => True) ((inner g rs m).view (entered g vs m)) s := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := params_ok d.fp ha hv
  have ea : (entered g vs m).arrs = m.arrs := by simp [entered, Head.frame, hl]
  refine ⟨p1, p2, fun y _ hy => p6 y hy, p4, fun a c hc => ?_, hm.ends hG⟩
  obtain ⟨r, x1, x2, -⟩ := p7 a c hc
  obtain ⟨y1, y2, -⟩ := (hm.vars ea).holds (ha.lies a r x1)
  rw [view_arr, at_old x1, y1]
  exact ⟨x2, y2⟩

end Small
