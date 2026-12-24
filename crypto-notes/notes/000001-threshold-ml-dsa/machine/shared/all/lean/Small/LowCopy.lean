import Small.LowLoop
import Small.LowX
/-! Copies, reveals of slices and commits. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

theorem copied_sound (hG : G.Ok) {enter fp frame n lim a b u v} {w : W} {wr : Bool} {bl : List Blk} {r q : Region} {m : Lang.St} {s : Ir.St}
    (h : Mem G bl m s lim) (hr : Lies bl r w true u) (hq : Lies bl q w wr v) (hl : r.len = q.len)
    (ha : Leads a n fp s u r.len) (hb : Leads b n fp s v q.len) :
    ∃ t s', exec G.E enter fp frame (copied (sh w) a b n).1 s = some (List.map .leak t, false, s') ∧ Mem G bl (copy r q m) s' lim ∧
      Framed G bl fp s s' ∧ s'.write = s.write ∧ s'.done = s.done ∧ (∀ y < n, s'.var y = s.var y) ∧ s'.var n = u ∧
      (copy r q m).vars = m.vars ∧ ∀ κ, Turns ((copied (sh w) a b n).2 u v r.len κ) [] (t.map .leak) (κ ()) := by
  have top : ∀ {r wr u}, Lies bl r w wr u → u + r.len * nb w + 2 ^ 33 ≤ 2 ^ 64 := fun k => by
    obtain ⟨x, y, -⟩ := h.holds k
    rw [← x]; exact y.end_lt (h.ends hG)
  have tu := top hr
  have tv := top hq
  have np := Nat.le_mul_of_pos_right r.len (nb_pos w)
  have e1 := ptr_sound (E := G.E) (enter := enter) (frame := frame) (n := n) ha (by omega)
  have k1 : Same n s (s.set n u) := .set (Nat.le_refl _)
  have e2 := ptr_sound (E := G.E) (enter := enter) (frame := frame) (n := n + 1) (hb.same k1 (Nat.le_refl _)) (by omega)
  have k2 := k1.trans (Same.set (n := n + 1) (v := v) (Nat.le_refl _)) (by omega)
  obtain ⟨u0, t, z, s3, e3, w3, k3⟩ := counted_sound (E := G.E) (enter := enter) (fp := fp) (frame := frame) (i := n + 2) (n := n + 3)
    (l := 0) (h := r.len) (lo := .lit 0) (hi := a.len) (s := (s.set n u).set (n + 1) v)
    (body := .seq (.ins (.get (2 ^ sh w) (n + 4) ⟨some (n + 1), some (n + 2), sh w, 0⟩)) (.ins (.put (2 ^ sh w) ⟨some n, some (n + 2), sh w, 0⟩ (.var (n + 4)))))
    (fun j s' t => Mem G bl (copy { r with len := j } q m) s' lim ∧ Framed G bl fp s s' ∧ s'.write = s.write ∧ s'.done = s.done ∧
      (∀ y < n, s'.var y = s.var y) ∧ s'.var n = u ∧ s'.var (n + 1) = v ∧ (copy { r with len := j } q m).vars = m.vars ∧
      t = (List.range' 0 j).flatMap fun i => [.leak [v + i <<< sh w], .leak [u + i <<< sh w]])
    (fun _ _ => False) (by omega) ⟨rfl, nofun⟩ ((k2.opd ha.low.2).trans ha.len) ⟨by decide, by omega⟩
    (fun x x' => by
      have st : ∀ {s'}, Same (n + 2) ((s.set n u).set (n + 1) v) s' → Mem G bl (copy { r with len := 0 } q m) s' lim ∧ Framed G bl fp s s' ∧
          s'.write = s.write ∧ s'.done = s.done ∧ (∀ y < n, s'.var y = s.var y) ∧ s'.var n = u ∧ s'.var (n + 1) = v ∧
          (copy { r with len := 0 } q m).vars = m.vars ∧ ([] : Events) = (List.range' 0 0).flatMap fun i => [.leak [v + i <<< sh w], .leak [u + i <<< sh w]] :=
        fun k => have k' := k2.trans k (by omega)
          ⟨h.same k', .of_mem k'.mem, k'.write, k'.done, k'.var, (k.var _ (by omega)).trans ((var_set_ne _ _ (by omega)).trans (var_set_same ..)),
            (k.var _ (by omega)).trans (var_set_same ..), rfl, rfl⟩
      exact ⟨st ((Same.set (by omega)).trans (.set (Nat.le_refl _)) (Nat.le_refl _)), st (.set (Nat.le_refl _)), st (.refl ..)⟩)
    (fun j s' t x ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1.same (.set (Nat.le_refl _)), a2, a3, a4,
      fun y hy => (var_set_ne _ _ (by omega)).trans (a5 y hy), (var_set_ne _ _ (by omega)).trans a6, (var_set_ne _ _ (by omega)).trans a7, a8⟩)
    fun j s' t _ jh ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ vj => by
      obtain ⟨x1, x2, -⟩ := a1.holds hq
      have en := x2.entry (j := j) (by omega)
      have ag : Ref.at fp s' ⟨some (n + 1), some (n + 2), sh w, 0⟩ = v + j <<< sh w := by simp [Ref.at, a7, vj]
      have g1 := exec_get (E := G.E) (enter := enter) (frame := frame) (y := n + 4) (ag ▸ en.2.1)
      rw [ag, x2.2 j (by omega), Lang.St.read, rd_slice_lt (by omega)] at g1
      rw [Lang.St.read, rd_slice_lt (by omega)] at en
      have cs : copy { r with len := j + 1 } q m = (copy { r with len := j } q m).change r.a
          (Lang.wr · (r.off + j) (rd ((copy { r with len := j } q m).arr q.a) (q.off + j))) := by simp only [copy, foldl_range_succ]
      generalize rd ((copy { r with len := j } q m).arr q.a) (q.off + j) = val at g1 en cs
      have k4 : Same (n + 4) s' (s'.set (n + 4) val) := .set (Nat.le_refl _)
      obtain ⟨i1, m1, fr⟩ := (a1.same k4).put (fp := fp) hG hr jh en.2.2
      have ap : Ref.at fp (s'.set (n + 4) val) ⟨some n, some (n + 2), sh w, 0⟩ = u + j <<< sh w := by
        simp [Ref.at, k4.var n (by omega), k4.var (n + 2) (by omega), a6, vj]
      have g2 := exec_put (E := G.E) (enter := enter) (frame := frame) (o := .var (n + 4)) (ap ▸ i1)
      simp only [ap, Opd.val, var_set_same] at g2
      refine ⟨_, false, _, exec_seq g1 g2, ⟨cs ▸ m1, a2.trans ((Framed.of_mem k4.mem).trans fr), a3, a4, fun y hy => (k4.var y (by omega)).trans (a5 y hy),
        (k4.var _ (by omega)).trans a6, (k4.var _ (by omega)).trans a7, cs ▸ a8, ?_⟩, k4.var _ (by omega), k4.var _ (by omega)⟩
      rw [a9, List.range'_concat, List.flatMap_append]; simp
  cases z
  · obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, rfl⟩ := k3
    rw [Nat.zero_max] at *
    refine ⟨u0 ++ (List.range' 0 r.len).flatMap fun i => [[v + i <<< sh w], [u + i <<< sh w]], s3, (exec_seq e1 (exec_seq e2 e3)).trans ?_,
      a1, a2, a3, a4, a5, a6, a8, fun κ => ?_⟩
    · simp [List.map_flatMap]
    · have := Turns.rep (f := fun j => do K.put [v + j <<< sh w]; K.put [u + j <<< sh w]) (t := fun _ => [])
        (u := fun i => [.leak [v + i <<< sh w], .leak [u + i <<< sh w]]) r.len 0 κ fun i _ _ k => Turns.put _ (Turns.put_one _ _)
      exact ((w3 _).trans this).cast (by simp) (by simp [List.map_flatMap])
  · exact k3.elim
/-- The relation after a copy. -/
theorem Rel.copied {x n n2 d bl ρ m m'} {s s' : Ir.St} (r2 : Rel G x n d bl ρ m s) (l : n ≤ n2) (m3 : Mem G bl m' s' (d.fp + x.frame))
    (v3 : ∀ y < n2, s'.var y = s.var y) (mv : m'.vars = m.vars) : Rel G x n d bl ρ m' s' :=
  r2.update m3 (fun y p => v3 y (Nat.lt_of_lt_of_le p.1 l)) (by rw [mv]) fun y hy => by
    have := r2.nv.2
    rw [v3 _ (by omega)]; simp only [Lang.St.var, mv]; exact r2.vars y hy
theorem claim_reveals (hG : G.Ok) (y z : Slice) : Claim G (.reveals y z) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hg
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨_, gd, p, a, n1, f1, h1, q, b, n2, f2, h2, rfl, rfl⟩ := h
  obtain ⟨g1, g2⟩ := guard_some gd
  obtain ⟨ra, rb, t1, t2, x1, x2, hl, rfl, rfl⟩ := hg
  obtain ⟨l, -, -, s2, k2, a1, b1, a2, b2, fin⟩ := two_slices (enter := run G.E dep) hG hr hk (fun _ h => h) h1 h2 x1 x2
  rw [g2] at a2
  rw [g1] at b2
  have r2 := hr.same k2 (Nat.le_refl _)
  obtain ⟨u, s3, e3, m3, fr, w3, d3, v3, p3, mv, tn⟩ := copied_sound (enter := run G.E dep) (frame := x.frame) hG r2.mem a2 b2 hl a1 b1
  have r3 := r2.copied l m3 v3 mv
  obtain ⟨z1, z2, -⟩ := m3.holds a2
  have top := z2.end_lt (m3.ends hG)
  have z1 : (Lang.St.read (copy (ρ.ptr ra) (ρ.ptr rb) m) (ρ.ptr ra)).size = ra.len := z1
  have np := Nat.le_mul_of_pos_right ra.len (nb_pos (x.h.arr y.a).w)
  have vl : a.len.val s3 = ra.len := by
    rw [← a1.len]; cases hc : a.len with
    | lit _ => rfl
    | var y => exact v3 y (by have := a1.low.2; rwa [hc] at this)
  have sm : sh (x.h.arr y.a).w < 4 ∧ nb (x.h.arr y.a).w ≤ 8 := by cases (x.h.arr y.a).w <;> decide
  rw [z1] at top
  have e4 := exec_alu (E := G.E) (enter := run G.E dep) (fp := d.fp) (frame := x.frame) (op := .shl) (w := 64) (d := n2 + 1) (a := a.len)
    (b := .lit (sh (x.h.arr y.a).w)) (s := s3) (by rw [vl]; omega) (show sh _ < _ by omega) nofun
  have md : sh (x.h.arr y.a).w % 64 = sh (x.h.arr y.a).w := Nat.mod_eq_of_lt (by omega)
  have lv : Opd.val s3 (.lit (sh (x.h.arr y.a).w)) = sh (x.h.arr y.a).w := rfl
  simp only [vl, lv, Alu.eval, Alu.leak, md, loud, if_true, shl_sh, Nat.mod_eq_of_lt (show ra.len * nb (x.h.arr y.a).w < 2 ^ 64 by omega)] at e4
  have k4 : Same (n2 + 1) s3 (s3.set (n2 + 1) (ra.len * nb (x.h.arr y.a).w)) := .set (Nat.le_refl _)
  have r4 := r3.same k4 (by omega)
  have z3 := z2.same k4
  have rv := z3.reveal
  rw [z1] at rv
  have e5 := exec_out (enter := run G.E dep) (fp := d.fp) (frame := x.frame) (args := [.var 0, .var n2, .var (n2 + 1), .lit (nb (x.h.arr y.a).w)])
    (s := s3.set (n2 + 1) (ra.len * nb (x.h.arr y.a).w)) (hk.outs rfl 2 (by simp))
  simp only [List.map_cons, List.map_nil, Opd.val, r4.io.1, var_set_same, k4.var n2 (by omega), p3] at e5
  rw [out_reveal ⟨hG.size.2.2, by omega, by omega, by omega⟩ (z1 ▸ z3.1) (Nat.mul_mod_left ..), rv, ← hr.dyn.2.1] at e5
  have dn := d3.trans k2.done
  refine fin (F := fun u v k => do
    (copied (sh (x.h.arr y.a).w) a b n2).2 u.1 v.1 u.2; K.put [sh (x.h.arr y.a).w]
    K.put [d.io, u.1, u.2 <<< sh (x.h.arr y.a).w, nb (x.h.arr y.a).w]; let _ ← K.get; pure k) rfl ?_
  refine Follows.after (t0 := []) e3 (noLeak_leaks _) ⟨fr, w3, fun y p => v3 y (Nat.lt_of_lt_of_le p.1 l)⟩ (fun κ => d3 ▸ tn _)
    (g := fun k κ => .put [sh (x.h.arr y.a).w] (.put [d.io, (spot x d ra).1, ra.len <<< sh (x.h.arr y.a).w, nb (x.h.arr y.a).w]
      (K.get fun _ => κ k))) ?_
  refine .last (exec_seq e4 e5) rfl dn r4 (.of_same k4 (by omega)) fun κ => ?_
  rw [dn, shl_sh]
  exact ((Turns.get_mark (by exact fun _ => nofun) (.refl _)).put _).put _
theorem claim_commit (hG : G.Ok) (y z : Slice) (c : Nat) : Claim G (.commit y z c) := by
  intro x n code f h hk dep d bl ρ m s t r hf hr hs hg
  simp only [lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨_, gd, p, a, n1, f1, h1, q, b, n2, f2, h2, u, hu, v, hv, rfl, rfl⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := guard_some gd
  simp only [bytesArr, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at g1 g2
  obtain ⟨ra, rb, t1, t2, x1, x2, hl, hg⟩ := hg
  obtain ⟨l, ea, -, s2, k2, a1, b1, a2, b2, fin⟩ := two_slices (enter := run G.E dep) hG hr hk (fun _ h => h) h1 h2 x1 x2
  rw [g1.1, g1.2] at a2
  rw [g2.1] at b2
  have r2 := hr.same k2 (Nat.le_refl _)
  obtain ⟨u3, s3, e3, m3, fr, w3, d3, v3, -, mv, tn⟩ := copied_sound (enter := run G.E dep) (frame := x.frame) hG r2.mem a2 b2 hl a1 b1
  have r3 := r2.copied l m3 v3 mv
  obtain ⟨u1, -, u2, -⟩ := r3.arr _ u hu
  obtain ⟨v1, -, v2, -⟩ := r3.arr _ v hv
  rw [g1.1] at u2
  rw [g3] at v2
  obtain ⟨y1, y2, -⟩ := m3.holds u2
  obtain ⟨z1, z2, -⟩ := m3.holds v2
  have tu := y2.end_lt (m3.ends hG)
  have tv := z2.end_lt (m3.ends hG)
  rw [y1, show nb .u8 = 1 from rfl] at tu
  rw [z1, show nb .u8 = 1 from rfl] at tv
  have e4 := ptr_sound (E := G.E) (enter := run G.E dep) (frame := x.frame) (n := n2) u1 (by omega)
  have k4 : Same n2 s3 _ := Same.set (v := d.ad.getD y.a 0) (Nat.le_refl n2)
  have e5 := ptr_sound (E := G.E) (enter := run G.E dep) (frame := x.frame) (n := n2 + 1) (v1.same k4 l) (by omega)
  have k5 := k4.trans (Same.set (n := n2 + 1) (v := d.ad.getD c 0) (Nat.le_refl _)) (by omega)
  have r5 := r3.same k5 l
  have y3 := (y2.same k5).bytes
  have z3 := (z2.same k5).bytes
  rw [y1] at y3
  rw [z1] at z3
  have dn := k5.done.trans (d3.trans k2.done)
  have e6 := exec_out (enter := run G.E dep) (fp := d.fp) (frame := x.frame) (args := [.var 0, .var n2, u.len, .var (n2 + 1), v.len])
    (s := (s3.set n2 (d.ad.getD y.a 0)).set (n2 + 1) (d.ad.getD c 0)) (hk.outs rfl 1 (by simp))
  simp only [List.map_cons, List.map_nil, (u1.same k5 l).len, (v1.same k5 l).len] at e6
  simp only [Opd.val, r5.io.1, var_set_same, var_set_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n2))] at e6
  rw [out_commit ⟨hG.size.2.2, by omega, by omega, by omega, by omega⟩ y3 z3, dn, ← hr.lens g0 _ g4, ← hr.lens g0 _ g5, ← hr.dyn.2.1] at e6
  have pre : ∀ {t r}, Follows G x n dep d bl ρ (.call 1 [.var 0, .var n2, u.len, .var (n2 + 1), v.len] none) (fun k => do
        K.put [d.io, d.ad.getD y.a 0, d.lens.getD y.a 0, d.ad.getD c 0, d.lens.getD c 0]
        if d.durable k then do let _ ← K.get; pure (k + 1) else do K.put []; fun _ => .done)
      ((s3.set n2 (d.ad.getD y.a 0)).set (n2 + 1) (d.ad.getD c 0)) t r → _ := fun h =>
    fin (F := fun u v k => do
        (copied 0 a b n2).2 u.1 v.1 u.2
        K.put [d.io, d.ad.getD y.a 0, d.lens.getD y.a 0, d.ad.getD c 0, d.lens.getD c 0]
        if d.durable k then do let _ ← K.get; pure (k + 1) else do K.put []; fun _ => .done) rfl
      (Follows.after (t0 := []) e3 (noLeak_leaks _) ⟨fr, w3, fun y p => v3 y (Nat.lt_of_lt_of_le p.1 l)⟩ (fun κ => d3 ▸ tn _)
      (Follows.plain (u0 := []) (t0 := []) e4 rfl k4 l (fun _ => .refl _) (Follows.plain (u0 := []) (t0 := []) e5 rfl (.set (Nat.le_refl _)) (by omega)
        (fun _ => .refl _) h)))
  by_cases du : G.E.durable s.done = true
  · rw [if_pos du] at hg e6
    obtain ⟨rfl, rfl⟩ := hg
    refine pre (.last e6 (ea ▸ rfl) rfl (r5.update ⟨r5.mem.size, r5.mem.read, r5.mem.span, r5.mem.safe, r5.mem.fixed, r5.mem.len, r5.mem.blk,
      r5.mem.apart⟩ (fun _ _ => rfl) rfl r5.vars) ⟨fun _ _ _ => rfl, rfl, fun _ _ => rfl⟩ fun κ => ?_)
    simp only [dn, hr.dyn.2.2, du, if_true]
    rw [ea]
    exact (Turns.get_mark (by exact fun _ => nofun) (.refl _)).put _
  · rw [if_neg du] at hg e6
    obtain ⟨rfl, rfl⟩ := hg
    refine (pre (t := []) (r := none) ⟨_, true, _, e6, rfl, rfl, g0, fun κ => ?_⟩).cast (by simp)
    simp only [dn, hr.dyn.2.2, du]
    exact Turns.put _ (Turns.put_one _ _)

end Small
