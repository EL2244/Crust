import Refine.ChainLocked.Proof.Pipe.Lanes
/-! # wire.rs: the test of heads, one turn, and the round of turns -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet (max_eq be_length u32_to_be u64_to_be)
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps prepare
open alloc.collections.vec_deque (VecDeque)

theorem sift_spec (hw : Wide) {κ} (i : core.ops.function.Fn κ wire.Head Bool) (k : κ) (keep : Head → Bool)
    (hk : ∀ h, i.call k h = ok (keep (headOf h))) (q : Queue) (hl : q.items.length < 2 ^ 60) :
    wire.sift i q k ⦃ r => r.items = q.items.filter fun w => keep (headOf w.1) ⦄ := by
  have w := max_eq hw
  unfold wire.sift wire.sift_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun j (z : Queue) => z.items = q.items.drop j ++ (q.items.take j).filter fun w => keep (headOf w.1))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' z hj e hI
    have hj' : j.val < q.items.length := hn ▸ hj
    simp only [wire.sift_loop.body, e, bind_tc_ok]
    rw [List.drop_eq_getElem_cons hj'] at hI
    step as ⟨o, z1, ho, hz⟩
    rw [hI] at ho hz
    obtain rfl : o = some q.items[j.val] := ho
    rw [List.take_succ_eq_append_getElem hj', List.filter_append]
    generalize q.items[j.val] = x at *
    obtain ⟨x1, x2, x3⟩ := x
    simp only [hk, bind_tc_ok]
    change spec (if keep (headOf x1) = true then _ else _) _
    split
    · step as ⟨z2, h2⟩
      exact ⟨_, rfl, by simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' z e hI
    simp only [wire.sift_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, hn]; simp⟩
theorem retain_spec (hw : Wide) {κ} (i : core.ops.function.Fn κ wire.Head Bool) (k : κ) (keep : Head → Bool)
    (hk : ∀ h, i.call k h = ok (keep (headOf h))) (p : wire.Pipe) (hp : PipeGood p) (hl : ∀ q ∈ p.out.val, q.items.length < 2 ^ 60) :
    wire.Pipe.retain i p k ⦃ q => pipeOf q = (pipeOf p).retain keep ∧ PipeGood q ⦄ := by
  let f (l : Lane) : Lane := let q := l.queue.filter (keep ·.head); ⟨q, if q = [] then none else l.refused⟩
  let L := lanesOf p.out.val p.refused.val
  have hL : L.length = p.out.val.length := lanes_length hp.lanes
  have turns : wire.Pipe.retain_loop i ⟨0#usize, p.out.len⟩ p.out p.refused k ⦃ y =>
      lanesOf y.1.val y.2.val = L.map f ∧ PipeGood { p with out := y.1, refused := y.2 } ⦄ := by
    unfold wire.Pipe.retain_loop
    refine index_loop _ (fun j (y : alloc.vec.Vec Queue × alloc.vec.Vec (Option U64)) =>
      lanesOf y.1.val y.2.val = (L.take j).map f ++ L.drop j ∧ PipeGood { p with out := y.1, refused := y.2 } ∧
        y.1.val.length = p.out.val.length ∧ ∀ m, j ≤ m → y.1.val[m]! = p.out.val[m]! ∧ y.2.val[m]! = p.refused.val[m]!)
      _ _ _ _ (by simp) ⟨by simp [L], hp, rfl, fun _ _ => ⟨rfl, rfl⟩⟩ ?_ ?_
    · rintro j it it' ⟨v, r⟩ hj e ⟨h1, g, h2, h3⟩
      have hj' : j.val < p.out.val.length := by simpa using hj
      have lr : r.val.length = v.val.length := g.lanes
      dsimp only at h1 h2 h3
      obtain ⟨a1, a2⟩ := h3 j.val le_rfl
      simp only [wire.Pipe.retain_loop.body, e, bind_tc_ok]
      step as ⟨vd, back, hvd, hback⟩
      rw [← getElem!_pos v.val j.val (by omega), a1] at hvd
      step with sift_spec hw i k keep hk vd (hl vd (hvd ▸ mem_get hj')) as ⟨q, hq⟩
      have es : (back q).val = v.val.set j.val q := by rw [hback]; simp
      step as ⟨q', hq'⟩
      obtain rfl : q' = q := by rw [hq', es]; simp [show j.val < v.val.length by omega]
      step as ⟨b, hb⟩
      have gq : QueueGood q' := fun w hw => hp.places vd (hvd ▸ mem_get hj') w (List.mem_of_mem_filter (hq ▸ hw))
      have eq : (q'.items.map waitingOf) = (L[j.val]!).queue.filter (keep ·.head) := by
        rw [lanes_get hp.lanes hj', laneOf, hq, ← hvd, List.filter_map]; rfl
      have next : ∀ t, laneOf q' t = f L[j.val]! → ((L.take j.val).map f ++ L.drop j.val).set j.val (laneOf q' t) =
          (L.take (j.val + 1)).map f ++ L.drop (j.val + 1) := fun t ht => by
        have hj : j.val < L.length := by omega
        rw [ht, List.set_append_right _ _ (by simp), List.take_succ_eq_append_getElem hj, List.drop_eq_getElem_cons hj,
          getElem!_pos L _ hj]
        simp only [List.length_map, List.length_take, Nat.min_eq_left hj.le, Nat.sub_self, List.set_cons_zero, List.map_append,
          List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
      have rest : ∀ (t : Option U64) m, j.val + 1 ≤ m →
          (v.val.set j.val q')[m]! = p.out.val[m]! ∧ (r.val.set j.val t)[m]! = p.refused.val[m]! := fun t m hm => by
        rw [← (h3 m (by omega)).1, ← (h3 m (by omega)).2]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show j.val ≠ m by omega)]
      split
      · have z : q'.items = [] := by simpa [hb] using ‹b = true›
        step as ⟨_, back1, _, hb1⟩
        have e1 : (back1 none).val = r.val.set j.val none := by rw [hb1]; simp
        refine ⟨_, rfl, ?_, good_set g gq (by simp) es e1, by simp [es, h2], ?_⟩
        · rw [es, e1, lanes_set, h1, next]
          simp only [f, ← eq, laneOf, z]; rfl
        · dsimp only; rw [es, e1]; exact rest _
      · have z : q'.items ≠ [] := by simpa [hb] using ‹¬ b = true›
        have e1 := (set_same r.val j.val).symm
        refine (spec_ok _).2 ⟨_, rfl, ?_, good_set g gq (fun x hx => g.times x (hx ▸ mem_get (l := r.val) (by omega))) es e1, by simp [es, h2], ?_⟩
        · dsimp only
          rw [es, e1, lanes_set, h1, next]
          simp only [f, ← eq]
          rw [if_neg (by simpa using z), lanes_get hp.lanes hj', a2]; rfl
        · dsimp only; rw [es, e1]; exact rest _
    · rintro it it' ⟨v, r⟩ e ⟨h1, g, -⟩
      simp only [wire.Pipe.retain_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [← hL] using h1, g⟩
  unfold wire.Pipe.retain
  step with turns as ⟨v, r, h1, g⟩
  exact ⟨by rw [pipe_eq, pipe_eq, h1]; rfl, g⟩

variable {σ : Type} (send : Pipe.Net σ) (now wait : ℕ)
theorem piece_pos (h : Head) (body : Bytes) (a : ℕ) : 0 < (h.piece body a).length := by simp [Head.piece]
/-- A turn keeps the number of queues and the place of the round. Only a piece that leaves is paid. -/
theorem turn_facts (p : Pipe) (s : σ) (i : ℕ) : let y := p.turn send now wait s i
    y.2.1.lanes.length = p.lanes.length ∧ y.2.1.next = p.next ∧ y.2.1.pumped = p.pumped ∧ y.2.1.credit ≤ p.credit ∧
      (y.1 = some true → y.2.1.credit < p.credit) ∧ (y.1 = none → y.2 = (p, s)) := by
  unfold Pipe.turn
  split
  · simp
  · rename_i w rest _
    have := piece_pos w.head w.body w.place
    dsimp only
    split
    · simp
    · cases (send s i (w.head.piece w.body w.place)).1 <;> simp; omega
theorem refuse_spec (p : wire.Pipe) (hp : PipeGood p) (i : Usize) (now wait : U64) (hi : i.val < p.out.val.length)
    (hn : now.val < 2 ^ 63) (hwt : wait.val < 2 ^ 63) : p.refuse i now wait ⦃ q => PipeGood q ∧
      let first := (p.refused.val[i.val]!.map (·.val)).getD now.val
      pipeOf q = { pipeOf p with lanes := (lanesOf p.out.val p.refused.val).set i.val (if first + wait.val < now.val then ⟨[], none⟩
        else ⟨p.out.val[i.val]!.items.map waitingOf, some first⟩) } ⦄ := by
  have lr := hp.lanes
  unfold wire.Pipe.refuse
  step as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  have e0 : (core.option.Option.unwrap_or t now).val = (t.map (·.val)).getD now.val := by cases t <;> rfl
  have b0 : (core.option.Option.unwrap_or t now).val < 2 ^ 63 := by
    cases t with
    | none => exact hn
    | some x => exact hp.times x (ht ▸ mem_get (by omega))
  generalize core.option.Option.unwrap_or t now = first at e0 b0
  rw [← ht, ← e0]
  step as ⟨_, back, _, hback⟩
  have eb : (back (some first)).val = p.refused.val.set i.val (some first) := by rw [hback]; simp
  step as ⟨u, hu⟩
  split
  · rw [if_pos (by scalar_tac)]
    step as ⟨_, back1, _, hb1⟩
    step as ⟨q, hq1⟩
    step as ⟨_, back2, _, hb2⟩
    have e1 : (back1 q).val = p.out.val.set i.val q := by rw [hb1]; simp
    have e2 : (back2 none).val = p.refused.val.set i.val none := by rw [hb2]; simp [eb]
    refine ⟨good_set hp (fun y hy => by rw [hq1] at hy; cases hy) (by simp) e1 e2, ?_⟩
    rw [pipe_eq, e1, e2, lanes_set, laneOf, hq1]; rfl
  · rw [if_neg (by scalar_tac)]
    have e1 := (set_same p.out.val i.val).symm
    refine (spec_ok _).2 ⟨good_set hp (hp.places _ (mem_get hi)) (fun x hx => Option.some.inj hx ▸ b0) e1 eb, ?_⟩
    rw [pipe_eq]
    dsimp only
    rw [eb, e1, lanes_set, set_same]; rfl
theorem sent_spec (hw : Wide) (p : wire.Pipe) (hp : PipeGood p) (i : Usize) (n : U64) (hi : i.val < p.out.val.length)
    (hn : n.val ≤ p.credit.val) {h body a rest} (hq : p.out.val[i.val]!.items = (h, body, a) :: rest) :
    p.sent i n ⦃ q => PipeGood q ∧ pipeOf q = { pipeOf p with
      lanes := (lanesOf p.out.val p.refused.val).set i.val ⟨if a.val + 32768 < (bytesOf body).length then
        ⟨headOf h, bytesOf body, a.val + 32768⟩ :: rest.map waitingOf else rest.map waitingOf, none⟩
      credit := p.credit.val - n.val } ⦄ := by
  have w := max_eq hw
  have lr := hp.lanes
  have gq := hp.places _ (mem_get hi)
  obtain ⟨g1, g2⟩ := gq (h, body, a) (hq ▸ List.mem_cons_self)
  have grest : ∀ y ∈ rest, Small y.2.1.val ∧ (y.2.2.val < y.2.1.val.length ∨ y.2.2.val = 0) := fun y hy =>
    gq y (hq ▸ List.mem_cons_of_mem _ hy)
  have g3 : body.val.length < 2 ^ 60 := g1
  dsimp only at g2
  unfold wire.Pipe.sent
  step as ⟨c, hc, _⟩
  step as ⟨_, back, _, hback⟩
  have eb : (back none).val = p.refused.val.set i.val none := by rw [hback]; simp
  step as ⟨vd, back1, hvd, hb1⟩
  rw [← getElem!_pos p.out.val i.val hi] at hvd
  step as ⟨o1, q, ho1, hq1⟩
  rw [hvd, hq] at ho1 hq1
  replace hq1 : q.items = rest := hq1
  have e1 : (back1 q).val = p.out.val.set i.val q := by rw [hb1]; simp
  simp only [ho1, List.head?_cons, piece_eq, bind_tc_ok]
  step as ⟨a1, ha1⟩
  step as ⟨m, hm⟩
  split
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]
    step as ⟨q', back2, hq', hb2⟩
    obtain rfl : q' = q := by rw [hq']; simp [e1]
    step as ⟨a2, ha2⟩
    step as ⟨q2, hq2⟩
    have e2 : (back2 q2).val = p.out.val.set i.val q2 := by rw [hb2]; simp [e1]
    refine ⟨good_set hp (fun y hy => ?_) (by simp) e2 eb, ?_⟩
    · have lt : a1.val < m.val := ‹a1 < m›
      rcases List.mem_cons.1 (hq2 ▸ hy) with rfl | hy
      · exact ⟨g1, .inl (show a2.val < body.val.length by omega)⟩
      · exact grest y (hq1 ▸ hy)
    · rw [pipe_eq, e2, eb, lanes_set, laneOf, hq2, hq1, hc]; simp [waitingOf, ha2, pipeOf]
  · rw [if_neg (by rw [bytes_length]; scalar_tac)]
    refine (spec_ok _).2 ⟨good_set hp (fun y hy => grest y (hq1 ▸ hy)) (by simp) e1 eb, ?_⟩
    rw [pipe_eq]
    dsimp only
    rw [e1, eb, lanes_set, laneOf, hq1, hc]; rfl
theorem turn_spec (hw : Wide) (inst : core.ops.function.FnMut σ (Usize × alloc.vec.Vec U8) Bool)
    (hs : ∀ s x, x.2.val.length ≤ 32795 → inst.call_mut s x = ok (send s x.1.val (ownedOf x.2))) (p : wire.Pipe)
    (hp : PipeGood p) (i : Usize) (now wait : U64)
    (s : σ) (hi : i.val < p.out.val.length) (hn : now.val < 2 ^ 63) (hwt : wait.val < 2 ^ 63) :
    wire.Pipe.turn inst p i now wait s ⦃ r q t =>
      (r, pipeOf q, t) = (pipeOf p).turn send now.val wait.val s i.val ∧ PipeGood q ⦄ := by
  have w := max_eq hw
  have lr := hp.lanes
  have gq := hp.places _ (mem_get hi)
  rw [pipe_eq p, Pipe.turn]
  dsimp only
  rw [lanes_get lr hi, laneOf]
  unfold wire.Pipe.turn wire.Pipe.piece
  step as ⟨vd, hvd⟩
  step as ⟨o, ho⟩
  rw [← hvd] at gq ⊢
  cases hq : vd.items with
  | nil =>
    simp only [ho, hq, List.head?_nil, branch_none, bind_tc_ok, from_residual_eq]
    exact (spec_ok _).2 ⟨by rw [pipe_eq]; rfl, hp⟩
  | cons x rest =>
    obtain ⟨h, body, a⟩ := x
    obtain ⟨g1, g2⟩ := gq (h, body, a) (hq ▸ List.mem_cons_self)
    dsimp only at g1 g2
    simp only [ho, hq, List.head?_cons, branch_some, bind_tc_ok, List.map_cons, waitingOf,
      bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref]
    step with piece_spec hw h body a g1 (by omega) as ⟨v, hv⟩
    have short : v.val.length ≤ 32795 := by
      rw [← bytes_length, show bytes v.val = _ from hv, piece_length _ (by simp [headOf])]; omega
    rw [← hv]
    simp only [lift, bind_tc_ok, hs s (i, v) short]
    have lv : (UScalar.cast .U64 v.len).val = (ownedOf v).length := by rw [usize_cast_u64, bytes_length]; simp
    generalize UScalar.cast .U64 v.len = n at lv
    rw [← lv]
    split
    · rw [if_pos (by scalar_tac)]
      exact spec_bind (Refine.Nilas.wipe_vec _ (fun _ => ⟨_, rfl⟩) v) fun _ _ => (spec_ok _).2 ⟨by rw [pipe_eq], hp⟩
    rw [if_neg (by scalar_tac)]
    generalize send s i.val (ownedOf v) = y
    obtain ⟨left, s'⟩ := y
    change spec (if left = true then _ else _) _
    cases left
    · simp only [Bool.false_eq_true, if_false]
      step with refuse_spec p hp i now wait hi hn hwt as ⟨q, g, e⟩
      rw [e, ← hvd, hq]
      exact ⟨rfl, g⟩
    · simp only [if_true]
      step with sent_spec hw p hp i n hi (by scalar_tac) (hvd ▸ hq) as ⟨q, g, e⟩
      rw [e]
      exact ⟨rfl, g⟩

end Refine.ChainLocked
