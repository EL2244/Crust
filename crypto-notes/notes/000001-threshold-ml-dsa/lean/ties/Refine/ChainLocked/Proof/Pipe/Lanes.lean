import Refine.ChainLocked.Proof.Pieces.Head
/-! # wire.rs: the queues of the pipe, and the calls that do not send -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet (max_eq be_length u32_to_be u64_to_be)
open Refine.Freshet.Spec (be numberAt)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps prepare
open alloc.collections.vec_deque (VecDeque)

abbrev Queue := VecDeque (wire.Head × bytes.bytes.Bytes × Usize) Global
instance : Inhabited Queue := ⟨⟨[]⟩⟩
def laneOf (q : Queue) (t : Option U64) : Lane := ⟨q.items.map waitingOf, t.map (·.val)⟩
def lanesOf (o : List Queue) (r : List (Option U64)) : List Lane := List.zipWith laneOf o r
theorem pipe_eq (p : wire.Pipe) : pipeOf p = ⟨lanesOf p.out.val p.refused.val, p.credit.val, p.pumped.val, p.next.val⟩ := by
  simp only [pipeOf, lanesOf, List.zip, List.map_zipWith]; rfl
variable {o : List Queue} {r : List (Option U64)} {i : ℕ}
theorem lanes_length (h : r.length = o.length) : (lanesOf o r).length = o.length := by simp [lanesOf, h]
theorem lanes_get (h : r.length = o.length) (hi : i < o.length) : (lanesOf o r)[i]! = laneOf o[i]! r[i]! := by
  rw [getElem!_pos _ i (by rw [lanes_length h]; exact hi), getElem!_pos o i hi, getElem!_pos r i (h ▸ hi)]
  simp [lanesOf]
theorem lanes_set (q : Queue) (t : Option U64) : lanesOf (o.set i q) (r.set i t) = (lanesOf o r).set i (laneOf q t) := by
  refine List.ext_getElem (by simp [lanesOf]) fun k h1 h2 => ?_
  simp only [lanesOf, List.getElem_zipWith, List.getElem_set]
  split <;> rfl
theorem set_same {α} [Inhabited α] (l : List α) (i : ℕ) : l.set i l[i]! = l := by
  by_cases h : i < l.length
  · rw [getElem!_pos l i h, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)
theorem mem_get {α} [Inhabited α] {l : List α} (h : i < l.length) : l[i]! ∈ l := by rw [getElem!_pos l i h]; exact List.getElem_mem h
/-- Each message of the queue is short, and its next piece lies inside it. -/
def QueueGood (q : Queue) : Prop := ∀ w ∈ q.items, Small w.2.1.val ∧ (w.2.2.val < w.2.1.val.length ∨ w.2.2.val = 0)
theorem good_set {p z : wire.Pipe} (h : PipeGood p) {q : Queue} {t : Option U64} (hq : QueueGood q) (ht : ∀ x ∈ t, x.val < 2 ^ 63)
    (e1 : z.out.val = p.out.val.set i q) (e2 : z.refused.val = p.refused.val.set i t) : PipeGood z :=
  ⟨by simp [e1, e2, h.lanes], fun x hx => (List.mem_or_eq_of_mem_set (e2 ▸ hx)).elim (h.times x) fun e => ht x e.symm,
    fun x hx => (List.mem_or_eq_of_mem_set (e1 ▸ hx)).elim (h.places x) fun e => e ▸ hq⟩

theorem pipe_put_spec (hw : Wide) (p : wire.Pipe) (hp : PipeGood p) (i : Usize) (h : wire.Head) (body : Slice U8) (hi : i.val < 2 ^ 32)
    (hb : Small body.val) : p.put i h body ⦃ q => pipeOf q = (pipeOf p).put i.val (headOf h) (bytesOf body) ∧ PipeGood q ⦄ := by
  have w := max_eq hw
  let k := i.val + 1 - p.out.val.length
  have grown : wire.Pipe.put_loop p i ⦃ y => y.1.val = p.out.val ++ .replicate k default ∧ y.2.1 = p.credit ∧ y.2.2.1 = p.pumped ∧
      y.2.2.2.1 = p.next ∧ y.2.2.2.2.val = p.refused.val ++ .replicate k none ⦄ := by
    unfold wire.Pipe.put_loop
    refine loop.spec_decr_nat (fun z => i.val + 1 - z.out.val.length) (fun z => ∃ j ≤ k, z.out.val = p.out.val ++ .replicate j default ∧
      z.credit = p.credit ∧ z.pumped = p.pumped ∧ z.next = p.next ∧ z.refused.val = p.refused.val ++ .replicate j none) _ _ _ ?_
      ⟨0, by simp⟩
    rintro z ⟨j, hj, e1, e2, e3, e4, e5⟩
    have l1 := congrArg List.length e1
    have l5 := congrArg List.length e5
    have := hp.lanes
    simp only [List.length_append, List.length_replicate] at l1 l5
    unfold wire.Pipe.put_loop.body
    dsimp only
    split
    · have : z.out.val.length ≤ i.val := by scalar_tac
      step as ⟨vd, hvd⟩
      step as ⟨v, hv⟩
      step as ⟨v1, hv1⟩
      have : vd = default := by cases vd; exact congrArg _ hvd
      refine ⟨⟨j + 1, by omega, by rw [hv, e1, this, List.replicate_succ', List.append_assoc], e2, e3, e4,
        by rw [hv1, e5, List.replicate_succ', List.append_assoc]⟩, ?_⟩
      simp only [hv, List.length_append, List.length_singleton]; omega
    · have : i.val < z.out.val.length := by scalar_tac
      obtain rfl : j = k := by omega
      exact (spec_ok _).2 ⟨e1, e2, e3, e4, e5⟩
  unfold wire.Pipe.put
  step with grown as ⟨v, c, pm, nx, rf, e1, e2, e3, e4, e5⟩
  have lv : i.val < v.val.length := by rw [e1, List.length_append, List.length_replicate]; omega
  have g : PipeGood ⟨v, c, pm, nx, rf⟩ := ⟨by simp [e1, e5, hp.lanes], fun t ht => hp.times t (by simpa [e5] using ht), fun q hq => by
    rcases List.mem_append.1 (e1 ▸ hq) with a | a
    · exact hp.places q a
    · rw [List.eq_of_mem_replicate a]; intro w hw; cases hw⟩
  step as ⟨vd, back, hvd, hback⟩
  rw [← getElem!_pos v.val i.val lv] at hvd
  step as ⟨vd1, h1⟩
  have el : lanesOf v.val rf.val = lanesOf p.out.val p.refused.val ++
      .replicate (i.val + 1 - (lanesOf p.out.val p.refused.val).length) default := by
    rw [e1, e5, lanes_length hp.lanes, lanesOf, List.zipWith_append hp.lanes.symm, List.zipWith_replicate, Nat.min_self]; rfl
  have es : (back vd1).val = v.val.set i.val vd1 := by rw [hback]; simp
  refine ⟨?_, good_set g (i := i.val) (q := vd1) (t := rf.val[i.val]!) (fun w hw => ?_)
    (fun x hx => g.times x (hx ▸ mem_get (g.lanes ▸ lv))) es (set_same _ _).symm⟩
  · rw [pipe_eq, pipe_eq, Pipe.put]
    dsimp only
    rw [← el, lanes_get (o := v.val) g.lanes lv, es, e2, e3, e4, ← set_same rf.val i.val, lanes_set, set_same, ← hvd]
    simp [laneOf, h1, waitingOf]
  · rcases List.mem_append.1 (h1 ▸ hw) with a | a
    · exact g.places vd (hvd ▸ mem_get lv) w a
    · rw [List.mem_singleton.1 a]; exact ⟨hb, .inr rfl⟩

theorem is_empty_spec (p : wire.Pipe) (hp : PipeGood p) : p.is_empty ⦃ b => b = true ↔ (pipeOf p).IsEmpty ⦄ := by
  unfold wire.Pipe.is_empty wire.Pipe.is_empty_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ∀ j < k, p.out.val[j]!.items = []) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e hI
    simp only [wire.Pipe.is_empty_loop.body, e, bind_tc_ok]
    split
    · step as ⟨q, hq⟩
      step as ⟨c, hc⟩
      refine ⟨_, rfl, ?_⟩
      rw [hc, List.isEmpty_iff, hq, Nat.forall_lt_succ_right, and_iff_right (hI.1 ‹_›)]
    · exact (spec_ok _).2 ⟨_, rfl, ⟨fun c => absurd c (by simp), fun c => absurd (hI.2 fun j hj => c j (by omega)) ‹_›⟩⟩
  · intro it it' b e hI
    simp only [wire.Pipe.is_empty_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hI.trans ?_⟩
    rw [pipe_eq, Pipe.IsEmpty, List.forall_mem_iff_forall_getElem]
    dsimp only
    refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
    · have hj' : j < p.out.val.length := lanes_length hp.lanes ▸ hj
      rw [← getElem!_pos _ j hj, lanes_get hp.lanes hj', laneOf, h j (by simpa using hj')]; rfl
    · have hj' : j < p.out.val.length := by simpa using hj
      have := h j (by rw [lanes_length hp.lanes]; exact hj')
      rw [← getElem!_pos _ j, lanes_get hp.lanes hj'] at this
      simpa [laneOf] using this

/-- The bytes that wait in a queue. -/
def rest (q : Queue) : ℕ := (q.items.map fun w => w.2.1.val.length - w.2.2.val).sum
theorem sum_take_le (l : List ℕ) (k : ℕ) : (l.take k).sum ≤ l.sum := (List.take_sublist k l).sum_le_sum (by simp)
theorem waiting_spec (hw : Wide) (q : Queue) (hq : QueueGood q) (hl : q.items.length < 2 ^ 60) (hr : rest q < 2 ^ 60) :
    wire.waiting q ⦃ r => r.val = rest q ⦄ := by
  have w := max_eq hw
  unfold wire.waiting wire.waiting_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (b : Usize) => b.val = ((q.items.map fun w => w.2.1.val.length - w.2.2.val).take k).sum) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e hI
    have hk' : k.val < q.items.length := hn ▸ hk
    have up := sum_take_le (q.items.map fun w => w.2.1.val.length - w.2.2.val) (k.val + 1)
    have g := (hq _ (List.getElem_mem hk')).2
    simp only [wire.waiting_loop.body, e, bind_tc_ok]
    rw [List.sum_take_succ _ _ (by simpa using hk'), List.getElem_map, ← hI] at up ⊢
    unfold rest at hr
    step as ⟨x1, x2, x3, hx⟩
    step as ⟨n1, h1⟩
    step as ⟨y1, y2, y3, hy⟩
    rw [← hx] at up g hy ⊢
    obtain ⟨-, -, rfl⟩ := Prod.mk.inj hy |>.imp_right Prod.mk.inj
    dsimp only at up g ⊢
    step as ⟨d, hd⟩
    step as ⟨s, hs⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' b e hI
    simp only [wire.waiting_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, hn, List.take_of_length_le (by simp)]; rfl⟩
theorem backlog_spec (hw : Wide) (p : wire.Pipe) (hp : PipeGood p) (hl : ∀ q ∈ p.out.val, q.items.length < 2 ^ 60)
    (hb : (pipeOf p).backlog < 2 ^ 60) : p.backlog ⦃ r => r.val = (pipeOf p).backlog ⦄ := by
  have w := max_eq hw
  have e0 : (pipeOf p).backlog = (p.out.val.map rest).sum := by
    rw [pipe_eq, Pipe.backlog]
    refine congrArg List.sum (List.ext_getElem (by simp [lanes_length hp.lanes]) fun k h1 h2 => ?_)
    simp [lanesOf, laneOf, rest, waitingOf, Function.comp_def]
  rw [e0] at hb ⊢
  unfold wire.Pipe.backlog wire.Pipe.backlog_loop
  refine index_loop _ (fun k (b : Usize) => b.val = ((p.out.val.map rest).take k).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e hI
    have hk' : k.val < p.out.val.length := by simpa using hk
    have up := sum_take_le (p.out.val.map rest) (k.val + 1)
    simp only [wire.Pipe.backlog_loop.body, e, bind_tc_ok]
    rw [List.sum_take_succ _ _ (by simpa using hk'), List.getElem_map, ← hI, ← getElem!_pos p.out.val k.val hk'] at up ⊢
    step as ⟨q, hq⟩
    rw [← hq] at up ⊢
    step with waiting_spec hw q (hp.places q (hq ▸ mem_get hk')) (hl q (hq ▸ mem_get hk')) (by omega) as ⟨n, hn⟩
    step as ⟨s, hs⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' b e hI
    simp only [wire.Pipe.backlog_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, List.take_of_length_le (by simp)]⟩

end Refine.ChainLocked
