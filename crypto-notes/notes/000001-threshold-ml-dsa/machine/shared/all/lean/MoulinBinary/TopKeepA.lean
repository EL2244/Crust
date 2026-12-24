import MoulinBinary.KeepOut
import Small.TopMain
/-! What the checks give for an entry that keeps its store. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {D : Data} {keeps : List (Nat × EntryInfo)} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source}
/-- c is an ideal call of the entry p, whose commits succeed. -/
structure OfKeep (D : Data) (keeps : List (Nat × EntryInfo)) (p : Proc) (c : Call) : Prop where
  T : c.T = D.T
  I : c.I = D.image
  head : c.head = p.head
  entry : (c.entry, c.work) = ((D.keep keeps p.head).map fun g => (g.2.1, g.1.w + g.1.w')).getD (0, 0)
  durable : c.durable = fun _ => true
theorem kept_of (hS : S.Ok) (h : D.Ok vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) (hk : D.keepOk keeps p = true) {c : Call} {s0 : State} {ins}
    (hR : c.Ready s0 ins) (hT : c.T = D.T) (hI : c.I = D.image) (hh : c.head = p.head) {g : EntryInfo} {a : Nat} {L : Ops} {i : Info}
    (hg : D.keep keeps p.head = some (g, a, L)) (hi : D.tbl (key p.head.name) = some i) (he : c.entry = a ∧ c.work = g.w + g.w')
    (h6 : c.lens.length = 6) :
    KeepEntryInfo c s0.mem g.w g.w' i L ∧ c.args.length - c.T.args.length = onStack D.T p.head ∧ i.cost ≤ 2 ^ 1000 := by
  have z := h.entryInfos _ hp
  unfold Data.entryInfoOk at z
  simp only [hi] at z
  split at z
  case h_2 => cases z
  rename_i e0 _
  cases e0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at z
  obtain ⟨⟨⟨⟨⟨⟨-, z8⟩, z9⟩, z10⟩, z11⟩, z12⟩, z13⟩ := z
  simp only [Data.keepOk, hi, hg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at hk
  obtain ⟨⟨⟨⟨z1, z2⟩, z5⟩, z6⟩, z7⟩ := hk
  have ops : D.ops g.part g.count = some (a, L) := by
    simp only [Data.keep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨_, -, _, e, k⟩ := hg
    cases k; exact e
  have ar : (13 ≤ c.args.length ∧ c.args.length ≤ 14 ∧
      c.args.take 6 = [c.P.io, c.P.work, c.P.arr.getD 0 0, c.lens.getD 0 0, c.P.arr.getD 1 0, c.lens.getD 1 0]) ∧
      c.args.length = 2 + (p.head.params.map fun p => if p.size.isSome then 1 else 2).sum := by
    have s := (hS.entry _ hp).2.2.2
    have l5 : p.head.params.length = 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at s
      rcases s with s | s <;> simpa using congrArg List.length s
    unfold Call.args
    rw [hh]
    match c.P.arr, hR.lens.2.1, c.lens, h6, p.head.params, l5, s with
    | [_, _, _, _, _, _], _, [_, _, _, _, _, _], _, [_, _, _, _, _, _], _, s =>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, and_true] at s
      rcases s with ⟨s0, s1, s2, s3, s4, s5⟩ | ⟨s0, s1, s2, s3, s4, s5⟩ <;> simp [s0, s1, s2, s3, s4, s5]
  have pl : i.at_ ≤ c.I.bytes.length := by
    have f1 := (h.fns _ (List.mem_append_left _ hp)).1
    unfold Data.fnOk at f1
    split at f1
    · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at f1
      obtain ⟨⟨_, k1⟩, -⟩ := f1
      obtain ⟨i', k2, -, _, _, _, -, k3, -⟩ := checked_of k1
      rw [hi] at k2; cases k2
      rw [hI]; omega
    · simp [(hS.entry _ hp).1] at f1
  refine ⟨⟨hT ▸ h.two, ?_, he.1 ▸ chain_of hR hT hI h.two ops z2, pl, ar.1, ⟨he.2, z6, z7, z8, z5⟩, ?_⟩, ?_, z10⟩
  · rw [ar.2, he.1, hT, hI]; exact z1
  · rw [hT, hI]; exact ⟨z9, z11, z12, z13⟩
  · rw [ar.2, hT]; rfl

theorem walks_kept (hW : Walks) (h : D.Ok vec S) {p : Proc} {c : Call} (hc : OfKeep D keeps p c) {s0 : State} {ins} (hR : c.Ready s0 ins)
    (O : Oracle) {N F : Next} (hN : Covers c N) (hC : Calls c N F (D.failed c.P.code))
    (hH : ∀ f a d k i, D.hook f = some (a, d, k) → D.tbl f = some i → ∀ vs fp s r, hook (c.env O (D.callee vec S)) d k vs s = some r →
      Runs c N F s0.mem i (fun _ => hookLeak c.P.code a) true vs fp s r.1 r.2.1 none r.2.2) :
    ∀ d f q i vs fp s t b s', D.callee vec S f = some (.proc q) → D.tbl f = some i → vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O (D.callee vec S)) d q fp s = some (t, b, s') →
      Runs c N F s0.mem i (leaks c.T c.P.code (D.frags vec S) (D.outs c.P) d f) false vs fp s t b (some (q.res.val s')) s' := by
  have two : Two c.T := hc.T ▸ h.two
  refine hW c N F O _ D.tbl _ _ s0 ins hR (hc.I ▸ unpack_lt _) two.ok hN (fun f q e => ?_) (fun f k e => ?_) fun f d k e => ?_
  · have e' := e
    unfold Data.callee at e'
    split at e'; · cases e'
    split at e'; · cases e'
    obtain ⟨q', a, b⟩ := Option.map_eq_some_iff.1 e'
    cases b
    have m : ∃ x ∈ S.E ++ S.L, x.1 = f := by
      unfold Data.fn Data.proc at a
      split at a
      · rename_i x e; obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e; exact ⟨(f, x), by simp [e], rfl⟩
      · obtain ⟨x, e, -⟩ := Option.bind_eq_some_iff.1 a
        obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 e; exact ⟨(f, x), by simp [e], rfl⟩
    obtain ⟨x, hx, rfl⟩ := m
    have k := (h.fns x hx).1
    simp only [Data.fnOk, a, Bool.and_eq_true, Option.isSome_iff_exists] at k
    obtain ⟨⟨g, k1⟩, k2⟩ := k
    obtain ⟨i, k3, -, k4⟩ := checked_of k1
    rw [k3] at k2
    exact ⟨i, g, k3, by simp only [Data.frags, e, k1], hc.T ▸ hc.I ▸ k4, fun _ => by rw [hc.I]; simpa using k2⟩
  · have o : isOut f = true ∧ k = f := by
      unfold Data.callee at e
      split at e
      · cases e; exact ⟨‹_›, rfl⟩
      · split at e
        · cases e
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e
    obtain ⟨o, rfl⟩ := o
    have o' : 1 ≤ k ∧ k ≤ 3 := by simpa [isOut] using o
    refine ⟨by simp only [Data.frags, e], fun i hi vs fp s r hr => ?_⟩
    have z := h.stubs k (by simp; omega)
    unfold Data.stubOk at z
    rw [Option.mem_def.1 hi] at z
    split at z
    · rename_i i' a L e1 e2
      cases e1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at z
      obtain ⟨⟨⟨⟨⟨rfl, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩ := z
      obtain ⟨u, -, e3⟩ := Option.bind_eq_some_iff.1 e2
      have : D.outs c.P k = stubLeak c.T c.P k i.at_ L := by funext ex fp sp ra; simp only [Data.outs, o, e2, if_true, hc.T]
      rw [this]
      exact stub_runs hR two hN hC o' (hc.T ▸ z2) (chain_of hR hc.T hc.I h.two e3 z3) ⟨z4, z5, z6⟩
        (fun e => by subst e; simp only [Data.failed, e2, hc.T]) O _ vs fp s r hr
    · cases z
  · have o : isOut f = false ∧ ∃ a, D.hook f = some (a, d, k) := by
      unfold Data.callee at e
      split at e
      · cases e
      · split at e
        · cases e; exact ⟨Bool.eq_false_iff.2 ‹¬isOut f = true›, _, ‹_›⟩
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e
    obtain ⟨o, a, o'⟩ := o
    refine ⟨by simp only [Data.frags, e], fun i hi vs fp s r hr => ?_⟩
    have : D.outs c.P f = fun _ => hookLeak c.P.code a := by funext ex fp sp ra; simp [Data.outs, o, o']
    rw [this]
    exact hH f a d k i o' hi vs fp s r hr

end Small
