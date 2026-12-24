import Refine.GlazeLasting.Proof.Setup.Party.Toward
/-! # The rounds on links -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

theorem mapM_succ {α : Type} (f : ℕ → Option α) (k : ℕ) : (List.range (k + 1)).mapM f = (List.range k).mapM f >>= fun x => (f k).map (x ++ [·]) := by
  rw [List.range_succ, List.mapM_append]
  cases (List.range k).mapM f <;> cases e : f k <;> simp [e]
theorem fold_run {τ : Type} (g : τ → ℕ → Go τ) (l : List ℕ) (t : τ) : (l.foldlM g t).run =
    l.foldlM (fun (z : Except error.Abort τ) k => match z with | .ok x => (g x k).run | .error e => some (.error e)) (.ok t) := by
  have stuck (l : List ℕ) (e) : l.foldlM (fun (z : Except error.Abort τ) k => match z with | .ok x => (g x k).run | .error e => some (.error e)) (.error e) =
      some (.error e) := by induction l <;> simp_all
  induction l generalizing t with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    cases e : (g t k).run with
    | none => rw [show g t k = ExceptT.mk none from e]; simp only [e]; rfl
    | some y => rw [show g t k = ExceptT.mk (some y) from e]; simp only [e]; cases y; exacts [(stuck l _).symm, ih _]
theorem mapM_some {α : Type} (x : List α) : (x.map some).mapM id = some x := by induction x <;> simp_all
theorem mapM_none {α : Type} {x : List (Option α)} (h : none ∈ x) : x.mapM id = none := by
  induction x with
  | nil => cases h
  | cons a x ih => cases a <;> simp_all

section
variable [X : glaze_lasting.Ext] [Links.Laws]
theorem opened_spec {a p π f T N} (hp : Seats p π a) (hs : ShapeIs ⟨f, T, N⟩ a) (round : Usize) (hr : round.val ≤ 18) (sid dg) (y : Slice U8) (s n : Usize)
    (hn : n.val = a.N - 1) (hy : y.val.length = s.val + ∑ k ∈ Finset.range (a.N - 1), linked round.val (partner π.place k) π.place) :
    setup.Run.linked_loop0 ⟨0#usize, n⟩ round sid dg p.set p.place p.keys f T N y s (alloc.vec.Vec.new _) ⦃ o =>
      match (List.range (a.N - 1)).mapM fun k => if linked round.val (partner π.place k) π.place = 0 then some [] else
        unsealed π (bytes sid.val) (bytes dg.val) (partner π.place k) round.val (((bytes y.val).drop
          (s.val + ∑ i ∈ Finset.range k, linked round.val (partner π.place i) π.place)).take (linked round.val (partner π.place k) π.place)) with
      | some x => o.val.map (bytes ·.val.val) = x ∧ x.length = a.N - 1 ∧ ∀ k < a.N - 1, x[k]!.length = inner round.val (partner π.place k) π.place
      | none => o.val.length < a.N - 1 ⦄ := by
  have h32 : a.N ≤ 32 := hs.2.2.2.2.2.2
  have big := big32
  have ls : π.set.length = a.N := by rw [hp.2, List.length_range]
  have pl : p.place.val = π.place := by rw [hp.1.1]
  have lt := hp.1.2.2.2.2.1
  have top : y.val.length ≤ Usize.max := y.property
  generalize hf : (fun k => if linked round.val (partner π.place k) π.place = 0 then some [] else _) = g
  unfold setup.Run.linked_loop0
  rw [← hn]
  refine index_loop _ (fun k (q : Usize × alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) =>
    q.1.val = s.val + ∑ i ∈ Finset.range k, linked round.val (partner π.place i) π.place ∧ match (List.range k).mapM g with
      | some x => q.2.val.map (bytes ·.val.val) = x ∧ x.length = k ∧ ∀ i < k, x[i]!.length = inner round.val (partner π.place i) π.place
      | none => q.2.val.length < k) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨u, o⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    have lo : o.val.length ≤ k.val := by
      split at h2
      · rw [← h2.2.1, ← h2.1, List.length_map]
      · omega
    have room := Finset.sum_le_sum_of_subset (f := fun i => linked round.val (partner π.place i) π.place) (Finset.range_mono (show k.val + 1 ≤ a.N - 1 by omega))
    rw [Finset.sum_range_succ] at room
    have push (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (hz : g k.val = some (bytes z.val.val)) (lz : z.val.val.length = inner round.val (partner π.place k.val) π.place)
        (v : Usize) (hv : v.val = u.val + linked round.val (partner π.place k.val) π.place) :
        (do let o1 ← alloc.vec.Vec.push o z; ok (ControlFlow.cont (it', v, o1)) : Result (ControlFlow _ (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))))) ⦃ r => ∃ s', r = .cont (it', s') ∧
          s'.1.val = s.val + ∑ i ∈ Finset.range (k.val + 1), linked round.val (partner π.place i) π.place ∧ match (List.range (k.val + 1)).mapM g with
          | some x => s'.2.val.map (bytes ·.val.val) = x ∧ x.length = k.val + 1 ∧ ∀ i < k.val + 1, x[i]!.length = inner round.val (partner π.place i) π.place
          | none => s'.2.val.length < k.val + 1 ⦄ := by
      step as ⟨o1, e1⟩
      refine ⟨_, rfl, by rw [Finset.sum_range_succ]; dsimp only; omega, ?_⟩
      rw [mapM_succ, hz]
      cases e : (List.range k.val).mapM g <;> simp only [e] at h2
      · show o1.val.length < _
        simp [e1, h2]
      · next x =>
        refine ⟨by simp [e1, h2.1], by simp [h2.2.1], fun i hi => ?_⟩
        by_cases c : i = k.val
        · rw [getElem!_pos (x ++ _) i (by simp; omega), List.getElem_append_right (by omega)]; simp [lz, c]
        · rw [← h2.2.2 i (by omega), getElem!_pos (x ++ _) i (by simp; omega), List.getElem_append_left (by omega), getElem!_pos x i (by omega)]
    simp only [setup.Run.linked_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, zeroize.Zeroizing.new]
    refine spec_bind (partner_spec _ k (by omega)) fun j hj => spec_bind (linked_spec hs round j _) fun z hz => ?_
    rw [pl] at hj hz
    rw [hj] at hz
    step as ⟨v, hv⟩
    split
    · next c =>
      have z0 : linked round.val (partner π.place k.val) π.place = 0 := by have := congrArg UScalar.val c; omega
      refine push _ (by rw [← hf]; exact if_pos z0) ?_ v (by omega)
      rw [linked, ← inner] at z0
      simp only [ite_eq_right_iff] at z0
      show 0 = _
      omega
    · next c =>
      have z0 : linked round.val (partner π.place k.val) π.place ≠ 0 := fun e => c (UScalar.eq_of_val_eq (by omega))
      have le := linked_le round.val (partner π.place k.val) π.place
      step as ⟨m, m1, m2⟩
      refine spec_bind (Links.Laws.unclose sid dg j _ m hp.1 (by rw [hj, partner]; split <;> omega) (by omega)) fun x ⟨x1, x2⟩ => ?_
      have gk : g k.val = x.map (bytes ·.val.val) := by
        rw [← hf, x1, hj, show (UScalar.cast .U8 round).val = round.val by scalar_tac, m1, List.slice, bytes_take, bytes_drop, h1,
          show v.val - _ = linked round.val (partner π.place k.val) π.place by omega]
        exact if_neg z0
      cases x with
      | none =>
        refine (spec_ok _).2 ⟨_, rfl, by rw [Finset.sum_range_succ]; dsimp only; omega, ?_⟩
        rw [mapM_succ, gk]
        cases (List.range k.val).mapM g <;> exact Nat.lt_succ_of_le lo
      | some x =>
        refine push x gk ?_ v (by omega)
        have := x2 x rfl
        rw [linked, ← inner] at z0 hz
        simp only [alloc.vec.Vec.length] at this
        split at hz <;> omega
  · rintro it it' ⟨u, o⟩ e ⟨-, h⟩
    simp only [setup.Run.linked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨o, rfl, h⟩

variable {G : Trees.Grown} {F : Trees.Fns} [Transfers.Laws G] [Tests G F] [Rows G F] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {c : setup.Run E} {r : Run' ε ω}
theorem each_answer (w : Wide) (h : Mid c r) {f T N} (hs : ShapeIs ⟨f, T, N⟩ r.ask) {n : Usize} (hn : n.val = r.ask.N - 1) (rd : c.round.val = r.round)
    (hr : 11 ≤ r.round ∧ r.round ≤ 18) {o : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))} {x} (ho : o.val.map (bytes ·.val.val) = x) (lx : x.length = r.ask.N - 1)
    (hx : ∀ k < r.ask.N - 1, x[k]!.length = inner r.round (partner r.π.place k) r.π.place) :
    Runs (setup.Run.linked_loop3 I ⟨0#usize, n⟩ c f T N o (alloc.vec.Vec.new U8) (.Ok ())) (r.each [] fun r k => r.answer G F k x[k]!).run fun y z => match z with
      | .ok z => y.2.2 = .Ok () ∧ text y.2.1 = z.1 ∧ Same c y.1 r z.2 ∧ Mid y.1 z.2 ∧
          (r.round < 18 → z.1.length = ∑ k ∈ Finset.range (r.ask.N - 1), linked (r.round + 1) r.π.place (partner r.π.place k))
      | .error e => y.2.2 = .Err e := by
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  unfold setup.Run.linked_loop3 Run'.each
  rw [fold_run, List.range_eq_range', ← hn]
  refine Glaze.Runs.index_loop _ _ (fun k (q : setup.Run E × alloc.vec.Vec U8 × core.result.Result Unit error.Abort) z => match z with
    | .ok z => q.2.2 = .Ok () ∧ text q.2.1 = z.1 ∧ q.2.1.val.length ≤ k * 400000 ∧ Same c q.1 r z.2 ∧ Mid q.1 z.2 ∧
        (r.round < 18 → z.1.length = ∑ i ∈ Finset.range k, linked (r.round + 1) r.π.place (partner r.π.place i))
    | .error e => q.2.2 = .Err e) _ 0#usize n _ _ (by simp) ⟨rfl, rfl, by simp, ⟨rfl, rfl⟩, h, fun _ => rfl⟩ ?_ ?_
  · rintro k it it' ⟨c1, out, p⟩ (e | ⟨y, r1⟩) - hk e1 g <;> simp only [setup.Run.linked_loop3.body, e1, bind_tc_ok, uncurry_apply_pair]
    · obtain rfl : p = .Err e := g
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact Glaze.Runs.ok ⟨_, rfl, rfl⟩
    obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := g
    dsimp only at h1 h2 h3 h4 h5
    have ask : r1.ask = r.ask ∧ r1.round = r.round ∧ r1.π = r.π ∧ c1.round = c.round := by rw [h3.2, h3.1]; exact ⟨rfl, rfl, rfl, rfl⟩
    have lo : k.val < o.val.length := by rw [← ho, List.length_map] at lx; omega
    have ek : bytes o.val[k.val].val.val = x[k.val]! := by rw [← ho, getElem!_pos (List.map _ _) _ (by simpa using lo), List.getElem_map]
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, map_run]
    refine Glaze.Runs.step ?_
    step as ⟨z, hz⟩
    have := answer_runs (I := I) (G := G) (F := F) h4 w (ask.1 ▸ hs) k z.val.deref out (by rw [ask.1]; omega) (by rw [ask.2.1, ask.2.2.2, rd]) (ask.2.1 ▸ hr)
      (by rw [ask.2.1, ask.2.2.1, ← hx _ (by omega), ← ek, deref_val, hz, bytes_length]) (by omega)
    rw [deref_val, hz, ek] at this
    rw [hz]
    refine Runs.go this ?_ ?_
    · rintro ⟨_, c2, o2⟩ ⟨v, r2⟩ ⟨rfl, v1, v2, s1, s2, v3⟩
      dsimp only at v1 v2 v3
      rw [ask.2.1, ask.2.2.1] at v3
      refine Glaze.Runs.ok ⟨_, rfl, rfl, by rw [← h1]; exact v1, ?_, h3.trans s1, s2, fun d => by rw [Finset.sum_range_succ, ← h5 d, ← v3 d]; exact List.length_append⟩
      have := congrArg List.length v1
      simp only [text, List.length_append, bytes_length] at this ⊢
      omega
    · rintro ⟨_, c2, o2⟩ x rfl
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨c1, out, p⟩ (e | z) e1 g <;> simp only [setup.Run.linked_loop3.body, e1, bind_tc_ok, uncurry_apply_pair]
    · exact (spec_ok _).2 ⟨_, rfl, g⟩
    · exact (spec_ok _).2 ⟨_, rfl, g.1, g.2.1, g.2.2.2⟩
theorem gather_spec {P H} (hP : List.Forall₂ (Option.Rel ProverIs) (c.proving.val.take (List.length P)) P)
    (hH : List.Forall₂ (Option.Rel VerifierIs) (c.holding.val.take (List.length H)) H) {n : Usize} (lP : P.length = n.val) (lH : H.length = n.val) (few : n.val ≤ 32)
    (e1 : c.provers.val = []) (e2 : c.verifiers.val = []) : setup.Run.linked_loop4 I ⟨0#usize, n⟩ c (.Ok ()) ⦃ y =>
      (y.2 = .Ok () ∧ (∃ p h a b, y.1 = { c with proving := p, holding := h, provers := a, verifiers := b }) ∧ ∃ A B : List _, P = A.map some ∧ H = B.map some ∧
        List.Forall₂ ProverIs y.1.provers.val A ∧ List.Forall₂ VerifierIs y.1.verifiers.val B) ∨ y.2 = .Err (.Engine .OutOfTurn) ∧ (none ∈ P ∨ none ∈ H) ⦄ := by
  have big := big32
  have l1 := take_le hP
  have l2 := take_le hH
  unfold setup.Run.linked_loop4
  refine index_loop _ (fun k (y : setup.Run E × core.result.Result Unit error.Abort) =>
    (y.2 = .Ok () ∧ (∃ p h a b, y.1 = { c with proving := p, holding := h, provers := a, verifiers := b }) ∧
      (∀ j, k ≤ j → y.1.proving.val[j]? = c.proving.val[j]? ∧ y.1.holding.val[j]? = c.holding.val[j]?) ∧ ∃ A B : List _, P.take k = A.map some ∧ H.take k = B.map some ∧
      List.Forall₂ ProverIs y.1.provers.val A ∧ List.Forall₂ VerifierIs y.1.verifiers.val B) ∨ y.2 = .Err (.Engine .OutOfTurn) ∧ (none ∈ P ∨ none ∈ H))
    _ _ _ _ (by simp) (.inl ⟨rfl, ⟨_, _, _, _, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, [], [], rfl, rfl, e1 ▸ .nil, e2 ▸ .nil⟩) ?_ ?_
  · rintro k it it' ⟨c1, z⟩ hk e (⟨rfl, ⟨p, h, a, b, rfl⟩, g, A, B, a1, b1, a2, b2⟩ | ⟨rfl, g⟩) <;>
      simp only [setup.Run.linked_loop4.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true]
    swap
    · exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, g⟩⟩
    dsimp only at g a2 b2
    obtain ⟨lp, ep⟩ := List.getElem?_eq_some_iff.1 ((g k.val le_rfl).1.trans (List.getElem?_eq_getElem (by omega)))
    obtain ⟨lh, eh⟩ := List.getElem?_eq_some_iff.1 ((g k.val le_rfl).2.trans (List.getElem?_eq_getElem (by omega)))
    obtain ⟨u, u1, u2⟩ := all_get hP (i := k.val) (by simp; omega)
    obtain ⟨v, v1, v2⟩ := all_get hH (i := k.val) (by simp; omega)
    rw [List.getElem_take, ← ep] at u2
    rw [List.getElem_take, ← eh] at v2
    have la : a.val.length ≤ 32 ∧ b.val.length ≤ 32 := by
      have x := congrArg List.length a1; have y := congrArg List.length b1
      have := a2.length_eq; have := b2.length_eq
      simp at x y; omega
    unfold setup.Run.gather
    simp only [bind_assoc]
    refine spec_bind (at_mut p k lp) ?_
    rintro ⟨_, back⟩ ⟨rfl, hb⟩
    obtain ⟨x1, rfl⟩ | ⟨x, u, x1, rfl, hx⟩ := rel_cases u2
    · simp only [x1, core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, branch_err, from_engine]
      exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, .inl (List.mem_of_getElem? u1)⟩⟩
    simp only [x1, core.option.Option.take, uncurry_apply_pair, due_some, bind_tc_ok, branch_ok, bind_assoc]
    step as ⟨a', ha⟩
    refine spec_bind (at_mut' h k lh) ?_
    rintro ⟨_, back1⟩ ⟨rfl, hb1⟩
    obtain ⟨y1, rfl⟩ | ⟨y, v, y1, rfl, hy⟩ := rel_cases v2
    · simp only [y1, uncurry_apply_pair, due_none, bind_tc_ok, branch_err, from_engine]
      exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, .inr (List.mem_of_getElem? v1)⟩⟩
    simp only [y1, uncurry_apply_pair, due_some, bind_tc_ok, branch_ok, bind_assoc]
    step as ⟨b', hb'⟩
    refine ⟨_, rfl, .inl ⟨rfl, ⟨_, _, _, _, rfl⟩, fun j hj => ?_, A ++ [u], B ++ [v], ?_, ?_, ha ▸ List.rel_append a2 (.cons hx .nil), hb' ▸ List.rel_append b2 (.cons hy .nil)⟩⟩
    · dsimp only at hb hb1 ⊢
      rw [hb, hb1, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact g j (by omega)
    · rw [List.take_add_one, a1, u1]; simp
    · rw [List.take_add_one, b1, v1]; simp
  · rintro it it' y e g
    simp only [setup.Run.linked_loop4.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, g.imp_left fun ⟨g1, g2, _, A, B, a1, b1, g3⟩ => ⟨g1, g2, A, B, ?_, ?_, g3⟩⟩
    · rwa [List.take_of_length_le lP.le] at a1
    · rwa [List.take_of_length_le lH.le] at b1
end

variable [X : glaze_lasting.Ext] [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {F : Trees.Fns} [Transfers.Laws G] [Tests G F] [Rows G F] [Shares]
  {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run' ε ω}
  (w : Wide) (sg : σ.signers = r.ask.indices) (h : RunIs' B c r)
/-- The step went as the text says, and before round 18 its message has the bytes of the links. -/
def Sent (B : Box I L En σ) (q : setup.Request) (r : Run' ε ω) (x : core.result.Result (alloc.vec.Vec U8) error.Abort × setup.Run E)
    (z : Except error.Abort (Bytes × Run' ε ω)) : Prop := Went B q r.round x z ∧ ∀ y, z = .ok y → r.round < 18 →
  y.1.length = ∑ k ∈ Finset.range (r.ask.N - 1), linked (r.round + 1) r.π.place (partner r.π.place k)
theorem Sent.err {q x e} (h : x.1 = .Err e) : Sent B q r x (.error e) := ⟨h, fun _ e => by cases e⟩
include w sg h
/-- The answers to all partners, and in round 18 the opening of toss A. -/
theorem tail_runs (hr : 11 ≤ r.round ∧ r.round < 19) (ht : AreZ c.tied.val (r.share.take 8192)) {o : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))} {x}
    (ho : o.val.map (bytes ·.val.val) = x) (lx : x.length = r.ask.N - 1) (hx : ∀ k < r.ask.N - 1, x[k]!.length = inner r.round (partner r.π.place k) r.π.place) :
    Runs (do
      let i3 ← c.request.shape.parties - 1#usize
      let (self1, out, passed) ← setup.Run.linked_loop3 I { start := 0#usize, «end» := i3 } c c.request.shape.form c.request.shape.threshold c.request.shape.parties o
        (alloc.vec.Vec.new U8) (core.result.Result.Ok ())
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch passed
      match cf1 with
      | .Continue _ =>
        let i4 ← c.round + 1#usize
        if i4 < setup.shape.TOSS then
          ct.open_slice core.marker.CopyU8 out.deref
          ok (core.result.Result.Ok out, self1)
        else
          let i5 ← c.request.shape.parties - 1#usize
          let (self2, held) ← setup.Run.linked_loop4 I { start := 0#usize, «end» := i5 } { self1 with ends := (alloc.vec.Vec.new setup.transfers.Pair) }
            (core.result.Result.Ok ())
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch held
          match cf2 with
          | .Continue _ =>
            let v ← moulin_mpc.toss.Tosses.opening self2.tosses 4#u8
            setup.Run.send I self2 setup.shape.TOSS (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v])))
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8) (core.convert.FromSame error.Abort) residual
            ok (r1, self2)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8) (core.convert.FromSame error.Abort) residual
        ok (r1, self1))
      (do let (out, r) ← r.each [] fun r k => r.answer G F k x[k]!
          if r.round < 18 then pure (out, r) else
            let provers ← owed (r.proving.mapM id); let verifiers ← owed (r.holding.mapM id)
            pure ({ r with ends := [], proving := [], holding := [], provers, verifiers }.send calls En 19 [r.rnds.getD 0 []]) : Go _).run
      (Sent B c.request r) := by
  have hs := h.request.1
  have ⟨_, _, hN, _, _, h4, h32⟩ := hs
  have big := big32
  have rd := h.round.1
  have less : c.request.shape.parties - 1#usize ⦃ i => i.val = r.ask.N - 1 ⦄ := by step*
  have mid : Mid c r := ⟨h.pairs.1, ⟨h.channel.1.sid, h.channel.1.dg⟩, h.coins.2.2.2, h.share.2.2.2, h.ends.1, h.ends.2.1, h.ends.2.2.1, (h.ends.2.2.2.2 hr).1,
    (h.ends.2.2.2.2 hr).2⟩
  obtain ⟨t1, t2, t3, t4, -⟩ := h.tosses
  rw [if_neg (by omega)] at t2 t3
  obtain ⟨k1, k2, k3, k4⟩ := h.columns
  rw [if_pos hr.2] at k4
  refine Glaze.Runs.step (spec_mono less fun n hn => Runs.go (each_answer w mid hs hn rd (by omega) ho lx hx) ?_ ?_)
  swap
  · rintro ⟨c1, out, _⟩ e rfl
    simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok]
    exact (spec_ok _).2 (Sent.err rfl)
  rintro ⟨c1, out, _⟩ ⟨z, r1⟩ ⟨rfl, o1, same, m, lz⟩
  obtain ⟨e, p, q, rfl⟩ : ∃ e p q, c1 = { c with ends := e, proving := p, holding := q } := ⟨_, _, _, same.1⟩
  obtain ⟨e', p', q', rfl⟩ : ∃ e p q, r1 = { r with ends := e, proving := p, holding := q } := ⟨_, _, _, same.2⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ct.open_slice]
  have add : c.round + 1#usize ⦃ i => i.val = r.round + 1 ⦄ := by step*
  refine Glaze.Runs.step (spec_mono add fun i4 h5 => ?_)
  by_cases d : r.round < 18
  · rw [if_pos (by simp [h5]; omega), if_pos d]
    refine Glaze.Runs.ok ⟨⟨⟨_, rfl, o1⟩, fun x => by omega, rfl, rd, fun i hi => ?_⟩, fun _ e _ => by cases e; exact lz d⟩
    exact {
      request := h.request, round := ⟨hi, by dsimp only; omega⟩
      channel := ⟨h.channel.1, h.channel.2.1, h.channel.2.2.1, h.channel.2.2.2.1, fun t => by have := h.channel.2.2.2.2 t; omega⟩
      waiting := fun x => by dsimp only at x; omega
      pairs := h.pairs, coins := ⟨h.coins.1, nofun, h.coins.2.2⟩
      tosses := ⟨t1, (if_neg nofun).mpr t2, (if_neg (by dsimp only; omega)).mpr t3, t4, fun x => by dsimp only at x; omega⟩
      prep := ⟨h.prep.1, fun x => by dsimp only at x; omega, nofun, fun x => by dsimp only at x; omega, fun x => by dsimp only at x; omega,
        fun x => by dsimp only at x; omega⟩
      kept := h.kept, lifted := ⟨h.lifted.1, h.lifted.2.1, fun x => by dsimp only at x; omega⟩
      share := ⟨h.share.1, fun _ => h.share.2.1 hr.1, fun _ => ht, h.share.2.2.2⟩
      ends := ⟨m.ends, m.proving, m.holding, fun x => by dsimp only at x; omega, fun _ => ⟨m.who, m.counts⟩⟩
      columns := ⟨k1, k2, k3, k4.trans (if_pos (by dsimp only; omega)).symm⟩
      weights := ⟨h.weights.1, h.weights.2.1, h.weights.2.2.1, fun x => by dsimp only at x; omega⟩
      mac := fun x => by dsimp only at x; omega }
  rw [if_neg (by simp [h5]; omega), if_neg d]
  have none1 : c.provers.val = [] := List.length_eq_zero_iff.1 (k1.length_eq.trans k4)
  have none2 : c.verifiers.val = [] := List.length_eq_zero_iff.1 (k2.length_eq.trans (k3.symm.trans k4))
  refine Glaze.Runs.step (spec_mono less fun n' hn' => Glaze.Runs.step (spec_mono (gather_spec (I := I)
    (c := { c with ends := alloc.vec.Vec.new _, proving := p, holding := q }) m.proving m.holding (m.counts.1.trans hn'.symm) (m.counts.2.trans hn'.symm) (by omega) none1 none2) ?_))
  rintro ⟨c2, _⟩ (⟨rfl, ⟨p2, q2, a, b, rfl⟩, A, C, a1, b1, a2, b2⟩ | ⟨rfl, g⟩)
  swap
  · simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok]
    dsimp only at g
    rcases g with g | g
    · rw [mapM_none g, owed_none]; exact Glaze.Runs.ok (Sent.err rfl)
    · rw [mapM_none g]
      cases p'.mapM id <;> exact Glaze.Runs.ok (Sent.err rfl)
  dsimp only at a1 b1 a2 b2
  subst a1 b1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, mapM_some, owed_some]
  refine Glaze.Runs.step (spec_mono (tosses_opening t1 (i := 4#u8) (by simp; omega)) fun v hv => ?_)
  have f19 : r.ask.fields En 19 = [tossing' 4 .signers .signers] := by simp [Ask.fields]
  have sized : List.Forall₂ (Sized r.ch) (r.ask.fields En 19) [r.rnds.getD 0 []] := by
    rw [f19]
    refine .cons (fun _ _ => ?_) .nil
    rw [List.getD_eq_getElem _ _ (by omega), t1.2.2.2.1 _ (List.getElem_mem _)]
    simp [tossing', plain, Field.entryOf, len, Form.len, Form.bytes]
  refine spec_mono (send_spec' w B sg (c := { c with ends := alloc.vec.Vec.new _, proving := p2, holding := q2, provers := a, verifiers := b }) hs h.prep.1
    h.channel.1 h.channel.2.1 h.channel.2.2.2.1 _ _ (data := [r.rnds.getD 0 []]) (by simpa [alloc.slice.Slice.into_vec, owned, Array.make] using hv) (toss_val ▸ sized)) ?_
  rintro _ ⟨y, n, rfl, y1, y2, y3⟩
  rw [toss_val] at y1 y3
  have r18 : r.round + 1 = 19 := by omega
  have lA : A.length = r.ask.N - 1 := by simpa using m.counts.1
  refine ⟨⟨⟨_, rfl, y1⟩, fun _ => by rw [r18]; exact message_length h.channel.2.1 sized, rfl, rd, fun i hi => ?_⟩, fun _ _ x => absurd x d⟩
  rw [r18] at hi ⊢
  exact {
    request := h.request, round := ⟨hi, by simp⟩
    channel := ⟨y2, h.channel.2.1, h.channel.2.2.1, h.channel.2.2.2.1, fun t => by have := h.channel.2.2.2.2 t; omega⟩
    waiting := fun _ => ⟨y3, rfl⟩
    pairs := h.pairs, coins := ⟨h.coins.1, nofun, h.coins.2.2⟩
    tosses := ⟨t1, t2, t3, t4, fun x => by simp at x⟩
    prep := ⟨h.prep.1, fun x => by simp at x, nofun, fun x => by simp at x, nofun, fun x => by simp at x⟩
    kept := h.kept, lifted := ⟨h.lifted.1, h.lifted.2.1, nofun⟩
    share := ⟨h.share.1, fun _ => h.share.2.1 hr.1, fun _ => ht, h.share.2.2.2⟩
    ends := ⟨.nil, .nil, .nil, fun x => by simp at x, fun x => by simp at x⟩
    columns := ⟨a2, b2, lA.trans (show _ = C.length by simpa using m.counts.2.symm), lA⟩
    weights := ⟨h.weights.1, h.weights.2.1, h.weights.2.2.1, fun x => by simp at x⟩
    mac := fun x => by simp at x }

theorem links_sent (hr : 11 ≤ r.round ∧ r.round < 19) (y : Slice U8) (hy : y.val.length = r.ask.summed r.round r.π.place +
    ∑ k ∈ Finset.range (r.ask.N - 1), linked r.round (partner r.π.place k) r.π.place) :
    Runs (setup.Run.linked I c c.request.shape y) (r.onLinks calls En G F (bytes y.val)).run (Sent B c.request r) := by
  have hs := h.request.1
  have ⟨hf, _, hN, _, _, h4, h32⟩ := hs
  have rd := h.round.1
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  have less : c.request.shape.parties - 1#usize ⦃ i => i.val = r.ask.N - 1 ⦄ := by step*
  have sum : setup.summed c.request.shape c.round c.pairs.place ⦃ i => i.val = r.ask.summed r.round r.π.place ⦄ := rd ▸ pl ▸ summed_spec hs _ _
  unfold setup.Run.linked Run'.onLinks
  simp only [Std.lift, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    moulin_core.secret.Secret.new, core.option.Option.as_ref, uncurry_apply_pair, check_eq]
  refine Glaze.Runs.step (spec_mono sum fun s es => Glaze.Runs.step (spec_mono less fun n hn => Glaze.Runs.step (spec_mono
    (opened_spec h.pairs.1 hs c.round (by omega) c.channel.sid c.channel.digest y s n hn (by rw [es, rd, hy])) fun o ho => Glaze.Runs.step (spec_mono less fun n' hn' => ?_))))
  rw [h.channel.1.sid, h.channel.1.dg, es, rd] at ho
  split at ho
  swap
  · next e =>
    rw [e, if_neg (by simp [eq_iff_val]; omega)]
    simp only [branch_err, from_same, bind_tc_ok]
    exact Glaze.Runs.ok (Sent.err rfl)
  next x e =>
  obtain ⟨o1, o2, o3⟩ := ho
  rw [e, if_pos (by rw [← o1, List.length_map] at o2; simp [eq_iff_val]; omega)]
  simp only [branch_ok, bind_tc_ok]
  by_cases d : r.round = 11
  swap
  · rw [if_neg (by simp [eq_iff_val]; omega), if_neg d]
    exact tail_runs w sg h hr (h.share.2.2.1 (by omega)) o1 o2 o3
  rw [if_pos (by simp [eq_iff_val]; omega), if_pos d]
  have le : r.ask.summed r.round r.π.place ≤ y.val.length := by omega
  refine Glaze.Runs.step (spec_mono sum fun s' es' => Glaze.Runs.step ?_)
  step as ⟨u, u1, u2⟩
  have l0 := h.share.2.1 hr.1
  refine Glaze.Runs.step (spec_mono (Tests.dealt (G := G) (O := F) _ u hs h.share.1 l0) ?_)
  rintro ⟨z, s2⟩ g
  rw [show bytes u.val = (bytes y.val).take (r.ask.summed r.round r.π.place) by rw [u1, ← es', ← bytes_take]; simp [List.slice]] at g
  have keeps {v} (hv : dealt r.ask r.share ((bytes y.val).take (r.ask.summed r.round r.π.place)) = .ok v) : v.length = 143360 := by
    unfold dealt at hv
    split at hv
    · cases hv; rw [addAt_length, l0]
    · cases hv
  generalize dealt r.ask r.share ((bytes y.val).take (r.ask.summed r.round r.π.place)) = t at *
  rcases t with t | t <;> obtain ⟨rfl, g⟩ := g
  · simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok, tested_error]; exact Glaze.Runs.ok (Sent.err rfl)
  have lt := keeps rfl
  have ls : s2.val.length = 143360 := g.length.trans lt
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, tested_ok]
  refine Glaze.Runs.step (spec_mono (hf ▸ keyed_spec) fun i4 h5 => Glaze.Runs.step ?_)
  have lv : (⟨s2⟩ : alloc.vec.Vec zq.Zq).val.length = 143360 := ls
  step as ⟨a, ha, _⟩
  replace ha : a.val = s2.val.take 8192 := by rw [ha, h5]; simp [List.slice]
  refine Glaze.Runs.step (spec_mono (alloc.slice.Slice.to_vec_spec zq.Zq.Insts.CoreCloneClone a fun _ _ => rfl) fun v hv => ?_)
  have tied : AreZ v.val (t.take 8192) := by rw [show v.val = a.val by rw [hv]; rfl, ha]; exact g.take _
  obtain ⟨a1, b1⟩ | ⟨dr, key, a1, b1, hd⟩ := rel_cases h.coins.2.2.2
  · simp only [a1, b1, due_none, bind_tc_ok, branch_err, from_engine, owed_none]; exact Glaze.Runs.ok (Sent.err rfl)
  obtain ⟨a2, b2⟩ | ⟨R, row, a2, b2, hR⟩ := rel_cases h.kept.2
  · simp only [a1, b1, a2, b2, due_some, due_none, bind_tc_ok, branch_ok, branch_err, from_engine, owed_none, owed_some]; exact Glaze.Runs.ok (Sent.err rfl)
  simp only [due_of a1, owed_of b1, due_of a2, owed_of b2, bind_tc_ok, branch_ok]
  have own := Rows.own (G := G) (O := F) c.channel.digest v.deref hs h.pairs.1 hd (deref_val v ▸ tied) (by simp [lt]) hR
  rw [h.channel.1.dg] at own
  refine Runs.drawn own fun m mine _ hm => ?_
  exact tail_runs (c := { c with share := ⟨s2⟩, tied := v, own := some m }) (r := { r with share := t, mine := some mine }) w sg
    { h with share := ⟨g, fun _ => lt, fun x => by dsimp only at x; omega, .some hm⟩ } hr tied o1 o2 o3
theorem links_runs (hr : 11 ≤ r.round ∧ r.round < 19) (y : Slice U8) (hy : y.val.length = r.ask.summed r.round r.π.place +
    ∑ k ∈ Finset.range (r.ask.N - 1), linked r.round (partner r.π.place k) r.π.place) :
    Runs (setup.Run.linked I c c.request.shape y) (r.onLinks calls En G F (bytes y.val)).run (Went B c.request r.round) :=
  Glaze.Runs.mono (links_sent w sg h hr y hy) fun _ _ _ q => q.1
end Refine.GlazeLasting.Setup
