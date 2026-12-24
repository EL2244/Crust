import Refine.LargeEngine.Proof.Relay.Deal.Pool
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section
variable {Self : Type} {ty : UScalarTy}
theorem take_chosen_spec (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ] (hρ : ρ ≠ .Huge) (P : Plan) (i : Usize) (texts : Slice Text)
    (L : List Bits) (x) (g : Grid) (hP : Formed P) (hi : i.val < P.nodes.val.length) (ht : List.Forall₂ Reads texts.val L)
    (hn : L.length = P.terms.n.val) (hx : Holds ρ x g) (hp : g.planes = P.terms.n.val * coords ρ) (hc : g.count = (nodeAt P i.val).count.val) :
    relay.take_chosen B P i texts x ⦃ o texts' x' =>
      match byHolder P.terms.n.val (fun x j => chosen P.terms ρ j (dealtBy P i.val j) x) (g, L) with
      | .ok y => o = .Ok () ∧ Holds ρ x' y.1 ∧ List.Forall₂ Reads texts'.val y.2 ∧ y.2.length = L.length ∧ y.1.planes = g.planes ∧ y.1.count = g.count
      | .error e => o = .Err e ⦄ := by
  have W := Laws.words64 B
  unfold relay.take_chosen relay.take_chosen_loop
  refine exit_loop _ (fun j (s : Slice Text × Planes Self (UScalar ty)) => ∃ z, ((List.range P.terms.n.val).take j).foldlM
    (fun z j => (fun y => (y.1, z.2.set j y.2)) <$> chosen P.terms ρ j (dealtBy P i.val j) z.1 (z.2.getD j [])) (g, L) = .ok z ∧
    Holds ρ s.2 z.1 ∧ List.Forall₂ Reads s.1.val z.2 ∧ z.2.length = L.length ∧ z.1.planes = g.planes ∧ z.1.count = g.count) _ _ _
    ⟨_, rfl, hx, ht, rfl, rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨T, y⟩ hj e ⟨z, h1, h2, h3, h4, h5, h6⟩
    dsimp only at h2 h3
    have := h3.length_eq
    simp only [relay.take_chosen_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with (ordered_holds W P hP).2.1 i j hi hj as ⟨a, eq⟩
    step as ⟨s, back, e1, e2⟩
    have rd : Reads s (z.2.getD j.val []) := by rw [e1]; exact forall₂_at h3 _ _
    step with (chose_holds B ρ hρ P.terms j hP.terms hj).2 a s _ y z.1 rd h2 (h5.trans hp)
      (by rw [eq, h6, hc]; exact dealtBy_ok hP hi _) as ⟨o, s', y', e3⟩
    rw [eq] at e3
    have nx := foldlM_next (i := j.val) (by simpa using hj) h1
    have er := fun e => foldlM_error (e := e) (i := j.val) (by simpa using hj) h1
    simp only [List.getElem_range] at nx er
    unfold Took at e3
    split at e3 <;> rename_i ev
    · obtain ⟨rfl, e4, e5⟩ := e3
      have sh := chosen_shape ev
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inl ⟨_, rfl, _, by rw [nx, ev]; rfl, e5, ?_, by simpa using h4, sh.1.trans h5, sh.2.trans h6⟩
      simp only [e2, Slice.set_val_eq]
      exact forall₂_set h3 _ e4
    · subst e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [byHolder, er _ (by rw [ev]; rfl)]
  · rintro it it' ⟨x, T⟩ e ⟨z, h1, h2, h3⟩
    simp only [relay.take_chosen_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h1
    simp only [byHolder, h1]
    exact ⟨rfl, h2, h3⟩

theorem hand_chosen_spec (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] {r d z calls lanes} (T p : Slice Text) (i : Usize)
    (hP : Formed d.plan) (hi : i.val < d.plan.nodes.val.length) (hρ : ρ = (nodeAt d.plan i.val).ring)
    (ho : ∃ run, (nodeAt d.plan i.val).op = .Chosen run) (h : OnTable r d T.val p.val z calls lanes) (hc : calls < 2 ^ 50) (hl : lanes < 2 ^ 48) :
    relay.Relay.hand_chosen H r i T p ⦃ o r' T' p' =>
      Phase r d (d.chosen z i.val) (calls + 1) (lanes + (nodeAt d.plan i.val).count.val) (·.held = z.held) o r' T' p' ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 H.BaseInst⟩
  have um := Calls.wide
  have sm := hP.terms.small
  have ms := hP.mass; have := Build.count_le d.plan i.val; have := Build.nodes_le d.plan
  have cw : coords ρ ≤ 8 := by cases ρ <;> simp [coords]
  have : d.plan.terms.n.val * coords ρ ≤ 254 * 8 := Nat.mul_le_mul (by omega) cw
  obtain ⟨run, ho⟩ := ho
  obtain ⟨-, -, n1, n2⟩ := hP.nodes _ hi
  simp only [ho] at n2
  have use : InUse d.plan.terms ρ (.Aimed (nodeAt d.plan i.val).shape) := by
    rcases n1 with a | a
    · exact .inl (hρ ▸ a)
    · rcases n2.2.2.1 with b | b <;> simp [b] at a
  unfold relay.Relay.hand_chosen
  rw [h.names.1, Build.idx _ _ hi, ← Build.nodeAt_lt hi]
  simp only [bind_tc_ok]
  step as ⟨q, eq⟩
  subst eq
  step as ⟨w, ew⟩
  rw [← ew] at this
  step as ⟨m, em⟩
  rw [ew] at em this
  step with Calls.Planes.new_spec H.BaseInst m (nodeAt d.plan i.val).count (by omega) (by omega) as ⟨x, hx⟩
  rw [em] at hx
  step with take_chosen_spec H.BaseInst (hρ ▸ n2.2.1) _ i T z.texts x _ hP hi h.texts.1 h.texts.2 hx rfl rfl as ⟨o, T', x', e⟩
  simp only [Desk.chosen, ← hρ]
  split at e <;> rename_i ev <;> rw [ev]
  · rename_i y
    obtain ⟨rfl, e1, e2, e3, e4, e5⟩ := e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
    have h' : OnTable r d T'.val p.val { z with texts := y.2 } calls lanes := { h with texts := ⟨e2, e3.trans h.texts.2⟩ }
    step with hand_table H.BaseInst p h' hP.terms _ (nodeAt d.plan i.val).count i (some x') none (some _) none use (by simp) (by omega) e1 trivial
      ⟨by omega, by rintro _ ⟨⟩; exact ⟨e4, e5⟩, by rintro _ ⟨⟩⟩ hc hl as ⟨u, f, p', hu, ht⟩
    rw [h.names.1] at ht
    exact ⟨rfl, ht, rfl, rfl⟩
  · subst e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
    exact ⟨rfl, rfl, rfl⟩
end

variable [W : Fact Words64]
/-- The turn of node i in the pass over all nodes. It changes the table only at a chosen vector. -/
def chosenTurn (d : Desk) (z : Table) (i : ℕ) : Except Abort Table := if ∃ run, (nodeAt d.plan i).op = .Chosen run then d.chosen z i else pure z
theorem chosen_any_spec {r d z calls lanes} (T p : Slice Text) (i : Usize) (hP : Formed d.plan) (hi : i.val < d.plan.nodes.val.length)
    (h : OnTable r d T.val p.val z calls lanes) (hc : calls < 2 ^ 50) (hl : lanes < 2 ^ 48) :
    relay.Relay.chosen_any r i T p ⦃ o r' T' p' =>
      Phase r d (chosenTurn d z i.val) (calls + 1) (lanes + (nodeAt d.plan i.val).count.val) (·.held = z.held) o r' T' p' ⦄ := by
  unfold relay.Relay.chosen_any
  rw [h.names.1, Build.idx _ _ hi, ← Build.nodeAt_lt hi]
  simp only [bind_tc_ok]
  by_cases c : ∃ run, (nodeAt d.plan i.val).op = .Chosen run
  · have key := fun {Self ty} (H : base.Held Self (UScalar ty)) [HeldLaws H (nodeAt d.plan i.val).ring] =>
      hand_chosen_spec H T p i hP hi rfl c h hc hl
    rw [chosenTurn, if_pos c]
    obtain ⟨run, c⟩ := c
    have n2 := (hP.nodes _ hi).2.2.2
    simp only [c] at n2 ⊢
    have := n2.2.1
    generalize (nodeAt d.plan i.val).ring = ρ at key this ⊢
    cases ρ <;> first | exact key _ | exact absurd rfl this
  · rw [chosenTurn, if_neg c]
    split <;> first | exact absurd ⟨_, ‹_›⟩ c | exact (spec_ok _).2 ⟨rfl, h.mono (by omega) (by omega), rfl, rfl⟩

omit W in
theorem foldlM_filter' {σ ι ε : Type} (f : σ → ι → Except ε σ) (p : ι → Prop) (l : List ι) (z : σ) :
    (l.filter fun i => p i).foldlM f z = l.foldlM (fun z i => if p i then f z i else pure z) z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => by_cases c : p i <;> simp [List.filter_cons, c, ih]

theorem chosen_spec (r : relay.Relay) (d : Desk) (texts replies : Slice Text) (z : Table) (hP : Formed d.plan)
    (h : OnTable r d texts.val replies.val z d.plan.pools.val.length (2 ^ 36)) :
    relay.Relay.chosen r texts replies ⦃ o r' texts' replies' => Phase r d ((chosenAt d.plan).foldlM d.chosen z)
      (d.plan.pools.val.length + d.plan.nodes.val.length) (2 ^ 40) (·.held = z.held) o r' texts' replies' ⦄ := by
  have ms := hP.mass; have := Build.pools_le d.plan; have := Build.nodes_le d.plan
  have sum := fun i (hi : i ≤ d.plan.nodes.val.length) => nodes_sum d.plan (l := List.range i) List.nodup_range fun j m => by simp at m; omega
  rw [chosenAt, foldlM_filter']
  change _ ⦃ o r' texts' replies' => Phase r d ((List.range _).foldlM (chosenTurn d) z) _ _ _ o r' texts' replies' ⦄
  unfold relay.Relay.chosen relay.Relay.chosen_loop
  rw [h.names.1]
  refine exit_loop _ (fun i (s : relay.Relay × Slice Text × Slice Text) => ∃ y, ((List.range d.plan.nodes.val.length).take i).foldlM (chosenTurn d) z = .ok y ∧
    OnTable s.1 d s.2.1.val s.2.2.val y (d.plan.pools.val.length + i) (2 ^ 36 + ((List.range i).map fun k => (nodeAt d.plan k).count.val).sum) ∧
    s.1.view = r.view ∧ y.held = z.held) _ _ _ ⟨z, rfl, h.mono (Nat.le_add_right ..) (Nat.le_add_right ..), rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, T, p⟩ hk e ⟨y, h1, h2, h3, h4⟩
    have hk' : k.val < d.plan.nodes.val.length := by simpa using hk
    have := sum k.val hk'.le
    simp only [relay.Relay.chosen_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with chosen_any_spec T p k hP hk' h2 (by omega) (by omega) as ⟨o, x', T', p', e3⟩
    have nx := foldlM_next (i := k.val) (by simpa using hk') h1
    have er := fun e => foldlM_error (e := e) (i := k.val) (by simpa using hk') h1
    simp only [List.getElem_range] at nx er
    unfold Phase at e3
    split at e3 <;> rename_i ev
    · obtain ⟨rfl, e4, e5, e6⟩ := e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      exact .inl ⟨_, rfl, _, nx.trans ev, by simpa [List.range_succ, Nat.add_assoc] using e4, e5.trans h3, e6.trans h4⟩
    · obtain ⟨rfl, e4, e5⟩ := e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [er _ ev]
      exact ⟨rfl, e4.trans (h2.names.1.trans h.names.1.symm), e5.trans h3⟩
  · rintro it it' ⟨x, T, p⟩ e ⟨y, h1, h2, h3, h4⟩
    simp only [relay.Relay.chosen_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have := sum _ le_rfl
    rw [List.take_of_length_le (by simp)] at h1
    rw [h1]
    simp only [alloc.vec.Vec.len_val] at h2
    exact ⟨rfl, h2.mono le_rfl ((Nat.add_le_add_left this _).trans (by omega)), h3, h4⟩

end Refine.LargeEngine
