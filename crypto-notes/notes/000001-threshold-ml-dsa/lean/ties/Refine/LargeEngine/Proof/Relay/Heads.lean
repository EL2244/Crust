import Refine.LargeEngine.Proof.Relay.Show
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

variable [W : Fact Words64]
theorem xorAll_length {l : List Bytes} (h : ∀ x ∈ l, x.length = 32) : (xorAll l).length = 32 := by
  induction l using List.reverseRecOn with
  | nil => simp [xorAll, zeros]
  | append_singleton l y ih => rw [Pairs.xorAll_snoc, Pairs.xorBytes_length, ih fun x m => h x (by simp [m]), h y (by simp)]; rfl
theorem sumToward_length {m : List Bytes} {a v : ℕ} (hv : v < m.length) (h : ∀ x ∈ m, a + 32 * (m.length - 1) ≤ x.length) :
    (sumToward m a v).length = 32 := xorAll_length fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j1, j2⟩ := Pairs.mem_others.1 hj
  have := h _ (List.getElem_mem j1)
  rw [part, Pairs.total_const, List.getD_eq_getElem _ _ j1]
  simp only [List.length_take, List.length_drop]
  split <;> omega
theorem handed_length (n : ℕ) (l : List list.Part) (m : List Bytes) : (handed n l m).length ≤ handedBytes l := by
  rw [handed, handedBytes, List.length_flatMap]
  have e : (l.map fun p => (p.degree.val + 1) * partBytes p) = l.zipIdx.map fun p => (p.1.degree.val + 1) * partBytes p.1 := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
    rfl
  rw [e]
  refine List.sum_le_sum fun p _ => ?_
  rw [List.length_flatMap]
  refine (Pairs.sum_le (c := partBytes p.1) fun j _ => by simp).trans ?_
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by simp)

theorem partsAt_ok {P : Plan} (h : Formed P) (σ : Stage) : PartsOk (partsAt P σ) := by
  have := h.terms.small; have := h.terms.majority
  refine ⟨?_, fun p m => ?_⟩
  · simp only [partsAt, listedParts, List.length_map]
    exact (List.length_filter_le ..).trans ((tests_le h).trans (by norm_num))
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 mx
    have : degreeOf T.ring / coords T.ring ≤ 256 := by cases T.ring <;> simp [degreeOf, coords]
    have : (if σ = .Form then deg P.terms else P.terms.f.val) < 256 := by split <;> omega
    dsimp only
    rw [Build.word_small (by omega), Build.word_small (by omega)]
    omega
theorem listed_spec {P : Plan} (h : Formed P) (σ : Stage) : places.listed P σ ⦃ r => r.val = partsAt P σ ⦄ :=
  spec_mono ((ordered_holds W.out P h).2.2.2.2 σ).2 fun r e => by rw [partsAt, ← e, List.map_map]; simp [Function.comp_def]

theorem tails_spec (m : Slice (alloc.vec.Vec U8)) (head : Usize) (hm : ∀ b ∈ m.val, b.val.length < 2 ^ 48) (hn : m.val.length ≤ 256) :
    relay.tails m head ⦃ o => if ∃ b ∈ owned m.val, b.length < head.val then o = .Err .Malformed else
      ∃ T, o = .Ok T ∧ List.Forall₂ Reads T.val ((owned m.val).map fun b => textOf (b.drop head.val)) ⦄ := by
  have um := Calls.wide
  unfold relay.tails relay.tails_loop
  refine exit_loop _ (fun i (T : alloc.vec.Vec Text) => (∀ b ∈ m.val.take i, head.val ≤ b.val.length) ∧
    List.Forall₂ Reads T.val ((owned (m.val.take i)).map fun b => textOf (b.drop head.val))) _ _ _ ⟨by simp, .nil⟩ ?_ ?_
  · rintro j it it' T hj e ⟨h1, h2⟩
    have hj' : j.val < m.val.length := by simpa using hj
    have := h2.length_eq
    simp only [owned, List.length_map, List.length_take] at this
    simp only [relay.tails_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, ev⟩
    have := hm v (ev ▸ List.getElem_mem _)
    split <;> rename_i c
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [if_pos ⟨bytes v.val, List.mem_map_of_mem (ev ▸ List.getElem_mem _), by simpa using c⟩]
    · have c' : head.val ≤ v.val.length := by simpa using c
      step as ⟨v', ev'⟩
      obtain rfl : v' = v := ev'.trans ev.symm
      step as ⟨s, es, es'⟩
      step as ⟨t, et⟩
      step as ⟨T', eT⟩
      rw [List.take_succ_eq_append_getElem hj', ← ev]
      refine .inl ⟨_, rfl, fun b hb => ?_, ?_⟩
      · rcases List.mem_append.1 hb with hb | hb
        · exact h1 b hb
        · exact List.mem_singleton.1 hb ▸ c'
      · simp only [eT, owned, List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append h2 (.cons (by rwa [es, bytes_drop] at et) .nil)
  · rintro it it' T e ⟨h1, h2⟩
    simp only [relay.tails_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1 h2
    refine ⟨_, rfl, ?_⟩
    rw [if_neg (by
      rintro ⟨_, hb, c⟩
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
      have := h1 b hb'; simp at c; omega)]
    exact ⟨_, rfl, h2⟩

theorem all_done_spec (T : Slice Text) (L : List Bits) (h : List.Forall₂ Reads T.val L) :
    relay.all_done T ⦃ o => o = if ∃ l ∈ L, ¬ Spent l then .Err .Malformed else .Ok () ⦄ := by
  have l := h.length_eq
  unfold relay.all_done relay.all_done_loop
  refine span_scan stepsSize _ (fun i => ∀ x ∈ L.take i, Spent x) _ _ _ (by simp) ?_ ?_
  · intro j it it' _ hj e h1
    have hj' : j.val < L.length := by simpa [l] using hj
    simp only [relay.all_done_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, et⟩
    have rd : Reads t L[j.val] := by rw [et, ← List.getD_eq_getElem _ [] hj']; exact forall₂_at h _ _
    step with Calls.Text.done_spec t _ rd as ⟨o, eo⟩
    by_cases c : Spent L[j.val] <;> simp only [eo, c, if_true, if_false, branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
    · refine .inl ⟨trivial, fun x hx => ?_⟩
      rw [List.take_succ_eq_append_getElem hj'] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h1 x hx
      · exact List.mem_singleton.1 hx ▸ c
    · exact .inr (by rw [if_pos ⟨_, List.getElem_mem hj', c⟩])
  · intro it it' e h1
    simp only [relay.all_done_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [l])] at h1
    have : ¬ ∃ l ∈ L, ¬ Spent l := fun ⟨x, hx, c⟩ => c (h1 x hx)
    rw [if_neg this]
    exact ⟨_, rfl, rfl⟩

theorem cut_spec (m : Slice (alloc.vec.Vec U8)) (head n : Usize) (v : alloc.vec.Vec (alloc.vec.Vec U8)) (hv : v.val = []) (hn : m.val.length = n.val) :
    relay.Relay.heads_loop0 ⟨0#usize, n⟩ m v head ⦃ r => owned r.val = (owned m.val).map (·.take head.val) ⦄ := by
  have um := Calls.wide
  have := n.hBounds
  unfold relay.Relay.heads_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec (alloc.vec.Vec U8)) => owned x.val = (owned (m.val.take i)).map (·.take head.val))
    _ _ _ _ (by simp) (by simp [hv, owned]) ?_ ?_
  · intro j it it' x hj e h
    have := congrArg List.length h
    simp only [owned, List.length_map, List.length_take] at this
    simp only [relay.Relay.heads_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    obtain rfl : a' = a := ea'.trans ea.symm
    step as ⟨k, ek⟩
    step as ⟨s, es, es'⟩
    step as ⟨c, ec⟩
    step as ⟨x', ex⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), ← ea]
    simp only [owned, ex, List.map_append, List.map_cons, List.map_nil] at h ⊢
    rw [h, ec, es, ek]
    simp [bytes_take, List.slice]
  · intro it it' x e h
    simp only [relay.Relay.heads_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at h⟩

/-- What the starts of the replies are. -/
def Heads (d : Desk) (σ : Stage) (a : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) (x : List Bytes × ℕ) : Prop :=
  owned a.1.val = x.1 ∧ a.2.val = x.2 ∧ x.1.length = d.plan.terms.n.val ∧ ∀ b ∈ x.1, b.length < 2 ^ 59 ∧ (σ = .Form ∨ σ = .Last → 32 ≤ b.length)
theorem heads_spec (r : relay.Relay) (d : Desk) (σ : Stage) (m : Slice (alloc.vec.Vec U8)) (hP : Formed d.plan) (hr : r.plan = d.plan)
    (hd : r.round.val = d.round) (hn : m.val.length = d.plan.terms.n.val) :
    relay.Relay.heads r σ m ⦃ o => Matches (Heads d σ) o (d.heads σ (owned m.val)) ⦄ := by
  have um := Calls.wide
  have sm := hP.terms.small
  have ln : (owned m.val).length = d.plan.terms.n.val := by simp [owned, hn]
  have sums : (do
      let r ← macs.sums m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => do
        let i ← d.plan.terms.n - 1#usize
        let i1 ← 32#usize * i
        ok (core.result.Result.Ok (val, i1))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec U8) × Usize) (core.convert.FromSame Abort) residual) ⦃ o =>
      Matches (Heads d σ) o ((·, 32 * (d.plan.terms.n.val - 1)) <$> macSums (owned m.val)) ⦄ := by
    step with Calls.macs.sums_spec m (by omega) as ⟨o, ho⟩
    unfold macSums at ho ⊢
    split at ho <;> rename_i c <;> cases o <;> try exact ho.elim
    · simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
      step as ⟨i, ei⟩
      step as ⟨j, ej⟩
      rw [if_pos c]
      refine ⟨ho, by simp [ej, ei], by simp [ln], fun b hb => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
      rw [sumToward_length (by simpa using hv) (by simpa using c)]
      omega
    · simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
      rw [if_neg c]; exact ho
  have lists : ∀ f : Span → Slice (alloc.vec.Vec U8) → alloc.vec.Vec (alloc.vec.Vec U8) → Usize → Result (alloc.vec.Vec (alloc.vec.Vec U8)),
      f = relay.Relay.heads_loop0 → (do
      let parts ← places.listed d.plan σ
      let (head, _) ← list.bytes d.plan.terms parts.deref
      let lists1 ← f ⟨0#usize, d.plan.terms.n⟩ m (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) d.plan.terms.n) head
      let r ← list.relay d.plan.terms parts.deref lists1.deref
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let (v, _) := val
        ok (core.result.Result.Ok (v, head))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec U8) × Usize) (core.convert.FromSame Abort) residual) ⦃ o =>
      let head := ownBytes (partsAt d.plan σ) + 32 * (d.plan.terms.n.val - 1)
      Matches (Heads d σ) o ((fun y => (y.1, head)) <$> listRelayed d.plan.terms (partsAt d.plan σ) ((owned m.val).map (·.take head))) ⦄ := by
    rintro _ rfl
    have po := partsAt_ok hP σ
    step with listed_spec hP σ as ⟨parts, hp⟩
    have po' : PartsOk parts.deref.val := by simpa [hp] using po
    step with Calls.list.bytes_spec _ parts.deref hP.terms po' as ⟨head, len, eh, el⟩
    step with cut_spec m head _ (alloc.vec.Vec.with_capacity _ d.plan.terms.n) rfl hn as ⟨l, hl⟩
    step with Calls.list.relay_spec _ parts.deref l.deref hP.terms po' as ⟨o, ho⟩
    simp only [deref_val, hp, hl] at ho eh
    rw [← eh]
    generalize hM : (owned m.val).map (·.take head.val) = M at ho
    cases ev : listRelayed d.plan.terms (partsAt d.plan σ) M <;> rw [ev] at ho <;> cases o <;> try exact ho.elim
    · simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]; exact ho
    · simp only [branchOk, branchErr, fromErr, bind_tc_ok, spec_ok]
      rename_i y a
      unfold listRelayed at ev
      split at ev
      · rename_i c
        cases e2 : openParts d.plan.terms (partsAt d.plan σ) (handed d.plan.terms.n.val (partsAt d.plan σ) M) <;> rw [e2] at ev <;> cases ev
        refine (spec_ok _).2 ⟨ho.1, rfl, by simp, fun b hb => ?_⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
        have := handed_length d.plan.terms.n.val (partsAt d.plan σ) M
        have := (Pairs.sizes_le po).2
        rw [List.length_append, sumToward_length (by simpa [c.1] using hv) (fun x hx => by rw [c.2 x hx, c.1])]
        omega
      · cases ev
  unfold relay.Relay.heads Desk.heads
  have two : r.round ≤ 2#usize ↔ r.round.val ≤ 2 := by simp
  simp only [stageEq, bind_tc_ok, hr, ← hd, two, decide_eq_true_eq]
  by_cases c : r.round.val ≤ 2
  · simp only [c, if_true, true_or]; exact sums
  by_cases e : σ = .Echo
  · simp only [c, eq_true e, if_true, if_false, or_true]; exact sums
  by_cases f : σ = .Form
  · simp only [c, eq_false e, eq_true f, if_true, if_false, or_self, true_or]; exact lists _ rfl
  by_cases l : σ = .Last
  · simp only [c, eq_false e, eq_false f, eq_true l, if_true, if_false, or_self, or_true]; exact lists _ rfl
  simp only [c, eq_false e, eq_false f, eq_false l, if_false, or_self]
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) d.plan.terms.n (Rust.vec_clone _) as ⟨v, hv, hv'⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  · by_cases g : σ = .Notes <;> simp [g]; omega
  refine ⟨by simp [hv, owned], by by_cases g : σ = .Notes <;> simp [g, ei], by simp, fun b hb => ?_⟩
  obtain rfl := List.eq_of_mem_replicate hb
  simp [f, l]

end Refine.LargeEngine
