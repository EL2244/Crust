import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Proof.Prepare.Checks.Take
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open prepare
open Refine.RangeKeys (Wide push_loop owned_get)
open Refine.RangeKeys.Spec (numbers)
open Refine.Freshet (SettingIs mem_parties)
open Refine.Freshet.Prepare (Group Checking checkingOf)
open Refine.Freshet.Prepare.Check (joined_spec front_spec leave_out_spec)
/-! # The repair of parcels -/
namespace Files


theorem fair_spec (x : Slice U8) (f : Usize) : rules.fair x f ⦃ b => b = true ↔ Fair (bytesOf x) f.val ⦄ := by
  unfold rules.fair rules.fair_loop Fair
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  by_cases h0 : x.val = []
  · obtain ⟨⟨o, it⟩, e, rfl, -⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec ⟨1#usize, x.len⟩ (by simp [h0]))
    rw [loop]
    simp [rules.fair_loop.body, e, h0]
  have hp := List.length_pos_of_ne_nil h0
  refine spec_mono (all_loop _ (fun j => x.val[j - 1]!.val < x.val[j]!.val) 1#usize x.len _ (by scalar_tac) ?_ ?_) fun r hr => ?_
  · intro i it it' c h1 h2 e
    have : i.val < x.val.length := by simpa using h2
    simp only [rules.fair_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      exact ⟨_, rfl, by simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' c e
    simp [rules.fair_loop.body, e]
  · rw [hr]
    refine and_congr (by simp) ⟨fun h j hj => ?_, fun h j h1 h2 => ?_⟩
    · have hj' : j + 1 < x.val.length := by simpa using hj
      have := h (j + 1) (by simp) (by simpa using hj')
      simpa [bytes, Fin.lt_def, hj', (by omega : j < x.val.length)] using this
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by scalar_tac⟩
      have hk : k + 1 < x.val.length := by simpa using h2
      have := h k (by simpa using hk)
      simpa [bytes, Fin.lt_def, hk, (by omega : k < x.val.length)] using this

theorem holds_spec (x : Slice U8) (d : Usize) : rules.holds x d ⦃ b => b = true ↔ d.val ∈ numbers (bytesOf x) ⦄ := by
  unfold rules.holds rules.holds_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ d.val ∈ nats (x.val.take k)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro k it it' c hk e hI
    have hk' : k.val < x.val.length := by simpa using hk
    simp only [rules.holds_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_succ_eq_append_getElem hk', nats_append, List.mem_append, ← hI]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    · step as ⟨i, hi⟩
      rw [getElem!_pos x.val k.val hk'] at hi
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← hi]
      simp [‹¬ c = true›, nats, UScalar.eq_equiv, eq_comm]
  · intro it it' c e hI
    simp only [rules.holds_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [numbers, bytes, nats] using hI⟩

variable {g : Group} {x : freshet.prepare.coordinator.Checking} {lacks : Slice (alloc.vec.Vec U8)}
theorem short_spec (hx : (checkingOf x).Ok g) (f : Usize) (hl : lacks.val.length = g.s.n) : rules.short x f lacks ⦃ r =>
    r.val.length = g.s.n ∧ ∀ l < g.s.n, (r.val[l]! = true ↔ (owned lacks.val)[l]!.length ≤ f.val ∧ (checkingOf x).Joined (l + 1)) ⦄ := by
  unfold rules.short rules.short_loop
  have hm : lacks.val.length ≤ Usize.max := lacks.property
  refine spec_mono (push_loop _ (fun l (b : Bool) => b = true ↔ (owned lacks.val)[l]!.length ≤ f.val ∧ (checkingOf x).Joined (l + 1))
    lacks.len _ rfl ?_ ?_) fun r hr => by simpa [hl] using hr
  · intro i it it' out hi e ho
    have : i.val < lacks.val.length := by simpa using hi
    simp only [rules.short_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    rw [owned_get, bytes_length, ← hv]
    split
    · step as ⟨j, hj⟩
      step with joined_spec hx j (mem_parties.2 (by omega)) as ⟨b, hb⟩
      step as ⟨o, e'⟩
      exact ⟨b, o, by rw [hb, hj]; simp; scalar_tac, e', rfl⟩
    · step as ⟨o, e'⟩
      exact ⟨false, o, by simp; scalar_tac, e', rfl⟩
  · intro it it' out e
    simp [rules.short_loop.body, e]
theorem missed_spec (y : Checking) (f : ℕ) (short : Slice Bool) (d : Usize) (hn : lacks.val.length ≤ 256)
    (hl : short.val.length = lacks.val.length)
    (hs : ∀ l < lacks.val.length, (short.val[l]! = true ↔ (owned lacks.val)[l]!.length ≤ f ∧ y.Joined (l + 1))) :
    rules.missed short lacks d ⦃ r => nats r.val = missed y f (owned lacks.val) d.val ⦄ := by
  unfold rules.missed rules.missed_loop
  have big := usize_big
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => nats r.val = (List.range k).filter fun l =>
    (owned lacks.val)[l]!.length ≤ f ∧ y.Joined (l + 1) ∧ l ≠ d.val ∧ d.val ∈ numbers (owned lacks.val)[l]!) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · intro l it it' out hk e hI
    have hk' : l.val < lacks.val.length := by simpa using hk
    have len : out.val.length ≤ l.val := by rw [← nats_length, hI]; simpa using List.length_filter_le _ (List.range l.val)
    have s := hs l.val hk'
    simp only [rules.missed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.range_succ, List.filter_append, ← hI, List.filter_singleton]
    step as ⟨b, hb⟩
    rw [← hb] at s
    split
    · split
      · step as ⟨v, hv⟩
        step with holds_spec v.deref d as ⟨c, hc⟩
        rw [show bytesOf v.deref = (owned lacks.val)[l.val]! by rw [owned_get, ← hv]; simp [bytesOf]] at hc
        split
        · simp only [lift, bind_tc_ok]
          step as ⟨o, e'⟩
          refine ⟨_, rfl, ?_⟩
          rw [decide_eq_true ⟨(s.1 ‹_›).1, (s.1 ‹_›).2, by scalar_tac, hc.1 ‹_›⟩, e', nats_append]
          simp [nats]; scalar_tac
        · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false fun h => ‹¬ c = true› (hc.2 h.2.2.2)]; simp⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false fun h => by have := h.2.2.1; scalar_tac]; simp⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false fun h => ‹¬ b = true› (s.2 ⟨h.1, h.2.1⟩)]; simp⟩
  · intro it it' out e hI
    simp only [rules.missed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [missed, owned] using hI⟩

theorem fetches_spec {y} (hy : SettingIs y g.s) (hx : (checkingOf x).Ok g) (hl : lacks.val.length = g.s.n) :
    rules.fetches x y lacks ⦃ r z => (checkingOf z).Ok g ∧
      (r.val.map (nats ·.val), checkingOf z) = fetches (checkingOf x) g.s (owned lacks.val) ⦄ := by
  have big := usize_big
  have hn : g.s.n ≤ 128 := hy.ok.2
  unfold rules.fetches rules.fetches_loop
  step with short_spec hx y.f hl as ⟨short, s1, s2⟩
  rw [hy.f] at s2
  let M := missed (checkingOf x) g.s.f (owned lacks.val)
  let Out (i : ℕ) : Prop := g.s.f < (M i).length ∨ (checkingOf x).fronts[i]! = []
  refine index_loop _ (fun k (w : _ × alloc.vec.Vec (alloc.vec.Vec U8)) => (checkingOf w.1).Ok g ∧
    (∀ j ≥ k, (checkingOf w.1).fronts[j]! = (checkingOf x).fronts[j]!) ∧
    w.2.val.map (nats ·.val) = (List.range k).map (fun i => if Out i then [] else M i) ∧
    checkingOf w.1 = ((List.range k).filter Out).foldl (fun y i => y.leaveOut (i + 1)) (checkingOf x)) _ _ _ _ (by simp)
    ⟨hx, fun _ _ => rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨z, out⟩ hi e ⟨ok', same, h1, h2⟩
    dsimp only at ok' same h1 h2
    rw [hy.n] at hi
    have len : out.val.length = i.val := by simpa using congrArg List.length h1
    simp only [rules.fetches_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with missed_spec (lacks := lacks) (checkingOf x) g.s.f short.deref i (by omega) (by simp [s1, hl]) (by simpa [hl] using s2) as ⟨m, hm⟩
    have left (h : Out i.val) : (do
        let j ← i + 1#usize
        let z' ← freshet.prepare.coordinator.Checking.leave_out z j
        let o ← alloc.vec.Vec.push out (alloc.vec.Vec.new U8)
        ok (ControlFlow.cont (it', z', o)) : 
          Result (ControlFlow _ (alloc.vec.Vec (alloc.vec.Vec U8) × freshet.prepare.coordinator.Checking))) ⦃ r =>
        ∃ w : _ × alloc.vec.Vec (alloc.vec.Vec U8), r = .cont (it', w) ∧ (checkingOf w.1).Ok g ∧
          (∀ j ≥ i.val + 1, (checkingOf w.1).fronts[j]! = (checkingOf x).fronts[j]!) ∧
          w.2.val.map (nats ·.val) = (List.range (i.val + 1)).map (fun i => if Out i then [] else M i) ∧
          checkingOf w.1 = ((List.range (i.val + 1)).filter Out).foldl (fun y i => y.leaveOut (i + 1)) (checkingOf x) ⦄ := by
      step as ⟨j, hj⟩
      step with leave_out_spec ok' j (mem_parties.2 (by omega)) as ⟨z', hz, ok''⟩
      step as ⟨o, ho⟩
      refine ⟨(z', o), rfl, ok'', fun k hk => ?_, ?_, ?_⟩
      · rw [← same k (by omega), hz, hj]
        simp [Checking.leaveOut, List.getElem?_set_ne (by omega : i.val ≠ k)]
      · simp [ho, h1, List.range_succ, h, show nats ([] : List U8) = [] from rfl]
      · rw [List.range_succ, List.filter_append, List.filter_singleton, decide_eq_true h, List.foldl_append, ← h2, hz, hj]; rfl
    have ml : m.val.length = (M i.val).length := by rw [← nats_length, hm]
    split
    · exact left (.inl (by have := hy.f; scalar_tac))
    · step as ⟨j, hj⟩
      step with front_spec ok' j (mem_parties.2 (by omega)) as ⟨s, hs⟩
      rw [hj, Nat.add_sub_cancel, same _ le_rfl] at hs
      step as ⟨b, hb⟩
      split
      · exact left (.inr (by rw [← hs]; simp_all))
      · have no : ¬ Out i.val := fun h => h.elim (fun c => by have := hy.f; scalar_tac) fun c => by
          rw [← hs] at c; simp_all [bytes]
        step as ⟨o, ho⟩
        refine ⟨(z, o), rfl, ok', fun k hk => same k (by omega), ?_, ?_⟩
        · simp [ho, h1, List.range_succ, no, hm, M]
        · rw [List.range_succ, List.filter_append, List.filter_singleton, decide_eq_false no, cond_false, List.append_nil, ← h2]
  · rintro it it' ⟨z, out⟩ e ⟨ok', -, h1, h2⟩
    simp only [rules.fetches_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ok', ?_⟩
    rw [hy.n] at h1 h2
    exact Prod.ext h1 h2

end Files
end Refine.ChainLocked
