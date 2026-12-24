import Refine.LargeEngine.Proof.Run.Take.Slices
import Refine.LargeEngine.Proof.Run.Take.Tests
import Refine.LargeEngine.Proof.Run.Take.Cut
/-! The state after a reply, the sizes that the check reads, and the end. -/
noncomputable section
namespace Refine.LargeEngine.Reply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof

/-- What take gives. -/
def Taken (r : run.Run) (s : Party) (y : Except Abort Party) (o : core.result.Result Unit Abort) (r' : run.Run) : Prop :=
  r'.plan = r.plan ∧ r'.round = r.round ∧ match y with
    | .ok x => o = .Ok () ∧ x.plan = s.plan ∧ x.me = s.me ∧ x.round = s.round ∧
        ∀ i : Usize, i.val = s.round + 1 → Primed { r' with round := i } { x with round := x.round + 1 }
    | .error e => o = .Err e
theorem rounds_eq (P : Plan) : rounds P = P.last.val + levels P + 5 := by unfold rounds; omega
theorem unsent {P : Plan} {me l : ℕ} {x : check.Prover} {c : Proving} {sent : Prop} (h : Proves P me x c l sent) : Proves P me x c l False :=
  ⟨h.roles, h.tests, fun r hr => { h.staged r hr with kept := False.elim }⟩

variable {r : run.Run} {s : Party}
theorem prover_some (h : IsParty r s) (hs : s.Ready) (hp : ¬ s.Passed) (hr : s.plan.last.val + 1 < s.round) : ∃ x c, r.prover = some x ∧
    s.prover = some c ∧ Proves s.plan s.me x c (min (s.round - s.plan.last.val - 2) (levels s.plan)) (s.round + 3 < rounds s.plan) := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (hs.prover.2 ⟨hr, hp⟩)
  have := h.prover
  cases e' : r.prover <;> rw [e, e'] at this
  exacts [this.elim, ⟨_, c, rfl, e, this⟩]
theorem after_slices (h : IsParty r s) (hs : s.Ready) (hr : s.round ≤ s.plan.last.val) {r' : run.Run} (e : Same r r') {x : List Vector}
    (h1 : AreData r'.points.val x) (h2 : Filled s.plan x fun i => (nodeAt s.plan i).ready.val ≤ s.round) (h3 : TurnsOk s.plan.terms r'.turns)
    (h4 : r'.turns.val.length ≤ 16 * callsBefore s.plan (s.round + 1)) {a : Digest} (ha : bytes a.val = chained s.round s.view []) :
    Taken r s (.ok ({ s with points := x }.moved [])) (.Ok ()) { r' with view := a } := by
  have := rounds_eq s.plan; have := hs.plan.2.2.1
  have live : ¬ s.Passed := mt stage_over.1 (by omega)
  have n1 : s.prover = none := Option.not_isSome_iff_eq_none.1 (mt hs.prover.1 (by omega))
  have n2 : r.prover = none := by
    have := h.prover
    cases e' : r.prover <;> rw [n1, e'] at this
    exact this.elim
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.names
  rw [e]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => ⟨⟨⟨a1, a2, a3, hi, a5⟩, ⟨ha, h.bytes.2⟩, h1, h.drafts, ⟨h3, h4⟩, ?_, h.lists⟩,
    ⟨⟨hs.plan.1, hs.plan.2.1, Nat.le_add_left .., show s.round + 1 ≤ rounds s.plan + 1 by omega⟩, ⟨?_, hs.bytes.2⟩,
      filled_mono h2 fun j _ c => Nat.le_of_lt_succ c.1, fun _ => hs.drafts live, ?_, hs.listed, fun c => ?_⟩, show 2 ≤ s.round + 1 by omega, fun c => ?_⟩⟩
  · simp only [Party.moved, n1, n2]
  · show (chained s.round s.view []).length = 64
    rw [← ha]; simp
  · simp only [Party.moved, n1]; simp; omega
  · have : s.round + 1 = rounds s.plan := stage_last.1 c
    omega
  · have : s.round + 1 + 1 = rounds s.plan := stage_blind.1 c
    omega
theorem after_check (h : IsParty r s) (hs : s.Ready) (hr : s.plan.last.val < s.round) (hr' : s.round < rounds s.plan) {a : Digest}
    {n : Array U8 32#usize} {p : check.Prover} {l : alloc.vec.Vec base.Data} {V N : Bytes} {c : Proving} {L : List Vector} (ha : bytes a.val = V)
    (hn : bytes n.val = N) (hp : Proves s.plan s.me p c (min (s.round + 1 - s.plan.last.val - 2) (levels s.plan)) False) (hl : AreData l.val L)
    (h1 : s.round + 1 = rounds s.plan → List.Forall₂ (fun x v => Sized v x.1 1 (degreeOf x.1)) (rowsIn s.plan) L)
    (h2 : s.round + 2 = rounds s.plan →
      List.Forall₂ (fun x v => Sized v x.1 (s.plan.terms.slots.val * coords x.1) (degreeOf x.1)) (rowsIn s.plan) L) :
    Taken r s (.ok { s with view := V, note := N, prover := some c, last := L }) (.Ok ())
      { r with view := a, note := n, prover := some p, last := l } := by
  have := hs.plan.1.last
  have live : ¬ s.Passed := mt stage_over.1 (by omega)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.names
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => ⟨⟨⟨a1, a2, a3, hi, a5⟩, ⟨ha, hn⟩, h.points, h.drafts, ⟨h.turns.1, h.turns.2.trans ?_⟩, hp,
    h.lists.1, hl⟩, ⟨⟨hs.plan.1, hs.plan.2.1, Nat.le_add_left .., show s.round + 1 ≤ rounds s.plan + 1 by omega⟩,
      ⟨ha ▸ by simp, hn ▸ by simp⟩, filled_mono hs.points fun j hj _ => ⟨?_, by omega⟩, fun _ => hs.drafts live, ?_, hs.listed, fun c => h1 (stage_last.1 c)⟩,
      show 2 ≤ s.round + 1 by omega, fun c => h2 (stage_blind.1 c)⟩⟩
  · dsimp only
    rw [callsBefore_succ _ (by omega)]; omega
  · have := (hs.plan.1.nodes j hj).2.1
    omega
  · exact iff_of_true rfl ⟨Nat.succ_lt_succ hr, mt stage_over.1 (show ¬ rounds s.plan < s.round + 1 by omega)⟩
theorem after_last (h : IsParty r s) (hs : s.Ready) (hr : s.round = rounds s.plan) {v} (hv : AreData v.val (s.points.map Vector.cut)) :
    Taken r s (.ok { s with prover := none, drafts := [], points := s.points.map Vector.cut }) (.Ok ())
      { r with points := v, drafts := alloc.vec.Vec.new _, prover := none } := by
  have := hs.plan.1.last; have := rounds_eq s.plan
  have past : stage s.plan (s.round + 1) = .Over := stage_over.2 (by omega)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.names
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => ⟨⟨⟨a1, a2, a3, hi, a5⟩, h.bytes, hv, .nil, ⟨h.turns.1, h.turns.2.trans ?_⟩, trivial,
    h.lists⟩, ⟨⟨hs.plan.1, hs.plan.2.1, Nat.le_add_left .., show s.round + 1 ≤ rounds s.plan + 1 by omega⟩, hs.bytes,
      filled_mono (filled_digits hs.points) fun j hj _ => ⟨?_, by omega⟩, fun c => (c past).elim, iff_of_false nofun fun c => c.2 past, hs.listed,
      fun c => nomatch past.symm.trans c⟩, show 2 ≤ s.round + 1 by omega, fun c => nomatch past.symm.trans c⟩⟩
  · dsimp only
    rw [callsBefore_succ _ (by omega)]; omega
  · have := (hs.plan.1.nodes j hj).2.1
    omega

/-! ## Sizes -/
section
variable {P : Plan} {c : Proving} {v : List Vector}
theorem fits_roles {α : Type} {l : List α} {f : α → Ring} {planes count : Ring → ℕ} (e : c.map (·.ring) = l.map f)
    (h : List.Forall₂ (fun x v => Sized v (f x) (planes (f x)) (count (f x))) l v) : FitsRoles c v planes count := by
  have := (List.forall₂_map_left_iff (R := fun ρ v => Sized v ρ (planes ρ) (count ρ)) (f := f)).2 h
  rw [← e] at this
  exact List.forall₂_map_left_iff.1 this
theorem shown_form (h : List.Forall₂ (fun x v => Sized v x.1 x.2.1 x.2.2) (shown P .Form) v) :
    List.Forall₂ (fun x v => Sized v x.1 (P.terms.slots.val * coords x.1) (degreeOf x.1)) (rowsIn P) v := by
  rw [shown_eq, show shownBy P .Form = fun x => [(x.1, P.terms.slots.val * coords x.1, degreeOf x.1)] from rfl, ← List.map_eq_flatMap] at h
  exact List.forall₂_map_left_iff.1 h
theorem shown_blind (h : List.Forall₂ (fun x v => Sized v x.1 x.2.1 x.2.2) (shown P .Blind) v) :
    List.Forall₂ (fun x v => Sized v x.1 1 (degreeOf x.1)) (rowsIn P) v := by
  rw [shown_eq, show shownBy P .Blind = fun x => [(x.1, 1, degreeOf x.1)] from rfl, ← List.map_eq_flatMap] at h
  exact List.forall₂_map_left_iff.1 h
theorem shown_level (hP : Formed P) (e : c.map (·.ring) = (rowsIn P).map (·.1)) {l : Usize}
    (h : List.Forall₂ (fun x v => Sized v x.1 x.2.1 x.2.2) (shown P (.Level l)) v) : FitsRoles (c.filter (HasLevel P l.val)) v (fun _ => 1)
      fun ρ => degreeOf ρ * (2 * (layout P.steps.val ρ).blocks[l.val]! - 2) := by
  have e1 : shown P (.Level l) = ((rowsIn P).map (·.1)).flatMap fun ρ => if l.val < (layout P.steps.val ρ).blocks.length then
      [(ρ, 1, degreeOf ρ * (2 * (layout P.steps.val ρ).blocks[l.val]! - 2))] else [] := by
    rw [shown_eq, List.flatMap_map]
    refine List.flatMap_congr fun x hx => ?_
    obtain ⟨-, -, -, -, -, k⟩ := rowsIn_ok hP hx
    rw [← k, nats_length]; rfl
  rw [e1, ← e] at h
  clear e e1
  induction c generalizing v with
  | nil => cases h; exact .nil
  | cons x c ih =>
    rw [List.map_cons, List.flatMap_cons] at h
    by_cases k : HasLevel P l.val x
    · rw [if_pos (show _ < _ from k)] at h
      rw [List.filter_cons_of_pos (by simpa using k)]
      cases h with | cons a b => exact .cons a (ih b)
    · rw [if_neg (show ¬ _ < _ from k)] at h
      rw [List.filter_cons_of_neg (by simpa using k)]
      exact ih h
theorem parts_rings (P : Plan) : (partsAt P .Last).map (·.ring) = (rowsIn P).map (·.1) := by
  simp [partsAt, listedParts, rowsIn_rings, Function.comp_def]
theorem parts_last (hP : Formed P) {p : list.Part} (h : p ∈ partsAt P .Last) : p.ring ≠ .Huge ∧ p.count.val = degreeOf p.ring / coords p.ring := by
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (show p.ring ∈ (rowsIn P).map (·.1) from parts_rings P ▸ List.mem_map_of_mem h)
  obtain ⟨-, -, -, -, k, -⟩ := rowsIn_ok hP hx
  refine ⟨e ▸ k, ?_⟩
  simp only [partsAt, listedParts, List.map_map, List.mem_map] at h
  obtain ⟨T, -, rfl⟩ := h
  exact Build.word_small ((Nat.div_le_self ..).trans_lt (by have := ring_sizes T.ring; omega))
end

/-! ## The end -/
variable [W : Fact Words64]
theorem first_slot_spec (ρ : Ring) (d : base.Data) (g : Grid) (hρ : ρ ≠ .Huge) (h : IsData d (some (ρ, g))) (hg : coords ρ ≤ g.planes) :
    run.first_slot ρ d ⦃ x => IsData x (some (ρ, g.rows 0 (coords ρ))) ⦄ := by
  cases ρ <;> first | exact absurd rfl hρ | skip
  all_goals
    simp only [run.first_slot]
    refine spec_bind (Calls.seen_spec _ d g h) fun x ⟨hx, _⟩ => ?_
    step with Calls.Ring.planes_spec as ⟨i, hi⟩
    refine spec_bind (Calls.Planes.rows_spec _ x g hx 0#usize i (by simpa [hi] using hg)) fun y hy => ?_
    rw [hi] at hy
  exacts [spec_mono (Calls.Held.hold_spec onBit y) fun _ k => (k.2 _).2 hy, spec_mono (Calls.Held.hold_spec onSmall y) fun _ k => (k.2 _).2 hy,
    spec_mono (Calls.Held.hold_spec onWide y) fun _ k => (k.2 _).2 hy, spec_mono (Calls.Held.hold_spec onQ y) fun _ k => (k.2 _).2 hy]
/-- The values in slot 0. -/
def firstSlots (P : Plan) (v : List Vector) : List Vector :=
  ((partsAt P .Last).zip v).map fun x => some (x.1.ring, x.2.grid.rows 0 (coords x.1.ring))
theorem end_spec (h : IsParty r s) (hs : s.Ready) (hr : s.round = rounds s.plan) (slots : Slice base.Data) (v : List Vector) (hv : AreData slots.val v)
    (hz : List.Forall₂ (fun p v => Sized v p.ring (s.plan.terms.slots.val * coords p.ring) p.count.val) (partsAt s.plan .Last) v) :
    run.Run.end r slots ⦃ o r' => Taken r s
      (if (s.prover.getD []).Passes (firstSlots s.plan v) s.last then .ok { s with prover := none, drafts := [], points := s.points.map Vector.cut }
        else .error .Test) o r' ⦄ := by
  have hP := hs.plan.1
  have := rounds_eq s.plan; have := levels_ok hP; have := Build.umax; have := (parts_ok hP .Last).1; have := hz.length_eq; have := hv.length_eq
  have := Supply.sizes hP.terms
  obtain ⟨x, c, e1, e2, hc⟩ := prover_some h hs (mt stage_over.1 (by omega)) (by omega)
  have len : (firstSlots s.plan v).length = (partsAt s.plan .Last).length := by simp [firstSlots]; omega
  unfold run.Run.end
  rw [h.names.1]
  step with parts_spec hP .Last as ⟨parts, ep⟩
  apply spec_bind (Pₘ := fun (u : alloc.vec.Vec base.Data) => AreData u.val (firstSlots s.plan v))
  · unfold run.Run.end_loop0
    refine index_loop _ (fun i (u : alloc.vec.Vec base.Data) => AreData u.val ((firstSlots s.plan v).take i)) _ _ _ _ (by simp) .nil ?_ ?_
    · intro i it it' u hi e hu
      have hi : i.val < (partsAt s.plan .Last).length := by simpa [ep] using hi
      have k := (forall₂_getD hz hi none).grid
      have k' := forall₂_getD hv (i := i.val) (by omega) none
      rw [k.1] at k'
      have := hu.length_eq
      rw [List.length_take] at this
      simp only [run.Run.end_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [Build.idx' (x := (partsAt s.plan .Last)[i.val]) (by simp [ep]), bind_tc_ok, Build.sidx _ _ (by omega), bind_tc_ok]
      step with first_slot_spec _ _ _ (parts_last hP (List.getElem_mem hi)).1 k' (k.2.1 ▸ Nat.le_mul_of_pos_left _ (by omega)) as ⟨d, hd⟩
      step as ⟨u', hu'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hu', List.take_succ_eq_append_getElem (len ▸ hi)]
      refine snoc₂ hu ?_
      rw [List.getD_eq_getElem _ _ (by omega)] at hd
      simpa [firstSlots] using hd
    · intro it it' u e hu
      simp only [run.Run.end_loop0.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [len, ep])] at hu
      exact (spec_ok _).2 ⟨_, rfl, hu⟩
  intro u hu
  have fit : FitsRoles c (firstSlots s.plan v) coords fun ρ => degreeOf ρ / coords ρ := by
    refine fits_roles (hc.rings.trans (parts_rings _).symm) (List.forall₂_iff_get.2 ⟨len.symm, fun i h1 h2 => ?_⟩)
    have k := (forall₂_getD hz h1 none).grid
    rw [List.getD_eq_getElem _ _ (by omega)] at k
    exact ⟨v[i].grid.rows 0 _, by simp [firstSlots]; rfl, rfl, k.2.2.trans (parts_last hP (List.getElem_mem h1)).2⟩
  rw [← Build.word_small (n := min _ _) (by omega), ← h.names.2.1] at hc
  obtain ⟨good, eg, hg⟩ := spec_imp_exists (((onCheck_holds W.out s.plan (alloc.vec.Vec.deref r.points) s.points r.me hP (by simpa using h.points)
    (hs.stands (by omega)) (h.names.2.1 ▸ hs.plan.2.1)).2 x c _ _ hc).2.2.2.2.2 (alloc.vec.Vec.deref u) (alloc.vec.Vec.deref r.last) _ _
    (by simpa using hu) fit (by simpa using h.lists.2) (fits_roles hc.rings (hs.last (stage_last.2 hr))))
  obtain ⟨cut, ec, hcut⟩ := spec_imp_exists (cut_all r.points h.points)
  simp only [e1, e2, eg, ec, bind_tc_ok, alloc.vec.Vec.clear, Option.getD_some, ← hg]
  cases good
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    exact (spec_ok _).2 ⟨h.names.1.symm, rfl, rfl⟩
  · simp only [if_true, bind_tc_ok]
    have := after_last h hs hr hcut
    rw [h.names.1] at this
    exact (spec_ok _).2 this

end Refine.LargeEngine.Reply
