import Refine.LargeEngine.Proof.Run.Start.Admits
import Refine.LargeEngine.Proof.Run.Facts
import Refine.LargeEngine.Proof.Run.Draft
import Refine.LargeEngine.Proof.Relay.Read
/-! The drafts of chosen vectors, and the points of given ones. -/
noncomputable section
namespace Refine.LargeEngine.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
variable [W : Fact Words64]

theorem choose_spec (P : Plan) (hP : Formed P) (i me : Usize) (hi : i.val < P.nodes.val.length) (hc : isChosen P i.val = true)
    (hme : me.val < P.terms.n.val) (st : supply.Streams) (s : Taps) (d : base.Data) (v : Vector) (t : Text) (l : Bits) (hs : IsStreams st s)
    (hf : s.Fit P.terms) (hd : IsData d v) (hv : Sized v (nodeAt P i.val).ring (valuesOf P (nodeAt P i.val)) (nodeAt P i.val).count.val)
    (ht : Wrote t l) (hl : l.length < 2 ^ 59) {y} (hy : choose P.terms (nodeAt P i.val).ring me.val (nodeAt P i.val).shape
      ((List.range P.terms.n.val).map (dealtBy P i.val)) v.grid s = some y) :
    run.choose P (i, me) st d t ⦃ r st' t' => IsData r (some ((nodeAt P i.val).ring, y.1)) ∧ IsStreams st' y.2.2 ∧ Wrote t' (l ++ y.2.1) ⦄ := by
  have um := Calls.wide
  have small := hP.terms.small
  have := hP.mass
  have := Build.count_le P i.val
  obtain ⟨g, rfl, gp, gc⟩ := hv
  obtain ⟨len, eo⟩ : ∃ len, (nodeAt P i.val).op = .Chosen len := by simpa [isChosen] using hc
  have ok := (hP.nodes _ hi).2.2.2
  simp only [eo] at ok
  have runs : run.choose_loop ⟨0#usize, P.terms.n⟩ P.terms.n P.terms.f P.terms.slots P.terms.base P.terms.numbers P.nodes P.steps P.pools P.last
      P.tests P.groups P.values i (alloc.vec.Vec.with_capacity _ P.terms.n) ⦃ r =>
        r.val.map runsOf = (List.range P.terms.n.val).map (dealtBy P i.val) ⦄ := by
    unfold run.choose_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec _) => x.val.map runsOf = (List.range k).map (dealtBy P i.val)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro j it it' x hj e h
      have lx : x.val.length = j.val := by simpa using congrArg List.length h
      simp only [run.choose_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with (ordered_holds W.out P hP).2.1 i j hi hj as ⟨p, hp⟩
      step as ⟨x', ex⟩
      exact ⟨_, rfl, by rw [ex, List.map_append, h, List.range_succ]; simp [hp]⟩
    · intro it it' x e h
      simp only [run.choose_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
  have un := unknowns_length P.terms (nodeAt P i.val).ring []
  have planes : g.planes = (unknowns P.terms (nodeAt P i.val).ring (.Wire (nodeAt P i.val).shape) []).length := by
    rw [gp, valuesOf]
    rcases ok.2.2.1 with e | e <;> simp [e, un]
  simp only [run.choose, uncurry_apply_pair, node_idx hi, bind_tc_ok]
  step with runs as ⟨r, hr⟩
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice _) r () = Result.ok r.slice from rfl, bind_tc_ok]
  have key : ∀ {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) [HeldLaws H (nodeAt P i.val).ring],
      (do
        let p ← base.seen H d
        let (x, st', t') ← supply.choose H.BaseInst (P.terms, me) st ((nodeAt P i.val).shape, r.slice) p t
        let d' ← H.hold x
        Result.ok (d', st', t')) ⦃ r st' t' => IsData r (some ((nodeAt P i.val).ring, y.1)) ∧ IsStreams st' y.2.2 ∧ Wrote t' (l ++ y.2.1) ⦄ := by
    intro _ _ H _
    step with seen_spec H d g hd as ⟨p, hp, _⟩
    step with (chose_holds H.BaseInst _ ok.2.1 P.terms me hP.terms hme).1 st s _ r.slice p g t l y ok.2.2.1 hs hf
      (show r.val.length = _ by simpa using congrArg List.length hr) hp planes (by omega) (fun x hx => by
        obtain ⟨j, -, e⟩ := List.mem_map.1 (hr ▸ List.mem_map_of_mem (f := runsOf) hx)
        rw [← e, gc]; exact dealtBy_ok hP hi j) ht hl (by rw [show r.slice.val = r.val from rfl, hr]; exact hy) as ⟨x, st', t', e1, e2, e3⟩
    step as ⟨d', _, e4⟩
    exact ⟨(e4 _).2 e1, e3, e2⟩
  have ne := ok.2.1
  generalize (nodeAt P i.val).ring = ρ at key ne ⊢
  cases ρ
  exacts [key onBit, key onSmall, key onWide, key onQ, (ne rfl).elim]

/-- One vector of dealChosen. -/
def chosenTurn (P : Plan) (me : ℕ) (x : List Vector × Bits × Taps) (v : ℕ × Vector) : Option (List Vector × Bits × Taps) := let n := nodeAt P v.1
  (fun y => (x.1 ++ [some (n.ring, y.1)], x.2.1 ++ y.2.1, y.2.2)) <$>
    choose P.terms n.ring me n.shape ((List.range P.terms.n.val).map (dealtBy P v.1)) v.2.grid x.2.2
def HasPoints (P : Plan) (i : ℕ) (v : Vector) : Prop := Sized v (nodeAt P i).ring (coords (nodeAt P i).ring) (nodeAt P i).count.val

theorem choose_all_spec (P : Plan) (hP : Formed P) (me : Usize) (hme : me.val < P.terms.n.val) (st : supply.Streams) (s : Taps)
    (chosen : Slice base.Data) (C : List Vector) (t : Text) (l : Bits) (hs : IsStreams st s) (hf : s.Fit P.terms) (hd : AreData chosen.val C)
    (hC : List.Forall₂ (fun i v => Sized v (nodeAt P i).ring (valuesOf P (nodeAt P i)) (nodeAt P i).count.val) (chosenAt P) C)
    (ht : Wrote t l) (hl : l.length ≤ 2 ^ 57) {y} (hy : dealChosen P me.val C s = some y) : run.choose_all P me st chosen t ⦃ r _ t' =>
      AreData r.val y.1 ∧ Wrote t' (l ++ y.2.1) ∧ List.Forall₂ (HasPoints P) (chosenAt P) y.1 ∧ y.2.1.length ≤ 2 ^ 57 ⦄ := by
  have um := Calls.wide
  have := hP.mass
  have := Build.nodes_le P
  have lc := hC.length_eq
  have ld := hd.length_eq
  have bound : ∀ k ≤ P.nodes.val.length, (((List.range k).filter (isChosen P)).map fun i => (nodeAt P i).count.val).sum ≤ mass P := fun k hk =>
    nodes_sum P (List.nodup_range.filter _) fun i hi => by simp at hi; omega
  unfold run.choose_all run.choose_all_loop
  refine index_loop _ (fun k (x : supply.Streams × Text × alloc.vec.Vec base.Data) => ∃ z, let done := (List.range k).filter (isChosen P)
    (((chosenAt P).zip C).take done.length).foldlM (chosenTurn P me.val) ([], [], s) = some z ∧ AreData x.2.2.val z.1 ∧ IsStreams x.1 z.2.2 ∧
    Wrote x.2.1 (l ++ z.2.1) ∧ List.Forall₂ (HasPoints P) done z.1 ∧ z.2.1.length ≤ 2 ^ 18 * (done.map fun i => (nodeAt P i).count.val).sum ∧
    z.2.2.Fit P.terms) _ _ _ _ (by simp) ⟨_, rfl, by simp [alloc.vec.Vec.with_capacity, AreData], hs, by simpa using ht, .nil, by simp, hf⟩ ?_ ?_
  · rintro i it it' ⟨a, b, out⟩ hi e ⟨z, h1, h2, h3, h4, h5, h6, h7⟩
    have hi' : i.val < P.nodes.val.length := by simpa using hi
    dsimp only at h2 h3 h4
    simp only [run.choose_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, node_idx hi']
    cases eo : (nodeAt P i.val).op <;> dsimp only
    case Chosen =>
      have yes : isChosen P i.val = true := by simp [isChosen, eo]
      have lt := filter_lt hi' yes
      have el := filter_at hi' yes
      rw [← chosenAt_eq] at lt
      set n := ((List.range i.val).filter (isChosen P)).length with en
      have lo : out.len.val = n := by simpa using h2.length_eq.trans h5.length_eq.symm
      have lz : n < ((chosenAt P).zip C).length := by simp; omega
      have ez : ((chosenAt P).zip C)[n] = (i.val, C.getD n none) := by
        rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega)]; exact Prod.ext el rfl
      obtain ⟨x, hx⟩ := foldlM_some lz h1 hy
      have nx := foldlM_next lz h1
      rw [hx] at nx
      simp only [ez, chosenTurn, Option.map_eq_map, Option.map_eq_some_iff] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have sz := forall₂_at hC lt none
      rw [show (chosenAt P)[n] = i.val from el] at sz
      have := bound i.val hi'.le
      have sh := choose_shape hP.terms h7 hc
      have ro := (dealtBy_ok hP hi' me.val).2.2
      rw [List.getD_eq_getElem (List.map _ _) _ (by simpa using hme), List.getElem_map, List.getElem_range] at sh
      rw [Build.sidx _ _ (by omega), bind_tc_ok]
      step with choose_spec P hP i me hi' yes hme a _ _ _ b _ h3 h7 (forall₂_at hd (i := out.len.val) (by omega) none) (lo ▸ sz) h4
        (by rw [List.length_append]; omega) (lo ▸ hc) as ⟨d, a', b', e1, e2, e3⟩
      step as ⟨out', e4⟩
      refine ⟨_, rfl, (z.1 ++ [some (_, c.1)], z.2.1 ++ c.2.1, c.2.2), ?_, e4 ▸ forall₂_snoc h2 e1, e2, by simpa using e3, ?_, ?_, sh.2.2.2.1⟩ <;> rw [filter_yes yes]
      · rw [List.length_append]; exact nx
      · exact forall₂_snoc h5 ⟨_, rfl, sh.1, sh.2.1.trans sz.grid.2.2⟩
      · simp only [List.map_append, List.sum_append, List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    all_goals
      simp only [spec_ok]
      refine ⟨_, rfl, z, ?_⟩
      rw [filter_no (by simp [isChosen, eo])]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rintro it it' ⟨a, b, out⟩ e ⟨z, h1, h2, -, h4, h5, h6, -⟩
    simp only [run.choose_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have := bound _ le_rfl
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← chosenAt_eq] at h1 h5 h6 this
    rw [List.take_of_length_le (by simp)] at h1
    obtain rfl : z = y := Option.some.inj (h1.symm.trans hy)
    exact ⟨h2, h4, h5, by omega⟩

omit W in
theorem placed_spec (P : Plan) (given : alloc.vec.Vec base.Data) (G : List Vector) (hd : AreData given.val G) (hl : (givenAt P).length = G.length) :
    run.placed P given ⦃ r => AreData r.val ((List.range P.nodes.val.length).map fun i =>
      if i ∈ givenAt P then G.getD ((givenAt P).idxOf i) none else none) ⦄ := by
  have ld := hd.length_eq
  unfold run.placed run.placed_loop
  have first := alloc.vec.from_elem_spec base.Data.Insts.CoreCloneClone .None P.nodes.len (Calls.Data.clone_eq .None)
  step with first as ⟨out, eo, _⟩
  refine index_loop _ (fun k (x : alloc.vec.Vec base.Data × alloc.vec.Vec base.Data × Usize) =>
    x.2.2.val = ((List.range k).filter (isGiven P)).length ∧ x.1.val.length = given.val.length ∧ x.1.val.drop x.2.2.val = given.val.drop x.2.2.val ∧
    AreData x.2.1.val ((List.range P.nodes.val.length).map fun i =>
      if i < k ∧ i ∈ givenAt P then G.getD ((givenAt P).idxOf i) none else none)) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, ?_⟩ ?_ ?_
  · simp [eo, AreData, List.forall₂_iff_get, IsData]
  · rintro i it it' ⟨a, b, n⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi' : i.val < P.nodes.val.length := by simpa using hi
    dsimp only at h1 h2 h3 h4
    simp only [run.placed_loop.body, e, bind_tc_ok, uncurry_apply_pair, node_idx hi']
    cases eo : (nodeAt P i.val).op <;> dsimp only
    case Given =>
      have yes : isGiven P i.val = true := by simp [isGiven, eo]
      have lt := filter_lt hi' yes
      have ix := filter_idx hi' yes
      rw [← givenAt_eq, ← h1] at lt ix
      have lb : b.val.length = P.nodes.val.length := by simpa using h4.length_eq
      have := given.property
      step as ⟨d, back, e1, e2⟩
      step as ⟨_, back', _, e3⟩
      step as ⟨n', e4⟩
      have ed : d = given.val[n.val] := by
        have := congrArg (·[0]?) h3
        simp only [List.getElem?_drop, add_zero] at this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
        exact e1.trans (Option.some.inj this)
      refine ⟨_, rfl, by rw [filter_yes yes, List.length_append, e4, h1]; rfl, by simp [e2, h2], ?_, ?_⟩
      · simp only [e2, e4, alloc.vec.Vec.set_val_eq]
        rw [List.drop_set_of_lt (by omega), ← List.drop_drop, h3, List.drop_drop]
      · have := forall₂_set h4 i.val (ed ▸ forall₂_at hd (i := n.val) (by omega) none)
        simp only [e3, alloc.vec.Vec.set_val_eq]
        refine cast (congrArg (AreData _) (Eq.symm ?_)) this
        refine List.ext_getElem (by simp) fun j h _ => ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_set]
        by_cases c : i.val = j
        · subst c
          rw [if_pos rfl, if_pos ⟨by omega, by simp [givenAt_eq, hi', yes]⟩, ix]
        · rw [if_neg c]; exact if_congr (and_congr_left' (by omega)) rfl rfl
    all_goals
      have no : isGiven P i.val = false := by simp [isGiven, eo]
      simp only [spec_ok]
      refine ⟨_, rfl, by rw [filter_no no]; exact h1, h2, h3, ?_⟩
      refine cast (congrArg (AreData _) (List.map_congr_left fun j _ => if_congr (and_congr_left fun m => ?_) rfl rfl)) h4
      have : j ≠ i.val := fun c => by simp [c, givenAt_eq, no] at m
      omega
  · rintro it it' ⟨a, b, n⟩ e ⟨-, -, -, h⟩
    simp only [run.placed_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    convert h using 4 with j
    simp +contextual [givenAt_eq]

end Refine.LargeEngine.Start
