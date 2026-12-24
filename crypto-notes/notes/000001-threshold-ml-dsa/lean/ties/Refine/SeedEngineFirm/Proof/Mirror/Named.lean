import Refine.SeedEngineFirm.Proof.Mirror.Base
import Refine.SeedEngine.Proof.Short
import Refine.SeedEngine.Proof.Terms.Lists
/-! # Lanes that descriptions name -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass}

theorem basic_spec (P : Plan) (w i : Usize) (h : Framed P) : firm.lanes.Plan.basic P w i ⦃ r => let n := node P w.val
    r = if w.val < P.nodes.val.length ∧ i.val < n.count.val then match n.op with
      | .Drawn .. => some (w, n.ring, none)
      | .Low a => if ∃ r b, (node P a.val).op = .Drawn r b then some (w, .Bit, none) else none
      | .OfSet U => some (w, n.ring, some U)
      | _ => none else none ⦄ := by
  unfold firm.lanes.Plan.basic
  by_cases hw : w.val < P.nodes.val.length
  · have ok := (h.nodes _ hw).2.2.2.2
    simp only [Terms.node_read hw, bind_tc_ok]
    rw [if_neg (by scalar_tac)]
    by_cases hi : i.val < (node P w.val).count.val
    · rw [if_neg (by scalar_tac)]
      simp only [hw, hi, and_self, if_true]
      generalize (node P w.val).op = op at ok
      cases op <;> try exact (spec_ok _).2 rfl
      rename_i a
      simp only [Terms.node_read (ok.2.1.trans hw), bind_tc_ok]
      cases (node P a.val).op <;> simp
    · rw [if_pos (by scalar_tac)]; simp [hi]
  · dsimp only; rw [if_pos (by scalar_tac)]; simp [hw]
theorem reply_spec (P : Plan) (w : Wire) : firm.lanes.Plan.reply P w ⦃ r => r = (P.steps.val.find? (·.out = some w)).bind (·.public) ⦄ := by
  unfold firm.lanes.Plan.reply firm.lanes.Plan.reply_loop
  refine span_scan stepsSize _ (fun k => ∀ s ∈ P.steps.val.take k, s.out ≠ some w) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e h
    have hi : i.val < P.steps.val.length := by simpa using hi
    simp only [firm.lanes.Plan.reply_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step with core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec Wire.Insts.CoreCmpPartialEqWire wireEq_eq s.out (some w) as ⟨b, hb⟩
    split
    · step as ⟨s1, hs1⟩
      rw [List.find?_eq_some_iff_getElem.2 ⟨by simp_all, i.val, hi, rfl, fun j hj => by
        simpa using h P.steps.val[j] (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)⟩, hs1]
      exact .inr rfl
    · refine (spec_ok _).2 (.inl ⟨rfl, ?_⟩)
      rw [List.take_succ_eq_append_getElem hi, List.forall_mem_append]
      exact ⟨h, by simp_all⟩
  · intro it it' e h
    simp only [firm.lanes.Plan.reply_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [List.find?_eq_none.2 (by simpa using h)]; rfl⟩
theorem tallies_spec (P : Plan) : program.firm.Plan.tallies P ⦃ l => l.val = tallies P ⦄ := by
  unfold program.firm.Plan.tallies tallies
  cases P.firm
  · exact empty_spec _
  · simp
theorem last_tally_spec (P : Plan) (h : 0 < (tallies P).length) :
    firm.lanes.Plan.last_tally P ⦃ r l => r = (tallies P)[0]!.commit ∧ l.val = ringsOf P 0 ⦄ := by
  unfold firm.lanes.Plan.last_tally program.firm.Plan.rings_of program.firm.Plan.rings_of_loop
  obtain ⟨s, e, hs⟩ := spec_imp_exists (tallies_spec P)
  have : 0 < s.val.length := hs ▸ h
  obtain ⟨t, e', ht⟩ := spec_imp_exists (Slice.index_usize_spec s 0#usize this)
  have ht : t = (tallies P)[0]! := by rw [ht, ← hs, getElem!_pos s.val 0 this]; rfl
  simp only [e, e', bind_tc_ok]
  refine spec_bind (list_loop _ id (fun j => t.tests.val[j]!.ring) (fun _ => True) _ _ (by simp) ?_ ?_) fun r hr => (spec_ok _).2 ⟨by rw [ht], ?_⟩
  · intro i it it' x hi e hl
    have hi : i.val < t.tests.val.length := by simpa using hi
    simp only [program.firm.Plan.rings_of_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨y, hy⟩
    exact ⟨_, _, rfl, hy, by rw [hu, getElem!_pos t.tests.val _ hi]; rfl⟩
  · intro it it' x e
    simp [program.firm.Plan.rings_of_loop.body, e]
  · rw [ringsOf, ← ht, map_of_get (g := fun j => t.tests.val[j]!.ring) rfl fun _ _ => rfl]
    simpa using hr.1
/-- One lane of planes of bits. -/
theorem bit_spec {m n c y} (x : Slice U64) (w i : Usize) (h : Planes m n c x.val y) (hw : w.val = (c + 63) / 64) (hi : i.val < c) :
    firm.lanes.bit x w i ⦃ r => Planes m n 1 r.val ((y.drop i.val).take 1) ⦄ := by
  have hl := h.1
  rw [← hw] at hl
  unfold firm.lanes.bit firm.lanes.bit_loop
  step as ⟨_, _⟩
  step as ⟨k, hk⟩
  have hk : k.val = n := by rw [hk, Slice.len_val, Slice.length, hl]; exact Nat.mul_div_cancel _ (by omega)
  refine spec_mono (list_loop _ (·.val) (fun e => (bit x.val (64 * (e * w.val) + i.val)).toNat) (fun _ => True) _ _ rfl ?_ ?_) ?_
  · intro e it it' r he nx hr
    have := Terms.plane_le (w := w.val) (hk ▸ he)
    have := x.property
    have : n ≤ n * w.val := Nat.le_mul_of_pos_right _ (by omega)
    simp only [firm.lanes.bit_loop.body, nx, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨p, hp⟩
    step as ⟨z, hz⟩
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    step as ⟨u, hu⟩
    step as ⟨r', hr'⟩
    refine ⟨_, u, rfl, hr', ?_⟩
    rw [hu, UScalar.val_and, ht, bit_eq, show (64 * (e.val * w.val) + i.val) / 64 = p.val by omega,
      show (64 * (e.val * w.val) + i.val) % 64 = s.val by omega, getElem!_pos x.val _ (by omega), ← hz, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  · intro it it' r e
    simp [firm.lanes.bit_loop.body, e]
  · rintro r ⟨hr, -⟩
    have len : r.val.length = n := by simpa [hk] using congrArg List.length hr
    have val : ∀ e < n, ∀ j < 64, bit r.val (64 * e + j) = (decide (j = 0) && bit x.val (64 * (e * w.val) + i.val)) := fun e he j hj => by
      have := congrArg (·[e]?) hr
      simp only [List.getElem?_map, List.getElem?_range (hk ▸ he), List.getElem?_eq_getElem (len ▸ he), Option.map_some, Option.some.injEq] at this
      rw [bit_eq, show (64 * e + j) / 64 = e by omega, show (64 * e + j) % 64 = j by omega, getElem!_pos r.val _ (len ▸ he), this]
      cases bit x.val _ <;> cases j <;> simp [Nat.testBit_succ]
    refine ⟨by simp [len], fun e he j h1 h2 => by rw [show 64 * (e * ((1 + 63) / 64)) = 64 * e by omega, val e he j (by omega)]; simp; omega, ?_⟩
    rw [h.2.2, ← hw, List.take_one, List.head?_drop, List.getElem?_map, List.getElem?_range hi]
    refine congrArg (fun z => [z]) (Finset.sum_congr rfl fun e he => ?_)
    rw [show 64 * (e * ((1 + 63) / 64)) = 64 * e by omega, val e (Finset.mem_range.1 he) 0 (by omega)]; simp
theorem take_one {α β : Type} (f : α → β) {l : List α} {i} (h : i < l.length) : ((l.map f).drop i).take 1 = [f l[i]] := by
  rw [List.take_one, List.head?_drop, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
theorem lane_spec (h : IsMirror M g) (w : Wire) (i : Usize) (hw : w.val < g.plan.nodes.val.length) (hi : i.val < (node g.plan w.val).count.val)
    (hr : PlainRing (node g.plan w.val).ring ∨ ShortRing (node g.plan w.val).ring) : firm.lanes.Mirror.lane M w i ⦃ d =>
      IsVec (deg g.plan) (deg g.plan) (node g.plan w.val).ring 1 d (lanesOf i.val 1 (g.mem.points w.val)) ⦄ := by
  have hv := point_of h hw
  simp only [firm.lanes.Mirror.lane, point_read h hw, count_read h hw, bind_tc_ok]
  generalize M.store.points.val[w.val]! = d at hv
  by_cases t : (g.mem.points w.val).There
  swap
  · obtain ⟨rfl, e⟩ := Terms.none_of hv t
    simp [e, lanesOf]
  rcases hr with (e | e | e | e) | e | e <;> rw [e] at hv ⊢
  · obtain ⟨a, rfl, e1, e2⟩ := hv.bit t
    dsimp only
    step as ⟨k, hk⟩
    step with bit_spec a.deref k i (by simpa using e2) hk hi as ⟨r, hr⟩
    rw [e1]; exact ⟨rfl, hr⟩
  · obtain ⟨a, rfl, e1, e2, e3⟩ := hv.residue t
    dsimp only
    step as ⟨y, hy⟩
    simp [lift, alloc.slice.Slice.into_vec, e1, lanesOf, take_one res (e2 ▸ hi), IsVec, hy, Red, e3 _ (List.getElem_mem _)]
  · obtain ⟨a, rfl, e1, e2⟩ := hv.k t
    dsimp only
    step as ⟨y, hy⟩
    simp [lift, alloc.slice.Slice.into_vec, e1, lanesOf, elsK, take_one elK (e2 ▸ hi), IsVec, hy]
  · obtain ⟨a, rfl, e1, e2, e3⟩ := hv.f t
    dsimp only
    step as ⟨y, hy⟩
    simp [lift, alloc.slice.Slice.into_vec, e1, lanesOf, elsF, take_one elF (e2 ▸ hi), IsVec, hy, RedF, e3 _ (List.getElem_mem _)]
  · obtain ⟨a, rfl, e1, e2, e3⟩ := hv.ten t
    dsimp only
    step as ⟨y, hy⟩
    simp [lift, alloc.slice.Slice.into_vec, e1, lanesOf, take_one resS (e2 ▸ hi), IsVec, hy, RedS, e3 _ (List.getElem_mem _)]
  · obtain ⟨a, rfl, e1, e2, e3⟩ := hv.p26 t
    dsimp only
    step as ⟨y, hy⟩
    simp [lift, alloc.slice.Slice.into_vec, e1, lanesOf, elsP, take_one elP (e2 ▸ hi), IsVec, hy, RedPs, e3 _ (List.getElem_mem _)]
theorem less_spec (m planes ring) (a : U32) (d v) : PlainRing ring ∨ ShortRing ring → IsVec m planes ring 1 d v → v.There →
    a.val < (if ring = .Short then 1021 else q) → firm.lanes.less ring a d ⦃ r => IsVec m planes ring 1 r (match v with
      | .q l => .q (l.map ((a.val : Fq) - ·)) | .ten l => .ten (l.map ((a.val : Fs) - ·)) | v => v.neg) ⦄ := by
  intro hr hv t ha
  have neg (l : List K) : l.map (- ·) = l := by simp [negK]
  unfold firm.lanes.less
  rcases hr with (rfl | rfl | rfl | rfl) | rfl | rfl
  · obtain ⟨x, rfl, e1, e2⟩ := hv.bit t
    dsimp only
    rw [e1, vecClone_eq _ fun _ => rfl]; simpa [Vec.neg, neg] using e1 ▸ hv
  · obtain ⟨x, rfl, rfl, e2, e3⟩ := hv.residue t
    obtain ⟨z, ez⟩ := List.length_eq_one_iff.1 e2
    simp only [ringEq_eq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, bind_tc_ok] at ha ⊢
    step as ⟨y, hy⟩
    step with subQ_spec a y ⟨ha, rfl⟩ ⟨e3 _ (hy ▸ List.getElem_mem _), rfl⟩ as ⟨r, h1⟩
    simpa [lift, alloc.slice.Slice.into_vec, IsVec, Red, ez, hy, IsQ, res] using h1
  · obtain ⟨x, rfl, rfl, e2⟩ := hv.k t
    dsimp only
    rw [vecClone_eq _ fun _ => rfl]; simpa [Vec.neg, neg] using hv
  · obtain ⟨x, rfl, rfl, e2, e3⟩ := hv.f t
    obtain ⟨z, ez⟩ := List.length_eq_one_iff.1 e2
    dsimp only
    step as ⟨y, hy⟩
    step with minusF_spec _ y isF_zero.1 (e3 _ (hy ▸ List.getElem_mem _)) as ⟨r, h1⟩
    simpa [lift, alloc.slice.Slice.into_vec, IsVec, RedF, ez, hy, Vec.neg, elsF, isF_zero.2, IsF] using h1
  · obtain ⟨x, rfl, rfl, e2, e3⟩ := hv.ten t
    obtain ⟨z, ez⟩ := List.length_eq_one_iff.1 e2
    simp only [ringEq_eq, decide_true, if_true, bind_tc_ok] at ha ⊢
    step as ⟨y, hy⟩
    step with fp.sub_spec a y (isS_self ha) (isS_self (e3 _ (hy ▸ List.getElem_mem _))) as ⟨r, h1⟩
    simpa [lift, alloc.slice.Slice.into_vec, IsVec, RedS, ez, hy, IsS, resS] using h1
  · obtain ⟨x, rfl, rfl, e2, e3⟩ := hv.p26 t
    obtain ⟨z, ez⟩ := List.length_eq_one_iff.1 e2
    dsimp only
    step as ⟨y, hy⟩
    step with fp.P.minus_spec _ y isP26_zero.1 (e3 _ (hy ▸ List.getElem_mem _)) as ⟨r, h1⟩
    simpa [lift, alloc.slice.Slice.into_vec, IsVec, RedPs, ez, hy, Vec.neg, elsP, isP26_zero.2, IsP26] using h1

end Mirror

theorem named_holds : Named := fun _ => ⟨Mirror.basic_spec, fun P w => by
    obtain ⟨r, e, rfl⟩ := spec_imp_exists (Mirror.reply_spec P w); exact e,
  fun P _ => Mirror.last_tally_spec P, fun _ _ w i _ h => Mirror.lane_spec h w i, Mirror.less_spec,
  fun _ _ d h => by cases d <;> first | rfl | exact h.elim⟩

end Refine.SeedEngineFirm.Proof
