import Refine.FrazilRobust.Proof.Coordinator.Step
import Refine.FrazilRobust.Proof.Coordinator.Meets
/-! # The tests on sums and points -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open Refine.SeedEngineFirm (ArePoints)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

theorem by_tags_spec (h : St g t B R a β C O E) (hr : IsCourse r c) (hc : Ended g c) :
    coordinator.after.Coordinator.by_tags C r ⦃ U => U.val = Office.byTags g c ∧ U.val < 2 ^ g.profile.n.val ⦄ := by
  unfold coordinator.after.Coordinator.by_tags Office.byTags
  have Q := hr.reads; have S := h.ground.sizes
  have m := (or_lt_iff.1 hc.1.picks.2.1).1
  rw [← Q.shown, ← Q.missed] at *
  rcases r.shown with _ | s
  · simpa using m
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 s.property
  try dsimp only
  step as ⟨i, hi⟩
  step with ones_spec as ⟨n, hn, _⟩
  simp only [Std.lift, bind_tc_ok]
  have := wide_cast n
  have ft : C.terms.f.val = g.profile.f.val := by rw [h.terms]; omega
  generalize hb : decide (UScalar.cast .Usize n > C.terms.f) = b
  have eb : b = true ↔ g.profile.f.val < card y.val := by rw [← hb]; simp [e] at hi; subst hi; scalar_tac
  have : (UScalar.cast_fromBool .Usize b).val < 2 := by cases b <;> simp
  step as ⟨z, hz⟩
  have ez : z.val = if g.profile.f.val < card y.val then y.val else x.val := by cases b <;> simp_all
  rw [UScalar.val_or, and_not, Q.signers, ez]
  exact ⟨by simp [e, nats], or_lt_iff.2 ⟨m, ldiff_lt hc.1.signers_lt _⟩⟩
theorem stop_spec (h : St g t B R a β C O []) (ha : a < 2 ^ 57) (hβ : ∀ x ∈ β, FitGot g x.2) :
    coordinator.after.Coordinator.stop C ⦃ U C' => U.val = O.stop.2 ∧ U.val < 2 ^ g.profile.n.val ∧ St g t B R (a + 34) none C' O.stop.1 [] ⦄ := by
  unfold coordinator.after.Coordinator.stop Office.stop coordinator.after.Coordinator.stop_loop
  have k := h.beside; have S := h.ground.sizes
  rw [h.inv.beside.1]
  simp only [core.option.Option.take, uncurry_apply_pair]
  rcases e : C.beside with _ | ⟨r, got⟩ <;> rcases β with _ | ⟨c, y⟩ <;> rw [e] at k <;> cases k
  · exact (spec_ok _).2 ⟨rfl, Nat.two_pow_pos _, e ▸ h.mono (by omega)⟩
  obtain ⟨hr, rfl⟩ := ‹_ ∧ _›
  have fit := hβ _ rfl
  have lg : got.val.length = g.profile.n.val := by simpa using fit.1
  have w := (h.inv.beside.2 _ rfl).1.1.sizes
  dsimp only [Option.elim] at w S ⊢
  refine spec_bind (over_loop (List.range got.val.length) _ (fun k (U : U32) => U.val = those k fun j => ∃ a ∈ (gotIn got.val)[j]?.join, a.length ≠ 64)
    (fun U => U.val = those (List.range got.val.length) fun j => ∃ a ∈ (gotIn got.val)[j]?.join, a.length ≠ 64) _ _ (by simp) rfl ?_ ?_) fun U hU => ?_
  · intro i it it' U hi e hU
    have hi' : i.val < got.val.length := by simpa using hi
    simp only [coordinator.after.Coordinator.stop_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∃ a ∈ (gotIn got.val)[i.val]?.join, a.length ≠ 64) ?_ fun b hb => ?_
    · rw [gotIn_at _ _ hi', ← ho]
      cases o <;> simp [coordinator.after.torn, UScalar.eq_equiv]
    simp only [Std.lift, bind_tc_ok]
    step with flag_spec b i (by omega) as ⟨f, hf⟩
    exact ⟨_, rfl, by rw [UScalar.val_or, hU, hf, List.getElem_range, those_flag hb]⟩
  · intro it it' U e hU
    simp only [coordinator.after.Coordinator.stop_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hU⟩
  step with end_spec h.unside (by omega) hr.ends w.2.2.2.1 as ⟨C1, h1⟩
  rw [show r.positions.len.val = c.positions.length by simpa [Desk.pairs] using congrArg List.length hr.reads.positions] at h1
  step with erase_spec h1 (by omega) hr.ends as ⟨C2, h2⟩
  exact ⟨by simpa using hU, hU ▸ those_lt fun j m => by simpa [lg] using m, h2⟩
/-- What follows if the list beside does not go on. -/
theorem after_test (h : St g t B R a β C O []) (ha : a < 2 ^ 52) (hβ : ∀ x ∈ β, FitGot g x.2) (hr : IsCourse r c) (hc : HasPassed g c) (U : U32)
    (hU : U.val &&& c.tale.signers = U.val) (b : Blame) {y} (e : blamed b = y) (hy : y.any < 2 ^ g.profile.n.val) (first : Bool) {P : List (List ℕ)}
    (hf : first = true ↔ P = []) (hp : β.isSome → P = []) (d : alloc.vec.Vec seed_engine.store.Data)
    (hd : P ≠ [] → ArePoints t .Residue 1280 (U.val.ldiff y.any) d.val (residuesBy (P[·]!))) :
    (do
      let (i2, C1) ← coordinator.after.Coordinator.stop C
      let i3 ← Std.lift (b.named ||| i2)
      let i4 ← Blame.any { b with named := i3 }
      let i5 ← Std.lift (~~~ i4)
      let left ← Std.lift (U &&& i5)
      if first then
        let i6 ← Blame.any { b with named := i3 }
        if i6 = 0#u32 then coordinator.run.Coordinator.dismiss C1 r { b with named := i3 } else
          let i7 ← core.num.U32.count_ones left
          let i8 ← Std.lift (UScalar.cast .Usize i7)
          if i8 <= C1.group.profile.f then coordinator.run.Coordinator.dismiss C1 r { b with named := i3 } else
            let s3 ← Std.lift (Array.to_slice (Std.Array.empty U8))
            let bodies ← coordinator.after.Coordinator.showings r left s3
            Coordinator.send C1 (.After r (.Places { b with named := i3 })) left letter.PLACES bodies.deref
      else coordinator.after.Coordinator.decoded C1 r left d.deref { b with named := i3 }) ⦃
    let x := O.stop; let b : Blamed := ⟨y.named ||| x.2, y.late⟩; let left := U.val.ldiff b.any
    Gave g t B R (if P ≠ [] then x.1.decoded g t c left (P[·]!) b
      else if b.any = 0 ∨ card left ≤ g.profile.f.val then x.1.dismiss g c b else x.1.send (.places c b) left 14 (c.showings left [])) ⦄ := by
  have G := h.ground
  step with stop_spec h (by omega) hβ as ⟨V, C1, e1, l1, h1⟩
  simp only [Std.lift, bind_tc_ok]
  have eb : blamed { b with named := b.named ||| V } = ⟨y.named ||| O.stop.2, y.late⟩ := by rw [← e, ← e1]; simp [blamed]
  have lb : Blamed.any ⟨y.named ||| O.stop.2, y.late⟩ < 2 ^ g.profile.n.val := any_lt.2 ⟨or_lt_iff.2 ⟨(any_lt.1 hy).1, e1 ▸ l1⟩, (any_lt.1 hy).2⟩
  step with any_spec as ⟨n, hn⟩
  rw [eb] at hn
  have el := and_not U n
  rw [hn] at el
  have sub : (U &&& ~~~n).val &&& c.tale.signers = (U &&& ~~~n).val := el ▸ sub_iff.2 fun j k => sub_iff.1 hU j (sub_iff.1 (ldiff_sub ..) j k)
  have lt := lt_of_sub sub hc.1.1.signers_lt
  have out := dismiss_spec h1 (by omega) hr.ends hc.1.1.cut_lt _ eb lb
  rw [← el]
  split
  · rw [if_neg (not_not.2 (hf.1 ‹_›))]
    step with any_spec as ⟨m, hm⟩
    rw [eb] at hm
    split
    · rw [if_pos (.inl (by scalar_tac))]; exact out
    step with ones_spec as ⟨k, hk, _⟩
    have := wide_cast k
    rw [h1.group]
    split
    · rw [if_pos (.inr (by scalar_tac))]; exact out
    rw [if_neg (by rw [← hm, ← hk]; scalar_tac)]
    step with showings_spec G hr hc _ sub (Std.Array.empty U8).to_slice (by simp) as ⟨l, k1, k2⟩
    have k := send_spec (w := .places c _) h1 (by omega) (.After r (.Places _)) _ letter.PLACES l.deref ⟨hr, eb⟩ ⟨hc, sub, lb, nofun⟩ lt
      (by rw [lanes_kind.2.2.1]; simp [Answered]) (by rwa [deref_val])
    rw [deref_val, k1, lanes_kind.2.2.1] at k
    exact k
  · have ne := mt hf.2 ‹_›
    rw [if_pos ne]
    refine decoded_spec h1 (by omega) hr hc _ lt _ ?_ _ eb lb
    obtain rfl : β = none := Option.not_isSome_iff_eq_none.1 (mt hp ne)
    rw [deref_val, el, show O.stop.2 = 0 by rw [Office.stop, h.inv.beside.1]; rfl, Nat.or_zero]
    exact hd ne
theorem tested_spec (h : St g t B R a β C O []) (ha : a < 2 ^ 51) (hβ : ∀ x ∈ β, FitGot g x.2) (hr : IsCourse r c) (hc : HasPassed g c)
    (z : coordinator.after.Sums) {y} (hz : IsSumming z y) (U : U32) (hy : FitSumming g y U.val) (hU : U.val &&& c.tale.signers = U.val)
    (hs : ∀ j ∈ rising U.val, y.sums[j]!.length = lanes g.profile) (hp : β.isSome → y.places = []) :
    Turns' g t B R (coordinator.after.Coordinator.tested C r z U) (O.tested g t c y U.val) := by
  obtain rfl := h.group
  unfold Turns' coordinator.after.Coordinator.tested Office.tested
  have G := h.ground; have w := hc.1.1.sizes; have S := G.sizes; have Q := hr.reads; have p := hc.2.1
  obtain ⟨e1, -, e3, -⟩ := summing_fields hz
  refine Tracks.rich fun χ hχ => ?_
  refine .step (opened_spec hr (by omega)) fun n hn => .step (Usize.sub_spec (by scalar_tac)) fun i hi => ?_
  refine .step (alloc.vec.Vec.is_empty_spec ..) fun first hf => ?_
  replace hf : first = true ↔ y.places = [] := by simp [hf, ← e3]
  refine .step (((tales_holds G.words).2.2 r.story).2.2.1 (by rw [Q.tale]; omega) i).1 fun o ho => ?_
  simp only [Std.lift, bind_tc_ok]
  have ei : i.val = c.opened - 1 := by scalar_tac
  refine .step (((opens_holds G.words).2.2.2.2 C.group G.robust).1 _ i _ χ (by
    rw [ei, to_slice_val, e1, ← hχ, ← Q.tale, ← ei, ← ho]
    cases o
    · exact congrArg (chi _ · _ _) zeros_bytes
    · rfl)) fun w ⟨w1, w2⟩ => ?_
  have lw := chi_length hχ
  refine .step (members_spec U) fun all hall => ?_
  refine .step (test_spec G hr hc z hz hy hU w.deref (by rwa [deref_val]) (by rw [deref_val, ← lw, ← w1]; simp [elsF]) all.deref (by rwa [deref_val]) hs)
    fun ⟨d, z1⟩ ⟨k1, k2⟩ => ?_
  rw [deref_val, w1] at k1 k2
  simp only [uncurry_apply_pair]
  have lb : Blamed.any ⟨y.blame.named ||| those (rising U.val) (¬ Meeting C.group.profile c y χ ·), y.blame.late⟩ < 2 ^ C.group.profile.n.val :=
    any_lt.2 ⟨or_lt_iff.2 ⟨(any_lt.1 hy.2.2.1).1, those_lt fun j => rising_lt (lt_of_sub hU hc.1.1.signers_lt)⟩, (any_lt.1 hy.2.2.1).2⟩
  have rest := after_test h (by omega) hβ hr hc U hU z1.blame k1 lb first hf hp d k2
  simp only [Std.lift, bind_tc_ok] at rest
  change Tracks _ _ (match O.beside.filter fun _ => Blamed.any ⟨y.blame.named ||| those (rising U.val) (¬ Meeting C.group.profile c y χ ·), y.blame.late⟩ = 0 with
    | some x => _ | none => _)
  refine .step (any_spec _) fun m hm => ?_
  rw [k1] at hm
  have k := h.beside
  rw [h.inv.beside.1, ← hm]
  split
  swap
  · rw [show β.filter (fun _ => decide (m.val = 0)) = none by cases β <;> simp; scalar_tac]
    exact Turns'.pure rest
  rw [show β.filter (fun _ => decide (m.val = 0)) = β by cases β <;> simp; scalar_tac]
  simp only [core.option.Option.take, uncurry_apply_pair]
  rcases e : C.beside with _ | ⟨r', got⟩ <;> rcases β with _ | ⟨c', y'⟩ <;> rw [e] at k <;> cases k
  · have : ({ C with beside := none } : Coordinator) = C := by rw [← e]
    dsimp only
    rw [this]; exact Turns'.pure rest
  obtain ⟨hr', rfl⟩ := ‹_ ∧ _›
  refine Turns'.rich fun x hx => ?_
  dsimp only
  step with erase_spec h.unside (by omega) hr.ends as ⟨C1, h1⟩
  exact step_spec (by simpa using h1) (by omega) hr' (h.inv.beside.2 _ rfl).1 (h.inv.beside.2 _ rfl).2.2 got (hβ _ rfl) hx
theorem points_spec (W : Words64) (o : Option (alloc.vec.Vec U8)) :
    coordinator.after.points o ⦃ v => v.map (nats ·.val) = (o.map (bytes ·.val)).bind (unpackQ 1280) ⦄ := by
  unfold coordinator.after.points
  rcases o with _ | x
  · simp
  step with places_zero as ⟨n, hn⟩
  subst hn
  step with SeedEngine.Proof.take_residues_spec W _ 1280#usize (by simp) as ⟨v, hv⟩
  rw [deref_val] at hv
  rcases SeedEngine.Proof.Take.cases hv with ⟨rfl, e⟩ | ⟨s, _, rfl, e, rfl⟩ <;> simpa [core.result.Result.ok] using e.symm
omit X in
theorem bounded_of {b l} (h : unpackQ 1280 b = some l) : Bounded 1280 q l :=
  ⟨SeedEngine.Proof.Take.unpackQ_length h, by simpa using (Option.filter_eq_some_iff.1 h).2⟩
theorem placed_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (hr : IsCourse r c) (b : Blame)
    (fit : FitWork g t O.asked False (.places c (blamed b))) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    coordinator.after.Coordinator.placed C r b got ⦃ Gave g t B R (O.placed g t c (blamed b) (gotIn got.val)) ⦄ := by
  unfold coordinator.after.Coordinator.placed Office.placed coordinator.after.Coordinator.placed_loop
  obtain ⟨hc, hA, hb, -⟩ := fit
  have G := h.ground; have M := G.max; have An := h.inv.asked; have l32 := rising_le O.asked
  have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  dsimp only
  obtain ⟨P, hP'⟩ : ∃ P : ℕ → Option (List ℕ), ∀ j : ℕ, (gotIn got.val)[j]?.join.bind (unpackQ 1280) = P j := ⟨_, fun _ => rfl⟩
  simp only [hP']
  step with members_spec as ⟨all, hall⟩
  rw [h.fields.asked] at hall
  step with empties_spec core.clone.CloneU32 (fun _ => rfl) as ⟨pl, hpl⟩
  rw [h.n] at hpl
  let I (k : List ℕ) (x : Blame × U32 × alloc.vec.Vec seed_engine.store.Data × alloc.vec.Vec (alloc.vec.Vec U32)) : Prop :=
    blamed x.1 = (blamed b).join ((gotIn got.val).blame k (P · = none)) ∧ x.2.1.val = those k (fun j => (P j).isSome) ∧ x.2.2.1.val.length ≤ k.length ∧
    List.Forall₂ (fun a l => ∃ v, a = .Residues v ∧ P l = some (nats v.val)) x.2.2.1.val (k.filter fun j => (P j).isSome) ∧
    x.2.2.2.val.map (nats ·.val) = (List.range g.profile.n.val).map fun j => if j ∈ k then (P j).getD [] else []
  refine spec_bind (over_loop (rising O.asked) _ I (I (rising O.asked)) _ _ (by simp [← hall]) ⟨by simp, rfl, by simp, by simp, by simp [hpl, nats]⟩ ?_ ?_)
    fun ⟨b1, U, d, pl1⟩ ⟨k1, k2, _, k4, k5⟩ => ?_
  · rintro i it it' ⟨b1, U, d, pl1⟩ hi e ⟨k1, k2, k3, k4, k5⟩
    dsimp only at k1 k2 k3 k4 k5
    have li : i.val < all.val.length := by rwa [← hall, nats_length] at hi
    have lk := List.length_take_le' i.val (rising O.asked)
    obtain ⟨_, e1, jn, j32, m⟩ := member_at hall An i.val li
    simp only [coordinator.after.Coordinator.placed_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    rw [← hj] at e1 jn j32 m
    rw [← e1]
    step as ⟨o, ho⟩
    step with points_spec G.words as ⟨v, hv⟩
    rw [ho, ← gotIn_at _ _ (by omega), hP'] at hv
    rcases v with _ | v <;> dsimp only
    · step as ⟨j2, hj2⟩
      step as ⟨j3, hj3⟩
      obtain ⟨rfl, rfl⟩ : j2 = j ∧ j3 = j := ⟨hj2.trans hj.symm, hj3.trans hj.symm⟩
      step as ⟨o3, ho3⟩
      step with fault_spec _ _ _ j32 as ⟨b2, hb2⟩
      refine ⟨_, rfl, by rw [hb2, blame_concat, if_pos (show P j3.val = none from hv.symm), k1, ho3, ← is_some_got]; rfl, by simp [those_concat, k2, ← hv], by simp at k3 ⊢; omega,
        by simpa [List.filter_append, ← hv] using k4, ?_⟩
      rw [k5]
      refine List.map_congr_left fun l _ => ?_
      by_cases c : l = j3.val <;> simp [c, ← hv]
    · step as ⟨j2, hj2⟩
      obtain rfl : j2 = j := hj2.trans hj.symm
      step with bit_spec _ j32 as ⟨f, hf⟩
      simp only [Std.lift, bind_tc_ok]
      rw [clone_vec _ (fun _ => rfl), bind_tc_ok]
      step as ⟨d1, hd1⟩
      step as ⟨j4, hj4⟩
      obtain rfl : j4 = j2 := hj4.trans hj.symm
      have lp : pl1.val.length = g.profile.n.val := by simpa using congrArg List.length k5
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, by rw [blame_concat, if_neg (by simp [← hv]), k1], by simp [those_concat, k2, ← hv, hf], by simp [hd1] at k3 ⊢; omega, ?_, ?_⟩
      · rw [List.filter_append, hd1]
        exact List.rel_append k4 (by simp [← hv])
      · simp only [hback, alloc.vec.Vec.set_val_eq, List.map_set, k5]
        refine List.ext_getElem (by simp) fun l _ _ => ?_
        by_cases c : j4.val = l
        · subst c; simp [← hv]
        · simp [c, Ne.symm c]
  · rintro it it' ⟨b1, U, d, pl1⟩ e k
    simp only [coordinator.after.Coordinator.placed_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
  dsimp only at k1 k2 k4 k5
  simp only [uncurry_apply_pair]
  rw [← k1, ← k2]
  have bit (j) : U.val.testBit j ↔ j ∈ rising O.asked ∧ (P j).isSome := k2 ▸ testBit_those ..
  have sub : U.val &&& c.tale.signers = U.val := sub_iff.2 fun j m => sub_iff.1 hA j (mem_rising.1 ((bit j).1 m).1).2
  have Un := lt_of_sub sub hc.1.1.signers_lt
  have lb : (blamed b1).any < 2 ^ g.profile.n.val := k1 ▸ join_lt.2 ⟨hb, blame_lt _ _ fun j => rising_lt An⟩
  have good (j) (m : U.val.testBit j) : Bounded 1280 q (if U.val.testBit j then (P j).getD [] else []) := by
    obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 ((bit j).1 m).2
    obtain ⟨x, -, e'⟩ := Option.bind_eq_some_iff.1 ((hP' j).trans e)
    rw [if_pos m, e]; exact bounded_of e'
  have A : ArePoints t .Residue 1280 U.val d.deref.val (residuesBy fun j => if U.val.testBit j then (P j).getD [] else []) := by
    have e : SeedEngine.Batch.listed U.val = _ := k2 ▸ rising_those O.asked fun j => (P j).isSome
    simp only [Bool.decide_eq_true] at e
    rw [← e] at k4
    rw [deref_val]
    exact rel_mem k4 fun _ l m ⟨v, e1, e2⟩ => have m := (mem_rising.1 m).2; e1 ▸ point_of (by simp [m, e2]) (good l m)
  step with places_zero as ⟨n, hn⟩
  subst hn
  rw [h.terms]
  step with (SeedEngineFirm.Proof.fitCalls_holds G.words t .Residue 1280#usize U _ _ (fitting G Un (.inl rfl) (by simp)) A).1 as ⟨x, hx⟩
  split
  · rw [if_pos (hx.1 ‹_›)]
    exact decoded_spec h (by omega) hr hc U Un _ A _ rfl lb
  · rw [if_neg (mt hx.2 ‹_›)]
    refine spec_mono (lanes_with_spec h (by omega) hr hc U sub pl1 (k5.trans (List.map_congr_left fun j _ => ?_))
      (.inr ⟨by simp, fun j m => ?_⟩) _ rfl lb) fun _ k => k.1
    · rcases e : P j with _ | l <;> simp [bit, e]
    · simpa [rising_lt Un m] using good j (mem_rising.1 m).2

end Refine.FrazilRobust.Proof.Bureau
