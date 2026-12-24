import Refine.FrazilRobust.Proof.Coordinator.Opening
/-! # What the bodies of one message leave -/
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

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

section
omit X
variable {y : Course} {n : ℕ} {got : Got}
/-- The list y is c after some bodies have opened, with the outcome o. -/
structure Stage (g : Group) (c y : Course) (o : Outcome) : Prop where
  same : y = { c with voices := y.voices, missed := y.missed, shown := y.shown }
  ended : Ended g y
  refused : o = .refused → y.missed = 0 ∧ y.shown = none ∧ (0 < y.opened → ∀ v ∈ y.voices, v.chain.isSome)
  passed : o = .passed → 0 < y.opened ∧ ∀ v ∈ y.voices, v.accept.length = 32 ∧ (v.bundles = [] ∨ Bounded (bundles g.profile) q v.bundles)
theorem Stage.tale {o} (h : Stage g c y o) : y.tale = c.tale := by rw [h.same]
theorem Stage.tags {o} (h : Stage g c y o) : tags y = tags c := by rw [h.same]; rfl
theorem bne_zero (x : U32) : (x != 0#u32) = true ↔ x.val ≠ 0 := by rw [bne_iff_ne, ne_eq, UScalar.eq_equiv]; rfl
theorem mem_mapIdx_zip {γ : Type} {f : ℕ → Voice × ℕ → γ} {w} (m : w ∈ (c.voices.zip c.all).mapIdx f) : ∃ l x, x.1 ∈ c.voices ∧ x.2 ∈ c.all ∧ w = f l x := by
  obtain ⟨l, hl, rfl⟩ := List.mem_mapIdx.1 m
  exact ⟨l, _, (List.of_mem_zip (List.getElem_mem hl)).1, (List.of_mem_zip (List.getElem_mem hl)).2, rfl⟩
theorem picked_lt (hc : FitCourse g c n True) (f : ℕ × ℕ → Bool) : setOf ((c.all.zipIdx.filter f).map (·.1)) < 2 ^ g.profile.n.val :=
  setOf_lt fun j m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    exact rising_lt hc.signers_lt (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hx).1)
theorem chains_fit (hg : Robust g.profile) (hc : FitCourse g c n True) : FitCourse g (c.chains g got) n True ∧ (c.chains g got).opened = c.opened ∧
    ∀ v ∈ (c.chains g got).voices, v.chain.isSome := by
  have := hc.sizes; have := robust_sizes hg
  rw [chains_eq]
  obtain ⟨a, b⟩ := hc.voiced (n' := n) (H' := True) (k := c.opened) (s := c.shown)
    (l := (c.voices.zip c.all).mapIdx fun l x => { x.1 with chain := some (chainIn g c l x.2) }) (by simp; omega) (by omega)
    (or_lt_iff.2 ⟨(or_lt_iff.1 hc.picks.2.1).1, picked_lt hc _⟩) hc.picks.2.2 fun w m => by
      obtain ⟨l, x, m1, -, rfl⟩ := mem_mapIdx_zip m
      have := hc.voice m1
      exact this
  exact ⟨a, b, fun w m => by obtain ⟨l, x, -, -, rfl⟩ := mem_mapIdx_zip m; rfl⟩
end
theorem position_fit (G : Ground g t) {y o} (h : Stage g c y o) (ho : o = .refused) (lt : y.opened < y.tale.released) (got : Got) (i a : ℕ)
    (hl : ∀ j ∈ y.all, a + Course.each g ≤ (got.at j).length) :
    Stage g c (y.position g got i a).1 (y.position g got i a).2 ∧ (y.position g got i a).1.opened = y.opened + 1 := by
  have hc := h.ended.1; have sz := hc.sizes; have := G.sizes; have bl := bodyBytes_le G.served G.robust
  obtain ⟨r1, r2, -⟩ := h.refused ho
  have more (f : ℕ → Voice × ℕ → Voice) (hf : ∀ l x, (f l x).terms = (termed g y got i a x).terms ∧ (f l x).sent = x.1.sent) (s)
      (hs : ∀ x ∈ s, x.1 ||| x.2 < 2 ^ g.profile.n.val) := hc.voiced (n' := y.tale.steps.length) (H' := True) (k := y.opened + 1) (s := s)
    (l := (y.voices.zip y.all).mapIdx f) (by simp; omega) (by omega) (or_lt_iff.1 hc.picks.2.1).1 hs fun w m => by
      obtain ⟨l, x, m1, m2, rfl⟩ := mem_mapIdx_zip m
      obtain ⟨v1, v2, v3⟩ := hc.voice m1
      have := hl _ m2
      refine ⟨by simp [(hf l x).1, termed, v1], fun z mz => ?_, by unfold Counts; rw [(hf l x).2]; exact v3⟩
      rw [(hf l x).1] at mz
      rcases List.mem_append.1 mz with mz | mz
      · exact v2 z mz
      · rw [List.mem_singleton.1 mz]
        simp only [termsIn, elementsIn_length, bodyIn, wrapped, under_length, partOf, List.length_take, List.length_drop, Course.each] at *
        omega
  rw [position_eq]
  split_ifs
  · obtain ⟨a1, a2⟩ := more (pointed g y got i a) (fun _ _ => ⟨rfl, rfl⟩) y.shown hc.picks.2.2
    refine ⟨⟨by rw [h.same], ⟨a1, a2.trans_le lt⟩, nofun, fun _ => ⟨by erw [a2]; omega, fun w m => ?_⟩⟩, a2⟩
    obtain ⟨l, x, -, -, rfl⟩ := mem_mapIdx_zip m
    refine ⟨le_length .., ?_⟩
    simp only [pointed]
    rcases e : unpackQ (bundles g.profile) _ with _ | u
    · exact .inl rfl
    · exact .inr ⟨SeedEngine.Proof.Take.unpackQ_length e, by simpa using (Option.filter_eq_some_iff.1 e).2⟩
  · obtain ⟨a1, a2⟩ := more (keyed g y got i a) (fun _ _ => ⟨rfl, rfl⟩) y.shown hc.picks.2.2
    exact ⟨⟨by rw [h.same], ⟨a1, a2.trans_le lt⟩, fun _ => ⟨r1, r2, fun _ w m => by obtain ⟨l, x, -, -, rfl⟩ := mem_mapIdx_zip m; rfl⟩, nofun⟩, a2⟩
  · obtain ⟨a1, a2⟩ := more (keyed g y got i a) (fun _ _ => ⟨rfl, rfl⟩) (some (fittingAt g y got i a 0, fittingAt g y got i a 1))
      fun x m => by cases m; exact or_lt_iff.2 ⟨picked_lt hc _, picked_lt hc _⟩
    exact ⟨⟨by rw [h.same], ⟨a1, a2.trans_le lt⟩, nofun, nofun⟩, a2⟩
theorem opening_spec (G : Ground g t) (hC : C.group = g) (ht : C.counts.tested.val < 2 ^ 62) (hr : IsCourse r c) (h : Stage g c c .refused)
    (ho : c.opened = c.tale.released - c.bodies) (hb : 0 < c.bodies) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) (i : Usize) (hi : i.val = c.tagAt g)
    (hl : ∀ j ∈ c.all, stopAt g c ≤ ((gotIn got.val).at j).length) :
    coordinator.run.Coordinator.open C r got i ⦃ u C' r' => let x := c.opening g (gotIn got.val)
      outcome u = x.2.1 ∧ IsCourse r' x.1 ∧ (∃ k : U64, C' = { C with counts := { C.counts with tested := k } } ∧ k.val = C.counts.tested.val + x.2.2) ∧
      x.2.2 ≤ 16 ∧ Stage g c x.1 x.2.1 ∧ (x.2.1 = .refused → x.1.opened = c.tale.released) ⦄ := by
  subst hC
  unfold coordinator.run.Coordinator.open Course.opening
  have hc := h.ended.1; have sz := hc.sizes; have gs := G.sizes; have M := G.max
  obtain ⟨l1, l2, -, l4⟩ := parts_le G.robust hc
  have st : stopAt C.group c = c.tagAt C.group + 16 + Course.each C.group * c.bodies := by rw [stopAt, if_pos hb]
  have lt : c.tagAt C.group < 2 ^ 12 := by unfold Course.tagAt; omega
  dsimp only
  step with ((tales_holds G.words).2.2 r.story).1 as ⟨d, hd⟩
  rw [hr.reads.tale] at hd
  step with opened_spec hr (by omega) as ⟨o, eo⟩
  step with two_tags as ⟨i1, h1⟩
  step with each_spec G as ⟨i2, h2, _⟩
  have : i1.val + i2.val ≤ Usize.max := by omega
  step as ⟨each, he⟩
  have pos : 0 < c.tale.steps.length := Nat.pos_of_ne_zero fun e => by simp [Course.bodies, List.length_eq_zero_iff.1 e] at hb
  step with chains_spec G hr hc got hg i hi (fun w m => by
    obtain ⟨-, -, k⟩ := hc.voice m
    have f1 := (sentBy_forms (p := C.group.profile) (y := c.tale) le_rfl).2.1
    have f2 := sentBy_succ (p := C.group.profile) (y := c.tale) (n := c.tale.steps.length - 1) (k := 2) (by omega)
    have e2 : c.bodies = c.tale.steps[c.tale.steps.length - 1].released := by
      rw [Course.bodies, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    rw [Nat.sub_add_cancel pos, gain, ← e2] at f2
    simp only [if_true] at k
    rw [k.k (by omega), k.p (by omega), if_neg (by simp [OverP]), if_pos (by simp [OverP]), f1, f2, if_pos (show 0 < c.tale.releasedIn c.tale.steps.length from (by omega : 0 < c.tale.released))]
    simp [hb]) (fun j m => by have := hl j m; omega) as ⟨r1, h1r⟩
  obtain ⟨c1, c2, c3⟩ := chains_fit (got := gotIn got.val) G.robust hc
  have same : c.chains C.group (gotIn got.val) = { c with voices := (c.chains C.group (gotIn got.val)).voices
                                                          missed := (c.chains C.group (gotIn got.val)).missed } := rfl
  have sh : (c.chains C.group (gotIn got.val)).shown = none := (h.refused rfl).2.1
  generalize c.chains C.group (gotIn got.val) = y at *
  have et : y.tale = c.tale := by rw [same]
  have ends : Ended C.group y := ⟨et ▸ c1, by rw [c2, et]; omega⟩
  have em := h1r.reads.missed
  split
  · rw [if_pos (em ▸ (bne_zero _).1 ‹_›), spec_ok]
    exact ⟨rfl, h1r, ⟨_, rfl, rfl⟩, by simp, ⟨by rw [same], ends, nofun, nofun⟩, nofun⟩
  have m0 : y.missed = 0 := em ▸ not_not.1 (mt (bne_zero _).2 ‹_›)
  rw [if_neg (not_not.2 m0)]
  have ln : r1.story.numbers.len.val = c.tale.numbers.length := by rw [← et, ← h1r.reads.tale]; simp [tale]
  set F := fun (x : Course × Outcome × ℕ) (i : ℕ) => if x.2.1 = .refused then
    (let z := x.1.position C.group (gotIn got.val) i (c.tagAt C.group + 16 + Course.each C.group * (i - c.opened)); (z.1, z.2, x.2.2 + 1)) else x with hF
  let I (k : ℕ) (s : coordinator.Counts × Run × coordinator.run.End) : Prop := let x := (List.range' c.opened (k - c.opened)).foldl F (y, .refused, 0)
    outcome s.2.2 = x.2.1 ∧ IsCourse s.2.1 x.1 ∧ (∃ n : U64, s.1 = { C.counts with tested := n } ∧ n.val = C.counts.tested.val + x.2.2) ∧
      x.2.2 ≤ k - c.opened ∧ Stage C.group c x.1 x.2.1 ∧ (x.2.1 = .refused → x.1.opened = k)
  unfold coordinator.run.Coordinator.open_loop
  refine spec_bind (index_loop _ (fun k s => c.opened ≤ k ∧ I k s) (I c.tale.numbers.length) _ _ _ (by omega) ⟨eo.ge, ?_⟩ ?_ ?_) ?_
  · simp only [I, eo, Nat.sub_self, List.range'_zero, List.foldl_nil]
    exact ⟨rfl, h1r, ⟨_, rfl, rfl⟩, le_rfl, ⟨by rw [same], ends, fun _ => ⟨m0, sh, fun _ => c3⟩, nofun⟩, fun _ => c2⟩
  · rintro k it it' ⟨n, s, u⟩ hk e ⟨k0, k1, k2, ⟨m, rfl, k3⟩, k4, k5, k6⟩
    simp only [coordinator.run.Coordinator.open_loop.body, e, bind_tc_ok]
    simp only [I]
    rw [show k.val + 1 - c.opened = k.val - c.opened + 1 by omega, List.range'_concat, List.foldl_concat, Nat.one_mul, Nat.add_sub_cancel' k0]
    generalize (List.range' c.opened (k.val - c.opened)).foldl F (y, .refused, 0) = x at *
    dsimp only at k1 k2
    cases u
    · have er : x.2.1 = .refused := k1.symm
      simp only [coordinator.run.refused, bind_tc_ok, if_true, hF, if_pos er]
      have : m.val + (1#u64).val ≤ U64.max := by simp [U64.max_eq]; omega
      step as ⟨m1, hm1⟩
      have kt := kinds_val.2.2.2.2.2.2
      have : i.val + story.TAG.val ≤ Usize.max := by omega
      step as ⟨a1, ha1⟩
      have : o.val ≤ k.val := by omega
      step as ⟨a2, ha2⟩
      have b1 : each.val * (a2.val + 1) ≤ each.val * c.bodies := Nat.mul_le_mul_left _ (by omega)
      have b2 : each.val * c.bodies ≤ 4128 * 16 := Nat.mul_le_mul (by omega) l4
      rw [Nat.mul_succ] at b1
      have : each.val * a2.val ≤ Usize.max := by omega
      step as ⟨a3, ha3⟩
      have : a1.val + a3.val ≤ Usize.max := by omega
      step as ⟨a4, ha4⟩
      have ee : each.val = Course.each C.group := by omega
      have ea : a4.val = c.tagAt C.group + 16 + Course.each C.group * (k.val - c.opened) := by rw [ha4, ha1, ha3, ha2, hi, kt, ee, eo]
      have long : ∀ j ∈ x.1.all, a4.val + Course.each C.group ≤ ((gotIn got.val).at j).length := fun j mj => by
        have := hl j (by rwa [Course.all, k5.tale] at mj)
        rw [ee] at b1 ha3; omega
      step with position_spec G k2 k5.ended.1 got hg d k a4 (by rw [k5.tale, hd]) (k6 er).symm (by rw [k6 er]; omega) long as ⟨u1, s1, p1, p2⟩
      obtain ⟨q1, q2⟩ := position_fit G k5 er (by rw [k6 er, k5.tale]; omega) _ k.val a4.val long
      rw [← ea]
      exact ⟨_, rfl, by omega, p2, p1, ⟨m1, rfl, by omega⟩, by omega, q1, fun _ => by rw [q2, k6 er]⟩
    all_goals
      have er : x.2.1 ≠ .refused := k1 ▸ nofun
      simp only [coordinator.run.refused, bind_tc_ok, Bool.false_eq_true, if_false, hF, if_neg er, spec_ok]
      exact ⟨_, rfl, by omega, k1, k2, ⟨m, rfl, k3⟩, by omega, k5, fun z => absurd z er⟩
  · rintro it it' ⟨n, s, u⟩ e ⟨-, k⟩
    simp only [coordinator.run.Coordinator.open_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ln ▸ k⟩
  · rintro ⟨n, s, u⟩ ⟨k1, k2, ⟨m, rfl, k3⟩, k4, k5, k6⟩
    exact (spec_ok _).2 ⟨k1, k2, ⟨m, rfl, k3⟩, by omega, k5, fun z => by rw [k6 z]; omega⟩

end Refine.FrazilRobust.Proof.Bureau
