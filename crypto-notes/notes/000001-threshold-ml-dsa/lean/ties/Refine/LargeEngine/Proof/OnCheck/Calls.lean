import Refine.LargeEngine.Proof.OnCheck.One
import Refine.LargeEngine.Proof.Side.Facts
import Refine.LargeEngine.Proof.Side.Sums
/-! # The loops over the rings -/
noncomputable section
namespace Refine.LargeEngine.Checks
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open seed_engine (Abort)
open Common (Bytes)

variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me l : Usize} {x : check.Prover} {c : Proving} {sent : Prop}

theorem staged_idle {l : ℕ} {r : Role} (hl : ¬ HasLevel P l r) (s : Staged P r.state l sent) : Staged P r.state l True :=
  { s with kept := fun _ h => absurd h hl }
/-- A ring whose levels are all folded keeps its sizes. -/
theorem staged_past [Fact Words64] {l : ℕ} {r : Role} (hP : Formed P) (hl : ¬ HasLevel P l r) (s : Staged P r.state l sent) :
    Staged P r.state (l + 1) False := by
  obtain ⟨a, b, -⟩ := (Sides.capped hP r.ring).stay
  unfold HasLevel at hl
  have e := s.entries
  have g := s.groups
  dsimp only at e
  rw [if_neg (by omega), if_neg (by omega)] at e
  rw [if_neg (by omega)] at g
  exact ⟨s.values, by dsimp only; rwa [if_neg (by omega), if_neg (by omega)], s.extra, by rwa [if_neg (by omega)], s.sets,
    fun _ => s.first (by omega), False.elim⟩
theorem placed {me l : ℕ} (h : Proves P me x c l sent) {r : Role} (hr : r ∈ c) : Placed P r :=
  ⟨h.tests.1 ▸ List.mem_map_of_mem hr, h.tests.2 r hr⟩
theorem sides_len {me l : ℕ} (h : Proves P me x c l sent) : (alloc.vec.Vec.len x.sides).val = c.length := by simpa using h.roles.length_eq
theorem tests_len : (alloc.vec.Vec.len P.tests).val = (List.range P.tests.val.length).length := by simp

variable [Fact Words64] (G : Ground P d pts me)
include G
theorem new_spec (g : Array U8 64#usize) (without : U64) (e : Proving.start P pts me.val (bytes g.val) = some c) :
    check.Prover.new P d me g without ⦃ r => Proves P me.val r c 0 False ⦄ := by
  unfold check.Prover.new check.Prover.new_loop
  refine spec_bind (list_loop (List.range P.tests.val.length) _ (fun a b (v : alloc.vec.Vec check.One) => ∃ front rest, c = front ++ rest ∧
      front.length ≤ a.length ∧ List.Forall₂ (IsRole P me.val) v.val front ∧ (∀ r ∈ front, Staged P r.state 0 False) ∧
      List.Forall₂ (fun i r => ∃ S, Sided.start P pts me.val (testAt P i).ring i (bytes g.val) = some S ∧ r = ⟨_, i, S⟩)
        (b.filter fun i => (testAt P i).rows.isSome) rest)
    (fun v => List.Forall₂ (IsRole P me.val) v.val c ∧ ∀ r ∈ c, Staged P r.state 0 False) _ _ tests_len
    ⟨[], c, rfl, le_rfl, .nil, by simp, start_each e⟩ ?_ ?_) fun v p => (spec_ok _).2 ⟨p.1, tests_iff.2 (start_key e), p.2⟩
  · rintro i it it' v a y b ec ei cap nx ⟨front, rest, rfl, len, h1, h2, h3⟩
    obtain ⟨rfl, lt⟩ := range_mid ec
    rw [← ei] at lt h3
    simp only [check.Prover.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (test_at lt) ?_
    rintro _ rfl
    by_cases hr : (testAt P i.val).rows.isSome
    · rw [List.filter_cons_of_pos (by simpa using hr)] at h3
      rcases h3 with _ | ⟨⟨S, eS, rfl⟩, h3⟩
      rw [if_pos (by simpa using hr)]
      refine spec_bind (one_new G (mem_rows.2 ⟨lt, hr⟩) g without eS) fun o p => spec_bind (vec_push h1 p.1 (by omega)) fun w q =>
        (spec_ok _).2 ⟨_, rfl, _, _, (List.append_cons ..), by simpa using len, q, fun r hr => ?_, h3⟩
      rcases List.mem_append.1 hr with m | m
      · exact h2 r m
      · exact List.mem_singleton.1 m ▸ p.2
    · rw [List.filter_cons_of_neg (by simpa using hr)] at h3
      rw [if_neg (by simpa using hr)]
      exact (spec_ok _).2 ⟨_, rfl, _, _, rfl, by simp; omega, h1, h2, h3⟩
  · rintro it it' v nx ⟨front, rest, rfl, -, h1, h2, h3⟩
    simp only [check.Prover.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    cases h3
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2⟩

variable (h : Proves P me.val x c l.val sent)
include h
theorem level_spec : check.Prover.level x P d l ⦃ r x' =>
    AreData r.val (c.level P pts me.val l.val).1 ∧ Proves P me.val x' (c.level P pts me.val l.val).2 l.val True ⦄ := by
  unfold check.Prover.level check.Prover.level_loop
  let I := fun (a b : Proving) (u : alloc.vec.Vec check.One × alloc.vec.Vec base.Data) => let y := a.level P pts me.val l.val
    List.Forall₂ (IsRole P me.val) u.1.val (y.2 ++ b) ∧ AreData u.2.val y.1 ∧ ∀ r ∈ y.2, Staged P r.state l.val True
  refine spec_bind (list_loop c _ I (I c []) _ _ (sides_len h) ⟨h.roles, .nil, by simp [Proving.level]⟩ ?_ ?_) fun ⟨v, out⟩ p =>
    (spec_ok _).2 ⟨p.2.1, by simpa using p.1, tests_iff.2 (level_key.trans (tests_iff.1 h.tests)), p.2.2⟩
  · rintro i it it' ⟨v, out⟩ a y b ec ei cap nx ⟨h1, h2, h3⟩
    have hy : y ∈ c := by simp [ec]
    have e2 : i.val = (Proving.level P pts me.val a l.val).2.length := by simpa [Proving.level] using ei
    have e1 : (Proving.level P pts me.val a l.val).1.length ≤ a.length := by simpa [Proving.level] using List.length_filter_le ..
    simp only [check.Prover.level_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, I, level_snoc]
    refine spec_bind (vec_at h1 e2) fun o ho => spec_bind (one_levels ho) fun n hn => ?_
    by_cases hl : HasLevel P l.val y
    · rw [if_pos (show l < n from (UScalar.lt_equiv ..).2 (hn ▸ hl)), if_pos hl]
      refine spec_bind (vec_lend h1 e2) fun ⟨o, back⟩ ⟨ho, hb⟩ => spec_bind (one_level G ho (placed h hy) (h.staged y hy) hl)
        fun ⟨u, o'⟩ ⟨p1, p2, p3⟩ => spec_bind (vec_push h2 p1 (by omega)) fun w q => (spec_ok _).2 ⟨_, rfl, hb _ _ p2, q, fun r hr => ?_⟩
      rcases List.mem_append.1 hr with m | m
      · exact h3 r m
      · exact List.mem_singleton.1 m ▸ p3
    · rw [if_neg (show ¬ l < n from fun k => hl (((UScalar.lt_equiv ..).1 k).trans_eq hn)), if_neg hl]
      refine (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2, fun r hr => ?_⟩
      rcases List.mem_append.1 hr with m | m
      · exact h3 r m
      · exact List.mem_singleton.1 m ▸ staged_idle hl (h.staged y hy)
  · rintro it it' ⟨v, out⟩ nx p
    simp only [check.Prover.level_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
theorem take_spec (hs : sent) {s : Slice base.Data} {v : List Vector} {g : Array U8 64#usize} {z} (hv : AreData s.val v)
    (fit : FitsRoles (c.filter (HasLevel P l.val)) v (fun _ => 1) fun ρ => degreeOf ρ * (2 * (layout P.steps.val ρ).blocks[l.val]! - 2))
    (e : c.takeLevel P pts me.val l.val (bytes g.val) v = some z) : check.Prover.take_level x P d l s g ⦃ r x' =>
      r = (if z.1 then .Ok () else .Err .Test) ∧ Proves P me.val x' z.2 (l.val + 1) False ⦄ := by
  unfold check.Prover.take_level check.Prover.take_level_loop
  refine spec_bind (list_loop c _ (fun a b (u : alloc.vec.Vec check.One × Usize × Bool) => ∃ front y,
      Proving.takeLevel P pts me.val l.val (bytes g.val) b (v.drop u.2.1.val) = some y ∧ z = (u.2.2 && y.1, front ++ y.2) ∧
      front.length = a.length ∧ u.2.1.val ≤ a.length ∧ List.Forall₂ (IsRole P me.val) u.1.val (front ++ b) ∧
      (∀ r ∈ front, Staged P r.state (l.val + 1) False) ∧ FitsRoles (b.filter (HasLevel P l.val)) (v.drop u.2.1.val) (fun _ => 1)
        fun ρ => degreeOf ρ * (2 * (layout P.steps.val ρ).blocks[l.val]! - 2))
    (fun u => u.2 = z.1 ∧ List.Forall₂ (IsRole P me.val) u.1.val z.2 ∧ ∀ r ∈ z.2, Staged P r.state (l.val + 1) False) _ _ (sides_len h)
    ⟨[], z, e, by simp, rfl, le_rfl, h.roles, by simp, fit⟩ ?_ ?_) fun ⟨v, good⟩ ⟨p1, p2, p3⟩ => ?_
  · rintro i it it' ⟨w, k, good⟩ a y b ec ei cap nx ⟨front, t, h0, rfl, len, hk, h1, h2, h3⟩
    have hy : y ∈ c := by simp [ec]
    have next := take_cons h0
    simp only [check.Prover.take_level_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    dsimp only at *
    refine spec_bind (vec_at h1 (ei.trans len.symm)) fun o ho => spec_bind (one_levels ho) fun n hn => ?_
    by_cases hl : HasLevel P l.val y
    · rw [if_pos (show l < n from (UScalar.lt_equiv ..).2 (hn ▸ hl))]
      rw [if_pos hl] at next
      rw [List.filter_cons_of_pos (by simpa using hl)] at h3
      have lt : k.val < v.length := by
        have := h3.length_eq
        simp at this; omega
      rw [List.drop_eq_getElem_cons lt] at next h3
      obtain ⟨t1, t2, e1, e2, rfl⟩ := next
      rcases h3 with _ | ⟨f1, f2⟩
      refine spec_bind (vec_lend h1 (ei.trans len.symm)) fun ⟨o, back⟩ ⟨ho, hb⟩ => spec_bind (slice_at hv lt none) fun u hu => ?_
      rw [List.getD_eq_getElem _ _ lt] at hu
      refine spec_bind (one_take G ho (placed h hy) (h.staged y hy) hl hs hu f1 e1) fun ⟨u, o'⟩ ⟨p1, p2, p3⟩ =>
        spec_bind (next_index hk cap) fun k' hk' => (spec_ok _).2 ⟨_, rfl, front ++ [_], t2, hk' ▸ e2, ?_, by simpa using len, by simp; omega,
          hb _ _ p2, fun r hr => ?_, hk' ▸ f2⟩
      · simp [p1, Bool.and_assoc]
      · rcases List.mem_append.1 hr with m | m
        · exact h2 r m
        · exact List.mem_singleton.1 m ▸ p3
    · rw [if_neg (show ¬ l < n from fun k => hl (((UScalar.lt_equiv ..).1 k).trans_eq hn))]
      rw [if_neg hl] at next
      rw [List.filter_cons_of_neg (by simpa using hl)] at h3
      obtain ⟨t2, e2, rfl⟩ := next
      refine (spec_ok _).2 ⟨_, rfl, front ++ [y], t2, e2, by simp, by simpa using len, by simp; omega, by simpa using h1, fun r hr => ?_, h3⟩
      rcases List.mem_append.1 hr with m | m
      · exact h2 r m
      · exact List.mem_singleton.1 m ▸ staged_past G.formed hl (h.staged y hy)
  · rintro it it' ⟨w, k, good⟩ nx ⟨front, t, h0, rfl, -, -, h1, h2, -⟩
    simp only [check.Prover.take_level_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    obtain rfl := Option.some.inj h0
    exact (spec_ok _).2 ⟨_, rfl, by simp, h1, by simpa using h2⟩
  · have p : Proves P me.val ⟨v⟩ z.2 (l.val + 1) False := ⟨p2, tests_iff.2 ((takeLevel_key e).trans (tests_iff.1 h.tests)), p3⟩
    dsimp only at p1
    rw [← p1]
    cases good <;> exact (spec_ok _).2 ⟨rfl, p⟩
theorem form_spec {g : Array U8 64#usize} {z} (e : formPoints P pts me.val (bytes g.val) = some z) :
    check.Prover.form x P d g ⦃ r x' => AreData r.val z ∧ Proves P me.val x' c l.val sent ⦄ := by
  unfold check.Prover.form check.Prover.form_loop
  refine list_loop (List.range P.tests.val.length) _ (fun a b (u : check.Prover × alloc.vec.Vec base.Data × Usize) => ∃ z1 z2 c1 c2,
      z = z1 ++ z2 ∧ c = c1 ++ c2 ∧ z1.length = a.length ∧ u.2.2.val = c1.length ∧ c1.length ≤ a.length ∧ AreData u.2.1.val z1 ∧
      List.Forall₂ (IsRole P me.val) u.1.sides.val c ∧ c2.map (·.test) = (b.filter fun i => (testAt P i).rows.isSome) ∧
      List.Forall₂ (fun i v => ∃ x, v = some ((testAt P i).ring, x) ∧ if (testAt P i).rows.isSome then
        formOf P pts me.val (testAt P i).ring i (bytes g.val) = some x else x = sumsOf P pts (testAt P i).ring i (bytes g.val)) b z2) _ _ _
    tests_len ⟨[], z, [], c, rfl, rfl, rfl, rfl, le_rfl, .nil, h.roles, h.tests.1, form_each e⟩ ?_ ?_
  · rintro i it it' ⟨y, out, k⟩ a j b ec ei cap nx ⟨z1, _, c1, c2, rfl, e1, len, hk, le, h1, h2, h3, _ | ⟨⟨t, rfl, ht⟩, h4⟩⟩
    obtain ⟨rfl, lt⟩ := range_mid ec
    rw [← ei] at lt h3 ht
    simp only [check.Prover.form_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    dsimp only at *
    refine spec_bind (test_at lt) ?_
    rintro _ rfl
    by_cases hr : (testAt P i.val).rows.isSome
    · rw [List.filter_cons_of_pos (by simpa using hr)] at h3
      obtain ⟨r, c2, rfl, er, h3⟩ := List.map_eq_cons_iff.1 h3
      have hy : r ∈ c := by simp [e1]
      rw [if_pos hr, ← er, ← (placed h hy).2] at ht
      rw [if_neg (by simpa [Option.isSome_iff_ne_none] using hr)]
      refine spec_bind (vec_lend (e1 ▸ h2) hk) fun ⟨o, back⟩ ⟨ho, hb⟩ => spec_bind (one_form G ho (placed h hy) (h.staged r hy) ht)
        fun ⟨u, o'⟩ ⟨p1, p2⟩ => spec_bind (vec_push h1 p1 (by omega)) fun w q => spec_bind (next_index (hk.le.trans le) cap) fun k' hk' =>
        (spec_ok _).2 ⟨_, rfl, _, _, c1 ++ [r], c2, ?_, by simpa using e1, by simpa using len, by simp; omega, by simpa using le, q,
          by simpa [e1] using hb _ _ p2, h3, h4⟩
      rw [← ei, ← er, ← (placed h hy).2]; simp
    · rw [List.filter_cons_of_neg (by simpa using hr)] at h3
      rw [if_neg hr] at ht
      rw [if_pos (by simpa using hr)]
      refine spec_bind (Sides.sums_of_spec G.formed G.data G.stands i lt (by simpa using hr) g) fun u p =>
        spec_bind (vec_push h1 p (by omega)) fun w q =>
        (spec_ok _).2 ⟨_, rfl, _, _, c1, c2, ?_, e1, by simpa using len, hk, by simp; omega, q, h2, h3, h4⟩
      rw [← ei, ht]; simp
  · rintro it it' ⟨y, out, k⟩ nx ⟨z1, _, c1, c2, rfl, -, -, -, -, h1, h2, -, ⟨⟩⟩
    simp only [check.Prover.form_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2, h.tests, h.staged⟩
theorem open_spec : check.Prover.open x P ⦃ r => AreData r.val c.opened ⦄ := by
  unfold check.Prover.open check.Prover.open_loop
  refine list_loop c _ (fun a _ (u : alloc.vec.Vec base.Data) => AreData u.val (Proving.opened a)) _ _ _ (sides_len h) .nil ?_ ?_
  · rintro i it it' out a y b ec ei cap nx h1
    have hy : y ∈ c := by simp [ec]
    simp only [check.Prover.open_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (vec_at (ec ▸ h.roles) ei) fun o ho => spec_bind (one_open G ho (placed h hy) (h.staged y hy)) fun u p =>
      spec_bind (vec_push h1 p (by simpa [Proving.opened])) fun w q => (spec_ok _).2 ⟨_, rfl, by simpa [Proving.opened, AreData] using q⟩
  · rintro it it' out nx p
    simp only [check.Prover.open_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
theorem blind_spec {s : Slice base.Data} {v : List Vector} (hv : AreData s.val v) (fit : FitsRoles c v (P.terms.slots.val * coords ·) degreeOf) :
    check.Prover.blind x P d s ⦃ r x' => AreData r.val (c.blind P pts me.val v) ∧ Proves P me.val x' c l.val sent ⦄ := by
  unfold check.Prover.blind check.Prover.blind_loop
  let I := fun (a _b : Proving) (u : alloc.vec.Vec check.One × alloc.vec.Vec base.Data) =>
    List.Forall₂ (IsRole P me.val) u.1.val c ∧ AreData u.2.val (a.blind P pts me.val v)
  refine spec_bind (list_loop c _ I (I c []) _ _ (sides_len h) ⟨h.roles, .nil⟩ ?_ ?_) fun ⟨v, out⟩ p =>
    (spec_ok _).2 ⟨p.2, p.1, h.tests, h.staged⟩
  · rintro i it it' ⟨w, out⟩ a y b ec ei cap nx ⟨h1, h2⟩
    have hy : y ∈ c := by simp [ec]
    obtain ⟨lt, size⟩ := mid_getD (ec ▸ fit) none
    rw [← ei] at lt size
    simp only [check.Prover.blind_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (vec_lend (ec ▸ h1) ei) fun ⟨o, back⟩ ⟨ho, hb⟩ => spec_bind (slice_at hv lt none) fun u hu =>
      spec_bind (one_blind G ho (placed h hy) (h.staged y hy) hu size) fun ⟨t, o'⟩ ⟨p1, p2⟩ =>
      spec_bind (vec_push h2 p1 (by simpa [Proving.blind])) fun w q => (spec_ok _).2 ⟨_, rfl, by simpa [ec] using hb _ _ p2,
        by simpa [Proving.blind, AreData, List.mapIdx_concat, gridAt, ei] using q⟩
  · rintro it it' ⟨w, out⟩ nx p
    simp only [check.Prover.blind_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
theorem passes_spec {s t : Slice base.Data} {v w : List Vector} (hv : AreData s.val v) (fv : FitsRoles c v coords fun ρ => degreeOf ρ / coords ρ)
    (hw : AreData t.val w) (fw : FitsRoles c w (fun _ => 1) degreeOf) : check.Prover.passes x P s t ⦃ r => (r = true ↔ c.Passes v w) ⦄ := by
  have e1 : Slice.len s = alloc.vec.Vec.len x.sides := by
    have := hv.length_eq; have := fv.length_eq; have := h.roles.length_eq; scalar_tac
  have e2 : Slice.len t = Slice.len s := by
    have := hv.length_eq; have := fv.length_eq; have := hw.length_eq; have := fw.length_eq; scalar_tac
  unfold check.Prover.passes check.Prover.passes_loop
  simp only [e1, e2, if_true, decide_true, bind_tc_ok]
  refine list_loop c _ (fun a _ (u : Bool) => u = true ↔ Proving.Passes a v w) _ _ _ (sides_len h) (by simp [Proving.Passes]) ?_ ?_
  · rintro i it it' good a y b ec ei cap nx h1
    have hy : y ∈ c := by simp [ec]
    obtain ⟨lt, size⟩ := mid_getD (ec ▸ fv) none
    obtain ⟨lt', size'⟩ := mid_getD (ec ▸ fw) none
    rw [← ei] at lt size lt' size'
    simp only [check.Prover.passes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_at (ec ▸ h.roles) ei) fun o ho => spec_bind (slice_at hv lt none) fun u hu => spec_bind (slice_at hw lt' none) fun u' hu' =>
      spec_bind (one_passes G ho (placed h hy) (h.staged y hy) hu size hu' size') fun k p => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, h1, p, ei]
    simp [Proving.Passes, List.zipIdx_append, or_imp, forall_and, gridAt]
  · rintro it it' good nx p
    simp only [check.Prover.passes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩

end Refine.LargeEngine.Checks
