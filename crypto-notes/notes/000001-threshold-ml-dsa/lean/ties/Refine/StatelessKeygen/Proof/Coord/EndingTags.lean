import Refine.StatelessKeygen.Proof.Coord.EndingDeliver
/-! # Sets of key tags that givers were asked for -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem triple_ne (x y : Usize × Usize × Usize) : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqUsize
    core.cmp.PartialEqUsize core.cmp.PartialEqUsize x y ⦃ _ => True ⦄ := by
  obtain ⟨a, b, d⟩ := x; obtain ⟨a', b', d'⟩ := y
  simp only [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne]
  simp
  split_ifs <;> simp
theorem triple_eq (x y : Bool × Usize × Usize) : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq core.cmp.PartialEqBool
    core.cmp.PartialEqUsize core.cmp.PartialEqUsize x y ⦃ _ => True ⦄ := by
  obtain ⟨a, b, d⟩ := x; obtain ⟨a', b', d'⟩ := y
  simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, core.cmp.impls.PartialEqBool.eq]
  split_ifs <;> simp

theorem take_set_goes (h : Goes S B o c) (hB : B + 1 < 2 ^ 32) (j p w : Usize) (hj : j.val < 4) (hp : p.val < 4) :
    ending.Coordinator.take_set c j p w ⦃ c' => Goes S (B + 1) o c' ⦄ := by
  have big := usize_big
  unfold ending.Coordinator.take_set
  have hw := h.shape.ending.wanted
  refine spec_bind (Pₘ := Wanted B) ?_ fun rest hr => ?_
  · unfold ending.Coordinator.take_set_loop
    refine index_loop _ (fun t x => Wanted t x) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · intro k it it' x hk e hx
      have up : Wanted (k.val + 1) x := ⟨hx.1.trans (by omega), hx.2⟩
      simp only [ending.Coordinator.take_set_loop.body, e, bind_tc_ok]
      step as ⟨t, _⟩
      refine spec_bind (triple_ne _ _) fun b _ => ?_
      split
      · step as ⟨t1, e1⟩
        have := hx.1
        have := hw.1
        step as ⟨r, er⟩
        refine ⟨_, rfl, by simp [er]; omega, fun z hz => ?_⟩
        simp only [er, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        exacts [hx.2 z hz, hw.2 _ (e1 ▸ List.getElem_mem _)]
      · exact (spec_ok _).2 ⟨_, rfl, up⟩
    · intro it it' x e hx
      simp only [ending.Coordinator.take_set_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx.1.trans (by simpa using hw.1), hx.2⟩
  step as ⟨x, back, ex, eb⟩
  obtain ⟨g, -, good⟩ := h.taken j (by simpa using hj)
  rw [← ex] at good
  subst eb
  have g1 : Goes S B o { c with replies := c.replies.set j none, ending := { c.ending with wanted := rest } } :=
    g.of { g.shape with ending := { g.shape.ending with wanted := hr } }
  have short : (do
      let (a, back1) ← Array.index_mut_usize c.ending.short j
      let a1 ← Array.update a p true
      let a2 := c.replies.set j none
      let a3 := back1 a1
      ok { c with replies := a2, ending := { c.ending with wanted := rest, short := a3 } }) ⦃ c' => Goes S (B + 1) o c' ⦄ := by
    step as ⟨a, back1, _, _⟩
    step as ⟨a1, _⟩
    have g2 := g1.mono (Nat.le_succ B)
    exact g2.of { g2.shape with ending := { g2.shape.ending with } }
  cases x with
  | none => exact short
  | some r =>
    cases r
    case Given y =>
      step with given_fits_spec as ⟨b⟩
      split
      · refine spec_bind (triple_eq _ _) fun b1 _ => ?_
        split
        · refine spec_mono (keep_given_spec (n := B) _ y g1.shape.ending.given (by omega) (good _ rfl)) ?_
          rintro c' ⟨e, k⟩
          exact g1.of (g1.shape.given (Nat.le_succ B) e k) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])
            (by rw [e]) (by rw [e])
        · exact short
      · exact short
    all_goals exact short

theorem after_tags_goes (h : Goes S B o c) (hB : B + 4 < 2 ^ 32) : ending.Coordinator.after_tags c ⦃ c' => Goes S (B + 4) o c' ⦄ := by
  unfold ending.Coordinator.after_tags
  refine spec_bind (Pₘ := Goes S (B + 4) o) ?_ fun c1 g => spec_mono (after_delivery_goes g) fun _ x => x.1
  unfold ending.Coordinator.after_tags_loop
  refine spec_mono (party_loop 1 (fun D x => Goes S D o x) _ params.PARTIES h ?_ ?_) fun _ x => by simpa [parties] using x
  · intro i it it' x D hi e hD g
    rw [parties] at hi hD
    have up := g.mono (Nat.le_succ D)
    simp only [ending.Coordinator.after_tags_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    have good := g.shape.asked y (ey ▸ List.getElem_mem _)
    cases y with
    | none => exact (spec_ok _).2 ⟨_, rfl, up⟩
    | some a =>
      cases a
      case Tags p w =>
        exact spec_bind (take_set_goes g (by omega) i p w hi (good _ rfl).1) fun _ g' => (spec_ok _).2 ⟨_, rfl, g'⟩
      all_goals exact (spec_ok _).2 ⟨_, rfl, up⟩
  · intro it it' x e
    simp only [ending.Coordinator.after_tags_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.StatelessKeygen.Coord
