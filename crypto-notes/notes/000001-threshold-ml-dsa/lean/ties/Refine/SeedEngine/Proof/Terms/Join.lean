import Refine.SeedEngine.Proof.Terms.Values
/-! # Sums of parts in all rings that join takes, and forms on local rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Terms
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit

theorem does_nat {M : ℕ} {op} (h : Does (fun a : U32 => a.val < M) (fun a => (a.val : ZMod M)) op (· + ·)) :
    Does (fun a : U32 => a.val < M) (·.val) op fun a b => (a + b) % M := fun a b ha hb => spec_mono (h a b ha hb) fun r e =>
  ⟨e.1, by dsimp only; rw [← (ZMod.natCast_eq_natCast_iff' ..).1 (e.2.trans (Nat.cast_add ..).symm), Nat.mod_eq_of_lt e.1]⟩
theorem join_wide_spec (x y : Slice U64) (h : y.val.length = x.val.length) :
    terms.join_wide x y ⦃ r => nats r.val = moved (2 ^ 64) true (nats x.val) (nats y.val) ⦄ := by
  unfold terms.join_wide terms.join_wide_loop
  refine spec_mono (write_loop (·.val) _ (fun j (v : U64) => v.val = ((x.val[j]!).val + (y.val[j]!).val) % 2 ^ 64) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [terms.join_wide_loop.body, e, bind_tc_ok, lift]
    step with Residue.slice_at_spec s i (by omega) as ⟨a, ha⟩
    step with Residue.slice_at_spec y i (by omega) as ⟨b, hb⟩
    step as ⟨s', hs⟩
    exact ⟨_, _, rfl, by rw [hs, Slice.set_val_eq], by rw [← p, ← ha, ← hb]; simp [U64.size_eq]⟩
  · rintro it it' s e
    simp [terms.join_wide_loop.body, e]
  · rintro r ⟨l, p, -⟩
    refine List.ext_getElem (by simp [moved, l, h]) fun j h1 h2 => ?_
    have hj : j < x.val.length := by simpa [l] using h1
    have := p j (by simpa using hj)
    rw [getElem!_pos r.val j (by omega), getElem!_pos x.val j hj, getElem!_pos y.val j (by omega)] at this
    simpa [nats, moved] using this

/-- join adds two parts of a ring, unless it is one of the rings over P or the large prime. -/
theorem join_spec {ring : Ring} {c a b x y} (hr : ring ≠ .P ∧ ring ≠ .Six ∧ ring ≠ .Large ∧ ring ≠ .Large6) (ha : IsPart ring c a x)
    (hb : IsPart ring c b y) : terms.Part.join a b ⦃ r => IsPart ring c r (x.add y) ⦄ := by
  have lt : ∀ l : List U64, ∀ z ∈ nats l, z < 2 ^ 64 := fun l z hz => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
    exact u.hBounds
  cases ring <;> first | (simp at hr; done) | skip
  case Bit => exact Dots.joinsParts_holds.1 _ _ a b x y (.inl rfl) ha hb
  case Residue => exact Dots.joinsParts_holds.1 _ _ a b x y (.inr rfl) ha hb
  all_goals cases a <;> cases b <;> simp only [IsPart] at ha hb
  case K =>
    obtain ⟨la, rfl⟩ := ha
    obtain ⟨lb, rfl⟩ := hb
    refine spec_bind (Dots.xor_vec _ _ (lb.trans la.symm)) fun r e => (spec_ok _).2 ⟨by simpa [xorBytes, la, lb] using congrArg List.length e, ?_⟩
    rw [e, wholeK, wholeK, wholeK, Vec.add, Codes.zip_range]
    refine congrArg Vec.k (List.map_congr_left fun i _ => ?_)
    rw [xorBytes, List.drop_zipWith, List.take_zipWith, ← xorBytes, kOf_xor (by simp [la, lb])]
  case F =>
    obtain ⟨la, ra, rfl⟩ := ha
    obtain ⟨lb, rb, rfl⟩ := hb
    refine spec_bind (Dots.zip_vec (does_nat addQ) _ _ ra rb (lb.trans la.symm)) fun r ⟨l, g, e⟩ => (spec_ok _).2 ⟨l.trans la, g, ?_⟩
    exact (move_f true (by simp [la, lb]) fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz; exact rb u hu).symm.trans
      (congrArg _ e.symm)
  case Short =>
    obtain ⟨la, ra, rfl⟩ := ha
    obtain ⟨lb, rb, rfl⟩ := hb
    exact spec_bind (Dots.zip_vec Dots.addS _ _ ra rb (lb.trans la.symm)) fun r ⟨l, g, e⟩ =>
      (spec_ok _).2 ⟨l.trans la, g, congrArg Vec.ten e.symm⟩
  case P26 =>
    obtain ⟨la, ra, rfl⟩ := ha
    obtain ⟨lb, rb, rfl⟩ := hb
    refine spec_bind (Dots.zip_vec (does_nat Dots.addS) _ _ ra rb (lb.trans la.symm)) fun r ⟨l, g, e⟩ => (spec_ok _).2 ⟨l.trans la, g, ?_⟩
    rw [pList_rows (by rw [nats_length, la]), pList_rows (by rw [nats_length, lb]), pList_rows (by rw [nats_length, l, la]),
      show nats r.val = moved 1021 true _ _ from e, rows_moved true Rabin.cast_p_zero (by simp [la, lb]) fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz; exact rb u hu]
    rfl
  all_goals
    obtain ⟨la, ⟨rfl, h1, h2⟩, rfl⟩ := ha
    obtain ⟨lb, -, rfl⟩ := hb
    rename_i u _ v _
    have len : (nats v.val).length = (nats u.val).length := by simp [la, lb]
    simp only [terms.Part.join, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (join_wide_spec u.slice v.deref (by rw [deref_val]; exact lb.trans la.symm)) fun r e => (spec_ok _).2 ?_
    have e : nats (⟨r⟩ : alloc.vec.Vec U64).val = moved (2 ^ 64) true (nats u.val) (nats v.val) := deref_val v ▸ e
    refine ⟨by rw [← nats_length, e]; exact (moved_len true len).trans (by rw [nats_length, la]), ⟨rfl, h1, h2⟩, ?_⟩
    rw [e]
  · rw [Codes.numbersOf_eq, Codes.numbersOf_eq, Codes.numbersOf_eq]
    exact (move_two true _ _).trans (congrArg _ (casts_moved true (two_64 h2) len (lt _)).symm)
  · exact (move_two true _ _).trans (congrArg _ (rows_moved true (two_64 h2) len (lt _) _ 256 c).symm)

theorem Lanes.evaluate {R : Type} [CommRing R] {ring wrap} {read : Vec → List R} (L : Lanes ring wrap read) {P s x c f} (hs : Stands P s x)
    (ok : FormOk P f ring c) (t : ∀ a ∈ formWires f, (x.points a).There) :
    evaluate x.points ring c f = wrap ((List.range c).map (formLane (fun w => read (x.points w)) f)) := by
  rw [(L.reads c).evaluate (x := x.points) (X := fun w i => (read (x.points w)).getD i 0) (p := fun _ => 0) (f := f)
    (fun w hw => by
      have a := L.wire hs (ok.2.2 w hw).1 (ok.2.2 w hw).2.1 (t w hw)
      rw [← range_getD _ (a.2.trans (ok.2.2 w hw).2.2)]; exact a.1) (by simp [L.starless ok])]
  exact congrArg wrap (List.map_congr_left fun i _ => by rw [Words.formAt, formLane, L.starless ok]; simp [add_comm])
/-- evaluate gives the points of a form modulo q and p and over K, F and the check ring modulo p. -/
theorem evaluate_on {P s x ring f} (hs : Stands P s x) (c : Usize) (hc : c.val < cap)
    (hr : (ring = .Residue ∨ ring = .K ∨ ring = .F) ∨ ShortRing ring) (hf : FormOk P f ring c.val) (t : ∀ a ∈ formWires f, (x.points a).There) :
    terms.evaluate s ring c f ⦃ r => IsVec (deg P) (deg P) ring c.val r (evaluate x.points ring c.val f) ∧
      (evaluate x.points ring c.val f).There ⦄ := by
  rcases hr with hr | rfl | rfl
  · exact evaluate_spec hs c hr hf t
  · refine spec_mono (Dots.evaluate_short (x := fun w => (x.points w).ss) c fun a ha => ?_) ?_
    · obtain ⟨w1, w2, w3⟩ := hf.2.2 _ ha
      exact ⟨short_held hs a w1 w2 (t _ ha) (w3 ▸ hc), (lanesShort.wire hs w1 w2 (t _ ha)).2.trans w3⟩
    · rintro _ ⟨v, rfl, q⟩
      rw [lanesShort.evaluate hs hf t]
      exact ⟨⟨rfl, q.length, q.1, q.2⟩, nofun⟩
  · refine spec_mono (Dots.evaluate_whole (x := fun w => (x.points w).ts) c fun a ha => ?_) ?_
    · obtain ⟨w1, w2, w3⟩ := hf.2.2 _ ha
      obtain ⟨l, e, v, n, r⟩ := (w2 ▸ hs.point w1).p26 (t _ ha)
      refine ⟨?_, (lanesWhole.wire hs w1 w2 (t _ ha)).2.trans w3⟩
      rw [v]
      exact ⟨by simpa [Vec.ts, elsP, n, w3] using hc, l,
        by rw [← e, getElem!_pos s.points.val _ (hs.points.1 ▸ w1), List.getElem?_eq_getElem], r, rfl⟩
    · rintro _ ⟨v, rfl, q⟩
      rw [lanesWhole.evaluate hs hf t]
      exact ⟨⟨rfl, q.length, q.1, q.2⟩, nofun⟩

end Refine.SeedEngine.Batch.Proof.Terms
