import Refine.RangeKeys.Proof.Honest.Played
/-! # From the end of a run to the claims -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical
open Refine.Nilas (terms)
variable {X : Ext} {O : Oracles} {grp : shape.Group} {g : Group} {u : Inputs} {e : Ended g}

theorem quiet_iff (d : Describes (runOf O g u) e) : e.Quiet O u ↔ (runOf O g u).Quiet := by
  obtain ⟨-, -, ⟨h, -⟩, -, -, h1, h2, h3, -⟩ := d
  obtain ⟨key, attempt, carded, held, z, s, y, w, _⟩ := e
  dsimp only at h h1 h2 h3
  subst h1 h2 h3
  unfold Ended.Quiet
  rw [h]; rfl
theorem certified (d : Describes (runOf O g u) e) : e.Certified u := by
  refine ⟨by rw [d.s]; exact d.carded.1, d.carded.2.1, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨List.map_eq_nil_iff.1 (congrArg (·.counted.named) d.key.1), List.map_eq_nil_iff.1 d.named,
    List.map_eq_nil_iff.1 (congrArg (·.named) d.key.1), List.map_eq_nil_iff.1 (congrArg (·.named) d.attempt.1)⟩
/-- Combine on the translated call gives what the specification gives. -/
theorem combine_gives (U : Under X O grp g) (d : Describes (runOf O g u) e) (T : List ℕ) {z : ℕ → Text} {r : ℕ → Vals}
    (h : ∀ l ∈ T, bytes (z l).val = pack (r l)) : @Ended.combine g X grp u e T z ⦃ o => Gives faultOf outcomeOf (fun _ => True) o
      ((runOf O g u).key.combine O g (runOf O g u).asked (fill g T fun l => pack (r l)) (bytes (u.seed 0 12).val)) ⦄ := by
  have c := ((combines O g grp U e.key fun _ => d.key.2).2.1 e.attempt (among grp T z).deref (u.seed 0 12) d.attempt.2).2
  have ko : coOpenedOf e.key.counted.opened = (runOf O g u).opened := congrArg (·.counted.opened) d.key.1
  rw [owned_all U.group h, d.key.1, show attemptOf g.b e.attempt = (runOf O g u).asked from d.attempt.1, ko,
    show ∀ r : Except Fault Outcome, (runOf O g u).opened.gate g r = r from fun _ => if_pos rfl] at c
  exact c
theorem rising_sub {T S : List ℕ} (h : g.Rising S) (s : T.Sublist S) : g.Rising T := ⟨h.1.sublist s, fun p hp => h.2 p (s.subset hp)⟩
theorem signs_of (U : Under X O grp g) (F : Facts (runOf O g u)) (V : (runOf O g u).Vouches) (d : Describes (runOf O g u) e)
    (q : (runOf O g u).Quiet) : @Ended.Signs g X grp u e := fun T sub len => by
  have B := F.combines V.toFair
  have W := F.answers V.toDeals
  have hT := rising_sub V.rising sub
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (B.quiet q)
  have out := (B.first T _ (bytes (u.seed 0 12).val) hT len W.response.1.1).1 σ
    (by rw [(F.decodes V.toFair).zeroOn T _ _ hT len W.response.1, W.response.2, hσ])
  obtain ⟨o, eo, ho, -⟩ := ok_of (combine_gives U d T fun l hl => d.z l (sub.subset hl)) out
  have v := B.verifies _ _ hσ
  cases o with
  | Missed => cases ho
  | Signed s l =>
    obtain ⟨rfl, hl⟩ := Outcome.signed.inj ho
    obtain rfl : l = alloc.vec.Vec.new U8 := alloc.vec.Vec.ext _ _ (List.map_eq_nil_iff.1 hl)
    refine ⟨s, eo, d.carded.1 ▸ v, fun now h1 h2 => ?_⟩
    obtain ⟨b, eb, hb⟩ := spec_imp_exists ((cards O g).2 e.carded now u.ctx u.M s.deref d.carded.2.2)
    rw [eb, hb.2 ⟨by rw [d.carded.2.1]; exact h1, by rw [d.carded.2.1]; exact h2, by rw [deref_val, d.carded.1]; exact v⟩]

variable (facts : ∀ R, Facts R)
include facts
theorem honestSigns : HonestSigns := fun _ _ _ _ _ U hs hh =>
  played U hs hh (facts _) (A := False) (fun _ _ h _ => h) False.elim False.elim fun _ V d =>
    ⟨certified d, fun q => signs_of U (facts _) V d ((quiet_iff d).1 q)⟩
theorem signsLive (c : Drawn) : SignsLive := fun w => by
  obtain ⟨X, O, domain, list, grp, g, u, e, U, hs, hr, hh, n, m, sh, l, r, V, q, -⟩ := c w
  exact ⟨X, O, domain, list, grp, g, u, e, U, hs, hr, hh, n, m, sh, played U hs hh (facts _) (A := True)
    (fun _ _ h a => ⟨a trivial, h (a trivial)⟩) (fun _ => V) (fun _ => ⟨l, r⟩) fun _ V d =>
      ⟨certified d, (quiet_iff d).2 q, signs_of U (facts _) V d q⟩⟩
theorem keyNeeded (c : Chosen) : KeyNeeded := fun w => by
  obtain ⟨X, O, domain, list, grp, g, u, e, U, hs, hr, hh, n, m, sh, l, r, V, q, p, k, j, hj, miss⟩ := c w
  refine ⟨X, O, domain, list, grp, g, u, e, U, hs, hr, hh, n, m, sh, played U hs hh (facts _) (A := True)
    (fun _ _ h a => ⟨a trivial, h (a trivial)⟩) (fun _ => V) (fun _ => ⟨l, r⟩) fun e V d =>
      ⟨certified d, signs_of U (facts _) V d q, d.carded.1 ▸ p, ?_⟩⟩
  have B := (facts _).combines V.toFair
  have W := (facts _).answers V.toDeals
  obtain ⟨c1, c2⟩ := ((facts _).gathers V.toDeals).share _ ((facts _).lays V.toFair).nonce.1
  have b : ∀ l, bytes (Refine.Nilas.Witness.vecOf (pack ((runOf O g u).share (runOf O g u).places l))).val = _ := fun l =>
    Refine.Nilas.Witness.vecOf_bytes (by have := usize_big; rw [pack_length, c1.1, packedLen]; omega)
  refine ⟨_, fun l hl => (b l).trans (congrArg pack (d.held l hl).symm), ?_, j, hj, ?_⟩
  · obtain ⟨o, eo, ho, -⟩ := ok_of (b := .missed) (combine_gives U d u.S fun l _ => b l)
      ((B.combine _ _ c1).trans (by rw [c2, ← Run.y, k]; rfl))
    cases o with
    | Missed => exact eo
    | Signed _ _ => cases ho
  · have sizes := V.toFair.sizes.1
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (combine_gives U d (u.S.take (g.f + 1))
      (z := Function.update e.z j (Refine.Nilas.Witness.vecOf (pack ((runOf O g u).share (runOf O g u).places j))))
      (r := Function.update (runOf O g u).response j ((runOf O g u).share (runOf O g u).places j)) fun l hl => by
        by_cases c : l = j
        · rw [c, Function.update_self, Function.update_self]; exact b j
        · rw [Function.update_of_ne c, Function.update_of_ne c]; exact d.z l (List.mem_of_mem_take hl))
    have len : ((runOf O g u).S.take ((runOf O g u).g.f + 1)).length = (runOf O g u).g.f + 1 := by rw [List.length_take]; omega
    have few := (B.first _ _ (bytes (u.seed 0 12).val) (rising_sub V.rising (List.take_sublist ..)) len.ge fun l => by
      by_cases c : l = j
      · rw [c, Function.update_self]; exact c1.1 j
      · rw [Function.update_of_ne c]; exact W.response.1.1 l).2 miss len
    cases o with
    | Ok _ => cases few.symm.trans ho.1
    | Err i => cases i <;> first | exact eo | cases few.symm.trans ho

end Refine.RangeKeys.Honest
