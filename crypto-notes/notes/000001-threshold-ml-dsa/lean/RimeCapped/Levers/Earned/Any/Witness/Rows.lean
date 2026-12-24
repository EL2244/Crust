import RimeCapped.Levers.Earned.Any.Witness.Claims
import RimeCapped.Levers.Earned.Any.Proof.Rows.All
import RimeCapped.Levers.Witness.Any.Rows
import RimeEarned.Proof.Until
/-! # Row 5 is live, and Respond answers -/
noncomputable section
namespace RimeCapped.Levers.Earned.AnySet.Wit
open Classical Finset Function Real Common Levers.Row
open Levers.Wit (flat flat_ball)
open Any.Wit (guess)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem fits_widest {r : Ints} (t : Programs r) (c : Challenge) :
    (r.row (widest t)).Fits c ↔ (∀ i, (r.row t).fixed i ≠ 0 → c i = (r.row t).fixed i) ∧ c ∈ Ball :=
  and_congr_right fun _ => by show c - _ + _ ∈ Ball ↔ _; rw [sub_add_cancel]
theorem widest_sound {r : Ints} (t : Programs r) : (widest t).Sound := by
  refine ⟨fun c h => ((fits_widest t c).1 h).2, ?_, fun _ _ h => h, fun _ _ h => ⟨h.1, fun z hz => by
    have := h.2 z hz
    convert this using 3
    exact Iff.rfl⟩⟩
  refine le_trans (by norm_num) ((Share.fitShare (1, 0.013) List.mem_cons_self (r.row t).fixed (fun i => by dsimp only; split_ifs <;> simp) ?_).trans ?_)
  · exact card_eq_one.2 ⟨0, Finset.ext fun i => by simp⟩
  · refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)
    obtain ⟨b, a, -⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨b, (fits_widest t c).2 ⟨a, b⟩⟩
theorem widest_check {r : Ints} (t : Programs r) (y) : (widest t).check 0 fun _ => some y := by
  refine ⟨?_, fun z hz => le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ h => ?_))) (Nat.zero_le _)⟩
  · simp [Row.excess, energy]; positivity
  · have := (h _ rfl).2
    simp [nu, Row.inner, Row.shift, turn, scale_zero, hz] at this
    exact absurd this (not_lt.2 (by positivity))
/-- The guess makes no request that reads a credit, so it wins as under two counts. -/
theorem guess_le {G : Sharing} (pr) (D : Any.Draws G) {U : Type} (u : Any.Party G × U) (cp w x msg) :
    Any.chance D w (guess D x msg) ≤ chance pr D cp w fun y => (guess D x msg y).via fun m => call (Request.base u m) := by
  refine RimeEarned.pr_aside_le _ (.right _ fun a => .right _ fun key => .right _ fun s => ?_)
  have d {Q α : Type} {R : Q → Type} (p : Prog Q R α) : discard p = p >>= fun _ => pure () := rfl
  simp only [Option.elim, guess, Any.Wit.blank, Any.Wit.hash, digest, challengeOf, d, via_bind, via_call, via_pure, serve_seq, serve_call, serve_pure, party,
    turned, step, Any.answer, after, start, bind_assoc, pure_bind, map_pure, bind_map_left, Option.isSome_none, Bool.false_eq_true, if_false]
  refine .right _ fun _ => .right _ fun _ => .right _ fun _ => .right _ fun _ => ?_
  exact Prog.Below.map _ fun _ h => ⟨⟨h.1, fun _ => Nat.zero_le _, Nat.zero_le _⟩, h.2⟩
theorem rowsLive : RowsLive := fun r hr => by
  have plain : ∀ r ∈ rows, r.nl ≤ 2 ^ 12 ∧ r.m ≤ 256 ∧ r.shape.N ≤ 10 ∧ r.K ≤ 10 := by decide
  obtain ⟨p1, p2, p3, p4⟩ := plain r hr
  obtain ⟨e⟩ : Nonempty (Fin r.nl ↪ Finset (Fin 16)) := Embedding.nonempty_of_card_le (by simpa using p1.trans (by norm_num))
  refine ⟨⟨⟨0, 0, e, fun _ => False, fun _ _ => False, fun _ _ => False⟩⟩, fun t C => ?_⟩
  have F := (Rows.rowsFit r hr _ (widest_sound t)).1 C (1 / 2 ^ 60) 0
  obtain ⟨I, -⟩ := Levers.Wit.places_first (ρ := r.row (widest t)) p2 (o := 0) (x := 0) (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩)
    (fun _ => rfl) (by simp [Earned.Ints.edge]) fun p => by
    rw [Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add, Nat.div_eq_of_lt (Nat.div_lt_self
      (dA_pos (divides ((Dvd.intro _ rfl).trans F.row.1.sizes.2.2.2.1) F.row.1.sizes.2.2.2.2) p) one_lt_two), Nat.cast_zero]
  have fit : (r.row (widest t)).Fits (flat + (r.row (widest t)).fixed) := (fits_widest t _).2 ⟨fun i h => by
    obtain rfl : i = 0 := by simpa using h
    exact (show flat 0 + 1 = 1 by decide +kernel), flat_ball⟩
  obtain ⟨D, near, pass, win⟩ := Any.Wit.zero_live F rfl (by simp [Ints.choice, Earned.Ints.choice]; positivity) (by simp [Ints.choice, Earned.Ints.choice])
    (by simp [Ints.choice, Earned.Ints.choice]) (by simp [Ints.choice, Earned.Ints.choice]) (y := (I, flat)) (mem_filter.2 ⟨flat_ball, fit⟩) (widest_check t _)
  refine ⟨widest_sound t, by norm_num, D, near, pass, fun U u msg => ⟨fun _ => ?_, ?_, fun w => (win msg w).trans_le (guess_le _ D u 0 w 0 msg)⟩⟩
  · exact ⟨⟨zero_le, fun _ => ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩,
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
  · have := Nat.mul_le_mul (show 2 * r.nl + 2 ≤ 2 * 2 ^ 12 + 2 by omega) p4
    unfold Any.hashes; dsimp only; omega
open RimeEarned in
theorem answers : Answers := fun G pr D a key s i v ready j x e hs cr h1 => by
  refine ⟨fun h => by simp [party, Purse.Owns, Purse.Short, h], fun h => ⟨s.put 0 i (.flagged v ready) ((s.books i).answered (v.first + j) x.1.I x.1.c),
    Purse.pay ⟨[(i, ())], fun _ => ∅, fun _ => cr, 0⟩ pr 0 (i, ()) [j], ?_⟩⟩
  simp [party, Purse.Owns, Purse.Short, not_lt.2 h, Any.State.take, hs, Purse.Room, h1, e, give, test, need, StateT.run, OptionT.run, bind, StateT.bind,
    OptionT.bind, OptionT.mk, pure, StateT.pure, OptionT.pure, liftM, monadLift, MonadLift.monadLift, OptionT.lift, Functor.map, Prog.bind, List.mapM, List.mapM.loop]
  generalize Any.respond D i key v j x = q
  induction q with
  | ret a => rfl
  | draw l k ih => simp only [Prog.bind, ih]
  | ask z k ih => simp only [Prog.bind, ih]
end RimeCapped.Levers.Earned.AnySet.Wit
