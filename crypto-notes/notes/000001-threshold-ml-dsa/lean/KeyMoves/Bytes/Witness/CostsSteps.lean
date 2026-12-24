import KeyMoves.Bytes.Witness.CostsRuns

/-! # The calls of one short act: repairs, loads and reads -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {F : Frame T} {M : Meter F} {a ν : ℕ} {st : State (On T)} {P : Public} {C : Picks (On T)} {k : ℕ → T.V}

section
attribute [local irreducible] Pays Small
set_option linter.unusedTactic false in
set_option maxHeartbeats 1000000 in
theorem pays_late (W : Within F a ν) (h : Small a st.place) (hC : ∀ K, C.plus K ⊆ K.all) {x} (hx : shortAct a x = true) (ev nm) :
    (early x = false → Pays M (step P C k x ev st) (M.u * work a ν + (2 * a + 1)) fun r => Small a r.2.2.place) ∧
      (x matches .point .. | .piece .. | .stream .. | .link .. →
        Pays M (idealStep P C k x ev (st, nm)) (M.u * work a ν + (2 * a + 1)) fun r => Small a r.2.2.1.place) := by
  have := Nat.zero_le (M.u * a); have := Nat.zero_le (M.u * a * a); have := Nat.zero_le (M.u * a * a * a)
  have := Nat.zero_le (M.u * ν); have := Nat.zero_le (M.u * a * ν)
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> cases x <;> cases e
  any_goals exact (pays_same h (by trivial)).le (Nat.zero_le _)
  all_goals
    simp only [shortAct, decide_eq_true_eq, ← Up.eq_1] at hx
    apply Pays.le
    case h =>
      simp only [step, idealStep, askLine, answer, file, testCell, mend, bare, vouch, holdBare, drawSalt, sendTerm, sendVerdict, testVerdict, holdPadded]
      repeat' first
        | (with_reducible show Up _ _
           first
            | with_reducible first
              | assumption | apply up_named h | apply up_cells | apply up_filter | apply up_filterMap | apply up_single | apply Flat.members
            | exact hx.1 | exact (card_singleton _).le | (apply up_load h; assumption) | exact hx.2 _ (mem_cells ‹_›))
        | (with_reducible show Flat _ _
           assumption)
        | (with_reducible apply Pays.after (pays_admitted W h _)
           rintro _ ⟨_, _, _⟩)
        | with_reducible first
          | intro _ | apply Pays.after (pays_seat h) | apply Pays.after (pays_member h) | apply Pays.after (pays_seedAt W h _ _) | apply Pays.guarded
          | apply Pays.after (.need _) | apply Pays.loop | apply Pays.seq | apply Pays.ite | apply pays_keepRow h | apply pays_hold h | apply Pays.failure
          | apply costs_pure | apply costs_val | apply costs_hash | apply costs_prf | apply costs_nonce | apply costs_decaps | apply costs_encaps
          | apply costs_value | apply costs_mac | apply costs_cover | apply costs_tagged | apply costs_saltOf | apply costs_passing h | apply costs_drawn
          | apply costs_padding | apply costs_barePoint W h | apply costs_sign | apply costs_ownValue | apply pays_namedPoints hC | apply costs_map
        | (with_reducible apply Pays.pure
           first
            | exact h | exact h.same rfl
            | (refine h.load rfl fun _ e => ?_; cases e <;> first | exact hx | exact (up_load h ‹(st.place _).loads _ = _› :)))
        | (split <;> [apply Pays.left; apply Pays.right])
    case l =>
      simp only [work, max_def]
      first | linarith | (split_ifs <;> linarith)
end
theorem pays_steps (W : Within F a ν) (h : Small a st.place) (hC : ∀ K, C.plus K ⊆ K.all) {x} (hx : shortAct a x = true) (ev) :
    Pays M (step P C k x ev st) (M.u * work a ν + (2 * a + 1)) fun r => Small a r.2.2.place := by
  cases e : early x
  exacts [(pays_late W h hC hx ev {}).1 e, pays_early W h hx e ev]

end KeyMoves.Bytes.Witness
