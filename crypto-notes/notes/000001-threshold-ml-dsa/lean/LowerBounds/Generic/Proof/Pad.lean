import LowerBounds.Generic.Proof.Assemble
/-! # The padded forger -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped ENNReal

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

omit [Fintype K] [Nonempty K] in
/-- On the view that the game gives it, the padded forger runs `B` on its own view, and answers for the added parties. -/
theorem pad_run (B : Forger ρ E) (D : Finset (Fin ρ.N)) (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct)
    (sh : Fin ρ.N → Fin E.n → ZMod E.P) :
    (pad ρ E B D).run (pk, pub, ct, fun j => if j ∈ (pad ρ E B D).corrupt then some (sh j) else none) =
      (B.run (pk, pub, ct, fun j => if j ∈ B.corrupt then some (sh j) else none)).via fun x =>
        if x.1 ∈ D \ B.corrupt then (partialSig ρ E pk pub ct (sh x.1) (S.rep pk x.2)).via fun y => y.elim else call x := by
  have e : ∀ j, j ∈ (pad ρ E B D).corrupt ↔ j ∈ B.corrupt ∨ j ∈ D := fun _ => mem_union
  refine congrArg₂ (fun a b => Prog.via a (B.run (pk, pub, ct, b))) (funext fun x => ?_) (funext fun j => ?_)
  · by_cases h : x.1 ∈ D \ B.corrupt
    · simp only [if_pos h, if_pos ((e _).2 (.inr (mem_sdiff.1 h).1)), Option.getD_some]
    · simp only [if_neg h]
  · by_cases h : j ∈ B.corrupt
    · simp only [if_pos h, if_pos ((e _).2 (.inl h))]
    · simp only [if_neg h]

theorem pad_wins (B : Forger ρ E) (D : Finset (Fin ρ.N)) :
    (law (game ρ E B) True).toReal ≤ (law (game ρ E (pad ρ E B D)) True).toReal := by
  rw [law_true, law_true]
  refine ENNReal.toReal_mono (prob_ne_top _) (le_trans ?_ (add_zero _).le)
  simp only [game, prob_decide_bind]
  refine prob_bind_le_add fun k => prob_bind_le_add fun key => prob_bind_le_add fun pd => ?_
  obtain ⟨pub, dk⟩ := pd
  refine prob_bind_le_add fun ct => prob_bind_le_add fun sh => ?_
  have e : ∀ j, j ∈ (pad ρ E B D).corrupt ↔ j ∈ B.corrupt ∨ j ∈ D := fun _ => mem_union
  dsimp only
  rw [pad_run, Common.serve_via, show ∀ x : ℝ≥0∞, x + 0 = x + 0 + ((0 : ℕ) : ℝ≥0∞) * 0 from fun x => by simp]
  refine serve_le (fun _ => false) _ _ (fun l l' : List Bytes => ∀ m ∈ l', m ∈ l) 0 ?_ _ 0 (Prog.Calls.none _ 0) [] []
    (fun _ h => h) _ _ 0 ?_
  · rintro ⟨i, msg⟩ l l' hl D1 D2 c hD
    by_cases hi : i ∈ B.corrupt
    · simpa [answer, hi, e, Common.serve_call] using hD 0 l l' hl
    by_cases hd : i ∈ D
    · simp only [answer, hi, hd, mem_sdiff, serve_via_empty, prog_bind_map, if_true, if_false, not_false_iff,
        and_self, Bool.false_eq_true, add_zero]
      exact prob_bind_le_add fun p => hD p _ _ fun m hm => List.mem_cons_of_mem _ (hl m hm)
    · simp only [answer, hi, hd, mem_sdiff, e, Common.serve_call, prog_bind_map, if_false, false_and, or_self,
        Bool.false_eq_true, add_zero]
      exact prob_bind_le_add fun p => hD p _ _ fun m hm => by
        rcases List.mem_cons.1 hm with h | h
        exacts [h ▸ List.mem_cons_self, List.mem_cons_of_mem _ (hl m h)]
  · rintro ⟨m, σ⟩ l l' hl
    refine prob_bind_le_add fun v => ?_
    simp only [prog_map_eq, prog_pure_bind, prob_pure_bool, decide_eq_true_eq, add_zero]
    split_ifs with h1 h2
    exacts [le_rfl, absurd ⟨h1.1, fun h => h1.2 (hl m h)⟩ h2, zero_le_one, le_rfl]

omit [Fintype K] [Nonempty K] in
theorem pad_asks (B : Forger ρ E) (D : Finset (Fin ρ.N)) (Q : ℕ) (h : Asks ρ E B Q) : Asks ρ E (pad ρ E B D) Q := fun v => by
  refine (Prog.Calls.via (o := fun _ => true) (k := 1) (fun x => ?_) (h _)).mono (by simp)
  split_ifs
  · exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => y.elim) (Prog.Calls.none _ 0)).mono (by simp)
  · exact (Prog.Calls.call_one _).mono (by simp)

theorem padded_holds : Padded := fun _ _ _ _ ρ E B => ⟨fun D => ⟨pad_wins ρ E B D, pad_asks ρ E B D⟩, fun h hN => by
  obtain ⟨D, hD, -, hc⟩ := exists_subsuperset_card_eq (subset_univ B.corrupt) (n := ρ.T - 1) (by omega)
    (by rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨D, by show #(B.corrupt ∪ D) + 1 = _; rw [union_eq_right.2 hD, hc]; omega⟩⟩

end LowerBounds.Generic
