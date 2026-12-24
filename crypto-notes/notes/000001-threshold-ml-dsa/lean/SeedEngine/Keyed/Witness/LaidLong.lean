import SeedEngine.Keyed.Main
/-! # Long streams and positions by program, with pages and own lists -/
noncomputable section
namespace SeedEngine.Keyed.Witness.Laid
open Common Finset Function Classical Setting Keyed.Proof
variable {G : Setting} [G.Chosen] {K : G.Keying} {X : G.Profile} {S : Finset G.Sets} {fill : G.Fill} {Y : G.Paging} {α : Type}

theorem laid_distinct (F : K.Fn) (a : G.KeyName) {n : ℕ} (A : K.Reader Y α) {m : ℕ} (hm : A.Calls (Y.mark (KCall.mark Call.starts)) m)
    (s : G.Real × Option K.Named) {B : Finset G.Dg} (hs : Named B s.1) (hB : #B + m ≤ n) {t : Finset K.Label}
    (ht : t ⊆ seedLabels K a B) : Distinct (fun l => K.Seeded l ∧ K.keyOf l = a) n (A.serve (openedLaid X S F fill) s) t := by
  induction A generalizing m s B t with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (hm b) s hs hB ht
  | ask c k ih =>
    refine distinct_bind (Z := fun r => ∃ B', B ⊆ B' ∧ #B' ≤ #B + (Y.mark (KCall.mark Call.starts) c).toNat ∧ Named B' r.2.1)
      ((card_seedLabels a B).trans (by omega)) ?_ ?_
      (fun r ⟨B', sub, card, hs'⟩ t' ht' => ih r.1 (hm.2 r.1) r.2 hs' ?_ (ht'.trans (seedLabels_mono a sub))) ht
    · rcases c with c | r
      · refine calls_via_one (o := Sum.elim (fun _ => false) fun l => (K.Seeded l ∧ K.keyOf l = a) ∧ l ∉ seedLabels K a B) (fun x => ?_) ?_
        · rcases x with z | l
          · exact Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none _ _)
          · exact (Prog.Calls.call (Sum.inr l)).mono (by simp)
        · rcases openedFilled_cases (X := X) (S := S) (fill := fill) F c s with ek | ⟨i, n', e, e', y, rfl, ek⟩ <;> rw [ek]
          exacts [opened_seeded F a c s hs, opened_seeded F a (.run (.reply i n' e' y)) s hs]
      · exact .map (.call_zero rfl _)
    · rcases c with c | r
      · refine Ends.via ?_ _
        rcases openedFilled_cases (X := X) (S := S) (fill := fill) F c s with ek | ⟨i, n', e, e', y, rfl, ek⟩ <;> rw [ek]
        exacts [named_opened F c s hs, named_opened F (.run (.reply i n' e' y)) s hs]
      · exact fun _ => ⟨B, Subset.rfl, Nat.le_add_right .., hs⟩
    · have := hm.1
      omega

/-- **The solver asks for at most one new label of a seed under a name for each start,** as in `Queries`. -/
theorem solverLaid_distinct (F : K.Fn) (T : Finset G.KeyName) (a : G.KeyName) (A : K.Reader Y Prop) (n : ℕ)
    (hn : A.Calls (Y.mark (KCall.mark Call.starts)) n) : Distinct K.Seeded n (solverLaid X S F fill T a A) ∅ := by
  refine distinct_toKey F K.keyOf T (hiddenKeys S) a K.Seeded (distinct_map _ ?_)
  refine laid_distinct F a A hn _ (B := ∅) ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ (by simp) (empty_subset _)
  · rcases h with h | h <;> cases h
  · cases h

/-- **Long streams.** For at most `n` starts, the terms sum to one for `F₀` and `n` for the generator under each hidden key outside `T`. -/
theorem long_laid (Y₀ : K.Label → Type) [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)] (F₀ : K.Key → (l : K.Label) → Y₀ l)
    (gen : (l : K.Label) → Y₀ l → K.Ans l) (T : Finset G.KeyName) (A : K.Reader Y Prop) (n : ℕ)
    (hn : A.Calls (Y.mark (KCall.mark Call.starts)) n) (hg : ∀ l, ¬ K.Seeded l → expanded gen l = unif _) :
    let F : K.Fn := fun k l => gen l (F₀ k l)
    termsLaid X S F fill T A = ∑ a ∈ hiddenKeys S \ T, (prf Y.oracle F₀ ((solverLaid X S F fill T a A).via (expanding gen)) +
      ∑ m ∈ range n, prg gen Y.oracle (toLabel gen K.Seeded m (solverLaid X S F fill T a A))) := by
  intro F
  exact sum_congr rfl fun a _ => longStreams _ _ _ _ _ _ Y.oracle F₀ gen K.Seeded _ n hg (solverLaid_distinct F T a A n hn)

/-- **A reply to a run of the program `P` in query form is a step of `filling`** on the table of `P`, before keys and pages. -/
theorem step_filled (t : G.Program → G.Answers) (P : G.Program) (hP : P.Shape X) (s : G.Real) (i n e y)
    (h : ∀ P', (Call.reply i n e y).program X s = some P' → P' = P) :
    (fun r => (r.1, r.2.on (t P).table)) <$> (asks X (.reply i n (s.completed fill i n e) y) s).via (give t) =
      filling X fill (.reply i n e y) (s.on (t P).table) := by
  rw [filling_reply]
  exact stepAgrees G X t P hP s (.reply i n (s.completed fill i n e) y) (fun _ => nofun) h

end SeedEngine.Keyed.Witness.Laid
