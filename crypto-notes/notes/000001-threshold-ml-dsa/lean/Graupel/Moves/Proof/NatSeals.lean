import Graupel.Adaptive.Whole.Proof.HopSeals
import Graupel.Moves.Proof.NatToss
/-! # Across resharing: openers are drawn late -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (count_still sealRate)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
variable {Q α σ : Type} {R : Q → Type} {E : Evaluator} {L : Line}

section
variable {w : Q → ℕ} {c : ℕ} {v : View L}
theorem count_turns {p : σ → Prog Q R (α × σ)} (h : ∀ s, (countJudge w).Still (· ≤ ·) c (p s) (p s)) :
    Turns (countJudge w) (fun k _ _ _ n => k ≤ n) v c p p := fun _ s _ _ r => count_any (h s) r fun a _ l => ⟨a, rfl, l⟩
theorem count_goes {p : σ → Prog Q R σ} (h : ∀ s, (countJudge w).Still (· ≤ ·) c (p s) (p s)) :
    Goes (countJudge w) (fun k _ _ _ n => k ≤ n) v c p p := fun _ s _ _ r => count_any (h s) r fun a _ l => ⟨a, l⟩
end
theorem box_pays (a t : ℕ) (x) : (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) (sealRate a t x) (box (L := L) x) (box x) :=
  fun k n r => Spent.mono (still_count (φ := 0) (Whole.costs_call (R := Two Sealed Table'.Ans) (w := Whole.sided (sealRate a t) 0)
    (Sum.inl x) le_rfl) k n ((Nat.zero_add _).trans_le r)) fun _ _ ⟨b, e⟩ => ⟨b, e.1, (Nat.zero_add _).symm.trans_le e.2⟩
attribute [local irreducible] Falls.Gate.State.send in
theorem sealing_follows (a t : ℕ) (P : Setting E) (κ : Dealt L) : Follows (countJudge (Whole.sided (sealRate a t) 0)) (sealing P κ) (sealing P κ)
    (fun k _ _ _ n => k ≤ n) ⟨a, a, 0, t, 6 * a, 0, 0⟩ := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have below := box_pays (L := L) a t
  have cell (z : Table' L) := side_free (R := Sealed) (V := Table'.Ans) (sealRate a t) z
  have gate (x s) := Still.late le (fun z => cell (.gate z)) x s
  have read (W : Given L) (c z) : (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) 0 (W.read (R := Sealed) c z) (W.read c z) :=
    .elim (cell (.pad c z)) fun _ => .pure le _
  have pad (W : Given L) (x : Input E L) (i) :
      (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) 0 (W.pad (R := Sealed) P x i) (W.pad P x i) := .among le (read W _) _ _ _
  have more {α : Type} {p : Prog _ (Two Sealed (Table'.Ans (L := L))) α} {c}
      (h : (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) 0 p p) :
      (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) c p p := h.mono le (Nat.zero_le _)
  exact {
    less := fun _ _ _ _ _ _ => le_trans, low := le_rfl, low' := Nat.zero_le _, up := fun _ _ _ z => below (.ora (.inl z))
    commit := fun _ _ _ st o => below (.ora (.inr (st, o))), coin := fun _ _ _ _ => count_turns fun _ => (cell _).map _
    gate := fun _ _ _ _ _ _ _ => count_still (more (((gate _ _).map _).map _))
    edge := fun _ _ _ _ _ _ => count_turns fun _ => more ((read _ _ _).map _)
    value := fun _ e => count_turns fun s => more ((gate (.edge e) s.1).map _)
    look := fun _ _ _ _ => more (cell _), give := fun _ _ _ _ => count_goes fun _ => .pure le _
    enter := fun _ _ _ => count_goes fun _ => .pure le _, lot := fun _ h _ _ _ => count_turns fun _ => more ((below (.lot h _ _)).map _)
    fix := fun _ h _ => count_turns fun _ => more ((still_nonce le P (fun z => cell (.place z)) _ _).bind (c' := 0) fun _ =>
      (pad _ _ _).bind (c' := 0) fun _ => (below (.lot h _ _)).map _)
    bare := fun _ h _ _ _ => count_turns fun _ => more ((below (.opens h)).map _)
    «unseal» := fun _ h _ => count_turns fun _ => more ((below (.opens h)).map _)
    test := fun _ st d o => count_turns fun _ => (below (.test st d o)).map _
    settle := fun _ _ _ => count_goes fun _ => .pure le _, free := fun _ _ _ _ _ => count_goes fun _ => ((gate _ _).map _).map _
    emit := fun _ i _ W => count_turns fun s => more ((Still.send le (fun z => cell (.gate z)) s.1 (W.view P) i W.t.signers W.I).map _)
    tell := fun _ _ => count_turns fun _ => more ((still_value P (fun z => cell (.place z)) _ _).bind (c' := 0) fun _ => (pad _ _ _).map _)
    close := fun _ _ _ _ => count_turns fun _ => Still.mono le (c := 0 + 0 + (5 * a + 2 * 0) + 0 + (a + 4 * 0))
      ((still_response le P (fun z => cell (.place z)) (fun z => below (.ora (.inl z))) _ _ _ _).bind fun _ => (pad _ _ _).bind fun _ =>
        (still_lock le P (fun z => cell (.place z)) (fun z => below (.ora (.inl z))) _ _ _ _).bind fun _ => (pad _ _ _).bind fun _ =>
        .pure le _) (by dsimp only; omega)
    mark := fun _ _ => count_turns fun _ => .pure le _, sync := fun _ _ _ => count_goes fun _ => .pure le _
    grow := fun _ _ _ _ _ _ r => r, frees := rfl }
variable (S : Source) (F : Primitives E) (rel : Bool) {B : Asker L S E} {q m : ℕ}
theorem seal_costs (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m) (a t : ℕ) :
    Whole.Costs (sealRate a t) ((committed L S F rel).run B ()) (11 * a + (a * q + (128 * t + 38 * a) * m)) :=
  vault_costs S F rel ⟨a, a, 0, t, 6 * a, 0, 0⟩ (fun k _ _ _ n => k ≤ n) (fun _ _ _ z => box_pays a t (.ora (.inl z)))
    (fun _ _ _ z => side_free _ (Table'.deal z)) (fun κ => sealing_follows a t _ κ) (fun _ => le_rfl)
    (priced_le S h h' le_rfl (by dsimp only; omega))
set_option exponentiation.threshold 600 in
theorem seals_late : Seals := fun L S _ F rel B _ q m h h' => by
  have r : Commit.eSeed (seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  obtain ⟨a, b, e, l⟩ := Falls.Wide.seal_terms q m
  have ora : Law.Calls Commit.Call.isOra ((committed L S F rel).run B ()) (q + 38 * m + 11) :=
    Law.calls_mono ((seal_costs S F rel h h' 1 0).calls fun x => by cases x <;> simp [sealRate, Commit.Call.isOra]) (by omega)
  have tests : Law.Calls Commit.Call.tests ((committed L S F rel).run B ()) (128 * m) :=
    Law.calls_mono ((seal_costs S F rel h h' 0 1).calls fun x => by cases x <;> simp [sealRate, Commit.Call.tests]) (by omega)
  have gains := (Pass.meets _ _ _ _ _).1 ((committed L S F rel).run B) _ fun _ => ora
  have near := Commit.bound _ _ _ _ _ _ tests gains ((Commit.parted _ _ _ _ _).1 _ _ gains) (r ▸ a) le_rfl b
  rw [r, r', Commit.twoSeeds, Commit.twoSeals, c, add_zero] at near
  exact (near_zero near (add_nonneg (chance_nonneg ..) e)).trans (add_le_add le_rfl l)
end Graupel.Reshare.Moves.Wide
