import Graupel.Adaptive.Whole.Proof.HopToss
import Graupel.Proof.CommitPart
import Graupel.Proof.CommitTop
import Graupel.Proof.Top.NumJoin
/-! # Openers are drawn late -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
variable {Q α σ : Type} {R : Q → Type} {E : Evaluator}

section
variable {w : Q → ℕ} {c : ℕ} {v : View}
theorem count_still {p p' : Prog Q R α} (h : (countJudge w).Still (· ≤ ·) c p p) : (countJudge w).Still (· ≤ ·) c p p' :=
  fun _ _ r => count_any h r fun a _ l => ⟨a, rfl, l⟩
theorem count_moves {p : σ → Prog Q R (α × σ)} (h : ∀ s, (countJudge w).Still (· ≤ ·) c (p s) (p s)) :
    Moves (countJudge w) (fun k _ _ _ n => k ≤ n) v c p p := fun _ s _ _ r => count_any (h s) r fun a _ l => ⟨a, rfl, l⟩
theorem count_goes {p : σ → Prog Q R σ} (h : ∀ s, (countJudge w).Still (· ≤ ·) c (p s) (p s)) :
    Goes (countJudge w) (fun k _ _ _ n => k ≤ n) v c p p := fun _ s _ _ r => count_any (h s) r fun a _ l => ⟨a, l⟩
end
/-- Weights on the calls of the games on commitments: a for an oracle and t for a test. -/
def sealRate (a t : ℕ) : Commit.Call (seals caps engine) → ℕ | .ora _ => a | .test .. => t | _ => 0
attribute [local irreducible] Gate.State.send in
theorem sealing_follows (a t : ℕ) (P : Setting E) (κ : Dealt) : Follows (countJudge (Whole.sided (sealRate a t) 0)) (sealing P κ) (sealing P κ)
    (fun k _ _ _ n => k ≤ n) ⟨a, a, 0, t, 6 * a, 0, 0⟩ := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have below (x) : (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) (sealRate a t x) (box x) (box x) :=
    fun k n r => Spent.mono (still_count (φ := 0) (Whole.costs_call (R := Two Sealed Table'.Ans) (w := Whole.sided (sealRate a t) 0)
      (Sum.inl x) le_rfl) k n ((Nat.zero_add _).trans_le r)) fun _ _ ⟨b, e⟩ => ⟨b, e.1, (Nat.zero_add _).symm.trans_le e.2⟩
  have cell (z : Table') := side_free (R := Sealed) (V := Table'.Ans) (sealRate a t) z
  have gate (x s) := Still.late le (fun z => cell (.gate z)) x s
  have pad (x S i) := Still.among le (fun z => cell (.pad z)) x S i
  have more {α : Type} {p : Prog _ (Two Sealed Table'.Ans) α} {c} (h : (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) 0 p p) :
      (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) c p p := h.mono le (Nat.zero_le _)
  exact {
    less := fun _ _ _ _ _ _ => le_trans, low := le_rfl, low' := Nat.zero_le _, up := fun _ _ _ z => below (.ora (.inl z))
    commit := fun _ _ _ st o => below (.ora (.inr (st, o))), coin := fun _ _ _ _ => count_moves fun _ => (cell _).map _
    gate := fun _ _ _ _ _ _ _ => count_still (more ((gate _ _).map _)), other := fun _ _ _ _ _ _ => more (cell _)
    edge := fun _ _ _ _ _ => count_moves fun _ => more ((cell _).map _), value := fun _ e => count_moves fun s => more (gate (.edge e) s)
    look := fun _ _ _ _ => more (cell _), lot := fun _ h _ _ _ => count_moves fun _ => more ((below (.lot h _ _)).map _)
    fix := fun _ h _ => count_moves fun _ => more ((Still.nonce le P (fun z => cell (.place z)) _ _).bind (c' := 0) fun _ =>
      (pad _ _ _).bind (c' := 0) fun _ => (below (.lot h _ _)).map _)
    bare := fun _ h _ _ _ => count_moves fun _ => more ((below (.opens h)).map _)
    «unseal» := fun _ h _ => count_moves fun _ => more ((below (.opens h)).map _)
    test := fun _ st d o => count_moves fun _ => (below (.test st d o)).map _
    settle := fun _ _ _ => count_goes fun _ => .pure le _, free := fun _ _ _ _ _ => count_goes fun _ => (gate _ _).map _
    emit := fun _ i _ W => count_moves fun s => more (Still.send le (fun z => cell (.gate z)) s (W.view P) i W.t.signers W.I)
    tell := fun _ _ => count_moves fun _ => more ((Still.value P (fun z => cell (.place z)) _ _).bind (c' := 0) fun _ => (pad _ _ _).map _)
    close := fun _ _ _ _ => count_moves fun _ => Still.mono le (c := 0 + 0 + (5 * a + 2 * 0) + 0 + (a + 4 * 0))
      ((Still.response le P (fun z => cell (.place z)) (fun z => below (.ora (.inl z))) _ _ _ _).bind fun _ => (pad _ _ _).bind fun _ =>
        (Still.lock le P (fun z => cell (.place z)) (fun z => below (.ora (.inl z))) _ _ _ _).bind fun _ => (pad _ _ _).bind fun _ =>
        .pure le _) (by dsimp only; omega)
    mark := fun _ _ => count_moves fun _ => .pure le _, sync := fun _ _ _ => count_goes fun _ => .pure le _
    finish := fun _ _ k _ _ w r => more (Still.each0 le fun _ => .elim (.sample le _) fun _ => .pure le _) k w r
    grow := fun _ _ _ _ _ _ r => r, frees := rfl }
variable (F : Primitives E) (n N : ℕ) (rel : Bool) {B : Caller E} {q m : ℕ} (h : ∀ i, Law.Calls Call.isOra (B i) q) (h' : Sends Call.isOra B m)
include h h' in
theorem seal_costs (a t : ℕ) : Whole.Costs (sealRate a t) ((committed F n N rel).run B ()) (11 * a + (a * q + (128 * t + 38 * a) * m)) :=
  vault_costs F n N rel _ _ (fun v s s' z => (sealing_follows a t ⟨F, n, N, .above (lazy (Sign.Top.dist engine) (Two.Up.start engine)
      fun _ => none).support_nonempty.some.table⟩ ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)).up v s s' z)
    (sealing_follows a t) (fun _ => le_rfl) fun i => (costs_of_two (h i) (h' i)).weaken (fun x => by
      unfold Rates.of; split_ifs <;> dsimp only <;> omega) le_rfl
set_option exponentiation.threshold 600 in
theorem seal_terms (q m : ℕ) : let v := Gains.counted (q + 38 * m + 11); let k : ℝ := q + 2 ^ 8 * (m + 2)
    let e := v.hideE 1 (128 * m) (2 ^ 64 / 2 ^ 384) + (2 ^ 67) ^ 2 / 2 ^ 385 + (max 0 (v.search 1 (128 * m) (2 ^ 64 / 2 ^ 512)) +
      2 ^ 67 * ((128 * m : ℕ) + 2 ^ 67) / 2 ^ 512) + v.factor 1 (128 * m) (2 ^ 512)
    0 ≤ v.hideE 1 (128 * m) (2 ^ 64 / 2 ^ 384) ∧ 0 ≤ v.factor 1 (128 * m) (2 ^ 512) ∧ 0 ≤ e ∧
      e ≤ k / 2 ^ 319 + 1 / 2 ^ 250 + k * (k - 1) / 2 / 2 ^ 512 := by
  have pairs := pairs_nonneg (q + 38 * m + 11 + 128 * m)
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  simp only [Gains.counted, Nat.cast_one, one_mul]
  push_cast at pairs ⊢
  rw [max_eq_right (by positivity)]
  have up : (q + 38 * m + 11 + 128 * m : ℝ) * (q + 38 * m + 11 + 128 * m - 1) ≤ (q + 2 ^ 8 * (m + 2)) * (q + 2 ^ 8 * (m + 2) - 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  generalize (q + 38 * m + 11 + 128 * m : ℝ) * (q + 38 * m + 11 + 128 * m - 1) = x at up ⊢
  generalize (q + 2 ^ 8 * (m + 2) : ℝ) * (q + 2 ^ 8 * (m + 2) - 1) = y at up ⊢
  linarith
set_option exponentiation.threshold 600 in
theorem seals' : Seals := fun _ F n N rel B _ _ _ q m h h' => by
  have r : Commit.eSeed (seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  obtain ⟨a, b, e, l⟩ := seal_terms q m
  have ora : Law.Calls Commit.Call.isOra ((committed F n N rel).run B ()) (q + 38 * m + 11) :=
    Law.calls_mono ((seal_costs F n N rel h h' 1 0).calls fun x => by cases x <;> simp [sealRate, Commit.Call.isOra]) (by omega)
  have tests : Law.Calls Commit.Call.tests ((committed F n N rel).run B ()) (128 * m) :=
    Law.calls_mono ((seal_costs F n N rel h h' 0 1).calls fun x => by cases x <;> simp [sealRate, Commit.Call.tests]) (by omega)
  have gains := (Pass.meets _ _ _ _ _).1 ((committed F n N rel).run B) _ fun _ => ora
  have near := Commit.bound _ _ _ _ _ _ tests gains ((Commit.parted _ _ _ _ _).1 _ _ gains) (r ▸ a) le_rfl b
  rw [r, r', Commit.twoSeeds, Commit.twoSeals, c, add_zero] at near
  exact (near_zero near (add_nonneg (chance_nonneg ..) e)).trans (add_le_add le_rfl l)
end Graupel.Falls.Wide
