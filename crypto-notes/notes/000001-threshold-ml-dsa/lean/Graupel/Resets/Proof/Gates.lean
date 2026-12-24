import Graupel.Adaptive.Whole.Proof.HopSeals
import Graupel.Resets.Proof.GatesServe
/-! # Graupel under copies: the gate's keys are drawn late, and commitments become a box -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law side_free count_still)
open Graupel.Falls.Wide.Entry (S WL WR readTop)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls Judge
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)
namespace Entry

theorem link_start {P : Setting E} :
    Link P .start .start ((fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) := by
  refine ⟨good_start, rfl, fun z _ => by cases z <;> rfl, fun p h o => ?_, fun _ c => absurd rfl c, fun _ _ _ => rfl⟩
  rcases o with ⟨_, _, a, _⟩ | ⟨_, _, _, _, a, _⟩ <;> cases a
/-- Each opener that the real steps read from the table is the opener that the box draws for its handle. -/
theorem entry (B : Caller E) : Shifted.late.chance ((gated F n N C rel).run B) ≤ (Commit.real _).chance ((committed F n N C rel).run B) := by
  have e1 := chance_joint (fun _ : Gate.Cell => unif Opener) (gated F n N C rel) (Shifted.lateHost call) .start
    (fun b _ => b && @decide True (propDecidable _)) B
  have e2 := chance_joint (laws S.νO fun _ => unif (Commit.Value S)) (committed F n N C rel) (Commit.realHost S) (fun _ => .new) (fun b _ => b) B
  rw [Shifted.late, Hop.box, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let Both (a : Dealt × Memory E × Unit) (b : Dealt × Memory E × Gate.State) (w : WL × WR) : Prop :=
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Link (setting F n N C a.1) a.2.1 b.2.2 w
  have first : j.J ((fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((gated F n N C rel).first ())
      ((committed F n N C rel).first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    refine j.map (still_dealing (j := j) (T := fun _ w => ∀ κ, Link (setting F n N C κ) .start .start w) (fun _ _ _ _ r => r) n
      (fun z => still_family .some (readL _ (by nofun)) (readTop z) (by nofun) _) 0 _ fun _ => link_start) ?_
    rintro κ _ w ⟨rfl, r⟩
    exact ⟨rfl, rfl, rfl, r _⟩
  have host (x a b w) (r : Both a b w) :
      j.J w ((gated F n N C rel).host x a) ((committed F n N C rel).host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨κ, m, s⟩ := a; obtain ⟨_, _, s'⟩ := b; obtain ⟨rfl, rfl, r⟩ := r
    exact j.map (leaves_post (j_serve κ x r) (serve_step _ _ x m ())) fun _ _ _ r => ⟨r.2.1, rfl, r.2.2.1, r.2.2.2 r.1⟩
  have last (o a b w) (r : Both a b w) : j.J w ((gated F n N C rel).last o a) ((committed F n N C rel).last o b) fun b b' _ => b = b' := by
    obtain ⟨κ, m, s⟩ := a; obtain ⟨_, _, s'⟩ := b; obtain ⟨rfl, rfl, r⟩ := r
    exact j.map (Judge.Still.forges less st_up _ o _ 0 w r) fun _ _ _ r => r.1 ▸ rfl
  refine j.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j.bind (Judge.serve host (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · simp only [show a.1 = b.1 from e, decide_true, Bool.and_true, le_refl]

/-! ## Counts -/
/-- Weights on the calls of the games on the gate: a for a call of the oracle and b for a message. -/
def gateRate (a b : ℕ) : Shifted.Call → ℕ | .ask .. => a | .send .. => b | .free .. => 0
attribute [local irreducible] Common.each in
theorem plain_follows (a b : ℕ) (P : Setting E) (κ : Dealt) : Follows (countJudge (Whole.sided (gateRate a b) 0)) (plain P κ) (plain P κ)
    (fun k _ _ _ n => k ≤ n) ⟨0, a, 0, 0, b, 0, 0, a⟩ := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have below (x : Shifted.Call) : (countJudge (R := RL) (Whole.sided (gateRate a b) 0)).Still (· ≤ ·) (gateRate a b x)
      (call (Sum.inl x)) (call (Sum.inl x)) :=
    fun k n r => Spent.mono (still_count (φ := 0) (Whole.costs_call (R := RL) (w := Whole.sided (gateRate a b) 0)
      (Sum.inl x) le_rfl) k n ((Nat.zero_add _).trans_le r)) fun _ _ ⟨b, e⟩ => ⟨b, e.1, (Nat.zero_add _).symm.trans_le e.2⟩
  have cell (z : Table') := side_free (R := Shifted.Call.Reply) (V := Table'.Ans) (gateRate a b) z
  have place (z) := cell (.place z)
  have pad (z) := cell (.pad z)
  have more {α : Type} {p : Prog _ RL α} {c} (h : (countJudge (Whole.sided (gateRate a b) 0)).Still (· ≤ ·) 0 p p) :
      (countJudge (Whole.sided (gateRate a b) 0)).Still (· ≤ ·) c p p := h.mono le (Nat.zero_le _)
  exact {
    less := fun _ _ _ _ _ _ => le_trans, low := Nat.zero_le _, low' := Nat.zero_le _, low'' := le_rfl
    up := fun _ _ _ z => cell (.top z), commit := fun _ _ _ st o => more (cell (.seal (st, o)))
    coin := fun _ _ _ _ => count_moves fun _ => (cell _).map _
    gate := fun _ _ _ d i k x => below (.ask d i k x)
    lot := fun _ _ _ _ => count_moves fun _ => more ((place _).bind (c' := 0) fun _ => (cell _).map _)
    fix := fun _ _ _ => count_moves fun _ => more ((still_veiled le P κ place pad _).bind (c' := 0) fun _ =>
      (place _).bind (c' := 0) fun _ => (cell _).bind (c' := 0) fun _ => .pure le _)
    bare := fun _ _ _ _ => count_moves fun _ => more ((place _).map _)
    «unseal» := fun _ _ _ => count_moves fun _ => more ((place _).map _)
    test := fun _ _ _ _ => count_moves fun _ => (cell _).map _
    settle := fun _ _ _ => count_goes fun _ => .pure le _
    free := fun _ d i x o => count_goes fun _ => (below (.free d i x o)).map _
    emit := fun _ i t W => count_moves fun _ => Still.bind (c := 0) (c' := b)
      (Still.each0 le fun x => .ite (place ⟨i, t, .wOpener, ⟨W.rid P.toSetting, x, 0⟩⟩) (.pure le _)) fun r => (below (sending P i W r)).map _
    tell := fun _ _ => count_moves fun _ => more ((still_telling le P κ place pad _).map _)
    close := fun _ _ _ _ => count_moves fun _ => more ((still_closing le P κ place pad (fun z => cell (.top z)) _ _ _).map _)
    grow := fun _ _ _ _ _ _ r => r, frees := rfl }
theorem gate_costs {B : Caller E} {q m : ℕ} (h : ∀ i, Law.Calls Call.isOra (B i) q) (h' : Sends Call.isOra B m) (a b : ℕ) :
    Whole.Costs (gateRate a b) ((gated F n N C rel).run B ()) (11 * 0 + (a * q + (56 * a + b) * m)) :=
  vault_costs F n N C rel _ _ (plain_follows a b (setting F n N C .some) .some).up (plain_follows a b) (fun _ => le_rfl)
    fun i => (costs_of_two (h i) (h' i)).weaken (fun x => by unfold Rates.of; split_ifs <;> dsimp only <;> omega) le_rfl
end Entry
/-- The layer calls the gate's oracle at most q + 56 m times and sends at most m messages. -/
theorem gates (bound : Shifted.Bound) : Gates := fun _ F n N C rel B _ _ _ q m h h' => by
  have asks : Law.Calls Shifted.Call.isAsk ((gated F n N C rel).run B ()) (q + 56 * m) := Law.calls_mono
    ((Entry.gate_costs F n N C rel h h' 1 0).calls fun x => by cases x <;> simp [Entry.gateRate, Shifted.Call.isAsk]) (by omega)
  have sends : Law.Calls Shifted.Call.isSend ((gated F n N C rel).run B ()) m := Law.calls_mono
    ((Entry.gate_costs F n N C rel h h' 0 1).calls fun x => by cases x <;> simp [Entry.gateRate, Shifted.Call.isSend]) (by omega)
  refine (bound _ _ _ asks sends).trans (add_le_add (Entry.entry F n N C rel B) (le_of_eq ?_))
  push_cast; ring
end Graupel.Resets.Wide
