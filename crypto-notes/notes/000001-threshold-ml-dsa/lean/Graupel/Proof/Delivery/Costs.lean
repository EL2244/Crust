import Graupel.Proof.Top.NumCostsPrf
import Graupel.Statement.Delivery.Claim
open Graupel.Control Graupel.Proof
/-! # Graupel: the counts of calls of the reductions for the bounds on delivery -/
noncomputable section
namespace Graupel
namespace Luck
namespace Count
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Graupel.Proof.Whole (sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each costs_via costs_serve costs_drawn costs_sample)
variable {E : Evaluator} {Q Z α : Type} {R : Q → Type} {V : Z → Type} {n : ℕ}

theorem costs_free (p : Prog Q R α) : Whole.Costs (fun _ => 0) p n := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨Nat.zero_le _, fun r => ih r⟩
/-- Calls of private oracles are not calls of the problem. -/
theorem asks_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Whole.Costs (sided (fun _ => 1) 0) p n) :
    Asks (aside ν p) n := by
  refine Whole.Costs.calls (w := fun _ => 1) (costs_map (costs_serve ?_ h _)) fun _ => le_rfl
  rintro (x | z) t
  · exact costs_map (costs_call _ le_rfl)
  · cases e : t z <;> simp only [keeps, e]
    exacts [costs_map (costs_sample _), trivial]

/-! ## The reduction to the PRF -/
/-- The calls of the PRF in one step, by the kind of its input. -/
def inputCost : Input → ℕ
  | .start _ => 1 | .coinOpeners _ => 7336 | .sign .. => 256 | .openers _ => 7224 | .values _ => 14504 | _ => 0
theorem rated_input (s : State E) (r x) : Rated 0 1 (step s r x) (inputCost x) := by
  unfold step; dsimp only
  split
  all_goals try simp only [inputCost]
  all_goals repeat' first
    | exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible apply costs_drawn; intro _)
    | (with_reducible first | apply rated_next | apply costs_then
       · first
         | exact rated_oracle _ | exact rated_hash _ | exact rated_digest .. | exact rated_coins ..
         | exact rated_openAll _ (fun _ _ => rated_oracle _) _ _
         | exact costs_mapM fun _ => rated_hash _
         | exact rated_forEach fun _ _ => rated_commitW ..
         | exact rated_gated ..
         | exact rated_forEach fun _ _ => rated_shareValue ..
         | exact rated_forEach fun _ _ => rated_shareResponse ..
         | exact rated_streams ..
         | exact rated_forEach fun _ _ => costs_add (rated_openAll _ (fun _ _ => rated_oracle _) ..) fun y =>
             Option.rec costs_pure (fun _ => costs_map (rated_pick ..)) y
       · omega
       try intro _)
    | split
/-- The same for a command or a message. -/
def messageCost : Command types ⊕ Input → ℕ
  | .inl (.other _) => 1 | .inl (.sign _) => 256 | .inl _ => 0 | .inr x => inputCost x
theorem input_le {p : Secrets} {x y} (h : input p x = some y) : inputCost y ≤ messageCost x := by
  unfold input at h
  split at h
  · cases h; exact le_rfl
  · split_ifs at h; cases h; exact le_rfl
  · cases h
  · cases h
  · cases h
  · cases h; exact le_rfl
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)
def moveCost : Move (scheme F T N) → ℕ | .step _ _ x => messageCost x | _ => 0
theorem costs_host {σ : Type} {w : Z → ℕ} {ora : (z : Oracle) → Prog Z V z.Ans}
    {answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)} (h : ∀ z, Whole.Costs w (ora z) 0)
    (h' : ∀ p x u, Whole.Costs w (answer p x u) (callRate 0 1 x)) (x g) :
    Whole.Costs w (hosting F T N ora answer x g) (moveCost F T N x) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (h z)
  · refine costs_ite (fun _ => costs_map ?_) trivial
    cases e : input (State.secrets (g.1.state i)) x with
    | none => trivial
    | some y => exact (costs_serve (h' _) (rated_input ..) _).mono (input_le e)
  · trivial
  · exact x.elim
theorem costs_asks (p : Prog Oracle Oracle.Ans α) : Whole.Costs (moveCost F T N) (asks F T N p) 0 :=
  costs_via (w := fun _ => 0) (fun _ => costs_call _ le_rfl) (costs_free p)
theorem costs_round (run x) : ∀ l : List Party, Whole.Costs (moveCost F T N) (Control.round F T N run x l) (l.length * messageCost x)
  | [] => trivial
  | j :: l => costs_le (n := messageCost x) (costs_call _ le_rfl)
      (fun _ => costs_add (m := 0) (costs_round run x l) fun _ => trivial) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem costs_signers (run x) (t : Task) :
    Whole.Costs (moveCost F T N) (Control.round F T N run x t.signers.toList) (128 * messageCost x) :=
  (costs_round F T N run x _).mono (Nat.mul_le_mul_right _ ((length_toList _).trans_le
    ((card_le_univ _).trans_eq (Fintype.card_fin 128))))
theorem costs_prepare (t : Task) : Whole.Costs (moveCost F T N) (prepare F T N t) (128 * 7337) :=
  costs_le (n := 128 * 1) (m := 128 * 7336) (costs_signers F T N _ _ t) (fun _ =>
    costs_le (n := 128 * 0) (m := 128 * 7336) (costs_signers F T N _ _ t) (fun _ =>
      costs_le (n := 128 * 7336) (m := 0) (costs_signers F T N _ _ t) (fun _ =>
        costs_le (n := 128 * 0) (m := 0) (costs_signers F T N _ _ t) (fun _ => trivial) le_rfl) le_rfl) le_rfl) le_rfl
theorem costs_first (pk t I msg) : Whole.Costs (moveCost F T N) (firstRounds F T N pk t I msg) (128 * 14817) :=
  costs_le (n := 128 * 7337 + 128 * 256) (m := 128 * 7224)
    (costs_add (costs_prepare F T N t) fun _ => costs_map (costs_signers F T N _ _ t))
    (fun ⟨⟨_, _⟩, _⟩ => costs_le (costs_asks ..) (fun _ => costs_le (costs_asks ..) (fun _ => costs_le (costs_asks ..)
      (fun _ => costs_add (n := 128 * 7224) (m := 0) (costs_signers F T N _ _ t) fun _ => trivial)
      (le_refl (128 * 7224))) (le_refl (128 * 7224))) (le_refl (128 * 7224))) le_rfl
theorem costs_ora (z : Oracle) : Whole.Costs (sided (fun _ : PrfCall => 1) 0)
    (call (Sum.inr z) : Prog Calls Calls.Ans z.Ans) 0 := costs_call _ le_rfl
theorem costs_probe (κ t r g a) : Whole.Costs (sided (fun _ => 1) 0) (probe F T N κ t r g a) 512 := by
  unfold probe; dsimp only
  split
  · refine costs_add (n := 128 * 4) (m := 0) (costs_each fun j => ?_) fun _ =>
      costs_map (costs_via (w := fun _ => 0) costs_ora (costs_free _))
    split
    · split
      · exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
      · trivial
    · trivial
  · trivial
theorem asks_prf (t I msg a) :
    Asks ((Luck.toPrf F T N C t a).run (fun y => firstRounds F T N y.1.pk t I msg) ()) (2 ^ 21) := by
  refine asks_aside _ (costs_le (n := 0) (m := 128 * 14817 + 512) ?_ (fun y => costs_add (costs_serve (fun x s => ?_)
    (costs_first F T N ..) _) fun r => costs_probe F T N ..) (by norm_num))
  · exact costs_add (n := 0) (m := 0) (costs_via (w := fun _ => 0) costs_ora (costs_free _)) fun _ =>
      costs_drawn fun _ => costs_drawn fun _ => trivial
  · refine costs_map (costs_host F T N costs_ora ?_ x s.1)
    rintro p (z | x | ⟨j, x⟩) u
    exacts [costs_map (costs_ora z), trivial, costs_map (costs_keyed F C (fun c => costs_call (Sum.inl c) le_rfl) ..)]
end Count
theorem costs : Costs := ⟨fun _ F T N C => Count.asks_prf F T N C, fun _ =>
  ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩, fun _ _ _ _ _ _ => ⟨le_rfl, fun _ _ _ _ _ => trivial⟩⟩⟩
end Luck
end Graupel
