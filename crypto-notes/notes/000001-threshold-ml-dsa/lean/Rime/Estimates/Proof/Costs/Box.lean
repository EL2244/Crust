import Rime.Estimates.Proof.Box.Built
import Rime.Estimates.Proof.Box.BuiltPass
import Rime.Estimates.Proof.Costs.Plan
import Rime.Estimates.Proof.KeyGeneration.CountTac
open Common.Hop Rime.Estimates.Rest.Core
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Rest.Core
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem free_of_steps {L : Layer I R α I' R' α'} {o c} (h : L.Steps o c (fun _ => True) 0) : Free L o c 0 :=
  ⟨fun _ => True, fun _ => 0, fun i => (h.first i).imp fun _ _ _ => ⟨trivial, Nat.zero_le _⟩,
    fun x s _ hx _ => Pass.spends_up (h.host x s hx trivial) (Nat.zero_le _) fun _ _ _ _ e => ⟨trivial, by omega⟩,
    fun a s _ => h.last a s trivial⟩
def left (F : Rest.Core.Frame) (b : ℕ) (s : Rest.Core.State) : ℕ := (if s.lost then 0 else b * (F.na - s.atts.length)) + 16
theorem answer_left (F : Rest.Core.Frame) (how : Write) (b : ℕ) (hb : how.cost false + 8 + (9 + how.cost true) * F.tries ≤ b)
    (x : Rest.Core.Call F.t) (s : Rest.Core.State) (m : ℕ) (hx : ¬ x.isOra) :
    Law.Spends (fun _ => true) (Rest.Core.answer F (.loop how) x s) (left F b s + m) fun y r => left F b y.2 + m ≤ r := by
  obtain ⟨rho, A, g, star, dealt, lost, atts, set⟩ := s
  cases x with
  | f y => exact (hx rfl).elim
  | deal rest => cases dealt <;> exact le_rfl
  | peek n i =>
    simp only [Rest.Core.answer]
    cases atts[n]? with
    | none => exact le_rfl
    | some a =>
      by_cases e : a.pick.isSome ∧ i < a.coins.length
      · simp only [eq_true e, if_true]; show _ ≤ _; simp only [left, List.length_set]; exact le_rfl
      · simp only [eq_false e, if_false]; exact le_rfl
  | draw a =>
    cases dealt with
    | none => exact le_rfl
    | some d =>
      simp only [Rest.Core.answer]
      split_ifs with e
      · have l : lost = false := by simpa using e.1
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt e.2.1
        subst l
        have v : left F b ⟨rho, A, g, star, some d, false, atts, set⟩ = b * j + b + 16 := by
          simp only [left, hj]; rw [show atts.length + j + 1 - atts.length = j + 1 by omega]; simp [Nat.mul_add]
        refine fun cs _ => Law.spends_map.2 (Law.spends_of_calls (calls_attempt F A g d.1 d.2 a how _ set) (by omega) fun r k hk => ?_)
        cases r with
        | none => simp only [left, if_true]; omega
        | some z =>
          simp only [left, List.length_append, List.length_singleton, hj]
          rw [show atts.length + j + 1 - (atts.length + 1) = j by omega]; simp only [Bool.false_eq_true, if_false]; omega
      · exact le_rfl
theorem spends_through {Q' β : Type} {R' : Q' → Type} {c : Q' → Bool} {p : P β} {n : ℕ} {E : β → ℕ → Prop}
    (f : Bytes → Prog Q' R' Out) (hf : ∀ y, Law.Calls c (f y) 1) (up : ∀ b m m', E b m → m ≤ m' → E b m')
    (h : Law.Spends (fun _ => true) p n E) : Law.Spends c (p.via f) n E := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    exact Law.spends_bind.2 (Law.spends_of_calls (hf y) h.1 fun o m l =>
      Pass.spends_up (ih o (h.2 o)) l fun b j j' u v => up b j j' u (by omega))
theorem calls_marked {Q β : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls c p n := Keygen.Cost.any h c
theorem boxFree : BoxFree := by
  refine ⟨fun ρ W C' => free_of_steps (passing ρ W C').2.1,
    fun F => ⟨fun w => ⟨fun _ => True, left F (9 * (F.tries + 1)), fun i _ _ _ _ => ⟨trivial, ?_⟩, fun x s m h _ => ?_, fun a s _ => ?_⟩,
      ⟨fun _ => True, left F (16 * (F.tries + 1)), fun i _ _ _ _ => ⟨trivial, ?_⟩, fun x s m h _ => ?_, fun a s _ => ?_⟩⟩⟩
  · simp [left, Nat.mul_assoc]
  · exact spends_through _ (fun _ => calls_one _)
      (fun _ _ _ u v => ⟨trivial, u.2.trans v⟩)
      ((answer_left F .kept _ (by simp only [Write.cost]; omega) x s m h).imp fun _ _ u => ⟨trivial, u⟩)
  · exact calls_marked (calls_through _ (fun _ => calls_one _) (Law.calls_mono (calls_ending ..) (by unfold left; omega)))
  · simp [left, Nat.mul_assoc]
  · exact spends_through _ (fun _ => calls_one _)
      (fun _ _ _ u v => ⟨trivial, u.2.trans v⟩)
      ((answer_left F .called _ (by simp only [Write.cost]; omega) x s m h).imp fun _ _ u => ⟨trivial, u⟩)
  · refine calls_marked (calls_through _ (fun _ => calls_one _) ?_)
    split
    · exact Rest.Core.calls_map _ (Law.calls_mono (calls_recompute (calls_read _ _) ..) (by unfold left; omega))
    · trivial
end Rime.Estimates.Costs
