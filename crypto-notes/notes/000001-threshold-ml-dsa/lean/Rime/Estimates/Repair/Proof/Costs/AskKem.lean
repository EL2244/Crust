import Rime.Estimates.Proof.Costs.AskBase
import Rime.Estimates.Proof.Costs.AskKem
import Rime.Estimates.Repair.Proof.Costs.AskBox
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Classical Function Shared.Games Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
open Rime.Estimates.Costs (leaves_through leaves_imp)
variable {G : Setting} {T : Signer G} {α : Type} {C' : PieceSet G} {ld : Party G} {ms : Party G → ℕ} {t : Box' T}
def Fixed (ms : Party G → ℕ) (t : Box' T) : Prop := t.lost ∨ t.won ∨ t.star = some ms
theorem refuse_fixed (lv : ℕ) (y : Keygen.Op T) (h : Fixed ms t) : Leaves (Fixed ms ·.2) (refuse C' ld lv t y) := by
  unfold refuse; split_ifs with e
  · exact h
  have s : t.star = some ms := (h.resolve_left fun a => e (.inl a)).resolve_left fun a => e (.inr a)
  by_cases b : isStar y = false
  · exact leaves_bind (act_frame C' ld lv t y) fun
      | some a, u => .inr (.inr (((u a rfl).1.resolve_left (by simp [b])).trans s)) | none, _ => .inl rfl
  · cases y <;> first | exact absurd rfl b | skip
    have : Gives (fun _ => False) (act C' ld lv t (.star ‹_›)) := by
      rw [act]; exact gives_must fun u => by rw [s] at u; cases u.1
    exact leaves_bind this fun | some a, u => (u a rfl).elim | none, _ => .inl rfl
theorem answer_fixed (lv : ℕ) (y : Keygen.Op T) (h : Fixed ms t) : Leaves (Fixed ms ·.2) (Still.Keygen.answer C' ld lv y t) := by
  cases y
  case pub => exact leaves_map _ fun _ => h
  all_goals exact refuse_fixed lv _ h
theorem kem_star (y : Keygen.Op T) (b : isStar y = false) : Gives (fun r => r.2.star = t.star) (kemAct C' ld t y) := by
  have side {β : Type} {P : β → Prop} {q : Act T β} (u : Gives P q) : Gives P (OptionT.mk (kemSide q.run) : OptionT (KemLow T) β) :=
    leaves_through u _
  cases y
  case ek => rw [kemAct]; exact gives_ite (fun _ => gives_map fun _ => rfl) fun _ => gives_fail
  case dec => rw [kemAct]; exact gives_ite (fun _ => gives_map fun _ => rfl) fun _ => gives_fail
  case send =>
    rw [kemAct]; split
    · refine gives_ite (fun _ => gives_any fun _ => side ?_) fun _ => gives_fail
      unfold sendRest
      repeat' first
        | with_reducible first
          | exact gives_fail | exact gives_stop | refine gives_pure ?_ | refine gives_any fun _ => ?_ | refine gives_ite (fun _ => ?_) fun _ => ?_
        | dsimp only | split
      all_goals rfl
    · exact gives_fail
  case take =>
    rw [kemAct]; split
    · exact gives_ite (fun _ => gives_map fun _ => rfl) fun _ => gives_fail
    · exact gives_fail
  all_goals exact side (leaves_imp (act_frame C' ld 3 t _) fun _ u a e => (u a e).1.resolve_left (by simp [b]))
theorem kem_fixed (y : Keygen.Op T) (h : Fixed ms t) : Leaves (Fixed ms ·.2) (kemAnswer C' ld y t) := by
  have k (y : Keygen.Op T) (b : isStar y = false) : Leaves (Fixed ms ·.2) (kemRefuse C' ld t y) := by
    unfold kemRefuse; split_ifs with e
    · exact h
    have s : t.star = some ms := (h.resolve_left fun a => e (.inl a)).resolve_left fun a => e (.inr a)
    exact leaves_bind (kem_star y b) fun | some a, u => .inr (.inr ((u a rfl).trans s)) | none, _ => .inl rfl
  cases y
  case ek => exact k _ rfl
  case dec => exact k _ rfl
  case send => exact k _ rfl
  case take => exact k _ rfl
  all_goals exact leaves_through (answer_fixed 3 _ h) _
theorem star_fixed (ms : Party G → ℕ) (t : Box' T) : Leaves (fun r => r.1.isSome → Fixed ms r.2) (kemAnswer C' ld (.star ms) t) := by
  refine leaves_through (p := refuse C' ld 3 t (.star ms)) ?_ _
  unfold refuse; split_ifs
  · exact fun e => nomatch e
  have : Gives (fun r => r.2.star = some ms) (act C' ld 3 t (.star ms)) := by rw [act]; exact gives_any fun _ => gives_pure rfl
  exact leaves_bind this fun | some a, u => fun _ => .inr (.inr (u a rfl)) | none, _ => fun e => nomatch e
theorem side_zero {Q : Type} {R : Q → Type} (c : Q → Bool) (p : Low T α) : Law.Calls (onBelow c) (kemSide (R := R) p) 0 :=
  calls_via (k := 0) (Shape.calls_none p) fun _ => calls_call _ le_rfl
variable (i₀ : Fin G.W.qRun)
export Rime.Estimates.Costs (isDec)
def asksDec : KemAsk G ⊕ Ora T ⊕ Cell G → Bool | .inl (.dec m _) => m = i₀ | _ => false
def opens (run : Option (Still.Keygen.Run G)) : Keygen.Op T → Bool | .dec m _ => m = i₀ | .take j .. => ∀ R ∈ run, R.ms j = i₀ | _ => false
def Tied (run : Option (Still.Keygen.Run G)) (t : Box' T) : Prop := ∀ R ∈ run, Fixed R.ms t
theorem pairing_calls (z : KemAsk G ⊕ Ora T ⊕ Cell G) : Law.Calls (onBelow (isDec i₀)) (toPairing z) (asksDec i₀ z).toNat := by
  rcases z with (m | ⟨m, ct⟩ | ⟨m, a, j⟩) | z <;> simp only [toPairing]
  · split; exacts [Shape.calls_map (calls_call _ le_rfl), Shape.calls_map (side_zero _ _)]
  · split
    · exact calls_call _ (by simp [isDec, asksDec, Fin.ext_iff])
    · exact Shape.calls_map (Law.calls_mono (side_zero _ _) (Nat.zero_le _))
  · split; exacts [calls_call _ le_rfl, trivial]
  · exact calls_call _ (Nat.zero_le _)
theorem side_dec (p : Low T α) : Law.Calls (asksDec i₀) (kemSide p : KemLow T α) 0 :=
  calls_via (k := 0) (Shape.calls_none p) fun _ => calls_call _ le_rfl
theorem kem_calls {run : Option (Still.Keygen.Run G)} (y : Keygen.Op T) (h : Tied run t) :
    Law.Calls (asksDec i₀) (kemAnswer C' ld y t) (opens i₀ run y).toNat := by
  have k (y : Keygen.Op T) {n : ℕ} (u : ¬ (t.lost ∨ t.won) → Few (asksDec i₀) n (kemAct C' ld t y)) :
      Law.Calls (asksDec i₀) (kemRefuse C' ld t y) n := by
    unfold kemRefuse; split_ifs with e
    exacts [trivial, Shape.calls_map (u e)]
  cases y
  case ek => exact k _ fun _ => by rw [kemAct]; exact few_ite (fun _ => few_map (calls_call _ le_rfl)) fun _ => trivial
  case dec => exact k _ fun _ => by rw [kemAct]; exact few_ite (fun _ => few_map (calls_call _ le_rfl)) fun _ => trivial
  case send =>
    refine k _ fun _ => ?_
    rw [kemAct]; split
    · exact few_ite (fun _ => few_then (calls_call _ le_rfl) fun _ => side_dec ..) fun _ => trivial
    · trivial
  case take j i V ct =>
    refine k _ fun e => ?_
    rw [kemAct]; split
    · rename_i n s
      refine few_ite (fun _ => few_map ?_) fun _ => trivial
      split
      · exact Law.calls_mono (side_dec ..) (Nat.zero_le _)
      · refine few_first (calls_call _ ?_) fun _ => few_lift (side_dec ..)
        by_cases b : n = i₀
        · have : opens (T := T) i₀ run (.take j i V ct) = true := decide_eq_true fun R u => by
            have v : t.star = some R.ms := ((h R u).resolve_left fun a => e (.inl a)).resolve_left fun a => e (.inr a)
            unfold starAt at s; split_ifs at s
            rw [v] at s; exact (Option.some.inj (Option.filter_eq_some_iff.1 s).1).trans b
          rw [this]; exact Bool.toNat_le _
        · simp [asksDec, b]
    · trivial
  all_goals exact side_dec ..
end Rime.Estimates.Repair.Costs
