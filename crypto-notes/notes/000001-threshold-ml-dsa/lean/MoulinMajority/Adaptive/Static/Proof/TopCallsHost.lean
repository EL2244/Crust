-- Counterpart under static corruption: `MoulinMajority.Proof.TopCallsHost`.
import MoulinMajority.Adaptive.Static.Model.Claims
import MoulinMajority.Adaptive.Static.Proof.TopCallsAnswer
import MoulinMajority.Adaptive.Static.Proof.TopCallsWorld
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one calls_add calls_le calls_sample)
open Shared.Gauss.Core (calls_recompute)
variable {G : Setup} {Q : Type} {R : Q → Type} {α : Type}

theorem calls_true {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret _ => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le (c x)) n)⟩
theorem counts_real (c : Ora → Bool) : (realHooks : Hooks G X).Counts c 1 0 where
  lift p n h := by rw [Nat.one_mul]; exact calls_true h
  leaves p P h := h
  wide _ := Law.calls_map.2 (calls_sample _)
  before _ _ _ hs := hs
theorem mode_counts {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b F : ℕ} (hη : η.Counts c a b)
    (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares)) (hf : ∀ w r κ, r.transcript.task.Ok → Law.Calls c (first w r κ) F) :
    (mode η first).Counts c State.Tame F (a * 1024 + b) where
  table w s hs := Law.spends_map.2 (Law.spends_of_calls (hη.lift _ 0 (calls_sample _)) (by simp) fun _ _ _ => hs)
  dith w r s hs := Law.spends_map.2 (Law.spends_of_calls (hη.lift _ 0 (calls_sample _)) (by simp) fun _ _ _ => hs)
  takes t j s hs := hs
  first w r κ s hr hs := Law.spends_map.2 (Law.spends_of_calls (hf w r κ hr) le_rfl fun _ _ _ => hs)
  enter e s hs := spends_enter hη e s hs
  after x s hs := spends_answer hη x s hs
theorem spends_host {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b F : ℕ} (hη : η.Counts c a b)
    (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares)) (hf : ∀ w r κ, r.transcript.task.Ok → Law.Calls c (first w r κ) F)
    (hF : F ≤ a * 1024 + b) (x : Move G) (z : GameState G) (hz : z.1.Oks ∧ z.2.Tame) :
    Law.Spends c (host (mode η first) x z) (a * 1024 + b) fun y _ => y.2.1.Oks ∧ y.2.2.Tame :=
  Law.spends_map.2 (spends_answerW (mode_counts hη first hf) Task.plan x z.1 z.2 hz.1 hz.2 hF)
theorem calm_init : (GameState.init : GameState G).1.Oks ∧ (GameState.init : GameState G).2.Tame :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

variable {c : Ora → Bool}
theorem host_real_spends : ∃ Inv : GameState G → Prop, Inv GameState.init ∧ ∀ (x : Move G) z, Inv z →
    Law.Spends c (host (mode realHooks fun _ _ _ => pure 0) x z) 1024 fun y _ => Inv y.2 :=
  ⟨fun z => z.1.Oks ∧ z.2.Tame, calm_init, fun x z hz =>
    spends_host (counts_real c) (fun _ _ _ => pure 0) (F := 0) (fun _ _ _ _ => trivial) (Nat.zero_le _) x z hz⟩
theorem calls_hash (y : Bytes) : Law.Calls c (hash y) 1 := calls_one _
theorem calls_verdict (b : Bool) (o : Win) (s : State G) : Law.Calls c (adversaryWins b o s) 1024 := by
  cases o with
  | forged no m σ =>
    simp only [adversaryWins]; cases s.stored[no]?
    · trivial
    · refine calls_le (n := 1) (m := 4 + 2) (calls_one _) (fun _ => calls_add (calls_add (n := 3) (m := 1)
        (calls_recompute calls_hash ..) fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_hash _) fun _ => trivial) fun _ =>
          calls_add (m := 0) (Chain.calls_digest calls_hash ..) fun _ => trivial) (by omega)
  | key no k => simp only [adversaryWins]; cases s.stored[no]?; exacts [trivial, Law.calls_map.2 (Law.calls_mono (calls_one _) (by omega))]
  | shareModP no x => trivial
  | shareModQ no x => trivial
end MoulinMajority.Adaptive
