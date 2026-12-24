import MoulinMajority.Proof.KemSeedCount
import MoulinMajority.Proof.RealYSplitBox
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.BotCount
open Classical Function Shared.Games Common MoulinMajority MoulinMajority.ByteMove
open Common (Layer Game Nothing onBelow)
open Shared.Gauss.Tool
variable {G : Setup} (k : Kit G) {β : Type}

abbrev isAsk' : BoxCall → Bool := (· matches .ask _)
theorem calls_plain {Q : Type} {R : Q → Type} {o : Q → Bool} {γ : Type} {p : Prog Q R γ} (h : Law.Calls (fun _ => true) p 0)
    (n : ℕ) : Law.Calls o p n := by
  induction p with
  | ret a => trivial
  | draw r f ih => exact fun x hx => ih x (h x hx)
  | ask x f ih => exact absurd h.1 (by simp)
theorem calls_funBox (f : Fun) : Law.Calls (onBelow isAsk') (funBox f) 1 := by
  cases f with
  | hash y => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | g w y => exact ⟨le_rfl, fun _ => trivial⟩
  | prf a w y => exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_low (z : KemCall G ⊕ Fun) (t : KemState G) : Law.Calls (onBelow isAsk') (botLow k z t) (KemSeed.isF z).toNat := by
  rcases z with y | f
  · exact calls_plain (KemSeed.answer_plain k false (fun _ => true) y t) _
  · exact Law.calls_map.2 (calls_funBox f)
theorem calls_serve (p : Sf G β) (t : KemState G) (n : ℕ) (h : Law.Calls KemSeed.isF p n) :
    Law.Calls (onBelow isAsk') (p.serve (botLow k) t) n := by
  induction p generalizing t n with
  | ret a => trivial
  | draw r f ih => exact fun c hc => ih c t n (h c hc)
  | ask z f ih => exact KemSeed.calls_bind_le (calls_low k z t) (fun a => ih _ _ _ (h.2 _)) h.1
theorem calls_host (x : SecretCall G) (s : Safe G × KemState G) : Law.Calls (onBelow isAsk') ((bot k).host x s) (2 ^ 7) :=
  Law.calls_map.2 (Law.calls_mono (calls_serve k _ _ _ (KemSeed.safe_calls k s.1 x)) (by norm_num))
theorem calls_last (b : Bool) (s : Safe G × KemState G) : Law.Calls (onBelow isAsk') ((bot k).last b s) (2 ^ 7) := by
  show Law.Calls _ (if b then botEnd s.1 else pure false) _
  split
  · unfold botEnd
    split
    · trivial
    · refine ⟨Nat.zero_le _, fun z => ?_⟩
      rcases z with _ | ⟨_, u⟩
      · trivial
      · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩
  · trivial
end MoulinMajority.ByteMove.BotCount
namespace MoulinMajority.ByteMove
open Classical Function Shared.Games Common MoulinMajority MoulinMajority.ByteMove.BotCount
open Common (Layer Game Nothing onBelow)
open Shared.Gauss.Tool
theorem botSteps : BotSteps := by
  intro G k _
  refine ⟨?_, ⟨fun _ => spends_of (P := fun _ => True) (fun _ _ => trivial) (leaves_true _),
    fun x s _ _ => spends_of (P := fun _ => True) (calls_host k x s) (leaves_true _), fun b s _ => calls_last k b s⟩⟩
  rintro (f | _) s h <;> try cases h
  refine ⟨funBox f, ?_, fun n => ?_⟩
  · cases f <;> rfl
  · cases f with
    | hash y => exact ⟨le_max_right .., fun _ => trivial⟩
    | g w y => exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    | prf a w y => exact ⟨rfl, le_max_left .., fun _ => trivial⟩
end MoulinMajority.ByteMove
