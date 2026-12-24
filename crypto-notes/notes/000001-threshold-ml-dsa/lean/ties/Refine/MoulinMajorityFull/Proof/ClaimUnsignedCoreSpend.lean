import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Field
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Model.Online
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β γ : Type}

inductive NoSpend : PostCommit G β → Prop
  | done (b : β) : NoSpend (.done b)
  | fail : NoSpend .fail
  | send (m : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (h : ∀ r l, NoSpend (k r l)) : NoSpend (.send m k)
  | ask (x : Ask) (k : x.Ans → PostCommit G β) (hx : ∀ key A m, x ≠ .spend key A m) (h : ∀ y, NoSpend (k y)) : NoSpend (.ask x k)

theorem NoSpend.bind {p : PostCommit G β} {f : β → PostCommit G γ} (hp : NoSpend p) (hf : ∀ b, NoSpend (f b)) :
    NoSpend (p >>= f) := by
  induction hp with
  | done b => exact hf b
  | fail => exact .fail
  | send m k _ ih => exact .send m _ fun r l => ih r l
  | ask x k hx _ ih => exact .ask x _ hx fun y => ih y
theorem NoSpend.map {p : PostCommit G β} (f : β → γ) (hp : NoSpend p) : NoSpend (f <$> p) :=
  NoSpend.bind hp fun _ => .done _
theorem noSpend_round (m : Outgoing G OutputShares) : NoSpend (exchange m : PostCommit G (Broadcast G × (Party G → Vals))) :=
  .send m _ fun _ _ => .done _
theorem noSpend_require (p : Prop) : NoSpend (require p : PostCommit G Unit) := by
  unfold require; split
  exacts [.done _, .fail]
theorem noSpend_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : NoSpend (fitted s f l : PostCommit G (ℕ → Vals)) := by
  unfold fitted; cases fit G.point s f l <;> first | exact .fail | exact .done _
theorem noSpend_listing (i : Party G) (s echo : Finset (Party G)) (x : OutputShares → Vals) (step : Step) :
    NoSpend (listing (O := OutputShares) (Q := Ask) (R := Ask.Ans) i s echo x step) :=
  NoSpend.map _ (noSpend_round _)
theorem noSpend_ask (x : Ask) (hx : ∀ key A m, x ≠ .spend key A m) : NoSpend (ask x : PostCommit G x.Ans) :=
  .ask x _ hx fun _ => .done _

theorem noSpend_opened (t : MoulinMajority.Task G) (i : Party G) (x : OutputShares → Vals) (step : Step) : NoSpend (openChecked t i x step) := by
  unfold openChecked
  repeat (first
    | exact NoSpend.done _ | exact NoSpend.fail | exact noSpend_round _ | exact noSpend_fitted _ _ _
    | exact noSpend_require _ | exact noSpend_ask _ nofun | exact noSpend_listing _ _ _ _ _
    | (refine NoSpend.bind ?_ ?_) | (refine NoSpend.map _ ?_)
    | dsimp only | (intro x; try (obtain ⟨_, _⟩ : _ × _ := x)))
theorem noSpend_spread (t : MoulinMajority.Task G) (i : Party G) (n : ℕ × ℕ) (x more : OutputShares → Vals) (step : Step) :
    NoSpend (openBatched t i n x more step) := by
  unfold openBatched
  repeat (first
    | exact NoSpend.done _ | exact NoSpend.fail | exact noSpend_round _ | exact noSpend_fitted _ _ _
    | exact noSpend_require _ | exact noSpend_ask _ nofun | exact noSpend_listing _ _ _ _ _
    | (refine NoSpend.bind ?_ ?_) | (refine NoSpend.map _ ?_)
    | dsimp only | (intro x; try (obtain ⟨_, _⟩ : _ × _ := x)))
theorem noSpend_storing (s : Finset (Party G)) (key : KeyInfo) (share : OutputShares → Vals) : NoSpend (storing s key share) := by
  unfold storing
  repeat (first
    | exact NoSpend.done _ | exact NoSpend.fail | exact noSpend_round _ | exact noSpend_fitted _ _ _
    | exact noSpend_require _ | exact noSpend_ask _ nofun | exact noSpend_listing _ _ _ _ _
    | (refine NoSpend.bind ?_ ?_) | (refine NoSpend.map _ ?_)
    | dsimp only | (intro x; try (obtain ⟨_, _⟩ : _ × _ := x)))
theorem noSpend_keygen (t : MoulinMajority.Task G) (i : Party G) (rid : Dig) (no of : ℕ) : NoSpend (keygenFinish t i rid no of) := by
  unfold keygenFinish
  repeat (first
    | exact noSpend_opened _ _ _ _ | exact noSpend_spread _ _ _ _ _ _ | exact noSpend_storing _ _ _
    | exact NoSpend.done _ | exact NoSpend.fail | exact noSpend_round _ | exact noSpend_fitted _ _ _
    | exact noSpend_require _ | exact noSpend_ask _ nofun | exact noSpend_listing _ _ _ _ _
    | (refine NoSpend.bind ?_ ?_) | (refine NoSpend.map _ ?_)
    | dsimp only | (intro x; try (obtain ⟨_, _⟩ : _ × _ := x)))
theorem noSpend_loading (t : MoulinMajority.Task G) (i : Party G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    NoSpend (openMaskedKey t i key word told) := by
  unfold openMaskedKey
  repeat (first
    | exact noSpend_spread _ _ _ _ _ _ | exact NoSpend.done _ | exact noSpend_ask _ nofun
    | (refine NoSpend.bind ?_ ?_) | dsimp only | (intro x; try (obtain ⟨_, _⟩ : _ × _ := x)))
theorem noSpend_resharing (t : MoulinMajority.Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) : NoSpend (resharing t i key ρ no) := by
  unfold resharing
  repeat (first
    | exact noSpend_storing _ _ _
    | exact NoSpend.done _ | exact NoSpend.fail | exact noSpend_round _ | exact noSpend_fitted _ _ _
    | exact noSpend_require _ | exact noSpend_ask _ nofun | exact noSpend_listing _ _ _ _ _
    | (refine NoSpend.bind ?_ ?_) | (refine NoSpend.map _ ?_)
    | dsimp only | (intro x; try (obtain ⟨_, _⟩ : _ × _ := x)))
theorem signing_form (t : MoulinMajority.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    ∃ rest : Bytes → PostCommit G Unit, signing t i p ts m = .ask (.spend p.key p.A m) rest ∧ ∀ mu, NoSpend (rest mu) := by
  refine ⟨fun mu => (PartySteps.done mu : PostCommit G Bytes).bind fun mu => _, rfl, fun mu => ?_⟩
  show NoSpend ((PartySteps.done mu : PostCommit G Bytes) >>= _)
  repeat (first
    | exact noSpend_opened _ _ _ _ | exact noSpend_spread _ _ _ _ _ _
    | exact NoSpend.done _ | exact NoSpend.fail | exact noSpend_round _ | exact noSpend_fitted _ _ _
    | exact noSpend_require _ | exact noSpend_ask _ nofun | exact noSpend_listing _ _ _ _ _
    | exact NoSpend.send _ _ fun _ _ => NoSpend.fail
    | (refine NoSpend.bind ?_ ?_) | (refine NoSpend.map _ ?_)
    | dsimp only | (intro x; try (obtain ⟨_, _⟩ : _ × _ := x)))
end Refine.MoulinMajorityFull
