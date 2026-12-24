import MoulinMajority.Adaptive.Witness.Tie.Values
/-! # The steps of the copy after the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} (t : MoulinMajority.Task (G.static C)) (i : Party G)

theorem up_ask (x : MoulinMajority.Ask) {f : x.Ans → x.up.Ans} (h : ∀ y, f (downAns x y) = y) :
    upPost f (MoulinMajority.ask x : MoulinMajority.PostCommit (G.static C) _) = ask x.up :=
  congrArg (PartySteps.ask _) (funext fun y => congrArg PartySteps.done (h y))
theorem up_openChecked {x x' y y'} (h : ∀ o, x (downShares o) = x' o) (hy : MoulinMajority.Step.up y = y') :
    upPost id (MoulinMajority.openChecked t i x y) = openChecked t.up i x' y' := by
  unfold MoulinMajority.openChecked openChecked
  exact steps_then (steps_listing i (by simp) (by simp) h hy) fun _ => steps_then (steps_fitted (by simp) (by simp) rfl) fun _ => rfl
theorem up_openBatched (n) {x x' z z' y y'} (h : ∀ o, x (downShares o) = x' o) (h' : ∀ o, z (downShares o) = z' o) (hy : MoulinMajority.Step.up y = y') :
    upPost id (MoulinMajority.openBatched t i n x z y) = openBatched t.up i n x' z' y' := by
  unfold MoulinMajority.openBatched openBatched
  simp only [up_parties, up_f, ← h, ← h', ← hy]
  exact steps_then (steps_exchange rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ =>
    steps_then (steps_listing i rfl rfl (fun _ => rfl) rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ => rfl
theorem up_storing (s : Finset (Party G)) {key : MoulinMajority.KeyInfo} {key'} {x : MoulinMajority.OutputShares → Vals} {x'} (hk : key.up = key')
    (hx : ∀ o, x (downShares o) = x' o) : upPost id (MoulinMajority.storing (G := G.static C) s key x) = storing s key' x' := by
  obtain rfl : (fun o => x (downShares o)) = x' := funext hx
  subst hk; rfl
theorem up_offsets {r r'} (h : r' = r) (A mu wt) :
    upPost id (MoulinMajority.ask (.offsets r A mu wt) : MoulinMajority.PostCommit (G.static C) _) = ask (.offsets r' A mu wt) := by subst h; rfl
theorem up_keygenFinish (sid no of) : upPost id (MoulinMajority.keygenFinish t i sid no of) = keygenFinish t.up i sid no of := by
  unfold MoulinMajority.keygenFinish keygenFinish
  simp only [up_parties, up_dealers, up_committee]
  refine steps_then (steps_exchange rfl) fun _ => steps_then (up_openChecked t i (fun _ => rfl) rfl) fun _ => ?_
  refine steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => ?_
  refine steps_then (up_openBatched t i _ (fun _ => rfl) (fun _ => rfl) rfl) fun _ => steps_then (steps_require .rfl) fun _ =>
    steps_then (steps_require .rfl) fun _ => ?_
  dsimp only [id]
  refine up_storing _ ?_ fun _ => ?_
  · simp only [MoulinMajority.KeyInfo.up]
  · simp only [downShares, MoulinMajority.Output.up, MoulinMajority.Broadcast.up]
theorem up_openMaskedKey (key : MoulinMajority.KeyInfo) (word told) :
    upPost (·.up) (MoulinMajority.openMaskedKey t i key word told) = openMaskedKey t.up i key.up word told := by
  unfold MoulinMajority.openMaskedKey openMaskedKey
  simp only [up_rounded]
  exact steps_then (up_openBatched t i _ (fun _ => rfl) (fun _ => rfl) rfl) fun _ => steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => rfl
theorem up_testShare (d c τ o) : testShare t.up d c τ o = MoulinMajority.testShare t d c τ (downShares o) := by
  simp only [testShare, up_row]; rfl
theorem up_signing (p : MoulinMajority.ReadyBatch) (ts m) : upPost id (MoulinMajority.signing t i p ts m) = signing t.up i p.up ts m := by
  unfold MoulinMajority.signing signing
  simp only [up_parties, up_row, up_testShare]
  exact steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => steps_then (steps_exchange rfl) fun _ =>
    steps_then (up_openBatched t i _ (fun _ => rfl) (fun _ => rfl) rfl) fun _ => steps_then (up_offsets (up_row t) ..) fun _ =>
    steps_then (steps_require .rfl) fun _ => steps_then (up_openChecked t i (fun _ => rfl) rfl) fun _ =>
    steps_then (up_openChecked t i (fun _ => rfl) rfl) fun _ => steps_then (steps_require .rfl) fun _ => rfl
theorem up_resharing (key : MoulinMajority.KeyInfo) (ρ no) : upPost id (MoulinMajority.resharing t i key ρ no) = resharing t.up i key.up ρ no := by
  unfold MoulinMajority.resharing resharing
  simp only [up_parties, up_receivers, up_f]
  exact steps_then (steps_exchange rfl) fun _ => steps_then (steps_listing i rfl rfl (fun _ => rfl) rfl) fun _ =>
    steps_then (steps_fitted rfl rfl rfl) fun _ => steps_then (steps_listing i rfl rfl (fun _ => rfl) rfl) fun _ =>
    steps_then (steps_require .rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ =>
    steps_then (steps_require .rfl) fun _ => up_storing _ rfl fun _ => rfl
end MoulinMajority.Adaptive
