import MoulinHelped.Adaptive.Witness.Tie.Values
/-! # The steps of the copy after the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} (t : MoulinHelped.Task (G.static C)) (i : Party G)

theorem up_ask (x : MoulinHelped.Ask) {f : x.Ans → x.up.Ans} (h : ∀ y, f (downAns x y) = y) :
    upPost f (MoulinHelped.ask x : MoulinHelped.PostCommit (G.static C) _) = ask x.up :=
  congrArg (PartySteps.ask _) (funext fun y => congrArg PartySteps.done (h y))
theorem up_openChecked {x x' y y'} (h : ∀ o, x (downShares o) = x' o) (hy : MoulinHelped.Step.up y = y') :
    upPost id (MoulinHelped.openChecked t i x y) = openChecked t.up i x' y' := by
  unfold MoulinHelped.openChecked openChecked
  exact steps_then (steps_listing i (by simp) (by simp) h hy) fun _ => steps_then (steps_fitted (by simp) (by simp) rfl) fun _ => rfl
theorem up_openBatched (n) {x x' z z' y y'} (h : ∀ o, x (downShares o) = x' o) (h' : ∀ o, z (downShares o) = z' o) (hy : MoulinHelped.Step.up y = y') :
    upPost id (MoulinHelped.openBatched t i n x z y) = openBatched t.up i n x' z' y' := by
  unfold MoulinHelped.openBatched openBatched
  simp only [up_parties, up_f, ← h, ← h', ← hy]
  exact steps_then (steps_exchange rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ =>
    steps_then (steps_listing i rfl rfl (fun _ => rfl) rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ => rfl
theorem up_storing (s : Finset (Party G)) {key : MoulinHelped.KeyInfo} {key'} {x : MoulinHelped.OutputShares → Vals} {x'} (hk : key.up = key')
    (hx : ∀ o, x (downShares o) = x' o) : upPost id (MoulinHelped.storing (G := G.static C) s key x) = storing s key' x' := by
  obtain rfl : (fun o => x (downShares o)) = x' := funext hx
  subst hk; rfl
theorem up_offsets {r r'} (h : r' = r) (A mu wt) :
    upPost id (MoulinHelped.ask (.offsets r A mu wt) : MoulinHelped.PostCommit (G.static C) _) = ask (.offsets r' A mu wt) := by subst h; rfl
@[simp] theorem up_testers : t.up.testers = t.testers := by simp only [Task.testers, up_receivers, up_parties]; rfl
theorem up_tagTest (of n) {x x' more more'} (s) (h : ∀ o, x (downShares o) = x' o) (h' : ∀ r o, more r (downShares o) = more' r o) :
    upPost id (MoulinHelped.tagTest t i of n x s more) = tagTest t.up i of n x' s more' := by
  obtain rfl : (fun o => x (downShares o)) = x' := funext h
  obtain rfl : (fun r o => more r (downShares o)) = more' := funext₂ h'
  have list (k) {y y'} (h : ∀ o, y (downShares o) = y' o) : upPost (C := C) id (do
      pure ((← MoulinHelped.fitted t.testers (t.degree true) (← MoulinHelped.listing i t.testers t.testers y (.tag k of x s))) 0)) = (do
      pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y' (.tag k of (fun o => x (downShares o)) s))) 0)) :=
    steps_then (steps_listing i rfl rfl h rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ => rfl
  unfold MoulinHelped.tagTest tagTest
  simp only [up_testers, up_degree]
  exact steps_then (list 2 fun _ => rfl) fun _ => steps_then (list 3 fun _ => rfl) fun _ => steps_then (list 4 fun _ => rfl) fun _ =>
    steps_then (list 5 fun _ => rfl) fun _ => steps_require .rfl
theorem up_keygenFinish (sid no of) : upPost id (MoulinHelped.keygenFinish t i sid no of) = keygenFinish t.up i sid no of := by
  unfold MoulinHelped.keygenFinish keygenFinish
  simp only [up_parties, up_dealers, up_committee]
  refine steps_then (steps_exchange rfl) fun _ => steps_then (up_openChecked t i (fun _ => rfl) rfl) fun _ => ?_
  refine steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => ?_
  refine steps_then (up_openBatched t i _ (fun _ => rfl) (fun _ => rfl) rfl) fun _ => steps_then (steps_require .rfl) fun _ =>
    steps_then (steps_require .rfl) fun _ => steps_then (up_tagTest t i _ _ _ (fun _ => rfl) fun _ _ => rfl) fun _ => ?_
  dsimp only [id]
  refine up_storing _ ?_ fun _ => rfl
  simp only [MoulinHelped.KeyInfo.up]
theorem up_openMaskedKey (key : MoulinHelped.KeyInfo) (word told) :
    upPost (·.up) (MoulinHelped.openMaskedKey t i key word told) = openMaskedKey t.up i key.up word told := by
  unfold MoulinHelped.openMaskedKey openMaskedKey
  simp only [up_rounded]
  exact steps_then (up_openBatched t i _ (fun _ => rfl) (fun _ => rfl) rfl) fun _ => steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => rfl
theorem up_testShare (d c τ o) : testShare t.up d c τ o = MoulinHelped.testShare t d c τ (downShares o) := by
  simp only [testShare, up_row]; rfl
theorem up_signing (p : MoulinHelped.ReadyBatch) (ts m) : upPost id (MoulinHelped.signing t i p ts m) = signing t.up i p.up ts m := by
  unfold MoulinHelped.signing signing
  simp only [up_parties, up_row, up_testShare]
  exact steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => steps_then (steps_exchange rfl) fun _ =>
    steps_then (up_openBatched t i _ (fun _ => rfl) (fun _ => rfl) rfl) fun _ => steps_then (up_offsets (up_row t) ..) fun _ =>
    steps_then (steps_require .rfl) fun _ => steps_then (up_openChecked t i (fun _ => rfl) rfl) fun _ =>
    steps_then (up_openChecked t i (fun _ => rfl) rfl) fun _ => steps_then (steps_require .rfl) fun _ => rfl
theorem up_resharing (key : MoulinHelped.KeyInfo) (ρ no) : upPost id (MoulinHelped.resharing t i key ρ no) = resharing t.up i key.up ρ no := by
  unfold MoulinHelped.resharing resharing
  simp only [up_parties, up_receivers]
  exact steps_then (steps_exchange rfl) fun _ => steps_then (steps_require .rfl) fun _ =>
    steps_then (up_tagTest t i _ _ _ (fun _ => rfl) fun _ _ => rfl) fun _ => up_storing _ rfl fun _ => rfl
/-! ## The deposit and four rounds -/
theorem up_additiveShares (o : MoulinHelped.OutputShares) : additiveShares t.up i (upShares o) = upShares (MoulinHelped.additiveShares t i o) := by
  funext x; simp only [additiveShares, up_signers]
  exact ite_congr (propext (by cases x <;> simp [Output.down])) (fun _ => rfl) fun _ => rfl
theorem up_macOf (τ o) : macOf t.up τ o = MoulinHelped.macOf t τ (downShares o) := by simp only [macOf, up_signers]; rfl
theorem up_depositOf (τ o) : depositOf t.up τ o = MoulinHelped.depositOf t τ (downShares o) := by simp only [depositOf, up_signers]; rfl
theorem up_macTimes (τ o x) : macTimes t.up τ o x = MoulinHelped.macTimes t τ (downShares o) x := by
  simp only [macTimes, up_signers, up_macOf]; rfl
theorem up_authenticated (d τ o) : authenticated t.up d τ o = MoulinHelped.authenticated t d τ (downShares o) := by
  funext k; simp only [authenticated, up_row]; rfl
theorem up_attemptProducts (p : MoulinHelped.ReadyBatch) (o τ) : attemptProducts t.up p.up o τ = MoulinHelped.attemptProducts t p (downShares o) τ := by
  simp only [attemptProducts, up_authenticated, up_macTimes, up_macOf]; rfl
theorem up_depositShare (p : MoulinHelped.ReadyBatch) (o) : depositShare t.up i p.up o = MoulinHelped.depositShare t i p (downShares o) := by
  simp only [depositShare, depositProducts, up_attemptProducts, up_signers, up_attempts, up_dealers]; rfl
theorem up_testGap (c v τ o) : testGap t.up c v τ o = MoulinHelped.testGap t c v τ (downShares o) := by
  simp only [testGap, up_depositOf, up_row]; rfl
theorem up_summed (l n) {x x' y y'} (own holds) (h : ∀ o, x (downShares o) = x' o) (hy : MoulinHelped.Step.up y = y') :
    upPost id (MoulinHelped.summed (G := G.static C) l n x y own holds) = summed l n x' y' own holds := by
  obtain rfl : (fun o => x (downShares o)) = x' := funext h
  subst hy; rfl
theorem up_fastSigning (p : MoulinHelped.ReadyBatch) (ts m) : upPost id (MoulinHelped.fastSigning t i p ts m) = fastSigning t.up i p.up ts m := by
  unfold MoulinHelped.fastSigning fastSigning
  simp only [up_signers, up_row, up_testShare, up_macTimes, up_macOf, up_depositOf, up_testGap]
  exact steps_then (up_ask _ (f := id) fun _ => rfl) fun _ => steps_then (up_summed _ _ _ _ (fun _ => rfl) rfl) fun _ =>
    steps_then (up_offsets (up_row t) ..) fun _ => steps_then (steps_require .rfl) fun _ =>
    steps_then (up_summed _ _ _ _ (fun _ => rfl) rfl) fun _ => steps_then (up_summed _ _ _ _ (fun _ => rfl) rfl) fun _ =>
    steps_then (up_summed _ _ _ _ (fun _ => rfl) rfl) fun _ => rfl
end MoulinHelped.Adaptive
