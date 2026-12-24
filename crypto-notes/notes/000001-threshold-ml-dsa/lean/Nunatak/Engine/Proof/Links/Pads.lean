import Nunatak.Engine.Proof.Links.Seeds
import Nunatak.Engine.Proof.Facts.Restrict
/-! # A part under a hidden pad is a uniform draw

The pads of a uniform table of seeds may be drawn apart. In the engine with drawn digests they are read at the dealer's first
answer under a name alone, so each is a fresh draw there, and a plain part under a fresh pad is uniform on the values that the
plan has. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts
open scoped ENNReal

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The pads of the seeds at one name, by party. -/
abbrev Pads (F : Field₂) (M : EtaMac) := (Party → PartOne F M) × (Party → Fin 65 → Fin 65 → PartTwo F M)
instance : Fintype (Pads F M) := inferInstance
instance : Nonempty (Pads F M) := inferInstance
/-- The table with its pads replaced. -/
def withPads (Θ : SeedTable F M) (T : Sid → Pads F M) : SeedTable F M :=
  fun n => { Θ n with padOne := (T n.2).1 n.1, padTwo := (T n.2).2 n.1 }
/-- Seeds with their pads set to zero. -/
def noPads (raw : Piece → Sid → Seed F M) : Piece → Sid → Seed F M := fun K s => { raw K s with padOne := 0, padTwo := 0 }

/-- A uniform table may have its pads drawn apart. -/
theorem mean_withPads (G : SeedTable F M → ℝ≥0∞) : mean (unif (SeedTable F M)) G =
    mean (unif (SeedTable F M)) fun Θ => mean (unif (Sid → Pads F M)) fun T => G (withPads Θ T) := by
  let f : SeedTable F M × (Sid → Pads F M) → SeedTable F M × (Sid → Pads F M) := fun x =>
    (withPads x.1 x.2, fun sd => (fun p => (x.1 (p, sd)).padOne, fun p => (x.1 (p, sd)).padTwo))
  have hf : ∀ x, f (f x) = x := fun _ => rfl
  have := mean_unif_equiv (⟨f, f, hf, hf⟩ : _ ≃ _) fun x => G x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
theorem mean_unif_coord {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (n : ι) (G : V → ℝ≥0∞) :
    mean (unif (ι → V)) (fun T => G (T n)) = mean (unif V) G := by
  rw [mean_unif_update n]
  simp only [update_self, mean_const]
theorem mean_update_any {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] {i : Fintype (ι → V)} (n : ι)
    (G : (ι → V) → ℝ≥0∞) : mean (@unif _ i _) G = mean (unif V) fun v => mean (@unif _ i _) fun T => G (update T n v) := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  exact mean_unif_update n G
/-- The two pads that one answer reads are uniform and independent. -/
theorem mean_pads (p p' : Party) (f k : Fin 65) (G : PartOne F M → PartTwo F M → ℝ≥0∞) :
    mean (unif (Pads F M)) (fun v => G (v.1 p) (v.2 p' f k)) =
      mean (unif (PartOne F M)) fun x => mean (unif (PartTwo F M)) fun y => G x y := by
  rw [mean_unif_prod]
  refine Eq.trans ?_ (mean_unif_coord p fun x => mean (unif (PartTwo F M)) fun y => G x y)
  refine congrArg _ (funext fun u => ?_)
  exact (mean_unif_coord p' fun w : Fin 65 → Fin 65 → PartTwo F M => G (u p) (w f k)).trans
    ((mean_unif_coord f fun w : Fin 65 → PartTwo F M => G (u p) (w k)).trans (mean_unif_coord k fun y => G (u p) y))

section Tables
variable {c : Corruption} (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (Θ : SeedTable F M) (T : Sid → Pads F M)
  (rq : Request) (sd : Sid)
theorem noPads_fetched : noPads (fetched c Fpr keys (withPads Θ T) rq sd) = noPads (fetched c Fpr keys Θ rq sd) := by
  funext K s
  simp only [noPads, fetched, cutAt, SeedView.of, tableView]
  split_ifs <;> rfl
/-- A value that reads no pad is the same over the table and over the table with its pads replaced. -/
theorem of_noPads {α : Sort _} (f : (Piece → Sid → Seed F M) → α) (hf : ∀ raw, f (noPads raw) = f raw) :
    f (fetched c Fpr keys (withPads Θ T) rq sd) = f (fetched c Fpr keys Θ rq sd) := by
  rw [← hf, noPads_fetched, hf]
theorem not_hidden_of_ne (ha : c.active = true) {roles : Roles} {K : Piece} (h : K ≠ hiddenPiece c roles) :
    ¬ hiddenKey c (roles (lacking K)) := fun e => h (by
  simp only [hiddenPiece, Corruption.role, ← e ha, Equiv.symm_apply_apply, lackedBy, lacking, Fin.rev_rev])
end Tables

section Answer
variable (A : Mat) (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M)
/-- The dealer's first answer with the pads given. -/
def answerWith (drawn : Prop) (c : Corruption) (pc : Party → ModPair) (p₁ : PartOne F M) (p₂ : PartTwo F M) :
    Ask F M (Stored F M) :=
  (if drawn then proveDrawn A rq sd raw else proveCalled A rq sd raw) >>= finish A rq sd raw c pc p₁ p₂
/-- The MACs on the two padded parts, under the keys `k₁` and `k₂`. -/
def macs (k₁ k₂ : B32) (one : PartOne F M) (two : PartTwo F M) : Ask F M (Answer F M) := do
  let m₁ ← ask' (.mac k₁ (.one one))
  let m₂ ← ask' (.mac k₂ (.two two))
  pure ((one, m₁), (two, m₂))
theorem finish_eq (c : Corruption) (pc : Party → ModPair) (p₁ : PartOne F M) (p₂ : PartTwo F M) (pf : Proved F) :
    finish A rq sd raw c pc p₁ p₂ pf = weightsOf ((raw 1 sd).coins 0).1 >>= fun w₁ => weightsOf ((raw 0 sd).coins 1).1 >>= fun w₂ =>
      macs (raw 0 sd).linkMac (raw 1 sd).linkMac
        ((plainOne A rq sd raw (keyPieceAt pc rq.plan.roles 0) pf w₂ + p₁).restrict rq)
        ((plainTwo A rq sd raw (keyPieceAt pc rq.plan.roles 1) pf w₁ + p₂).restrict rq) >>= fun out =>
      pure (storedOf A rq sd raw c pf w₁ w₂ out) := rfl
variable {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ)
theorem run_macs {α : Type} (k₁ k₂ : B32) (one : PartOne F M) (two : PartTwo F M) (f : Answer F M → Prog Q R α) :
    (X.ora (.mac k₁ (.one one)) >>= fun m₁ => X.ora (.mac k₂ (.two two)) >>= fun m₂ => f ((one, m₁), (two, m₂))) =
      X.run (macs k₁ k₂ one two) >>= f := by
  simp only [Plug.run, macs, ask', via_bind, via_call, via_pure, bind_assoc, pure_bind]
theorem dealOne_eq (key : ModPair) : X.dealOne A rq sd raw key = (do
    let vw ← X.view rq sd 0 key
    let pf ← X.run (X.dealerProof raw rq sd 0 vw.1)
    let w₁ ← X.run (weightsOf ((raw 1 sd).coins 0).1)
    let w₂ ← X.run (weightsOf ((raw 0 sd).coins 1).1)
    let pair ← X.pair rq sd 1 w₂ (points ((raw 0 sd).coins 1))
    let y ← sample (unif (PartTwo F M))
    let out ← X.run (macs (raw 0 sd).linkMac (raw 1 sd).linkMac
      (PartOne.restrict rq ((pf.2.1, pair, coinTags ((raw 1 sd).coinKeys 1) ((raw 0 sd).coins 1), fun k => encodeTag (vw.2.1 k),
        fun a => encodeAttempt (vw.2.2 a)) + (raw 0 sd).padOne)) (y.restrict rq))
    pure ⟨rq, pf.2.1, pf.2.2, (Check.Field.pair₁ F (ownTabs A rq sd raw vw.1 0).1 (ownTabs A rq sd raw vw.1 0).2.1
      (ownTabs A rq sd raw vw.1 0).2.2 w₁ ((raw 0 sd).proof 0) (points ((raw 1 sd).coins 0)),
      coinTags ((raw 0 sd).coinKeys 0) ((raw 1 sd).coins 0)), vw.1, pair, out⟩) := by
  simp only [← run_macs]; rfl
theorem dealTwo_eq (key : ModPair) : X.dealTwo A rq sd raw key = (do
    let vw ← X.view rq sd 1 key
    let pf ← X.run (X.dealerProof raw rq sd 1 vw.1)
    let w₁ ← X.run (weightsOf ((raw 1 sd).coins 0).1)
    let w₂ ← X.run (weightsOf ((raw 0 sd).coins 1).1)
    let pair ← X.pair rq sd 0 w₁ (points ((raw 1 sd).coins 0))
    let x ← sample (unif (PartOne F M))
    let out ← X.run (macs (raw 0 sd).linkMac (raw 1 sd).linkMac (x.restrict rq)
      (PartTwo.restrict rq (((vw.1 .nonce, vw.1 .commit), pf.1, pair, coinTags ((raw 0 sd).coinKeys 0) ((raw 1 sd).coins 0),
        fun k => encodeTag (vw.2.1 k), fun a => encodeAttempt (vw.2.2 a)) +
        (raw 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length))))
    pure ⟨rq, pf.2.1, pf.2.2, (Check.Field.pair₁ F (ownTabs A rq sd raw vw.1 1).1 (ownTabs A rq sd raw vw.1 1).2.1
      (ownTabs A rq sd raw vw.1 1).2.2 w₂ ((raw 1 sd).proof 1) (points ((raw 0 sd).coins 1)),
      coinTags ((raw 1 sd).coinKeys 1) ((raw 0 sd).coins 1)), vw.1, pair, out⟩) := by
  simp only [← run_macs]; rfl
theorem dealNone_eq : X.dealNone A rq sd raw = (do
    let gs ← sample (unif (Fin 6 → B64))
    let _ ← X.run (coinsAt A rq sd raw gs)
    let _ ← X.run (weightsOf ((raw 1 sd).coins 0).1)
    let _ ← X.run (weightsOf ((raw 0 sd).coins 1).1)
    let x ← sample (unif (PartOne F M))
    let y ← sample (unif (PartTwo F M))
    let out ← X.run (macs (raw 0 sd).linkMac (raw 1 sd).linkMac (x.restrict rq) (y.restrict rq))
    pure ⟨rq, gs, 0, 0, 0, 0, out⟩) := by
  simp only [← run_macs]; rfl
/-- Tags past the plan's attempts do not travel. -/
theorem restrict_one_tags (g : Fin 6 → B64) (p : FinalPair F) (ct : Fin 5 → F.E) (U : Fin 256 → TagWords)
    (T : Fin cap → AttemptTags M) (pad : PartOne F M) :
    PartOne.restrict rq ((g, p, ct, U, fun a => encodeAttempt (if a.val < rq.plan.attempts.length then T a else 0)) + pad) =
      PartOne.restrict rq ((g, p, ct, U, fun a => encodeAttempt (T a)) + pad) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))))
  by_cases h : a.val < rq.plan.attempts.length <;> simp [PartOne.restrict, h]
theorem restrict_two_tags (h : Halves .nonce × Halves .commit) (l : Fin 5 → LevelVals F) (p : FinalPair F) (ct : Fin 5 → F.E)
    (U : Fin 256 → TagWords) (T : Fin cap → AttemptTags M) (pad : PartTwo F M) :
    PartTwo.restrict rq ((h, l, p, ct, U, fun a => encodeAttempt (if a.val < rq.plan.attempts.length then T a else 0)) + pad) =
      PartTwo.restrict rq ((h, l, p, ct, U, fun a => encodeAttempt (T a)) + pad) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun a => ?_)))))
  by_cases h : a.val < rq.plan.attempts.length <;> simp [PartTwo.restrict, h]
theorem dealerCoord_noPads : dealerCoord A rq sd (noPads raw 0) (noPads raw 1) = dealerCoord A rq sd (raw 0) (raw 1) := by
  funext side; cases side <;> rfl
theorem dealtHalves_noPads : dealtHalves A rq sd (noPads raw 0) (noPads raw 1) = dealtHalves A rq sd (raw 0) (raw 1) := by
  unfold dealtHalves; rw [dealerCoord_noPads]
theorem localAtDealer_noPads : localAtDealer A rq sd (noPads raw 0) (noPads raw 1) = localAtDealer A rq sd (raw 0) (raw 1) := by
  unfold localAtDealer; rw [dealerCoord_noPads]
theorem localWith_noPads : Facts.localWith A rq sd (noPads raw 0) (noPads raw 1) = Facts.localWith A rq sd (raw 0) (raw 1) := by
  unfold Facts.localWith; rw [dealerCoord_noPads]
theorem answerWith_noPads : answerWith A rq sd (noPads raw) = answerWith A rq sd raw := by
  have e1 : tabOne A rq sd (noPads raw) = tabOne A rq sd raw := by unfold tabOne; rw [localAtDealer_noPads]
  have e2 : tabTwo A rq sd (noPads raw) = tabTwo A rq sd raw := by unfold tabTwo; rw [localAtDealer_noPads]
  have e3 : tabOwn A rq sd (noPads raw) = tabOwn A rq sd raw := by unfold tabOwn; rw [localAtDealer_noPads]
  have e4 : dealtPair A rq sd (noPads raw) = dealtPair A rq sd raw := by unfold dealtPair; rw [dealtHalves_noPads]
  have e5 : pairOf A rq sd (noPads raw) = pairOf A rq sd raw := by unfold pairOf; rw [e3]; rfl
  have e6 : storedOf A rq sd (noPads raw) = storedOf A rq sd raw := by
    unfold storedOf; rw [e1, e2, e5, dealtHalves_noPads]; rfl
  have e7 : plainOne A rq sd (noPads raw) = plainOne A rq sd raw := by unfold plainOne; rw [e5]; rfl
  have e8 : plainTwo A rq sd (noPads raw) = plainTwo A rq sd raw := by unfold plainTwo; rw [e5, e4]; rfl
  unfold answerWith proveDrawn proveCalled finish
  rw [e1, e2, e4, e6, e7, e8]
  rfl
end Answer

section Host
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) {c : Corruption} (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) {κ : FieldKernel F M} (Θ : SeedTable F M) (T : Sid → Pads F M)
theorem settleAt_withPads (hκ : κ.Reads c) :
    settleAt H E Fpr c a s named keys κ (withPads Θ T) = settleAt H E Fpr c a s named keys κ Θ := by
  funext rq sd z st
  have hf (K : Piece) (s' : Sid) : (fetched c Fpr keys (withPads Θ T) rq sd K s').fields =
      (fetched c Fpr keys Θ rq sd K s').fields := of_noPads Fpr keys Θ T rq sd (fun raw => (raw K s').fields) fun _ => rfl
  have e1 := hκ (fetched c Fpr keys (withPads Θ T) rq sd) (fetched c Fpr keys Θ rq sd) rq sd z z st.proto
    (fun s' _ => hf _ s') (fun ha K hK => fetched_known Fpr keys _ _ rq sd (not_hidden_of_ne ha hK)) rfl
  have e2 (ω : Laws.Fields M) := ideal_fields (c := c) a.2 (truePiece c s named)
    (seedP := seedsWith c rq.plan.roles sd (fetched c Fpr keys (withPads Θ T) rq sd) ω)
    (seedP' := seedsWith c rq.plan.roles sd (fetched c Fpr keys Θ rq sd) ω) rq sd z st.proto fun K => by
      simp only [seedsWith]
      split_ifs
      · simp only [Seed.withFields, Seed.fields]
      · exact hf K sd
  simp only [settleAt, Hook.eager, e1, e2]
theorem baseStay_withPads (hκ : κ.Reads c) (pc : Party → ModPair) :
    baseStay H E Fpr c a s named keys κ (withPads Θ T) pc = baseStay H E Fpr c a s named keys κ Θ pc := by
  unfold baseStay hookStay
  rw [settleAt_withPads H E Fpr a s named keys Θ T hκ]
  rfl
theorem plugFive_withPads (hκ : κ.Reads c) :
    plugFive H E Fpr c a s named keys κ (withPads Θ T) = plugFive H E Fpr c a s named keys κ Θ := by
  have e1 rq sd := of_noPads (c := c) Fpr keys Θ T rq sd (viewOf a.2 rq sd) fun raw => by
    unfold viewOf; rw [dealtHalves_noPads]; rfl
  have e2 rq sd seed := of_noPads (c := c) Fpr keys Θ T rq sd (fun raw st => proofReal a.2 seed raw st rq sd) fun raw => by
    unfold proofReal dealerTabs; rw [dealtHalves_noPads, localWith_noPads]
  have e3 rq sd := of_noPads (c := c) Fpr keys Θ T rq sd (rawOwn a.2 rq sd) fun raw => by
    unfold rawOwn ownTabs; rw [dealtHalves_noPads, localWith_noPads]
  have e4 rq sd := of_noPads (c := c) Fpr keys Θ T rq sd (halfOf a.2 rq sd) fun raw => by
    unfold halfOf partOfSeeds; rw [dealtHalves_noPads]; rfl
  unfold plugFive
  simp only [settleAt_withPads H E Fpr a s named keys Θ T hκ, e1, e3, e4, fun rq sd seed st => congrFun (e2 rq sd seed) st]
  rfl

theorem mean_cover_one (hR : Facts.Restrict) (rq : Request) (p : PartOne F M) (Ψ : PartOne F M → ℝ≥0∞) :
    mean (unif (PartOne F M)) (fun x => Ψ ((p + x).restrict rq)) = mean (unif (PartOne F M)) fun x => Ψ (x.restrict rq) := by
  have := congrArg (mean · Ψ) (hR.2.2.2.2.1 F M rq p)
  simpa only [mean_map] using this
theorem mean_cover_two (hR : Facts.Restrict) (rq : Request) (p : PartTwo F M) (Ψ : PartTwo F M → ℝ≥0∞) :
    mean (unif (PartTwo F M)) (fun x => Ψ ((p + x).restrict rq)) = mean (unif (PartTwo F M)) fun x => Ψ (x.restrict rq) := by
  have := congrArg (mean · Ψ) (hR.2.2.2.2.2.1 F M rq p)
  simpa only [mean_map] using this

theorem cover_one (hR : Facts.Restrict) (rq : Request) {Q τ : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ))
    (f : (y : Call F M) → Prog Q R (Call.Reply F M y)) (k₁ k₂ : B32) (p : PartOne F M) (two : PartTwo F M) (t : τ)
    (Φ : Answer F M × τ → ℝ≥0∞) :
    mean (unif (PartOne F M)) (fun x => mean (lawWith g ((macs k₁ k₂ ((p + x).restrict rq) two).via f) t) Φ) =
      mean (unif (PartOne F M)) fun x => mean (lawWith g ((macs k₁ k₂ (x.restrict rq) two).via f) t) Φ :=
  mean_cover_one hR rq p fun x => mean (lawWith g ((macs k₁ k₂ x two).via f) t) Φ
theorem cover_two (hR : Facts.Restrict) (rq : Request) {Q τ : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ))
    (f : (y : Call F M) → Prog Q R (Call.Reply F M y)) (k₁ k₂ : B32) (one : PartOne F M) (p : PartTwo F M) (t : τ)
    (Φ : Answer F M × τ → ℝ≥0∞) :
    mean (unif (PartTwo F M)) (fun y => mean (lawWith g ((macs k₁ k₂ one ((p + y).restrict rq)).via f) t) Φ) =
      mean (unif (PartTwo F M)) fun y => mean (lawWith g ((macs k₁ k₂ one (y.restrict rq)).via f) t) Φ :=
  mean_cover_two hR rq p fun y => mean (lawWith g ((macs k₁ k₂ one y).via f) t) Φ

set_option maxRecDepth 20000 in
variable (c κ) in
/-- With fresh pads, the dealer's first answer with drawn digests is that of the engine toward a corrupt signer. -/
theorem mean_first (hR : Facts.Restrict) (pc : Party → ModPair) (rq : Request) (sd : Sid) (h0 : ¬ c.At rq.plan.roles 0)
    {τ : Type} (g : (y : (EW H E).Q ⊕ Call F M) → τ → PMF (Two (EW H E).R (Call.Reply F M) y × τ)) (t : τ)
    (φ : Stored F M × τ → ℝ≥0∞) :
    (mean (unif (PartOne F M)) fun x => mean (unif (PartTwo F M)) fun y =>
      mean (lawWith g ((plugFive H E Fpr c a s named keys κ Θ).run (answerWith a.2 rq sd (fetched c Fpr keys Θ rq sd)
        (¬ c.At rq.plan.roles 2) c pc
        (if hiddenKey c (rq.plan.roles (lacking 0)) then x else (fetched c Fpr keys Θ rq sd 0 sd).padOne)
        (if hiddenKey c (rq.plan.roles (lacking 1)) then y else (fetched c Fpr keys Θ rq sd 1 sd).padTwo
          (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)))) t) φ) =
    mean (lawWith g ((plugFive H E Fpr c a s named keys κ Θ).dealFirst a.2 c pc rq sd (fetched c Fpr keys (stayed Θ) rq sd)) t)
      φ := by
  have pull : ∀ {β V : Type} [Fintype V] [Nonempty V] (x : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) β)
      (t : τ) (G : β × τ → V → ℝ≥0∞), mean (lawWith g x t) (fun r => mean (unif V) fun v => G r v) =
        mean (unif V) fun v => mean (lawWith g x t) fun r => G r v := fun x t G => mean_comm _ _ _
  have k1 K := of_stay (c := c) Fpr keys Θ rq sd (·.coins) (fun _ => rfl) K sd
  have k2 K := of_stay (c := c) Fpr keys Θ rq sd (·.coinKeys) (fun _ => rfl) K sd
  have k3 K := of_stay (c := c) Fpr keys Θ rq sd (·.linkMac) (fun _ => rfl) K sd
  have kc : coinsAt a.2 rq sd (fetched c Fpr keys (stayed Θ) rq sd) = coinsAt a.2 rq sd (fetched c Fpr keys Θ rq sd) := by
    funext gs; simp only [coinsAt, Inputs.dealerCoins]
  have p0 : pieceOf 0 = 0 := rfl
  have p1 : pieceOf 1 = 1 := rfl
  have s0 : (1 - 0 : Signer) = 1 := rfl
  have s1 : (1 - 1 : Signer) = 0 := rfl
  unfold Plug.dealFirst
  by_cases h1 : c.At rq.plan.roles 1
  · have h2 : ¬ c.At rq.plan.roles 2 := fun h => absurd (At.unique h1 h) (by decide)
    have n0 : ¬ hiddenKey c (rq.plan.roles (lacking 0)) := fun h => absurd ((hiddenKey_of_at h1 _).1 h) (by decide)
    have n1 : hiddenKey c (rq.plan.roles (lacking 1)) := (hiddenKey_of_at h1 _).2 rfl
    have e0 : fetched c Fpr keys (stayed Θ) rq sd 0 = fetched c Fpr keys Θ rq sd 0 := fetched_known Fpr keys _ _ rq sd n0
    have e1 : Θ (c.party, sd) = fetched c Fpr keys Θ rq sd 1 sd := (fetched_at Fpr keys Θ sd h1 rfl).symm
    simp only [if_pos h1, if_neg n0, if_pos n1, mean_const, answerWith, if_pos h2, proveDrawn, finish_eq, dealOne_eq, Plug.run,
      plugFive, proofReal, viewOf, if_neg (show ¬ (0 : Signer) = 1 by decide), via_bind, via_pure, via_sample,
      bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, k1, k2, k3, kc, e1,
      dealerTabs_zero a.2 rq sd _ e0, dealerTabs_one a.2 rq sd rfl, ownTabs_zero a.2 rq sd _ e0, rawOwn_eq, e0,
      restrict_one_tags, storedOf, plainOne, pairOf, tagsOf, p0, p1, s0, s1]
    rw [mean_comm]
    refine congrArg _ (funext fun gs => ?_)
    iterate 3 refine (pull _ _ _).symm.trans (congrArg _ (funext fun _ => ?_))
    rw [cover_two hR]
  · by_cases h2 : c.At rq.plan.roles 2
    · have n0 : hiddenKey c (rq.plan.roles (lacking 0)) := (hiddenKey_of_at h2 _).2 rfl
      have n1 : ¬ hiddenKey c (rq.plan.roles (lacking 1)) := fun h => absurd ((hiddenKey_of_at h2 _).1 h) (by decide)
      have e0 : Θ (c.party, sd) = fetched c Fpr keys Θ rq sd 0 sd := (fetched_at Fpr keys Θ sd h2 rfl).symm
      have e1 : fetched c Fpr keys (stayed Θ) rq sd 1 = fetched c Fpr keys Θ rq sd 1 := fetched_known Fpr keys _ _ rq sd n1
      simp only [if_neg h1, if_pos h2, if_pos n0, if_neg n1, mean_const, answerWith, if_neg (not_not.2 h2), proveCalled,
        finish_eq, dealTwo_eq, Plug.run, plugFive, proofReal, viewOf, if_true, via_bind, via_pure,
        bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, k1, k2, k3, e0,
        dealerTabs_zero a.2 rq sd _ rfl, dealerTabs_one a.2 rq sd e1, ownTabs_one a.2 rq sd e1, rawOwn_eq,
        restrict_two_tags, storedOf, plainTwo, pairOf, tagsOf, dealtPair, p0, p1, s0, s1, e1]
      rw [e1]
      iterate 4 refine (pull _ _ _).symm.trans (congrArg _ (funext fun _ => ?_))
      rw [cover_one hR]
    · have hn : ∀ p, hiddenKey c p := fun p ha => absurd (at_zero_of_both ⟨h1, h2⟩ ha) h0
      simp only [if_neg h1, if_neg h2, if_pos (hn _), answerWith, if_pos h2, proveDrawn, finish_eq, dealNone_eq, Plug.run,
        plugFive, via_bind, via_pure, via_sample, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_sample,
        mean_lawWith_pure, k1, k3, kc, storedOf]
      refine (congrArg _ (funext fun x => mean_comm _ _ _)).trans ((mean_comm _ _ _).trans (congrArg _ (funext fun gs => ?_)))
      iterate 3
        refine (congrArg _ (funext fun x => (pull _ _ _).symm)).trans ?_
        refine (pull _ _ _).symm.trans (congrArg _ (funext fun _ => ?_))
      simp only [cover_two hR]
      rw [mean_comm]
      simp only [cover_one hR]
      rw [mean_comm]

variable (c) in
/-- The dealer's first answer with drawn digests and with the hidden pads of `v`. -/
def padded (pc : Party → ModPair) (v : Pads F M) (rq : Request) (sd : Sid) : Ask F M (Stored F M) :=
  answerWith a.2 rq sd (fetched c Fpr keys Θ rq sd) (¬ c.At rq.plan.roles 2) c pc
    (if hiddenKey c (rq.plan.roles (lacking 0)) then v.1 (rq.plan.roles (lacking 0)) else (fetched c Fpr keys Θ rq sd 0 sd).padOne)
    (if hiddenKey c (rq.plan.roles (lacking 1)) then
      v.2 (rq.plan.roles (lacking 1)) (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)
    else (fetched c Fpr keys Θ rq sd 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length))
theorem firstAnswer_withPads (pc : Party → ModPair) (rq : Request) (sd : Sid) :
    firstAnswer a.2 rq sd (fetched c Fpr keys (withPads Θ T) rq sd) (¬ c.At rq.plan.roles 2) c pc =
      padded Fpr c a keys Θ pc (T sd) rq sd := by
  show answerWith a.2 rq sd _ _ c pc _ _ = _
  rw [of_noPads Fpr keys Θ T rq sd (answerWith a.2 rq sd) (answerWith_noPads a.2 rq sd), padded]
  refine congrArg₂ (answerWith a.2 rq sd (fetched c Fpr keys Θ rq sd) (¬ c.At rq.plan.roles 2) c pc) ?_ ?_
  · split_ifs with h
    · rw [fetched_hidden Fpr keys _ rq sd h]; rfl
    · rw [fetched_known Fpr keys _ Θ rq sd h]
  · split_ifs with h
    · rw [fetched_hidden Fpr keys _ rq sd h]; rfl
    · rw [fetched_known Fpr keys _ Θ rq sd h]
variable (c κ) in
/-- The engine with drawn digests, with the hidden pads read from the table `T`. -/
def hostPads (pc : Party → ModPair) (T : Sid → Pads F M) : (x : FCall (EW H E) F M) →
    (RState F M × EagerState F M × Store F M) × Table F M →
      PMF (FReply (EW H E) F M x × (RState F M × EagerState F M × Store F M) × Table F M) :=
  under (oracles H E) (engineWith c (opsWith (plugFive H E Fpr c a s named keys κ Θ) a.2
    (baseStay H E Fpr c a s named keys κ Θ pc) c pc fun rq sd _ =>
      (plugFive H E Fpr c a s named keys κ Θ).run (padded Fpr c a keys Θ pc (T sd) rq sd)))
theorem hostFour_withPads (hκ : κ.Reads c) (pc : Party → ModPair) :
    hostFour H E Fpr c a s named keys κ pc (withPads Θ T) = hostPads H E Fpr c a s named keys κ Θ pc T := by
  simp only [hostFour, hostPads, opsAt, plugFive_withPads H E Fpr a s named keys Θ T hκ,
    baseStay_withPads H E Fpr a s named keys Θ T hκ, firstAnswer_withPads]
end Host

section Store
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ) (A : Mat) (base : Ops F M W Q R σ)
  (c : Corruption) (pc : Party → ModPair) (first : Request → Sid → (Piece → Sid → Seed F M) → Prog Q R (Stored F M))
/-- A name under which values are stored keeps them. -/
theorem opsWith_stored (n : Sid) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ × Store F M)
    (hs : (s.2 n).isSome) : Leaves (fun r => (r.2.2.2 n).isSome) (engineWith c (opsWith X A base c pc first) x (z, s)) := by
  refine engineWith_keeps c _ (B := fun s => (s.2 n).isSome) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x z s hs
  · exact fun _ _ h => leaves_map _ (leaves_true (fun _ => h) _)
  · exact fun _ _ h => leaves_map _ (leaves_true (fun _ => h) _)
  · exact fun _ _ _ h => leaves_map _ (leaves_true (fun _ => h) _)
  · intro rq t₁ t₂ u h
    refine leaves_bind_all _ fun q => leaves_bind_all _ fun q' => ?_
    dsimp only
    split_ifs
    · split
      · exact leaves_pure h
      · refine leaves_bind_all _ fun S => leaves_pure ?_
        by_cases e : n = q.1
        · subst e; simp
        · simpa only [update_of_ne e] using h
    · exact leaves_pure h
  · exact fun _ _ _ _ _ _ _ h => leaves_map _ (leaves_true (fun _ => h) _)
  · exact fun _ _ _ _ h => leaves_map _ (leaves_true (fun _ => h) _)
  · exact fun _ _ h => leaves_map _ (leaves_true (fun _ => h) _)
end Store

set_option maxRecDepth 20000 in
theorem padHop : PadHop := by
  intro _ H E F M Fpr c a s named keys κ hκ pc α p f _
  rw [mean_withPads]
  refine congrArg _ (funext fun Θ => ?_)
  simp only [hostFour_withPads H E Fpr a s named keys Θ _ hκ]
  refine Eq.trans ?_ (readOnce (hostPads H E Fpr c a s named keys κ Θ pc) (hostFive H E Fpr c a s named keys κ pc Θ)
    (fun u n => (u.1.2.2 n).isSome) ?_ ?_ ?_ p startStage _)
  · exact congrArg (fun i => mean (@unif (Sid → Pads F M) i _) _) (Subsingleton.elim _ _)
  · rintro T T' x ⟨⟨z, st, G⟩, t⟩ hT
    refine congrArg (fun q => (lawWith (oracles H E) q t).map _) ?_
    by_cases hx : Deals x
    · rcases x with y | x
      · exact absurd hx id
      cases x <;> try exact absurd hx id
      simp only [engineWith, opsWith, dealWith]
      refine if_congr Iff.rfl (bind_congr fun q => bind_congr fun q' => ?_) rfl
      cases e : G q.1 with
      | some S => rfl
      | none => rw [hT q.1 (by simp [e])]
    · exact opsWith_other _ _ _ _ _ _ _ x hx _
  · rintro T x ⟨⟨z, st⟩, t⟩ r hr n hn
    exact mem_under_of_leaves (P := fun _ r => (r.2.2.2 n).isSome) _ _ x _ (opsWith_stored _ _ _ c pc _ n x z st hn) r hr
  · rintro x ⟨⟨z, st, G⟩, t⟩ Φ hΦ
    by_cases hx : Deals x
    · rcases x with y | x
      · exact absurd hx id
      cases x <;> try exact absurd hx id
      rename_i rq t₁ t₂
      simp only [hostPads, hostFive, hostStage, stage_eq, under, mean_map, engineWith]
      by_cases hg : ¬ c.At rq.plan.roles 0 ∧ rq.plan.Ok
      · simp only [if_pos hg, opsWith, dealWith, mean_lawWith_seq]
        refine (mean_comm _ _ _).trans (congrArg _ (funext fun q => ?_))
        have e := seedsZ_stay H E Fpr c a s named keys κ Θ rq q.1.1 (z.named rq q.1.1) q.1.2
        rw [show (baseStay H E Fpr c a s named keys κ Θ pc).seeds rq q.1.1 (z.named rq q.1.1, q.1.2) = _ from e]
        simp only [mean_lawWith_pure]
        split_ifs
        · cases e : G q.1.1 with
          | some S => simp only [mean_lawWith_pure]
          | none =>
            simp only [mean_lawWith_seq, mean_lawWith_pure]
            rw [mean_update_any q.1.1, ← mean_first H E Fpr c a s named keys κ Θ Facts.restrict pc rq q.1.1 hg.1,
              ← mean_pads (rq.plan.roles (lacking 0)) (rq.plan.roles (lacking 1)) (toCount rq.plan.fresh)
                (toCount rq.plan.attempts.length)]
            refine congrArg _ (funext fun v => ?_)
            simp only [update_self, padded]
            rw [mean_comm]
            refine congrArg _ (funext fun r => ?_)
            refine congrArg _ (funext fun T => hΦ _ _ _ fun n hn => ?_)
            exact dif_neg fun e => hn (by subst e; simp)
        · simp only [mean_lawWith_pure]
      · simp only [if_neg hg, mean_lawWith_pure]
    · have e : ∀ T, hostPads H E Fpr c a s named keys κ Θ pc T x ((z, st, G), t) =
          hostFive H E Fpr c a s named keys κ pc Θ x ((z, st, G), t) := fun T =>
        congrArg (fun q => (lawWith (oracles H E) q t).map _) (opsWith_other _ _ _ _ _ _ _ x hx _)
      simp only [e]
      exact mean_comm _ _ _
end Nunatak.Engine.Links
