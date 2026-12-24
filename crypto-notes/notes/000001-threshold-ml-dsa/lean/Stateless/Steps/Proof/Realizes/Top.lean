import Stateless.Steps.Proof.Realizes.TopHosts
import Stateless.Steps.Proof.Realizes.Fixed
import Stateless.Proof.Sessions.Top
/-! # `Realizes`, from the claim on fixed values

Both games are means, over the key, the forger's first stage, piece `J` of each item and the tag keys of `J`, of runs on fixed
values. The uniform tag keys of the real game are those of the game of sessions with their masks set by the simulator's tags. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open scoped ENNReal
open Nunatak (NoncePiece)
open Stateless.Sessions (Index Item Session Poly Polys Tag TagKey Named Book Pieces label applyChi keyTags itemTags itemPart
  trueValues respond IsSignature settledCount keyOf piecesOf itemVals law_matrix_bind_true law_sample_bind_true law_bind_true)
variable {P : Setup}

/-! ## The change of variables -/
/-- The tag keys `κ` with each mask set so that the tag on `ξ` is `G`. -/
def remask (ξ : Dig → Party → Item → Polys) (κ : Party → TagKey) (G : TagAt → Poly → Tag) : Party → TagKey :=
  fun W => ((κ W).1, (κ W).2.1, fun l i p => G (l, W, i) p - applyChi (κ W) p (ξ l W i p))
set_option synthInstance.maxSize 2048 in
theorem mean_remask (ξ : Dig → Party → Item → Polys) (f : (Party → TagKey) → ℝ≥0∞) :
    mean (unif (Party → TagKey)) f =
      mean (unif (Party → TagKey)) fun κ => mean (unif (TagAt → Poly → Tag)) fun G => f (remask ξ κ G) := by
  let j : (Party → TagKey) × (TagAt → Poly → Tag) → (Party → TagKey) × (TagAt → Poly → Tag) := fun z =>
    (remask ξ z.1 z.2, fun a p => (z.1 a.2.1).2.2 a.1 a.2.2 p + applyChi (z.1 a.2.1) p (ξ a.1 a.2.1 a.2.2 p))
  have hj : Involutive j := fun z => by
    refine Prod.ext (funext fun W => ?_) ?_
    · show ((z.1 W).1, (z.1 W).2.1, fun l i p =>
        (z.1 W).2.2 l i p + applyChi (z.1 W) p (ξ l W i p) - applyChi (z.1 W) p (ξ l W i p)) = z.1 W
      simp only [add_sub_cancel_right]
    · funext a p
      exact sub_add_cancel (z.2 a p) (applyChi (z.1 a.2.1) p (ξ a.1 a.2.1 a.2.2 p))
  have h := mean_unif_equiv hj.toPerm fun z => f z.1
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-! ## The games as means -/
section Games
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party)
/-- Piece `J` of every item. -/
abbrev OwnPieces := Dig → Index → NoncePiece × (Index → AttemptPiece)
/-- The values that both games fix. -/
def fixOf (a : Rho × Mat) (s : Pair) (n : Named) (held : Held P) (own : OwnPieces) (κ κ' : Party → TagKey)
    (G : TagAt → Poly → Tag) : Fix P :=
  ⟨H, a.2, PK.of a (image a.2 s), s, J, held, n, keyOf n J s, piecesOf n J own, update n.tagKey J κ, update n.tagKey J κ', G⟩
/-- A weight on the end of a run: it reads the matrix, the key, the pieces, the forger's output and what the game noted. -/
abbrev Weight (τ : Type) := Rho × Mat → Pair → Pieces → Bytes × Sig → τ → ℝ≥0∞
set_option synthInstance.maxSize 2048 in
/-- The mean of a weight over the real game. -/
def realMean (B : Forger P) (φ : Weight Notes) : ℝ≥0∞ :=
  mean (unif Rho) fun rho => mean Stock.key fun s =>
    let a : Rho × Mat := (rho, expandA rho)
    mean (B.first (a, image a.2 s)) fun y => mean (unif OwnPieces) fun own => mean (unif (Party → TagKey)) fun κ =>
      mean ((fixOf H J a s y.1 y.2.1 own κ 0 0).realRun (std J y.2.1) (fun _ => none)
        (B.rest y.2.2 fun W => keyTags (κ W) (keyOf y.1 J s W))) fun r => φ a s (piecesOf y.1 J own) r.1.1 r.1.2
set_option synthInstance.maxSize 2048 in
/-- The mean of a weight over the game of sessions. -/
def sessionsMean (B : Sessions.Forger) (ψ : Weight Book) : ℝ≥0∞ :=
  mean (unif Rho) fun rho => mean Stock.key fun s =>
    let a : Rho × Mat := (rho, expandA rho)
    let t := image a.2 s
    let pk := PK.of a t
    mean (B.first (a, t)) fun nx => mean (unif OwnPieces) fun own => mean (unif (Party → TagKey)) fun κJ =>
      let key := keyOf nx.1 J s
      let F := piecesOf nx.1 J own
      let κ := update nx.1.tagKey J κJ
      let held : Bytes → Party → Item → Poly → Tag := fun mu W i =>
        itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
      mean (lawWith (fun y (u : Book × (World.plain H expandA).env.σ) =>
          PMF.pure ((respond H a.2 pk t J (trueValues H a.2 s key F κ) held y u.1).1,
            (respond H a.2 pk t J (trueValues H a.2 s key F κ) held y u.1).2, u.2))
          (B.rest nx.2 fun W => keyTags (κ J W) (key W)) (⟨∅, ∅, ∅⟩, Sessions.w0 H expandA))
        fun r => ψ a s F r.1 r.2.1
/-- The chance of an event that reads the verdict of the stock verifier. -/
def onVerdict (pk : PK) (o : Bytes × Sig) (E : Prop → Prop) : ℝ≥0∞ :=
  mean ((World.plain H expandA).env.law (accepts (World.plain H expandA).hash 55 pk o.1 o.2)) fun ok => ind (E ok)
theorem law_onVerdict (pk : PK) (o : Bytes × Sig) (E : Prop → Prop) :
    (World.plain H expandA).env.law (do let ok ← accepts (World.plain H expandA).hash 55 pk o.1 o.2; pure (E ok)) True =
      onVerdict H expandA pk o E := by
  show (World.plain H expandA).env.law (E <$> accepts (World.plain H expandA).hash 55 pk o.1 o.2) True = _
  rw [Env.law_map, ← mean_ind_true, mean_map]; rfl
theorem onVerdict_mono (pk : PK) (o : Bytes × Sig) {E E' : Prop → Prop} (h : ∀ ok, E ok → E' ok) :
    onVerdict H expandA pk o E ≤ onVerdict H expandA pk o E' := mean_mono _ fun ok _ => ind_mono (h ok)
theorem onVerdict_le_one (pk : PK) (o : Bytes × Sig) (E : Prop → Prop) : onVerdict H expandA pk o E ≤ 1 :=
  mean_le_one _ fun _ => ind_le_one _
theorem onVerdict_const (pk : PK) (o : Bytes × Sig) (E : Prop) : onVerdict H expandA pk o (fun _ => E) = ind E := mean_const _ _
/-- The outcome of a real run, on the verdict `ok`. -/
def outcome (a : Rho × Mat) (s : Pair) (F : Pieces) (o : Bytes × Sig) (z : Notes) (ok : Prop) : Outcome :=
  let pk := PK.of a (image a.2 s)
  { valid := ok
    new := ¬ z.Approved (label (muOf H pk o.1)) ∨ o.1 ∉ z.asked ∨ ¬ IsSignature H a.2 s J F (muOf H pk o.1) o.2
    count := settledCount H a.2 pk s F ⟨z.started, ∅, ∅⟩
    labels := ((fun S : Session => S.label H pk) '' z.started).ncard
    reach := reachCount H a.2 pk s F z.started }

set_option synthInstance.maxSize 2048 in
/-- **The real game as a mean**, for any event. -/
theorem law_gameOn (hs : SameCode) (event : Outcome → Prop) (B : Forger P) :
    (World.plain H expandA).env.law (gameOn event H expandA J B) True = realMean H expandA J B fun a s F o z =>
      onVerdict H expandA (PK.of a (image a.2 s)) o fun ok => event (outcome H J a s F o z ok) := by
  unfold gameOn realMean
  rw [law_matrix_bind_true]
  refine congrArg _ (funext fun rho => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun s => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun ⟨n, held, x⟩ => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun own => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun κ => ?_)
  rw [law_bind_true]
  simp only [update_self]
  let X := fixOf H J (rho, expandA rho) s n held own κ 0 0
  refine Eq.trans ?_ (X.mean_real hs (World.plain H expandA).env.answer _ fun r =>
    onVerdict H expandA X.pk r.1 fun ok => event (outcome H J (rho, expandA rho) s X.F r.1 r.2 ok))
  exact congrArg _ (funext fun r => law_onVerdict H expandA _ r.1.1 _)

set_option synthInstance.maxSize 2048 in
/-- **The game of sessions as a mean**, for any event. -/
theorem law_sessions (event : Prop → Prop → ℕ → Prop) (B : Sessions.Forger) :
    (World.plain H expandA).env.law (Sessions.gameOn event H expandA J B) True = sessionsMean H expandA J B fun a s F o b =>
      let pk := PK.of a (image a.2 s)
      onVerdict H expandA pk o fun ok =>
        event ok (o.1 ∉ b.approved ∨ ¬ IsSignature H a.2 s J F (muOf H pk o.1) o.2) (settledCount H a.2 pk s F b) := by
  unfold Sessions.gameOn sessionsMean
  rw [law_matrix_bind_true]
  refine congrArg _ (funext fun rho => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun s => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun ⟨n, x⟩ => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun own => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun κ => ?_)
  rw [law_bind_true, lawWith_serve, mean_map]
  simp only [lawWith_pure, PMF.pure_map]
  exact congrArg _ (funext fun r => law_onVerdict H expandA _ r.1 _)

set_option synthInstance.maxSize 2048 in
/-- The game of sessions against the simulator, as a mean of `simRun`. -/
theorem sessionsMean_sim (hs : SameCode) (B : Forger P) (ψ : Weight Book) :
    sessionsMean H expandA J (toSessions H J B) ψ = mean (unif Rho) fun rho => mean Stock.key fun s =>
      let a : Rho × Mat := (rho, expandA rho)
      mean (B.first (a, image a.2 s)) fun y => mean (unif OwnPieces) fun own => mean (unif (Party → TagKey)) fun κ =>
        mean (unif (TagAt → Poly → Tag)) fun G =>
          mean ((fixOf H J a s y.1 y.2.1 own 0 κ G).simRun (std J y.2.1) (fun _ => none)
            (B.rest y.2.2 fun W => keyTags (κ W) (keyOf y.1 J s W))) fun r => ψ a s (piecesOf y.1 J own) r.1.1 r.2.2 := by
  unfold sessionsMean
  refine congrArg _ (funext fun rho => congrArg _ (funext fun s => (mean_map _ _ _).trans (congrArg _ (funext fun ⟨n, held, x⟩ =>
    congrArg _ (funext fun own => congrArg _ (funext fun κ => ?_))))))
  refine (Sessions.mean_lawWith_beside _ _ _ _ (ψ (rho, expandA rho) s (piecesOf n J own))).trans ?_
  have e : (fun W => keyTags (update n.tagKey J κ J W) (keyOf n J s W)) = fun W => keyTags (κ W) (keyOf n J s W) := by
    rw [update_self]
  rw [← e]
  exact (fixOf H J (rho, expandA rho) s n held own 0 κ 0).mean_sim hs _ fun r =>
    ψ (rho, expandA rho) s (piecesOf n J own) r.1 r.2

/-- The fixed values fit once the masks of the real tag keys are set by the simulator's tags. -/
theorem fixOf_ok (a : Rho × Mat) (s : Pair) (n : Named) (held : Held P) (own : OwnPieces) (κ : Party → TagKey)
    (G : TagAt → Poly → Tag) : (fixOf H J a s n held own (remask (itemVals a.2 (piecesOf n J own)) κ G) κ G).Ok where
  nonce l ν j h := update_of_ne h _ _
  attempt l ν a j h := update_of_ne h _ _
  sum := Sessions.sum_keyOf _ _ _
  named p h := ⟨update_of_ne h _ _, update_of_ne h _ _⟩
  lasting W := by simp only [fixOf, update_self]; exact ⟨rfl, rfl⟩
  masks W l i p := by simp only [fixOf, update_self]; rfl

/-- `Fix.End`, on the values that it reads. -/
def Ends (pk : PK) (z : Notes) (b : Book) : Prop :=
  (∀ m ∈ b.approved, z.Approved (label (muOf H pk m))) ∧ b.passed ⊆ z.started ∧ (∀ m ∈ b.approved, m ∈ z.asked) ∧
    ∀ S ∈ z.started, (Sess.mk .attempts false S).Valid ∧
      ∃ e, (e = S.E₁ ∨ e = S.E₂) ∧ e ≠ J ∧ Sessions.FactsHold J b.cookies (S.label H pk) S e
/-- **The real game is below the game of sessions against the simulator, up to `loss`**, for weights that `Ends` orders. -/
theorem realMean_le (hs : SameCode) (hf : OnFixed) {B : Forger P} {c n : ℕ} (hB : B.Within c n) {φ : Weight Notes}
    {ψ : Weight Book} (h1 : ∀ a s F o z, φ a s F o z ≤ 1)
    (h : ∀ a s F o z b, Ends H J (PK.of a (image a.2 s)) z b → φ a s F o z ≤ ψ a s F o b) :
    realMean H expandA J B φ ≤ sessionsMean H expandA J (toSessions H J B) ψ + ENNReal.ofReal (loss P c n) := by
  rw [sessionsMean_sim H expandA J hs, realMean]
  simp only [← mean_add_const]
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => mean_mono _ fun y _ => mean_mono _ fun own _ => ?_
  rw [mean_remask (itemVals (expandA rho) (piecesOf y.1 J own))]
  refine mean_mono _ fun κ _ => mean_mono _ fun G _ => ?_
  rw [mean_add_const]
  refine (hf P _ (fixOf_ok H J (rho, expandA rho) s y.1 y.2.1 own κ G) _ c n (hB _ _).1 (hB _ _).2 _
    (fun r => ψ (rho, expandA rho) s (piecesOf y.1 J own) r.1.1 r.2.2) (fun _ => h1 ..) fun r r' ⟨e, e'⟩ => ?_).trans
    (by rw [one_mul]; rfl)
  rw [← e]
  exact h _ _ _ _ _ _ e'

theorem loss_nonneg (P : Setup) (c n : ℕ) : 0 ≤ loss P c n := by
  have : (0 : ℝ) < Fintype.card P.F.E - 2 ^ 16 := sub_pos.2 (by exact_mod_cast card_gt P.F)
  unfold loss
  positivity

/-- The same for events. -/
theorem pr_le (hs : SameCode) (hf : OnFixed) {B : Forger P} {c n : ℕ} (hB : B.Within c n) {event : Outcome → Prop}
    {event' : Prop → Prop → ℕ → Prop} (h : ∀ (o : Outcome) (new : Prop) count, (o.new → new) → count ≤ o.count → event o →
      event' o.valid new count) :
    (World.plain H expandA).Pr (gameOn event H expandA J B) ≤
      (World.plain H expandA).Pr (Sessions.gameOn event' H expandA J (toSessions H J B)) + loss P c n := by
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (loss_nonneg P c n) ?_
  rw [law_gameOn H expandA J hs, law_sessions]
  refine realMean_le H expandA J hs hf hB (fun _ _ _ _ _ => onVerdict_le_one ..) fun a s F o z b ⟨h1, h2, h3, _⟩ =>
    onVerdict_mono _ _ _ _ fun ok => h (outcome H J a s F o z ok) _ _ ?_ (Sessions.settledCount_mono _ _ _ _ _ h2)
  rintro (e | e | e)
  exacts [.inl fun m => e (h1 _ m), .inl fun m => e (h3 _ m), .inr e]
end Games

/-- **`Realizes`**, from the code over operations and the claim on fixed values. -/
theorem realizes_of : SameCode → OnFixed → Realizes := fun hs hf _ H expandA J _ _ _ hB =>
  ⟨fun _ => pr_le H expandA J hs hf hB fun _ _ _ h l e => ⟨e.1, h e.2.1, l.trans e.2.2⟩,
    pr_le H expandA J hs hf hB fun _ _ _ h _ e => ⟨e.1, h e.2⟩⟩
end Stateless.Steps.Ops
