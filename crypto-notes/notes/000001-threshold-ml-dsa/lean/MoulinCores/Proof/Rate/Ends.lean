import MoulinCores.Proof.Rate.Trial
import MoulinCores.Proof.Fit

/-! # The calls after the message, beside the true vault and beside the blind one -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {α σ : Type} {N : Counts}

/-- The challenge of a message at `w₁`. -/
def challengeAt (H : Bytes → Out) (pk : PK) (msg : Bytes) (w : High) : Chal := sampleInBall (H (commitment H pk msg w))
/-- The view at Mask, and the view at Release. -/
def maskView (msg : Bytes) (c : Chal) : View := { msg, chal := c, kit := (0, 0) }
def fullView (msg : Bytes) (w : High) (c : Chal) (ψ : Vec 6 Fq) (D : Fp) : View := ⟨msg, w, c, ψ, (0, 0), D⟩
variable (p) in
/-- The calls after the message. The result says that the attempt has failed. -/
def finish (H : Bytes → Out) (k : Public) (msg : Bytes) : OnVault p Prop := do
  let w ← call (Ask.settle (2, 0) msg)
  let c := challengeAt H k.pk msg w
  if Admitted c then do
    let ψ ← call (Ask.low (2, 0) univ c)
    if ∀ i, p.Inside i (ψ i) then do
      let D ← call (Ask.mask (2, 0) (maskView msg c))
      let _ ← call (Ask.truth (2, 0) (fullView msg w c ψ D))
      let z ← call (Ask.verdict (2, 0) (fullView msg w c ψ D))
      pure (¬ ∃ y ∈ z, Formed k c w y)
    else pure True
  else pure True

theorem recorded_step {g : (x : Ask p) → Seen p → σ → PMF (x.Reply × σ)} {x : Ask p} {s : Seen p} (h : s.Allows N x) (t : σ)
    (f : x.Reply → OnVault p α) (φ : α × Seen p × σ → ℝ≥0∞) : mean (lawWith (recorded N g) (call x >>= f) (s, t)) φ =
      mean (g x s t) fun r => mean (lawWith (recorded N g) (f r.1) (s.note x r.1, r.2)) φ := by
  rw [mean_lawWith_call_seq, recorded, if_pos h, mean_map']
theorem onSlots_univ {β : Type} [Zero β] (x : Place → β) : onSlots (p := p) univ x = x := funext fun i => if_pos (mem_univ _)

variable {v : Choices p} {d : List (Vec 6 Fq)} {u : Vec 5 ℝ} {s : Seen p} (msg : Bytes) (w : High) {c : Chal} (ψ : Vec 6 Fq) (D : Fp)
/-- The record after each of the calls. -/
abbrev afterTop (s : Seen p) := s.note (.settle (2, 0) msg) w
abbrev afterLow (c : Chal) (s : Seen p) := (afterTop msg w s).note (.low (2, 0) univ c) ψ
abbrev afterMask (c : Chal) (s : Seen p) := (afterLow msg w ψ c s).note (.mask (2, 0) (maskView msg c)) D
abbrev afterTruth (c : Chal) (s : Seen p) := (afterMask msg w ψ D c s).note (.truth (2, 0) (fullView msg w c ψ D)) True

theorem Laid.top (h : Laid v d u s) : s.Allows N (.settle (2, 0) msg) := by
  obtain ⟨b, t, o, -⟩ := h.still
  refine ⟨⟨by simp [h.turn], by simp [b]⟩, by simp [t], ?_⟩
  simp [o]
theorem Laid.low (h : Laid v d u s) (fit : Fit c) : (afterTop msg w s).Allows N (.low (2, 0) univ c) := by
  obtain ⟨b, -, -, r, -⟩ := h.still
  exact ⟨⟨by simp [Seen.note, h.turn], by simp [Seen.note, b]⟩, fit, fun b _ => by simp [Seen.note, r]⟩
theorem Laid.mask (h : Laid v d u s) (fit : Fit c) : (afterLow msg w ψ c s).Allows N (.mask (2, 0) (maskView msg c)) := by
  obtain ⟨b, -, -, -, m, k, -⟩ := h.still
  exact ⟨⟨by simp [Seen.note, h.turn], by simp [Seen.note, b]⟩, fit, h.pool, by simp [Seen.note, k], by simp [Seen.note, m]⟩
theorem Laid.truth (fit : Fit c) : (afterMask msg w ψ D c s).Allows N (.truth (2, 0) (fullView msg w c ψ D)) :=
  ⟨⟨by simp [Seen.note], fit, fun b => by simp [Seen.note, Seen.plan, fullView]⟩, D, by simp [Seen.note, fullView, maskView]⟩
theorem Laid.verdict (h : Laid v d u s) (fit : Fit c) (hN : 1 ≤ N.tests) (win : ∀ i, p.Inside i (ψ i)) :
    (afterTruth msg w ψ D c s).Allows N (.verdict (2, 0) (fullView msg w c ψ D)) := by
  obtain ⟨-, -, -, -, -, -, t, n⟩ := h.still
  refine ⟨by simp [Seen.note], fit, win, by simp [Seen.note, t], ?_⟩
  simp only [Seen.note, if_true, n]; omega

/-- All tests pass on the values in the vault. -/
def Wins (H : Bytes → Out) (key : Key) (msg : Bytes) (V : Vault p) : Prop :=
  let t := V.tries (2, 0); let c := challengeAt H key.pub.pk msg t.arc
  Admitted c ∧ (∀ i, p.Inside i (V.low key (2, 0) c i)) ∧ (V.kits (0, 0)).Passes p.k (V.masked key (2, 0) (maskView msg c)) ∧
    Formed key.pub c t.arc (modq (t.noise.1 + scale c key.2.1))

theorem ruled_det (key : Key) {x : Ask p} {s : Seen p} (h : s.Allows N x) {V : Vault p} {r : x.Reply}
    (e : Vault.answer key x V = pure (r, V)) (f : x.Reply → OnVault p α) (φ : α × Seen p × Vault p → ℝ≥0∞) :
    mean (lawWith (ruled N key) (call x >>= f) (s, V)) φ = mean (lawWith (ruled N key) (f r) (s.note x r, V)) φ := by
  rw [ruled_eq, recorded_step h, e, mean_pure']
theorem blind_step (k : Public) {x : Ask p} {s : Seen p} (h : s.Allows N x) (hx : ¬ Early x) {arc : Name → High} {μ : PMF x.Reply}
    (e : s.reply k arc (fun a v => (modq ·.1) <$> given ((s.plan a).response (s.moves a)) (image k.1.2 · = s.coset k.2 a v)) x = μ)
    (f : x.Reply → OnVault p α) (φ : α × Seen p × (Name → High) → ℝ≥0∞) :
    mean (lawWith (blind N k) (call x >>= f) (s, arc)) φ = mean μ fun r => mean (lawWith (blind N k) (f r) (s.note x r, arc)) φ := by
  rw [blind_eq, recorded_step h, ← e]
  cases x <;> first | exact absurd trivial hx | simp only [blindAnswer, pure_bind, mean_bind', mean_pure']

theorem finish_true (H : Bytes → Out) (key : Key) (h : Laid v d u s) (hN : 1 ≤ N.tests) (V : Vault p) :
    mean (lawWith (ruled N key) (finish p H key.pub msg) (s, V)) (fun r => ind r.1) = ind ¬ Wins H key msg V := by
  refine (ruled_det key (h.top msg) rfl _ _).trans ?_
  simp only [Wins]
  generalize hc : challengeAt H key.pub.pk msg (V.tries (2, 0)).arc = c
  by_cases adm : Admitted c
  swap; · rw [if_neg adm, mean_lawWith_pure]; exact ind_congr (by simp [adm])
  have fit : Fit c := hc ▸ fit_sampleInBall _ (by rw [← hc] at adm; exact adm)
  rw [if_pos adm]
  refine (ruled_det key (h.low msg _ fit) rfl _ _).trans ?_
  rw [onSlots_univ]
  by_cases win : ∀ i, p.Inside i (V.low key (2, 0) c i)
  swap; · rw [if_neg win, mean_lawWith_pure]; exact ind_congr (by simp [win])
  rw [if_pos win]
  refine (ruled_det key (h.mask msg _ _ fit) rfl _ _).trans ?_
  refine (ruled_det key (Laid.truth msg _ _ _ fit) (r := True) (by simp [Vault.answer, fullView, maskView, Vault.masked]) _ _).trans ?_
  refine (ruled_det key (h.verdict msg _ _ _ fit hN win) rfl _ _).trans ?_
  rw [mean_lawWith_pure]
  refine ind_congr (not_congr ?_)
  simp only [fullView]
  split_ifs with b <;> simp [adm, win, b]

/-- The chance that a response on the coset of `ψ` meets `E`. -/
def onCoset (π : Plan p) (u : Vec 5 ℝ) (k : Public) (e : Vec 6 Fq) (w : High) (c : Chal) (ψ : Vec 6 Fq) (E : Vec 5 Fq → Prop) : ℝ≥0∞ :=
  mean (given (π.response u) (image k.1.2 · = e + (fun i => (ψ i - (ditherOf w 0 ψ).modq i) * 16⁻¹) + scale c k.2)) fun Z => ind (E (modq Z.1))

theorem finish_blind (H : Bytes → Out) (k : Public) (h : Laid v d u s) (hN : 1 ≤ N.tests) (arc : Name → High) {a : ℝ≥0∞}
    (ha : ∀ r known c D, Fit c → a ≤ min (.ofReal (passRate p.k r known c D)) 1) :
    let c := challengeAt H k.pk msg (arc (2, 0))
    a * (ind (Admitted c) * mean (unif (Vec 6 Fq)) fun ψ => ind (∀ i, p.Inside i (ψ i)) *
      onCoset (plan v) u k (d.sum - p.moved (p.total d)) (arc (2, 0)) c ψ (Formed k c (arc (2, 0)))) ≤
    mean (lawWith (blind N k) (finish p H k msg) (s, arc)) fun r => ind ¬ r.1 := by
  intro c
  refine le_of_le_of_eq ?_ (blind_step k (h.top msg) id (μ := pure (arc (2, 0))) rfl _ _).symm
  rw [mean_pure']
  by_cases adm : Admitted c
  swap; · simp [ind_neg adm]
  have fit : Fit c := fit_sampleInBall _ adm
  rw [if_pos adm, ind_pos adm, one_mul, ← mean_mul]
  refine le_of_le_of_eq ?_ (blind_step k (h.low msg _ fit) id (μ := onSlots univ <$> unif (Vec 6 Fq)) rfl _ _).symm
  rw [mean_map']
  refine mean_mono _ fun ψ _ => ?_
  rw [onSlots_univ]
  by_cases win : ∀ i, p.Inside i (ψ i)
  swap; · simp [ind_neg win]
  rw [if_pos win, ind_pos win, one_mul]
  refine le_of_le_of_eq ?_ (blind_step k (h.mask msg _ _ fit) id (μ := unif Fp) rfl _ _).symm
  refine le_mean _ fun D _ => ?_
  refine le_of_le_of_eq ?_ (blind_step k (Laid.truth msg _ _ _ fit) id (μ := pure True) ?_ _ _).symm
  swap
  · refine congrArg (fun t : Prop => (pure t : PMF Prop)) (eq_true ⟨rfl, ?_, ?_⟩)
    · simp [Seen.note, fullView]
    · simp [Seen.note, fullView, maskView]
  rw [mean_pure']
  refine le_of_le_of_eq ?_ (blind_step k (h.verdict msg _ _ _ fit hN win) id rfl _ _).symm
  simp only [Seen.reply, mean_bind', mean_lawWith_pure, Seen.toss, mean_biased]
  refine le_add_right (mul_le_mul' (ha _ _ (fullView msg (arc (2, 0)) c ψ D).chal _ (by dsimp only [fullView]; exact fit)) (le_of_eq ?_))
  simp only [if_true, mean_map', onCoset]
  have e1 : (afterTruth msg (arc (2, 0)) ψ D c s).plan (2, 0) = plan v := by simp [Seen.note, Seen.plan, h.plan]
  have e2 : (afterTruth msg (arc (2, 0)) ψ D c s).moves (2, 0) = u := by simp [Seen.note, h.moves]
  have e3 : (afterTruth msg (arc (2, 0)) ψ D c s).coset k.2 (2, 0) (fullView msg (arc (2, 0)) c ψ D) =
      d.sum - p.moved (p.total d) + (fun i => (ψ i - (ditherOf (arc (2, 0)) 0 ψ).modq i) * 16⁻¹) + scale c k.2 := by
    simp [Seen.note, Seen.coset, h.error, h.turn, fullView]
  rw [e1, e2, e3]
  exact mean_congr _ fun Z _ => ind_congr (by simp [c])

end MoulinCores.Rate
