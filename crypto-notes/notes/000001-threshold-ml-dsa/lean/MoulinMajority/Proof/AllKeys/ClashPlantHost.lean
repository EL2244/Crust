import MoulinMajority.Proof.AllKeys.ClashPlantStep
open Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
variable (C : Caps)

theorem hostP_congr (w w' : Plants) (x : Call) (l : List KeyState) (h1 : ∀ cls, x = .key cls → w'.1 l.length = w.1 l.length)
    (h2 : ∀ κ y k, x = .under κ y → l[κ]? = some k → stepP C (w'.2.1 κ) (w'.2.2 κ) y k = stepP C (w.2.1 κ) (w.2.2 κ) y k) :
    hostP C w' x l = hostP C w x l := by
  rcases x with z | cls | ⟨κ, y⟩
  · rfl
  · simp only [hostP, answerP, h1 cls rfl]
  · have e : IdealSigner.answer C (stepP C (w'.2.1 κ) (w'.2.2 κ)) (.under κ y) l =
        IdealSigner.answer C (stepP C (w.2.1 κ) (w.2.2 κ)) (.under κ y) l := by
      simp only [IdealSigner.answer]
      rcases e : l[κ]? with _ | k
      · rfl
      · simp only [h2 κ y k rfl e]
    cases y <;> simp only [hostP, answerP, e]

theorem hostP_putS (w : Plants) (i : ℕ) (v : Pair) (x : Call) (l : List KeyState) (h : ¬ DrawsS C i x l) :
    hostP C (w.putS i v) x l = hostP C w x l := by
  by_cases e : (∃ cls, x = .key cls) ∧ l.length = i
  · obtain ⟨⟨cls, rfl⟩, hl⟩ := e
    have hk : ¬ l.length < C.keys := fun hk => h ⟨⟨cls, rfl⟩, hl, hl ▸ hk⟩
    simp only [hostP, answerP, if_neg hk]
  · refine hostP_congr C w _ x l (fun cls ex => ?_) fun _ _ _ _ _ => rfl
    have : l.length ≠ i := fun hl => e ⟨⟨cls, ex⟩, hl⟩
    simp only [Plants.putS, update_of_ne this]
theorem hostP_drawS (w : Plants) (i : ℕ) (hw : w.1 i = Option.none) (cls : Moulin.Proof.Class) (l : List KeyState) (hl : l.length = i)
    (hk : i < C.keys) : hostP C w (.key cls) l = sample keyLaw >>= fun v => hostP C (w.putS i v) (.key cls) l := by
  subst hl
  simp only [hostP, answerP, if_pos hk, Plants.putS, update_self, hw, Option.elim]
  rfl
theorem hostP_putO (w : Plants) (i : ℕ) (v : Omega) (x : Call) (l : List KeyState) (h : ¬ DrawsO i x l) :
    hostP C (w.putO i v) x l = hostP C w x l := by
  refine hostP_congr C w _ x l (fun _ _ => rfl) fun κ y k ex hk => ?_
  by_cases e : κ = i
  · subst e
    simp only [Plants.putO, update_self]
    refine stepP_omega C _ _ _ y k fun ⟨ey, r, hr, hω⟩ => h ⟨by rw [ex, ey], k, hk, r, hr, hω⟩
  · simp only [Plants.putO, update_of_ne e]
theorem hostP_drawO (w : Plants) (i : ℕ) (hw : w.2.1 i = Option.none) (x : Call) (l : List KeyState) (h : DrawsO i x l) :
    hostP C w x l = sample (unif Omega) >>= fun v => hostP C (w.putO i v) x l := by
  obtain ⟨rfl, k, hk, r, hr, hω⟩ := h
  rw [Option.mem_def] at hk
  simp only [hostP, answerP, IdealSigner.answer, hk, Plants.putO, update_self, hw,
    stepP_drawO C _ k ⟨r, hr, hω⟩, _root_.map_bind]
theorem hostP_putQ (w : Plants) (i : ℕ) (v : Moulin.Proof.Quotient) (x : Call) (l : List KeyState) (h : ¬ DrawsQ i x l) :
    hostP C (w.putQ i v) x l = hostP C w x l := by
  refine hostP_congr C w _ x l (fun _ _ => rfl) fun κ y k ex hk => ?_
  by_cases e : κ = i
  · subst e
    simp only [Plants.putQ, update_self]
    refine stepP_qm C _ _ _ y k fun ⟨ey, hr, hs⟩ => h ⟨by rw [ex, ey], k, hk, hr, hs⟩
  · simp only [Plants.putQ, update_of_ne e]
theorem hostP_drawQ (w : Plants) (i : ℕ) (hw : w.2.2 i = Option.none) (x : Call) (l : List KeyState) (h : DrawsQ i x l) :
    ∃ (rho : Shared.Gauss.Key) (K : Mat → Moulin.Proof.Quotient → X (x.Reply × List KeyState)),
      hostP C w x l = (call (Ora.a rho) >>= fun A => sample (unif Moulin.Proof.Quotient) >>= K A) ∧
      ∀ v, hostP C (w.putQ i v) x l = call (Ora.a rho) >>= fun A => K A v := by
  obtain ⟨rfl, k, hk, hr, hs⟩ := h
  rw [Option.mem_def] at hk
  obtain ⟨rho, K, e1, e2⟩ := stepP_drawQ C (w.2.1 i) k hr hs
  refine ⟨rho, fun A v => (fun | some r => (some r.1, l.set i r.2) | Option.none => (Option.none, l)) <$> K A v, ?_, fun v => ?_⟩
  · simp only [hostP, answerP, IdealSigner.answer, hk, hw, e1, _root_.map_bind]
    exact congrArg _ (funext fun A => congrArg _ (funext fun v => congrArg (· <$> K A v) (funext fun o => by cases o <;> rfl)))
  · simp only [hostP, answerP, IdealSigner.answer, hk, Plants.putQ, update_self, e2 v, _root_.map_bind]
    exact congrArg _ (funext fun A => congrArg (· <$> K A v) (funext fun o => by cases o <;> rfl))
end MoulinMajority.AllKeys
