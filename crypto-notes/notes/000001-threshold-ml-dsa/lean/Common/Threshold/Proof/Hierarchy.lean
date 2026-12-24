import Common.Threshold.Proof.Tools
/-! # Proof of the hierarchy of notions -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Log S)

/-! ## Implications between the conditions -/
theorem Log.Released.answered {y : τ.Mark} {c : τ.Card} {r : Request τ} (h : w.Released y c r) : w.Answered c r := ⟨y, h⟩
theorem Log.Answered.approved {c : τ.Card} {r : Request τ} (h : w.Answered c r) : w.Approved c r := by
  obtain ⟨y, i, hi, run, hs, -⟩ := h; exact ⟨i, hi, run, hs⟩
theorem Model.Enough.mono {h : Holding τ} {P P' : τ.Card → Prop} (hP : ∀ c, P c → P' c) (e : M.Enough w h P) :
    M.Enough w h P' := by
  refine le_trans e (card_le_card fun x hx => ?_)
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.imp_left (hP x)⟩
/-- In a committee that bears its corrupt parties, enough parties that meet `P` include one of them. -/
theorem Model.Enough.some (hT : ∀ c B, M.tolerates c B → #B < c.T) {h : Holding τ} {P : τ.Card → Prop}
    (fit : M.Fit w h) (e : M.Enough w h P) : ∃ c ∈ h.com.parties, P c := by
  by_contra hn
  push Not at hn
  have lt := hT _ _ fit
  have : #{c ∈ h.com.parties | P c ∨ ¬ M.Honest w h c} ≤ #{c ∈ h.com.parties | ¬ M.Honest w h c} :=
    card_le_card fun c hc => by
      rw [mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.resolve_left (hn c hc.1)⟩
  exact absurd (le_trans (show h.com.T ≤ _ from e) this) (not_le.2 lt)
/-- Fewer parties that took part excuse fewer signatures. -/
theorem Model.Trivial.mono {d d' : τ.Card → Request τ → Prop} (hd : ∀ c r, d c r → d' c r) {x : Bool} {h : Holding τ}
    {m : τ.Msg} {l : Fin 5} (t : M.Trivial w d x h m l) : M.Trivial w d' x h m l := by
  fin_cases l
  · obtain ⟨r, hr, c, hc, e⟩ := t; exact ⟨r, hr, c, hc, hd c r e⟩
  · exact Model.Enough.mono M w (fun c ⟨r, hr, e⟩ => ⟨r, hr, hd c r e⟩) t
  · obtain ⟨r, hr, e⟩ := t; exact ⟨r, hr, e.mono M w fun c => hd c r⟩
  · obtain ⟨r, hr, e, a, b⟩ := t; exact ⟨r, hr, e.mono M w fun c => hd c r, fun c hc hh he => hd c r (a c hc hh he), b⟩
  · obtain ⟨r, hr, e, a, b⟩ := t; exact ⟨r, hr, e.mono M w fun c => hd c r, fun c hc hh => hd c r (a c hc hh), b⟩
/-- The exact sets excuse fewer signatures than the inclusions. -/
theorem Model.Trivial.relax {d : τ.Card → Request τ → Prop} {h : Holding τ} {m : τ.Msg} {l : Fin 5}
    (t : M.Trivial w d true h m l) : M.Trivial w d false h m l := by
  fin_cases l
  · exact t
  · exact t
  · exact t
  · obtain ⟨r, hr, e, a, -⟩ := t; exact ⟨r, hr, e, a, fun h => absurd h (by decide)⟩
  · obtain ⟨r, hr, e, a, -⟩ := t; exact ⟨r, hr, e, a, fun h => absurd h (by decide)⟩
/-- A signature that a higher level excuses is excused at each lower level, in a committee that bears its corrupt
parties, where the step from level 4 to level 3 at the exact sets is proved only for a scheme with no tokens. -/
theorem Model.Trivial.down (hT : ∀ c B, M.tolerates c B → #B < c.T) {d : τ.Card → Request τ → Prop} {x : Bool}
    {h : Holding τ} {m : τ.Msg} (fit : M.Fit w h) : ∀ {l l' : Fin 5}, l ≤ l' → (l = 3 → l' = 4 → x = false ∨ S.NoTokens) →
    M.Trivial w d x h m l' → M.Trivial w d x h m l := by
  have t43 : (x = false ∨ S.NoTokens) → M.Trivial w d x h m 4 → M.Trivial w d x h m 3 := fun hx ⟨r, hr, e, a, b⟩ =>
    ⟨r, hr, e, fun c hc hh _ => a c hc hh, fun hxt c hh ha => by
      refine ⟨(b hxt c hh ha).1, fun _ => ?_⟩
      rcases hx with hx | hx
      · simp [hx] at hxt
      · intro y hy; simp [hx r.aux c] at hy⟩
  have t32 : M.Trivial w d x h m 3 → M.Trivial w d x h m 2 := fun ⟨r, hr, e, _⟩ => ⟨r, hr, e⟩
  have t42 : M.Trivial w d x h m 4 → M.Trivial w d x h m 2 := fun ⟨r, hr, e, _⟩ => ⟨r, hr, e⟩
  have t21 : M.Trivial w d x h m 2 → M.Trivial w d x h m 1 := fun ⟨r, hr, e⟩ => e.mono M w fun c e => ⟨r, hr, e⟩
  have t10 : M.Trivial w d x h m 1 → M.Trivial w d x h m 0 := fun e => by
    obtain ⟨c, hc, r, hr, e⟩ := Model.Enough.some M w hT fit e
    exact ⟨r, hr, c, hc, e⟩
  intro l l' hl hx t
  fin_cases l <;> fin_cases l' <;> simp only [Fin.le_iff_val_le_val] at hl <;>
    (first | (simp at hl; done) | exact t | exact t10 t | exact t10 (t21 t) | exact t10 (t21 (t32 t)) |
      exact t10 (t21 (t42 t)) | exact t21 t | exact t21 (t32 t) | exact t21 (t42 t) |
      exact t32 t | exact t42 t | exact t43 (hx rfl rfl) t)

/-! ## One consent and enough consents -/
/-- Above level 0 a move asks more, so a key that the claim at level 0 covers is covered above it, and its lines are part
of the lines at level 0. -/
theorem Model.Agreed.weaken (hT : ∀ c B, M.tolerates c B → #B < c.T) {h : Holding τ} {new : Committee τ}
    (fit : M.Fit w h) (a : M.Agreed w true h new) : M.Agreed w false h new := by
  obtain ⟨aux, e⟩ := a
  exact ⟨aux, Model.Enough.some M w hT fit e⟩
theorem Model.Reach.weaken (hT : ∀ c B, M.tolerates c B → #B < c.T) {h₀ : Holding τ}
    (hp : ∀ h, M.Reach w false h₀ h → M.Fit w h) {h : Holding τ} (r : M.Reach w true h₀ h) : M.Reach w false h₀ h := by
  induction r with
  | first => exact .first
  | next _ a ih => exact .next ih (Model.Agreed.weaken M w hT (hp _ ih) a)
/-- A holding that honest parties took is one to which the key was agreed to move. -/
theorem Model.Line.reach {s : Bool} {h₀ h : Holding τ} (l : M.Line w s h₀ h) : M.Reach w s h₀ h := by
  induction l with
  | first => exact .first
  | next _ a _ _ ih => exact .next ih a
theorem Model.Line.weaken (hT : ∀ c B, M.tolerates c B → #B < c.T) {h₀ : Holding τ}
    (hp : ∀ h, M.Reach w false h₀ h → M.Fit w h) {h : Holding τ} (l : M.Line w true h₀ h) : M.Line w false h₀ h := by
  induction l with
  | first => exact .first
  | next _ a hc hn ih => exact .next ih (Model.Agreed.weaken M w hT (hp _ (Model.Line.reach M w ih)) a) hc hn
theorem Model.Protects.up (hT : ∀ c B, M.tolerates c B → #B < c.T) {h₀ : Holding τ} {l l' : Fin 5} (hl : l ≤ l')
    (p : M.Protects w (strictAt l) h₀) : M.Protects w (strictAt l') h₀ := by
  by_cases h0 : l = 0
  · by_cases h0' : l' = 0
    · subst h0 h0'; exact p
    · subst h0
      have : strictAt l' = true := by simp [strictAt, h0']
      rw [this]
      exact ⟨p.1, fun h r => p.2 h (Model.Reach.weaken M w hT p.2 r)⟩
  · have hl' : l' ≠ 0 := fun e => h0 (by subst e; exact Fin.le_zero_iff.mp hl)
    have e1 : strictAt l = true := by simp [strictAt, h0]
    have e2 : strictAt l' = true := by simp [strictAt, hl']
    rw [e2]; rw [e1] at p; exact p
/-- A win at a lower level is a win at each higher level, for a protected key. -/
theorem Model.New.up (hT : ∀ c B, M.tolerates c B → #B < c.T) {d : τ.Card → Request τ → Prop} {x : Bool}
    {f : Forgery τ} {l l' : Fin 5} (hl : l ≤ l') (hx : l = 3 → l' = 4 → x = false ∨ S.NoTokens)
    (hp : M.Protects w (strictAt l) f.origin) (n : M.New w d x l f) : M.New w d x l' f := by
  intro h hh t
  by_cases h0 : l = 0
  · subst h0
    by_cases h0' : l' = 0
    · subst h0'; exact n h hh t
    · have e : strictAt l' = true := by simp [strictAt, h0']
      rw [e] at hh
      have hh' := Model.Line.weaken M w hT hp.2 hh
      exact n h hh' (Model.Trivial.down M w hT (hp.2 h (Model.Line.reach M w hh')) hl hx t)
  · have hl' : l' ≠ 0 := fun e => h0 (by subst e; exact Fin.le_zero_iff.mp hl)
    have e1 : strictAt l = true := by simp [strictAt, h0]
    have e2 : strictAt l' = true := by simp [strictAt, hl']
    rw [e2] at hh
    rw [e1] at hp
    exact n h (by rw [e1]; exact hh)
      (Model.Trivial.down M w hT (hp.2 h (Model.Line.reach M w hh)) hl hx t)
theorem Model.New.mono {d d' : τ.Card → Request τ → Prop} (hd : ∀ c r, d c r → d' c r) {x : Bool} {l : Fin 5}
    {f : Forgery τ} (n : M.New w d' x l f) : M.New w d x l f := fun h hh t => n h hh (t.mono M w hd)
theorem Model.New.tighten {d : τ.Card → Request τ → Prop} {l : Fin 5} {f : Forgery τ} (n : M.New w d false l f) :
    M.New w d true l f := fun h hh t => n h hh t.relax
end Common.Threshold

/-! ## From conditions to chances -/

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S)

theorem Model.game_le {C : Finset τ.Id} {win win' : Goal S α} (h : ∀ a g, (win a g).Le (win' a g))
    (A : Adversary S α) : (M.game C win A).Le (M.game C win' A) := Prog.Le.bind fun x => h x.1 x.2
theorem Model.game_map {C : Finset τ.Id} (j : α → β) (win : Goal S β) (A : Adversary S α) :
    M.game C win (fun x => j <$> A x) = M.game C (fun a g => win (j a) g) A := by
  simp only [Model.game, Model.play, Prog.bind_eq, Prog.bind_assoc]
  congr 1; funext x
  obtain ⟨pub, state, shared⟩ := x
  simp only [Prog.map_eq, Prog.serve_bind, Prog.bind_assoc]
  rfl
theorem Model.forged_le {l l' : Fin 5} {P P' : Log S → Forgery τ → Prop}
    (hP : ∀ w f, M.Protects w (strictAt l) f.origin → P w f → M.Protects w (strictAt l') f.origin ∧ P' w f)
    (f : Forgery τ) (g : Config S) : (M.forged l P f g).Le (M.forged l' P' f g) := by
  simp only [Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨hv, hp⟩, h⟩ => ⟨⟨hv, (hP _ _ hp h).1⟩, (hP _ _ hp h).2⟩
theorem Model.unreleased_le_strong (K : Marking S) (l : Fin 5) (f : Forgery τ) (g : Config S) :
    (M.unreleased l f g).Le (M.strong K l (f, f.sig) g) := by
  simp only [Model.unreleased, Model.forged, Model.strong, Prog.bind_eq, Prog.pure_eq]
  exact Prog.Le.bind fun ok => Prog.Le.ret_bind fun y => Prog.Le.ret_bind fun _ => Prog.Le.ret_bind fun _ =>
    Prog.Le.ret fun ⟨h1, h2⟩ => ⟨h1, .inl (h2 y)⟩
/-- A condition that implies another, for protected keys, gives a smaller chance. -/
theorem Model.adv_forged_le (E : Env O RO) (C : Finset τ.Id) (A : Adversary S (Forgery τ)) {l l' : Fin 5}
    {P P' : Log S → Forgery τ → Prop}
    (hP : ∀ w f, M.Protects w (strictAt l) f.origin → P w f → M.Protects w (strictAt l') f.origin ∧ P' w f) :
    M.adv E C (M.forged l P) A ≤ M.adv E C (M.forged l' P') A :=
  Prog.Le.pr E (M.game_le (fun f g => M.forged_le hP f g) A)

theorem Proof.hierarchy : Hierarchy := by
  intro τ O RO S M E C A K hT
  refine ⟨fun l l' hl => ?_, fun l l' hl hx => ⟨?_, ?_⟩, fun l => ⟨?_, ?_, ?_⟩⟩
  · exact M.adv_forged_le E C A fun w f hp n =>
      ⟨Model.Protects.up M w hT hl hp, Model.New.up M w hT hl (fun _ _ => .inl rfl) hp n⟩
  · exact M.adv_forged_le E C A fun w f hp n =>
      ⟨Model.Protects.up M w hT hl hp, Model.New.up M w hT hl (fun a b => .inr (hx a b)) hp n⟩
  · exact M.adv_forged_le E C A fun w f hp n =>
      ⟨Model.Protects.up M w hT hl hp, fun y => Model.New.up M w hT hl (fun a b => .inr (hx a b)) hp (n y)⟩
  · exact M.adv_forged_le E C A fun w f hp n =>
      ⟨hp, (Model.New.mono M w (fun c r e => Log.Answered.approved w e) n).tighten⟩
  · exact M.adv_forged_le E C A fun w f hp n => ⟨hp, fun y => Model.New.mono M w (fun c r e => Log.Released.answered w e) n⟩
  · unfold Model.adv; rw [Model.game_map]
    exact Prog.Le.pr E (M.game_le (fun f g => M.unreleased_le_strong K l f g) A)
end Common.Threshold
