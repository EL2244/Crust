import Ml87.Glaze.Common.Tools.StatDistBind
import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `JointTest.Proof.NearTools`, cut to what is used here, with no constant changed.
/-! # Programs that lie within a distance under every host -/
noncomputable section
namespace JointTest.Proof
open Common
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {δ δ' : ℝ} {X X' X'' : Prog Q R α}

/-- The two programs lie within `δ` under every host. -/
def Within (δ : ℝ) (X X' : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, statDist (lawWith h X s) (lawWith h X' s) ≤ δ
theorem Within.refl (X : Prog Q R α) : Within 0 X X := fun _ _ _ => (statDist_self _).le
theorem Within.of_eq (e : X = X') : Within 0 X X' := e ▸ .refl X
theorem Within.mono (h : Within δ X X') (l : δ ≤ δ') : Within δ' X X' := fun _ e s => (h _ e s).trans l
theorem Within.trans (h : Within δ X X') (h' : Within δ' X' X'') : Within (δ + δ') X X'' := fun _ e s =>
  (statDist_triangle _ _ _).trans (add_le_add (h _ e s) (h' _ e s))
theorem Within.bind {K K' : α → Prog Q R β} {P : α → Prop} (h : Within δ X X') (l : Leaves P X)
    (h' : ∀ a, P a → Within δ' (K a) (K' a)) : Within (δ + δ') (X >>= K) (X' >>= K') := fun _ e s => by
  rw [lawWith_seq, lawWith_seq]
  have k := statDist_bind_le_add (lawWith e X s) (lawWith e X' s) (f := fun r => lawWith e (K r.1) r.2)
    (f' := fun r => lawWith e (K' r.1) r.2) fun r hr => h' r.1 (lawWith_leaves l s r hr) _ e r.2
  linarith [h _ e s]
theorem leaves_all (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_seq (leaves_all (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem Within.after {K K' : α → Prog Q R β} {P : α → Prop} (l : Leaves P X) (h' : ∀ a, P a → Within δ (K a) (K' a)) :
    Within δ (X >>= K) (X >>= K') := zero_add δ ▸ (Within.refl X).bind l h'
theorem Within.before (h : Within δ X X') (K : α → Prog Q R β) : Within δ (X >>= K) (X' >>= K) :=
  add_zero δ ▸ h.bind (leaves_all X) fun _ _ => .refl _
theorem Within.map (h : Within δ X X') (g : α → β) : Within δ (g <$> X) (g <$> X') := h.before fun a => .ret (g a)
theorem Within.draw (l : PMF α) {K K' : α → Prog Q R β} (h : ∀ a, Within δ (K a) (K' a)) :
    Within δ (sample l >>= K) (sample l >>= K') := .after (leaves_all _) fun a _ => h a
theorem Within.sample {l l' : PMF α} (h : statDist l l' ≤ δ) : Within δ (sample l : Prog Q R α) (sample l') :=
  fun _ _ _ => (statDist_map _ _ _).trans h
theorem Within.via (h : Within δ X X') (g : (x : Q) → Prog Q' R' (R x)) : Within δ (X.via g) (X'.via g) := fun _ e t => by
  rw [lawWith_via, lawWith_via]; exact h _ _ _
theorem Within.serve (h : Within δ X X') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Within δ (X.serve k s) (X'.serve k s) := fun _ e t => by
  have (p : Prog Q R α) : lawWith e (p.serve k s) t = (lawWith (under e k) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) :=
    ext_mean fun φ => by rw [mean_lawWith_serve, mean_map]
  rw [this, this]; exact (statDist_map _ _ _).trans (h _ _ _)
theorem Within.pr {X X' : P Prop} (h : Within δ X X') : Pr X ≤ Pr X' + δ ∧ Pr X' ≤ Pr X + δ := by
  have : |World.rom.Pr X - World.rom.Pr X'| ≤ δ :=
    (abs_apply_sub_le _ _ _).trans (statDist_bind_right _ fun s _ => (statDist_map _ _ _).trans (h _ _ s))
  rw [← World.rom_pr, ← World.rom_pr]
  exact ⟨by linarith [(abs_le.1 this).2], by linarith [(abs_le.1 this).1]⟩
theorem map_seq_eq {γ ε : Type} {g : α → γ} {g' : β → γ} (p : Prog Q R ε) {k : ε → Prog Q R α} {k' : ε → Prog Q R β}
    (h : ∀ d, g <$> k d = g' <$> k' d) : g <$> (p >>= k) = g' <$> (p >>= k') := by
  rw [map_bind, map_bind]; exact congrArg _ (funext h)
theorem map_ite_eq {γ : Type} {c c' : Prop} [Decidable c] [Decidable c'] (e : c ↔ c') {g : α → γ} {g' : β → γ} {a b : Prog Q R α}
    {a' b' : Prog Q R β} (h : g <$> a = g' <$> a') (h' : g <$> b = g' <$> b') :
    g <$> (if c then a else b) = g' <$> (if c' then a' else b') := by
  by_cases y : c
  · rwa [if_pos y, if_pos (e.1 y)]
  · rwa [if_neg y, if_neg (mt e.2 y)]
theorem Within.map_after {γ ε : Type} {g : α → γ} {g' : β → γ} {p : Prog Q R ε} {k : ε → Prog Q R α} {k' : ε → Prog Q R β}
    {P : ε → Prop} (l : Leaves P p) (h : ∀ d, P d → Within δ (g <$> k d) (g' <$> k' d)) :
    Within δ (g <$> (p >>= k)) (g' <$> (p >>= k')) := by
  rw [map_bind, map_bind]; exact .after l h
theorem Within.map_sample {γ ε : Type} {g : α → γ} {g' : β → γ} {l l' : PMF ε} {k : ε → Prog Q R α} {k' : ε → Prog Q R β}
    (h : statDist l l' ≤ δ) (e : ∀ d, g <$> k d = g' <$> k' d) :
    Within δ (g <$> (Common.sample l >>= k)) (g' <$> (Common.sample l' >>= k')) := by
  rw [map_bind, map_bind, funext e]; exact (Within.sample h).before _
/-- Two hosts whose states are tied by a map, where each step pays its distance out of a potential. -/
theorem within_serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {H' : (x : Q) → τ → Prog Q' R' (R x × τ)} (f : σ → τ)
    (Inv : σ → Prop) (Φ : σ → ℝ) (pos : ∀ s, 0 ≤ Φ s)
    (step : ∀ x s, Inv s → ∃ δ, Within δ ((fun r => (r.1, f r.2)) <$> H x s) (H' x (f s)) ∧
      Leaves (fun r => Inv r.2 ∧ δ + Φ r.2 ≤ Φ s) (H x s)) (p : Prog Q R α) (s : σ) (hs : Inv s) :
    Within (Φ s) ((fun r => (r.1, f r.2)) <$> p.serve H s) (p.serve H' (f s)) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact (Within.refl _).mono (pos s)
  | hs β l k ih => exact .draw l fun b => ih b s hs
  | hc x k ih =>
    obtain ⟨δ, w, l⟩ := step x s hs
    have one := Within.after (δ := Φ s - δ) l fun r hr => (ih r.1 r.2 hr.1).mono (by linarith [hr.2])
    have two := w.before fun r => (k r.1).serve H' r.2
    rw [bind_map_left] at two
    rw [serve_seq, serve_seq, serve_call, serve_call, map_bind]
    exact (one.trans two).mono (by linarith)
end JointTest.Proof
