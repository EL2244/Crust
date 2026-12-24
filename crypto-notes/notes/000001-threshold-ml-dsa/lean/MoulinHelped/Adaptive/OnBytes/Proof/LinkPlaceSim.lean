-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceSim`.
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.LawVia
import Shared.Games.Base.Mean
import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β β' γ γ' ι : Type}

abbrev Fixed := (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z
abbrev Tri (G : Setup) := HiddenStore G × HiddenStore G × PMF (Tabs G)
variable (k : Kit G) (g : Fixed) (x : Vault G)
def rl (p : Low G β) (σ : Stand G × HiddenStore G × Log) (F : β × Stand G × HiddenStore G × Log → ℝ≥0∞) : ℝ≥0∞ :=
  avg (fixed g (p.serve (low k) σ)) F
def rr (p : Low G β) (σ : Stand G × HiddenStore G × Tabs G) (F : β × Stand G × HiddenStore G × Tabs G → ℝ≥0∞) : ℝ≥0∞ :=
  avg (fixed g (p.serve (filled k x) σ)) F
theorem rl_bind (p : Low G β) (f : β → Low G γ) (σ F) : rl k g (p >>= f) σ F = rl k g p σ fun r => rl k g (f r.1) r.2 F := by
  unfold rl; rw [show p >>= f = p.bind f from rfl, Law.serve_bind]; exact (congrArg (avg · F) (fixed_bind ..)).trans (avg_bind' ..)
theorem rr_bind (p : Low G β) (f : β → Low G γ) (σ F) : rr k g x (p >>= f) σ F = rr k g x p σ fun r => rr k g x (f r.1) r.2 F := by
  unfold rr; rw [show p >>= f = p.bind f from rfl, Law.serve_bind]; exact (congrArg (avg · F) (fixed_bind ..)).trans (avg_bind' ..)
theorem rl_pure (b : β) (σ F) : rl k g (pure b) σ F = F (b, σ) := avg_pure ..
theorem rr_pure (b : β) (σ F) : rr k g x (pure b) σ F = F (b, σ) := avg_pure ..
theorem rr_sample (q : PMF β) (σ F) : rr k g x (sample q) σ F = avg q fun b => F (b, σ) :=
  (avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))
def gc : (c : Cell) → c.Ans := fun c => g (.inr c)
def go : (c : Ora) → c.Ans := fun c => g (.inl c)
theorem fixed_onCell (p : Sh β) : fixed g (onCell p) = fixed (gc g) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact ih _
theorem fixed_onOra (p : X β) : fixed g (onOra p) = fixed (go g) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact ih _
theorem serve_one {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (y : Q) (s : σ) :
    (Prog.ask y .ret).serve h s = h y s := (congrArg _ (funext fun _ => rfl)).trans (bind_pure (h y s))
theorem rl_safely (y : SecretCall G) (σ F) : rl k g (safely y) σ F =
    avg (fixed (gc g) (plain k σ.2.1 y)) fun r => F (r.1, σ.1, r.2, σ.2.2.note k σ.2.1 y r.1) := by
  unfold rl safely; rw [serve_one]; simp only [low, noted, fixed_map, fixed_onCell, avg_map]
theorem rr_safely (y : SecretCall G) (σ F) : rr k g x (safely y) σ F =
    avg (fixed (gc g) (σ.2.1.answer k y)) fun r => F (r.1, σ.1, r.2, σ.2.2) := by
  unfold rr safely; rw [serve_one]; simp only [filled, fixed_map, fixed_onCell, avg_map]
theorem rl_bare (y : StepCall G) (σ F) : rl k g (bare y) σ F = avg (fixed (go g) (y.answer σ.1)) fun r => F (r.1, r.2, σ.2) := by
  unfold rl bare; rw [serve_one]; simp only [low, fixed_map, fixed_onOra, avg_map]

def Sim (p : Low G β) (p' : Low G β') (P : Tri G → Prop) (Q : β → β' → Tri G → Prop) : Prop :=
  ∀ z lg t, P t → ∀ (F : β × Stand G × HiddenStore G × Log → ℝ≥0∞) (F' : β' × Stand G × HiddenStore G × Tabs G → ℝ≥0∞),
    (∀ b b' t₁ lg₁, Q b b' t₁ → F (b, z, t₁.1, lg₁) ≤ avg t₁.2.2 fun T => F' (b', z, t₁.2.1, T)) →
    rl k g p (z, t.1, lg) F ≤ avg t.2.2 fun T => rr k g x p' (z, t.2.1, T) F'
variable {k g x}
theorem Sim.pure {b : β} {b' : β'} {P Q} (h : ∀ t, P t → Q b b' t) : Sim k g x (Pure.pure b) (Pure.pure b') P Q := fun z lg t p F F' c => by
  simp only [rl_pure, rr_pure]; exact c _ _ _ _ (h t p)
theorem Sim.mono {p : Low G β} {p' : Low G β'} {P P' Q Q'} (h : Sim k g x p p' P Q) (hp : ∀ t, P' t → P t)
    (hq : ∀ b b' t, Q b b' t → Q' b b' t) : Sim k g x p p' P' Q' :=
  fun z lg t e F F' c => h z lg t (hp t e) F F' fun b b' t₁ lg₁ q => c b b' t₁ lg₁ (hq _ _ _ q)
theorem Sim.of {p : Low G β} {p' : Low G β'} {P Q} (h : ∀ t₀, P t₀ → Sim k g x p p' (· = t₀) Q) : Sim k g x p p' P Q :=
  fun z lg t e => h t e z lg t rfl
theorem Sim.bind {p : Low G β} {p' : Low G β'} {f : β → Low G γ} {f' : β' → Low G γ'} {P Q Q'} (h : Sim k g x p p' P Q)
    (h' : ∀ b b', Sim k g x (f b) (f' b') (Q b b') Q') : Sim k g x (p >>= f) (p' >>= f') P Q' := fun z lg t e F F' c => by
  simp only [rl_bind, rr_bind]
  exact h z lg t e _ _ fun b b' t₁ lg₁ q => h' b b' z lg₁ t₁ q F F' c
theorem Sim.left {p : Low G β} {f : β → Low G γ} {p' : Low G γ'} {P Q Q'} (h : Sim k g x p (Pure.pure ()) P Q)
    (h' : ∀ b, Sim k g x (f b) p' (Q b ()) Q') : Sim k g x (p >>= f) p' P Q' := by
  simpa only [pure_bind] using h.bind (f' := fun _ => p') fun b _ => h' b
theorem Sim.map {p : Low G β} {p' : Low G β'} {f : β → γ} {f' : β' → γ'} {P} {Q : γ → γ' → Tri G → Prop}
    (h : Sim k g x p p' P fun b b' => Q (f b) (f' b')) : Sim k g x (f <$> p) (f' <$> p') P Q :=
  h.bind fun _ _ => .pure fun _ q => q
theorem Sim.mapM {f : ι → Low G β} {f' : ι → Low G β'} (L : List ι) (J : List (ι × β × β') → Tri G → Prop)
    (h : ∀ done i rest, done.map (·.1) ++ i :: rest = L → Sim k g x (f i) (f' i) (J done) fun b b' => J (done ++ [(i, b, b')])) :
    Sim k g x (L.mapM f) (L.mapM f') (J []) fun l l' t => ∃ d, d.map (·.1) = L ∧ l = d.map (·.2.1) ∧ l' = d.map (·.2.2) ∧ J d t := by
  suffices u : ∀ (rest : List ι) (done : List (ι × β × β')), done.map (·.1) ++ rest = L → Sim k g x (rest.mapM f) (rest.mapM f') (J done)
      fun l l' t => ∃ d, d.map (·.1) = rest ∧ l = d.map (·.2.1) ∧ l' = d.map (·.2.2) ∧ J (done ++ d) t by simpa using u L [] rfl
  intro rest
  induction rest with
  | nil => exact fun done _ => .pure fun t j => ⟨[], rfl, rfl, rfl, by simpa using j⟩
  | cons i rest ih =>
    intro done e
    simp only [List.mapM_cons]
    refine (h done i rest e).bind fun b b' => (ih (done ++ [(i, b, b')]) (by simpa using e)).bind fun l l' => .pure ?_
    rintro t ⟨d, rfl, rfl, rfl, j⟩
    exact ⟨(i, b, b') :: d, rfl, rfl, rfl, by simpa using j⟩
theorem Sim.atom {y y' : SecretCall G} {P} {Q : y.Reply → y'.Reply → Tri G → Prop}
    (h : ∀ t, P t → ∀ (F : y.Reply × HiddenStore G → ℝ≥0∞) (F' : y'.Reply × HiddenStore G → Tabs G → ℝ≥0∞),
      (∀ b b' t₁, Q b b' t₁ → F (b, t₁.1) ≤ avg t₁.2.2 (F' (b', t₁.2.1))) →
      avg (fixed (gc g) (plain k t.1 y)) F ≤ avg t.2.2 fun T => avg (fixed (gc g) (t.2.1.answer k y')) (F' · T)) :
    Sim k g x (safely y) (safely y') P Q := fun z lg t e F F' c => by
  simp only [rl_safely, rr_safely]
  exact h t e _ (fun r T => F' (r.1, z, r.2, T)) fun b b' t₁ q => c b b' t₁ _ q
theorem Sim.lone {y : SecretCall G} {q : PMF β'} {P} {Q : y.Reply → β' → Tri G → Prop}
    (h : ∀ t, P t → ∀ (F : y.Reply × HiddenStore G → ℝ≥0∞) (F' : β' × HiddenStore G → Tabs G → ℝ≥0∞),
      (∀ b b' t₁, Q b b' t₁ → F (b, t₁.1) ≤ avg t₁.2.2 (F' (b', t₁.2.1))) →
      avg (fixed (gc g) (plain k t.1 y)) F ≤ avg t.2.2 fun T => avg q fun b => F' (b, t.2.1) T) :
    Sim k g x (safely y) (sample q) P Q := fun z lg t e F F' c => by
  simp only [rl_safely, rr_sample]
  exact h t e _ (fun r T => F' (r.1, z, r.2, T)) fun b b' t₁ q => c b b' t₁ _ q
theorem Sim.unsample {p : Low G β} {b' : β'} {P Q} (h : Sim k g x p (sample (.pure b')) P Q) : Sim k g x p (Pure.pure b') P Q :=
  fun z lg t e F F' c => by simpa only [rr_sample, rr_pure, avg_pure] using h z lg t e F F' c
end MoulinHelped.Adaptive.OnBytes.Linking.Place
