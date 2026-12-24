import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Advance
import Ml87.Glaze.Common.Tools.Coupled
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealLink`, cut to what is used here, with no constant changed.
/-! # Programs whose results are coupled under every host -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

def Link (P : α → β → Prop) (p : Prog Q R α) (p' : Prog Q R β) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ),
  Coupled (fun r r' => P r.1 r'.1 ∧ r.2 = r'.2) 1 0 (lawWith h p s) (lawWith h p' s)
namespace Link
variable {P : α → β → Prop} {P' : γ → δ → Prop} {p q : Prog Q R α} {p' q' : Prog Q R β}
theorem pure {a : α} {b : β} (h : P a b) : Link P (pure a : Prog Q R α) (pure b) := fun _ _ _ => .pure ⟨h, rfl⟩
theorem bind {f : α → Prog Q R γ} {f' : β → Prog Q R δ} (h : Link P p p') (hf : ∀ a b, P a b → Link P' (f a) (f' b)) :
    Link P' (p >>= f) (p' >>= f') := fun σ g s => by
  rw [lawWith_seq, lawWith_seq]
  simpa using (h σ g s).bind (k₂ := 1) (ε₂ := 0) fun a b r => r.2 ▸ hf a.1 b.1 r.1 σ g a.2
theorem refl (p : Prog Q R α) : Link Eq p p := fun _ _ _ => (Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl⟩) le_rfl le_rfl
theorem right (p : Prog Q R α) {f : α → Prog Q R γ} {f' : α → Prog Q R δ} (hf : ∀ a, Link P' (f a) (f' a)) :
    Link P' (p >>= f) (p >>= f') := (refl p).bind fun _ _ e => e ▸ hf _
theorem mono {P₂ : α → β → Prop} (h : Link P p p') (i : ∀ a b, P a b → P₂ a b) : Link P₂ p p' := fun σ g s =>
  (h σ g s).mono (fun _ _ r => ⟨i _ _ r.1, r.2⟩) le_rfl le_rfl
theorem map {f : α → γ} {f' : β → δ} (h : Link (fun a b => P' (f a) (f' b)) p p') : Link P' (f <$> p) (f' <$> p') :=
  h.bind fun _ _ r => .pure r
theorem same (h : Link P p p') (e : q.Same p) (e' : q'.Same p') : Link P q q' := fun σ g s => by
  rw [e, e']; exact h σ g s
theorem draw_left (l : PMF γ) {f : γ → Prog Q R α} (h : ∀ a, Link P (f a) p') : Link P (.draw l f) p' := fun σ g s F F' h1 h2 => by
  show mean (l.bind _) F ≤ _
  rw [mean_bind]
  exact mean_le _ fun a _ => h a σ g s F F' h1 h2
theorem serve (h : Link P p p') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Link (fun r r' => P r.1 r'.1 ∧ r.2 = r'.2) (p.serve k s) (p'.serve k s) := fun τ g t F F' h1 h2 => by
  rw [mean_lawWith_serve, mean_lawWith_serve]
  exact h _ (under g k) (s, t) _ _ (fun _ => h1 _) fun a b r => h2 _ _ ⟨⟨r.1, congrArg Prod.fst r.2⟩, congrArg Prod.snd r.2⟩
/-- Two hosts that are linked call by call. -/
theorem run {I : σ → τ → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (h : ∀ x s t, I s t → Link (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (k x s) (k' x t)) (p : Prog Q R α) {s t} (i : I s t) :
    Link (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (p.serve k s) (p.serve k' t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l f ih => exact right (sample l) fun a => ih a i
  | ask x f ih => exact (h x s t i).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, r⟩ => ih a r
theorem pr {p p' : Prog Q R Prop} (h : Link Eq p p') (E : Env Q R) : E.Pr p ≤ E.Pr p' := by
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun s _ => ?_)
  simpa using h _ E.answer s (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => r.1 ▸ le_rfl
end Link

variable {G : Setup} {F : Face G} {old new : Prop} {Z : Stage → α → α → Prop} {u : Stage}
/-- The first run ends with a spare coin, which is the toss that the second run sends. -/
def Meets (old new : Prop) (Z : Stage → α → α → Prop) (u : Stage) :
    (α ⊕ Sent G × (Got G → PartyProg G α)) × Coins G → α ⊕ Sent G × (Got G → PartyProg G α) → Prop
  | (.inl a, _), .inl b => Z u a b
  | (.inr (m', f'), c), .inr (m, f) => m'.body = m.body ∧ m'.echo = m.echo ∧ m'.dealing = m.dealing ∧ u.Ok m.echo ∧
      (old ∧ Opens m.echo → m.coin = some c) ∧ ∀ r' r, Hears old new m.echo r' r → Twin old new Z (u.next m.echo) (f' r') (f r)
  | _, _ => False
theorem Twin.link {p' p : PartyProg G α} (h : Twin old new Z u p' p) : Link (Meets old new Z u)
    (ofCoins (advance (F := F) false p') >>= fun r => (r, ·) <$> ofCoins (Coin.unif (Coins G))) (ofCoins (advance false p)) := by
  induction h with
  | ret q => exact .draw_left _ fun _ => .pure q
  | coin m f f' _ ih => exact .right (sample _) ih
  | draw l f f' _ ih => exact .right (call (Top.draw false l)) ih
  | send m f f' a b c => exact .draw_left _ fun _ => .pure ⟨rfl, rfl, rfl, a, fun x => absurd x b, c⟩
  | toss m f f' a c => exact .draw_left _ fun _ => .right (sample _) fun _ => .pure ⟨rfl, rfl, rfl, a, fun _ => rfl, c⟩
end MoulinUnaided.EngineWire
