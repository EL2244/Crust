import Ml87.Glaze.Centred.Proof.Plants.Tidy
-- A copy of `Glaze.Centred.Proof.Plants.FoldsTools` at the constants of ML-DSA-87.
/-! # A run that may end early beside a run of the simulator -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Q Q' Q'' O S σ τ α β α' β' ι : Type} {V : Q → Type} {V' : Q' → Type} {V'' : Q'' → Type}

/-- The left run from `s` is worth at most the right run, along the relation `L` of the results. Both share the state `o`. -/
def Le (H : (x : Q') → O → PMF (V' x × O)) (h : Host V S) (emb : σ → O → S) (p : Prog Q V α) (s : σ) (p' : Prog Q' V' β) (L : α → σ → β → Prop) : Prop :=
  ∀ o (G : α × S → ℝ≥0∞) (G' : β × O → ℝ≥0∞), (∀ a s' c o', L a s' c → G (a, emb s' o') ≤ G' (c, o')) → val h early₁ p G (emb s o) ≤ mean (lawWith H p' o) G'
namespace Le
variable {H : (x : Q') → O → PMF (V' x × O)} {h : Host V S} {emb : σ → O → S} {p : Prog Q V α} {s : σ} {p' : Prog Q' V' β} {L : α → σ → β → Prop} {L' : α' → σ → β' → Prop}
theorem pure {a c} (l : L a s c) : Le H h emb (pure a) s (pure c) L := fun o G G' e => by
  rw [val_pure, mean_lawWith_pure]; exact e _ _ _ _ l
theorem bind (l : Le H h emb p s p' L) {f : α → Prog Q V α'} {f' : β → Prog Q' V' β'} (l' : ∀ a s' c, L a s' c → Le H h emb (f a) s' (f' c) L') :
    Le H h emb (p >>= f) s (p' >>= f') L' := fun o G G' e => by
  rw [val_seq, mean_lawWith_seq]; exact l o _ _ fun a s' c o' x => l' a s' c x o' G G' e
theorem mono {L' : α → σ → β → Prop} (l : Le H h emb p s p' L) (i : ∀ a s' c, L a s' c → L' a s' c) : Le H h emb p s p' L' :=
  fun o G G' e => l o G G' fun a s' c o' x => e a s' c o' (i a s' c x)
theorem map (l : Le H h emb p s p' L) {f : α → α'} {f' : β → β'} (i : ∀ a s' c, L a s' c → L' (f a) s' (f' c)) : Le H h emb (f <$> p) s (f' <$> p') L' :=
  l.bind (f := fun a => Pure.pure (f a)) (f' := fun c => Pure.pure (f' c)) fun a s' c x => pure (i a s' c x)
theorem mapL {L' : α' → σ → β → Prop} {f : α → α'} (l : Le H h emb p s p' fun a => L' (f a)) : Le H h emb (f <$> p) s p' L' := by
  simpa using l.map (f' := id) (L' := L') fun _ _ _ x => x
theorem mapR {L' : α → σ → β' → Prop} {f : β → β'} (l : Le H h emb p s p' fun a s c => L' a s (f c)) : Le H h emb p s (f <$> p') L' := by
  simpa using l.map (f := id) (L' := L') fun _ _ _ x => x
/-- A step of the left run alone. -/
theorem left {f : α → Prog Q V α'} {L' : α' → σ → β → Prop} (l : Le H h emb p s (Pure.pure ()) fun a s' _ => Le H h emb (f a) s' p' L') : Le H h emb (p >>= f) s p' L' := by
  simpa using l.bind (f' := fun _ => p') fun _ _ _ x => x
theorem draw (l : PMF τ) {f : τ → Prog Q V α} {f' : τ → Prog Q' V' β} (i : ∀ a, Le H h emb (f a) s (f' a) L) : Le H h emb (sample l >>= f) s (sample l >>= f') L :=
  fun o G G' e => by
  rw [val_seq, val_sample, mean_lawWith_sample_seq]; exact mean_mono _ fun a _ => i a o G G' e
theorem sample (l : PMF τ) {L : τ → σ → τ → Prop} (i : ∀ a, L a s a) : Le H h emb (sample l) s (sample l) L := by
  simpa using draw l (f := Pure.pure) (f' := Pure.pure) fun a => pure (H := H) (h := h) (emb := emb) (i a)
theorem closed (c : Prog Empty Nil τ) {L : τ → σ → τ → Prop} (i : ∀ a, L a s a) : Le H h emb (closed c) s (closed c) L := by
  induction c with
  | ret a => exact pure (i a)
  | draw l k ih => exact draw l ih
  | ask x => exact x.elim
theorem zero (z : ∀ o G, val h early₁ p G (emb s o) = 0) : Le H h emb p s p' L := fun o G _ _ => (z o G).le.trans zero_le
theorem ite {c : Prop} [Decidable c] {q : Prog Q V α} {q' : Prog Q' V' β} (l : c → Le H h emb p s p' L) (l' : ¬ c → Le H h emb q s q' L) :
    Le H h emb (if c then p else q) s (if c then p' else q') L := by
  split
  exacts [l ‹_›, l' ‹_›]
variable {k : (x : Q'') → τ → Prog Q' V' (V'' x × τ)} {I : σ → τ → Prop} {g : τ}
theorem each {m : ℕ} {f : Fin m → Prog Q V α} {f' : Fin m → Prog Q'' V'' β} {P : Fin m → α → β → Prop}
    (l : ∀ j s g, I s g → Le H h emb (f j) s ((f' j).serve k g) fun a s' r => P j a r.1 ∧ I s' r.2) (i : I s g) :
    Le H h emb (each m f) s ((each m f').serve k g) fun a s' r => (∀ j, P j (a j) (r.1 j)) ∧ I s' r.2 := by
  induction m generalizing s g with
  | zero => exact pure ⟨fun j => j.elim0, i⟩
  | succ m ih =>
    simp only [each_succ, serve_seq, serve_pure]
    exact (l 0 s g i).bind fun a s' c x => (ih (P := fun j => P j.succ) (fun j => l j.succ) x.2).bind fun v s'' w y =>
      pure ⟨fun j => by cases j using Fin.cases <;> [exact x.1; exact y.1 _], y.2⟩
theorem across [Fintype ι] {f : ι → Prog Q V α} {f' : ι → Prog Q'' V'' β} {P : ι → α → β → Prop}
    (l : ∀ j s g, I s g → Le H h emb (f j) s ((f' j).serve k g) fun a s' r => P j a r.1 ∧ I s' r.2) (i : I s g) :
    Le H h emb (across f) s ((across f').serve k g) fun a s' r => (∀ j, P j (a j) (r.1 j)) ∧ I s' r.2 := by
  rw [Generated.across, Generated.across, serve_map]
  exact (each (fun j => l _) i).map fun a s' c x => ⟨fun j => by simpa using x.1 (Fintype.equivFin ι j), x.2⟩
/-- A loop of the left run alone. -/
theorem eachL {m : ℕ} {f : Fin m → Prog Q V α} {P : Fin m → α → Prop} {J : σ → Prop}
    (l : ∀ j s, J s → Le H h emb (f j) s (Pure.pure ()) fun a s' _ => P j a ∧ J s') (i : J s) :
    Le H h emb (Common.each m f) s (Pure.pure ()) fun a s' _ => (∀ j, P j (a j)) ∧ J s' := by
  induction m generalizing s with
  | zero => exact pure ⟨fun j => j.elim0, i⟩
  | succ m ih =>
    rw [each_succ]
    exact left ((l 0 s i).mono fun a s' _ x => left ((ih (P := fun j => P j.succ) (fun j => l j.succ) x.2).mono fun v s'' _ y =>
      pure ⟨fun j => by cases j using Fin.cases <;> [exact x.1; exact y.1 _], y.2⟩))
theorem acrossL [Fintype ι] {f : ι → Prog Q V α} {P : ι → α → Prop} {J : σ → Prop}
    (l : ∀ j s, J s → Le H h emb (f j) s (Pure.pure ()) fun a s' _ => P j a ∧ J s') (i : J s) :
    Le H h emb (Generated.across f) s (Pure.pure ()) fun a s' _ => (∀ j, P j (a j)) ∧ J s' :=
  mapL ((eachL (fun j => l _) i).mono fun a s' c x => ⟨fun j => by simpa using x.1 (Fintype.equivFin ι j), x.2⟩)
end Le
theorem val_via {h : Host V S} (f : (x : Q'') → Prog Q V (V'' x)) (g : Host V'' S) (e : ∀ x F s, val h early₁ (f x) F s = mean (g x s) (Sum.elim early₁ F))
    (p : Prog Q'' V'' α) (F) (s) : val h early₁ (p.via f) F s = val g early₁ p F s := by
  induction p generalizing s with
  | ret a => exact (val_ret _).trans (val_ret _).symm
  | draw l k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x k ih =>
    refine (val_seq (f x) fun r => (k r).via f).trans ?_
    rw [e, val_ask]; exact congrArg _ (congrArg _ (funext fun r => ih r.1 r.2))

end Glaze.Game.Generated.Plants.Folding
