import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.FollowsTools` at the constants of ML-DSA-87.
/-! # A program under a plain host beside a program whose run may end early -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Function Classical
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Q Q' α β α' β' σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}

/-- Each test of the first run that is zero on `Z` lies below each test of the second that dominates it along `L`. -/
def Pairs (g : (x : Q) → σ → PMF (R x × σ)) (h : Host R' τ) (p : Prog Q R α) (s : σ) (p' : Prog Q' R' β) (t : τ) (L : α × σ → β × τ → Prop)
    (Z : α × σ → Prop := fun _ => False) : Prop := ∀ (G : α × σ → ℝ≥0∞) (G' : β × τ → ℝ≥0∞), (∀ r, G r ≤ 1) → (∀ r, Z r → G r = 0) →
  (∀ r r', L r r' → G r ≤ G' r') → mean (lawWith g p s) G ≤ val h early₁ p' G' t
namespace Pairs
variable {g : (x : Q) → σ → PMF (R x × σ)} {h : Host R' τ} {p : Prog Q R α} {s : σ} {p' : Prog Q' R' β} {t : τ} {L : α × σ → β × τ → Prop} {Z : α × σ → Prop}
  {L' : α' × σ → β' × τ → Prop} {Z' : α' × σ → Prop}
theorem pure {a b} (e : L (a, s) (b, t)) : Pairs g h (pure a) s (pure b) t L Z := fun _ _ _ _ le => by
  rw [mean_lawWith_pure, val_pure]; exact le _ _ e
theorem bind (a : Pairs g h p s p' t L) {f : α → Prog Q R α'} {f' : β → Prog Q' R' β'} (b : ∀ r r', L r r' → Pairs g h (f r.1) r.2 (f' r'.1) r'.2 L' Z') :
    Pairs g h (p >>= f) s (p' >>= f') t L' Z' := fun G G' one z le => by
  rw [mean_lawWith_seq, val_seq]
  exact a _ _ (fun _ => mean_le_one _ one) (fun _ => False.elim) fun r r' l => b r r' l G G' one z le
theorem map (a : Pairs g h p s p' t L Z) {f : α → α'} {f' : β → β'} (b : ∀ r r', L r r' → L' (f r.1, r.2) (f' r'.1, r'.2))
    (c : ∀ r, Z r → Z' (f r.1, r.2) := by exact fun _ => False.elim) : Pairs g h (f <$> p) s (f' <$> p') t L' Z' := fun G G' one z le => by
  rw [mean_lawWith_map, val_map]
  exact a _ _ (fun _ => one _) (fun r e => z _ (c r e)) fun r r' l => le _ _ (b r r' l)
theorem mono (a : Pairs g h p s p' t L Z) {L₁ : α × σ → β × τ → Prop} {Z₁} (b : ∀ r r', L r r' → L₁ r r') (c : ∀ r, Z r → Z₁ r := by exact fun _ => False.elim) :
    Pairs g h p s p' t L₁ Z₁ := fun G G' one z le => a G G' one (fun r e => z r (c r e)) fun r r' l => le _ _ (b r r' l)
theorem right (a : Pairs g h p s p' t L Z) {f : β → β'} {L₁ : α × σ → β' × τ → Prop} (b : ∀ r r', L r r' → L₁ r (f r'.1, r'.2)) :
    Pairs g h p s (f <$> p') t L₁ Z := id_map p ▸ a.map b fun _ e => e
theorem sample (l : PMF α) {L : α × σ → α × τ → Prop} (e : ∀ a, L (a, s) (a, t)) : Pairs g h (sample l) s (sample l) t L Z := fun _ _ _ _ le => by
  rw [mean_lawWith_sample, val_sample]; exact mean_mono _ fun a _ => le _ _ (e a)
theorem closed (c : Prog Empty Nil α) {L : α × σ → α × τ → Prop} (e : ∀ a, L (a, s) (a, t)) : Pairs g h (closed c) s (closed c) t L Z := by
  induction c with
  | ret a => exact pure (e a)
  | draw l k ih => exact (sample l (L := fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩ => ih a
  | ask x k ih => exact x.elim
/-- A part on the left alone. -/
theorem alone {b} (e : Leaves (fun a => ∀ s', L (a, s') (b, t)) p) : Pairs g h p s (Pure.pure b) t L Z := fun _ _ _ _ le => by
  rw [val_pure]; exact mean_le _ fun r hr => le _ _ (lawWith_leaves e _ r hr _)
theorem draw (l : PMF ι) {f : ι → Prog Q R α} {f' : ι → Prog Q' R' β} (e : ∀ a, Pairs g h (f a) s (f' a) t L Z) :
    Pairs g h (Common.sample l >>= f) s (Common.sample l >>= f') t L Z :=
  (sample l (L := fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩ => e a
theorem shut (c : Prog Empty Nil ι) {f : ι → Prog Q R α} {f' : ι → Prog Q' R' β} (e : ∀ a, Pairs g h (f a) s (f' a) t L Z) :
    Pairs g h (Gyre.Links.closed c >>= f) s (Gyre.Links.closed c >>= f') t L Z :=
  (closed c (L := fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩ => e a
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {q : Prog Q R α} {q' : Prog Q' R' β} (e : c ↔ c') (a : c → Pairs g h p s p' t L Z) (b : ¬ c → Pairs g h q s q' t L Z) :
    Pairs g h (if c then p else q) s (if c' then p' else q') t L Z := by
  by_cases k : c
  · rw [if_pos k, if_pos (e.1 k)]; exact a k
  · rw [if_neg k, if_neg (mt e.2 k)]; exact b k
/-- Loops, where each pass keeps `I`, moves along `le` and gives a fact that later states keep. -/
theorem each {I : σ → τ → Prop} {le : τ → τ → Prop} (refl : ∀ t, le t t) (trans : ∀ {a b c}, le a b → le b c → le a c) {n : ℕ} {f : Fin n → Prog Q R α}
    {f' : Fin n → Prog Q' R' β} {q : Fin n → α → β → τ → Prop} (stay : ∀ l a b t t', q l a b t → le t t' → q l a b t')
    (one : ∀ l s' t', I s' t' → le t t' → Pairs g h (f l) s' (f' l) t' fun r r' => q l r.1 r'.1 r'.2 ∧ I r.2 r'.2 ∧ le t' r'.2) (i : I s t) :
    Pairs g h (each n f) s (each n f') t fun r r' => (∀ l, q l (r.1 l) (r'.1 l) r'.2) ∧ I r.2 r'.2 ∧ le t r'.2 := by
  induction n generalizing s t with
  | zero => exact pure ⟨fun l => l.elim0, i, refl _⟩
  | succ n ih =>
    refine (one 0 s t i (refl _)).bind fun r r' ⟨a, b, c⟩ => (ih (fun l => stay l.succ) (fun l s' t' i' e => one l.succ s' t' i' (trans c e)) b).bind
      fun v v' ⟨d, e, k⟩ => pure ⟨fun l => ?_, e, trans c k⟩
    cases l using Fin.cases
    exacts [stay _ _ _ _ _ a k, d _]
theorem across [Fintype ι] {I : σ → τ → Prop} {le : τ → τ → Prop} (refl : ∀ t, le t t) (trans : ∀ {a b c}, le a b → le b c → le a c) {f : ι → Prog Q R α}
    {f' : ι → Prog Q' R' α} (one : ∀ l s' t', I s' t' → le t t' → Pairs g h (f l) s' (f' l) t' fun r r' => r.1 = r'.1 ∧ I r.2 r'.2 ∧ le t' r'.2) (i : I s t) :
    Pairs g h (across f) s (across f') t fun r r' => r.1 = r'.1 ∧ I r.2 r'.2 ∧ le t r'.2 :=
  (each refl trans (q := fun _ a b _ => a = b) (fun _ _ _ _ _ e _ => e) (fun _ => one _) i).map fun _ _ ⟨a, b⟩ => ⟨by rw [funext a], b⟩
/-- One program under two hosts whose answers pair. -/
theorem serve {Q₀ σ₀ τ₀ : Type} {R₀ : Q₀ → Type} {k : (x : Q₀) → σ₀ → Prog Q R (R₀ x × σ₀)} {k' : (x : Q₀) → τ₀ → Prog Q' R' (R₀ x × τ₀)}
    {I : σ₀ → σ → τ₀ → τ → Prop} (one : ∀ x a s b t, I a s b t → Pairs g h (k x a) s (k' x b) t fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2)
    (c : Prog Q₀ R₀ α) {a b} (i : I a s b t) : Pairs g h (c.serve k a) s (c.serve k' b) t fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2 := by
  induction c generalizing a s b t with
  | ret x => exact pure ⟨rfl, i⟩
  | draw l f ih => exact (sample l (L := fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩ => ih a i
  | ask x f ih => exact (one x a s b t i).bind fun ⟨⟨y, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, j⟩ => ih y j
theorem via {Q₀ : Type} {R₀ : Q₀ → Type} {k : (x : Q₀) → Prog Q R (R₀ x)} {k' : (x : Q₀) → Prog Q' R' (R₀ x)} {I : σ → τ → Prop}
    (one : ∀ x s t, I s t → Pairs g h (k x) s (k' x) t fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (c : Prog Q₀ R₀ α) (i : I s t) :
    Pairs g h (c.via k) s (c.via k') t fun r r' => r.1 = r'.1 ∧ I r.2 r'.2 := by
  induction c generalizing s t with
  | ret x => exact pure ⟨rfl, i⟩
  | draw l f ih => exact (sample l (L := fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩ => ih a i
  | ask x f ih => exact (one x s t i).bind fun ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, j⟩ => ih y j
theorem eachServe {Q₀ σ₀ τ₀ : Type} {R₀ : Q₀ → Type} {k : (x : Q₀) → σ₀ → Prog Q R (R₀ x × σ₀)} {k' : (x : Q₀) → τ₀ → Prog Q' R' (R₀ x × τ₀)}
    {I : σ₀ → σ → τ₀ → τ → Prop} {n : ℕ} {f f' : Fin n → Prog Q₀ R₀ α} (one : ∀ l a s b t, I a s b t →
      Pairs g h ((f l).serve k a) s ((f' l).serve k' b) t fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2) {a b} (i : I a s b t) :
    Pairs g h ((Common.each n f).serve k a) s ((Common.each n f').serve k' b) t fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2 := by
  induction n generalizing a s b t with
  | zero => exact pure ⟨rfl, i⟩
  | succ n ih =>
    simp only [each_succ, serve_seq]
    exact (one 0 a s b t i).bind fun _ _ ⟨e, j⟩ => (ih (fun l => one l.succ) j).bind fun _ _ ⟨e', j'⟩ => pure ⟨by rw [e, e'], j'⟩
end Pairs
/-- A whole run, where the states of `Lost` are worth nothing. -/
theorem whole {Q₀ σ₀ τ₀ : Type} {R₀ : Q₀ → Type} {g : (x : Q) → σ → PMF (R x × σ)} {h : Host R' τ} {k : (x : Q₀) → σ₀ → Prog Q R (R₀ x × σ₀)}
    {k' : (x : Q₀) → τ₀ → Prog Q' R' (R₀ x × τ₀)} {I : σ₀ → σ → τ₀ → τ → Prop} {Lost : σ₀ → Prop} (keep : ∀ x a, Lost a → Leaves (fun r => Lost r.2) (k x a))
    (one : ∀ x a s b t, I a s b t → Pairs g h (k x a) s (k' x b) t (fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2) fun r => Lost r.1.2)
    (c : Prog Q₀ R₀ α) {a s b t} (i : I a s b t) :
    Pairs g h (c.serve k a) s (c.serve k' b) t (fun r r' => r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2) fun r => Lost r.1.2 := by
  have stays (c : Prog Q₀ R₀ α) a (l : Lost a) : Leaves (fun r => Lost r.2) (c.serve k a) := by
    induction c generalizing a with
    | ret x => exact l
    | draw p f ih => exact fun y => ih y a l
    | ask x f ih =>
      have := keep x a l
      show Leaves _ (k x a >>= _)
      generalize k x a = q at this
      induction q with
      | ret y => exact ih y.1 y.2 this
      | draw p f' ih' => exact fun y => ih' y (this y)
      | ask y f' ih' => exact fun y => ih' y (this y)
  induction c generalizing a s b t with
  | ret x => exact .pure ⟨rfl, i⟩
  | draw l f ih => exact (Pairs.sample l (L := fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl⟩ => ih a i
  | ask x f ih =>
    intro G G' le z d
    refine (mean_lawWith_seq ..).trans_le (le_trans ?_ (val_seq ..).ge)
    refine one x a s b t i _ _ (fun _ => mean_le_one _ le) (fun r l => le_antisymm (mean_le _ fun y hy => (z _ (lawWith_leaves (stays _ _ l) _ y hy)).le) zero_le) ?_
    rintro ⟨⟨y, a'⟩, s'⟩ ⟨⟨_, b'⟩, t'⟩ ⟨rfl, j⟩
    exact ih y j G G' le z d

end Glaze.Game.Generated.Plants.Follow
