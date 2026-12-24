import Ogive.Proof.Three.BaseOnly
import Common.Tools.Law
/-! # An order between laws along a relation -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop
open scoped ENNReal
variable {α β γ δ σ τ Q : Type} {R : Q → Type}

/-- Means of functions that are ordered along the relation are ordered. -/
def Le (μ : PMF α) (ν : PMF β) (r : α → β → Prop) : Prop := ∀ F G : _ → ℝ≥0∞, (∀ a b, r a b → F a ≤ G b) → avg μ F ≤ avg ν G
namespace Le
variable {μ : PMF α} {ν : PMF β} {r r' : α → β → Prop}
theorem pure {a : α} {b : β} (h : r a b) : Le (.pure a) (.pure b) r := fun F G e => by rw [avg_pure, avg_pure]; exact e a b h
theorem mono (h : Le μ ν r) (e : ∀ a b, r a b → r' a b) : Le μ ν r' := fun F G k => h F G fun a b x => k a b (e a b x)
theorem bind {f : α → PMF γ} {g : β → PMF δ} {s : γ → δ → Prop} (h : Le μ ν r) (k : ∀ a b, r a b → Le (f a) (g b) s) : Le (μ.bind f) (ν.bind g) s :=
  fun F G e => by rw [avg_bind, avg_bind]; exact h _ _ fun a b x => k a b x F G e
theorem same (μ : PMF α) : Le μ μ fun a b => a = b ∧ a ∈ μ.support := fun _ _ e => avg_le_avg fun a h => e a a ⟨rfl, h⟩
theorem all (h : ∀ a ∈ μ.support, ∀ b, r a b) : Le μ ν r := fun F G e => by
  refine (avg_le_avg (F' := fun _ => avg ν G) fun a ha => ?_).trans (avg_const ..).le
  exact (avg_const ν (F a)).ge.trans (avg_le_avg fun b _ => e a b (h a ha b))
theorem left {f : γ → PMF α} {ρ : PMF γ} (h : ∀ c ∈ ρ.support, Le (f c) ν r) : Le (ρ.bind f) ν r := fun F G e => by
  rw [avg_bind]; exact (avg_le_avg fun c hc => h c hc F G e).trans (avg_const ..).le
theorem right {f : γ → PMF β} {ρ : PMF γ} (h : ∀ c ∈ ρ.support, Le μ (f c) r) : Le μ (ρ.bind f) r := fun F G e => by
  rw [avg_bind]; exact (avg_const ρ _).ge.trans (avg_le_avg fun c hc => h c hc F G e)
theorem both {f : γ → PMF α} {g : γ → PMF β} (ρ : PMF γ) (h : ∀ c ∈ ρ.support, Le (f c) (g c) r) : Le (ρ.bind f) (ρ.bind g) r :=
  (same ρ).bind fun a _ x => x.1 ▸ h a x.2
theorem map {f : α → γ} {g : β → δ} {s : γ → δ → Prop} (h : Le μ ν fun a b => s (f a) (g b)) : Le (μ.map f) (ν.map g) s :=
  h.bind fun _ _ x => pure x
theorem mapLeft {f : α → γ} {s : γ → β → Prop} (h : Le μ ν fun a b => s (f a) b) : Le (μ.map f) ν s := by
  have := map (g := id) (s := s) h; rwa [PMF.map_id] at this
theorem mapRight {g : β → δ} {s : α → δ → Prop} (h : Le μ ν fun a b => s a (g b)) : Le μ (ν.map g) s := by
  have := map (f := id) (s := s) h; rwa [PMF.map_id] at this
/-- What holds on the support of the left law may be used. -/
theorem supp (h : Le μ ν r) {P : α → Prop} (s : ∀ a ∈ μ.support, P a) : Le μ ν fun a b => r a b ∧ P a := fun F G e => by
  refine (avg_le_avg (F' := fun a => if P a then F a else 0) fun a ha => by rw [if_pos (s a ha)]).trans (h _ G fun a b x => ?_)
  split_ifs with p
  exacts [e a b ⟨x, p⟩, zero_le]
end Le

/-- A simulation in which the left host has lost on dead states. -/
theorem val_le_dead {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Dead : σ → Prop) (Rel : σ → τ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (step : ∀ x s t, Rel s t → Le (h x s) (h' x t) fun y y' => Dead y.2 ∨ y.1 = y'.1 ∧ Rel y.2 y'.2)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t) (p : Prog Q R α) :
    (∀ s, Dead s → val h fin p s = 0) ∧ ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => exact ⟨fun s d => (val_ret ..).trans (lost a s d), fun s t r => by rw [val_ret, val_ret]; exact last a s t r⟩
  | draw q k ih =>
    refine ⟨fun s d => ?_, fun s t r => ?_⟩
    · rw [val_draw]; simp [(ih _).1 s d, avg]
    · rw [val_draw, val_draw]; exact avg_le_avg fun b _ => (ih b).2 s t r
  | ask x k ih =>
    refine ⟨fun s d => ?_, fun s t r => ?_⟩
    · rw [val_ask]; exact le_antisymm ((avg_le_avg fun y hy => ((ih y.1).1 y.2 (stay x s d y hy)).le).trans (avg_const ..).le) zero_le
    · rw [val_ask, val_ask]
      refine step x s t r _ _ fun y y' e => ?_
      rcases e with d | ⟨e, r'⟩
      · rw [(ih y.1).1 y.2 d]; exact zero_le
      · obtain ⟨a, s'⟩ := y; obtain ⟨a', t'⟩ := y'; cases e; exact (ih a).2 s' t' r'

/-! ## Families of cells that are read for the first time -/
variable {Z : Type} {V : Z → Type}
/-- The tables agree off S. -/
def Off (S : Z → Prop) (T T' : Tab V) : Prop := ∀ z, ¬ S z → T' z = T z
theorem Off.refl (S : Z → Prop) (T : Tab V) : Off S T T := fun _ _ => rfl
theorem Off.trans {S S' U : Z → Prop} {T T' T'' : Tab V} (h : Off S T T') (h' : Off S' T' T'') (s : ∀ z, S z → U z) (s' : ∀ z, S' z → U z) : Off U T T'' :=
  fun z n => (h' z fun x => n (s' z x)).trans (h z fun x => n (s z x))
theorem Off.update {S : Z → Prop} (T : Tab V) {z : Z} (h : S z) (v) : Off S T (Function.update T z v) :=
  fun y n => Function.update_of_ne (fun e => n (by rw [e]; exact h)) ..
/-- n programs on lazy tables against n independent laws. The i-th one reads new cells of S i alone, and C is a condition on the other cells. -/
theorem le_each (ν : (z : Z) → PMF (V z)) {n : ℕ} (f : Fin n → Prog Z V α) (q : Fin n → PMF β) (S : Fin n → Z → Prop) (C : Tab V → Prop)
    (r : Fin n → α → β → Tab V → Prop) (apart : ∀ i j z, S i z → S j z → i = j) (keepC : ∀ T T', C T → Off (fun z => ∃ i, S i z) T T' → C T')
    (keepR : ∀ i a b T T', r i a b T → (∀ z, S i z → T' z = T z) → r i a b T')
    (one : ∀ i T, C T → (∀ z, S i z → T z = none) → Le (lazyT ν (f i) T) (q i) fun y b => Off (S i) T y.2 ∧ r i y.1 b y.2)
    (T : Tab V) (hC : C T) (new : ∀ i z, S i z → T z = none) :
    Le (lazyT ν (each n f) T) (each n q) fun y b => Off (fun z => ∃ i, S i z) T y.2 ∧ ∀ i, r i (y.1 i) (b i) y.2 := by
  induction n generalizing T with
  | zero => exact Le.pure ⟨Off.refl _ _, fun i => i.elim0⟩
  | succ n ih =>
    rw [each, lazyT_bind]
    refine (one 0 T hC (new 0)).bind fun y b ⟨off, r0⟩ => ?_
    have up : Off (fun z => ∃ i, S i z) T y.2 := off.trans (Off.refl (S 0) _) (fun z h => ⟨0, h⟩) fun z h => ⟨0, h⟩
    have := ih (fun i => f i.succ) (fun i => q i.succ) (fun i => S i.succ) (fun i => r i.succ) (fun i j z a b => Fin.succ_injective _ (apart _ _ z a b))
      (fun T T' c o => keepC T T' c (o.trans (Off.refl (S 0) _) (fun z ⟨i, h⟩ => ⟨_, h⟩) fun z h => ⟨0, h⟩)) (fun i => keepR i.succ) (fun i => one i.succ) y.2
      (keepC T _ hC up) fun i z h => (off z fun h0 => Fin.succ_ne_zero i (apart _ _ z h h0)).trans (new _ z h)
    rw [lazyT_bind]
    refine this.bind fun v w ⟨o, rs⟩ => Le.pure ⟨off.trans o (fun z h => ⟨0, h⟩) fun z ⟨i, h⟩ => ⟨_, h⟩, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact keepR 0 _ _ _ _ r0 fun z h => o z fun ⟨i, hi⟩ => Fin.succ_ne_zero i (apart _ _ z hi h)
    | succ i => exact rs i
/-- A new cell is a draw. -/
theorem le_cell (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} (h : T z = none) :
    Le (lazyT ν (call z) T) (ν z) fun y b => y = (b, Function.update T z (some b)) ∧ b ∈ (ν z).support := by
  rw [lazyT_call_none h]; exact Le.mapLeft ((Le.same _).mono fun a b ⟨e, s⟩ => by subst e; exact ⟨rfl, s⟩)
end Ogive.Three.Proof.CoreTie
