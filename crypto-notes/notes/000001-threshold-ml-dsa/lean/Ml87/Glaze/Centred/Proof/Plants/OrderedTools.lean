import Ml87.Glaze.Centred.Proof.Plants.Tidy
-- A copy of `Glaze.Centred.Proof.Plants.OrderedTools` at the constants of ML-DSA-87.
/-! # Calls in order: rules for runs on all paths -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal

/-! ## Two hosts that agree along a run -/
section Runs
variable {Q Q' α β σ τ : Type} {V : Q → Type} {V' : Q' → Type} (J₀ J₁ : Host V σ) (S : σ → Prop)
/-- The hosts answer each call alike while `S` holds, and the run ends in `P`. -/
def Runs {α : Type} : Prog Q V α → σ → (α → σ → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw l k, s, P => ∀ b ∈ l.support, Runs (k b) s P
  | .ask y k, s, P => J₀ y s = J₁ y s ∧ ∀ r, .inr r ∈ (J₁ y s).support → S r.2 → Runs (k r.1) r.2 P
variable {J₀ J₁ S} {p : Prog Q V α} {s : σ} {P P' : α → σ → Prop}
theorem Runs.le (h : Runs J₀ J₁ S p s P) {F : α × σ → ℝ≥0∞} (hF : ∀ r, F r ≤ 1) : val J₀ early₁ p F s ≤ val (alarmed (¬ S ·) J₁) early₁ p F s := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]
  | draw l k ih => rw [val_draw, val_draw]; exact mean_mono _ fun b hb => ih b (h b hb)
  | ask y k ih =>
    rw [val_ask, val_ask, h.1, alarmed, mean_map]
    refine mean_mono _ fun r hr => ?_
    rcases r with b | r
    · exact le_rfl
    · by_cases e : S r.2
      · simpa [e] using ih r.1 (h.2 r hr e)
      · simp only [e, not_false_eq_true, if_true, Sum.elim_inl, Sum.elim_inr]
        exact (val_le (E := early₁) _ (fun _ => ind_le_one _) hF).trans (ind_pos rfl).ge
theorem Runs.bind {f : α → Prog Q V β} {P : β → σ → Prop} (h : Runs J₀ J₁ S p s fun a s => Runs J₀ J₁ S (f a) s P) : Runs J₀ J₁ S (p >>= f) s P := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r hr e => ih r.1 (h.2 r hr e)⟩
theorem Runs.mono (h : Runs J₀ J₁ S p s P) (i : ∀ a s, P a s → P' a s) : Runs J₀ J₁ S p s P' := by
  induction p generalizing s with
  | ret a => exact i _ _ h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r hr e => ih r.1 (h.2 r hr e)⟩
theorem Runs.seq {f : α → Prog Q V β} {P' : β → σ → Prop} (h : Runs J₀ J₁ S p s P) (hf : ∀ a s, P a s → Runs J₀ J₁ S (f a) s P') :
    Runs J₀ J₁ S (p >>= f) s P' := (h.mono hf).bind
theorem Runs.map {f : α → β} {P : β → σ → Prop} (h : Runs J₀ J₁ S p s fun a s => P (f a) s) : Runs J₀ J₁ S (f <$> p) s P := h.bind
theorem Runs.call {y : Q} {P : V y → σ → Prop} (e : J₀ y s = J₁ y s) (h : ∀ r, .inr r ∈ (J₁ y s).support → S r.2 → P r.1 r.2) :
    Runs J₀ J₁ S (call y) s P := ⟨e, h⟩
theorem Runs.serve {h : (x : Q') → τ → Prog Q V (V' x × τ)} {I : τ → σ → Prop} (hh : ∀ x g s, I g s → Runs J₀ J₁ S (h x g) s fun r s => I r.2 s)
    (p : Prog Q' V' α) {g s} (i : I g s) : Runs J₀ J₁ S (p.serve h g) s fun r s => I r.2 s := by
  induction p generalizing g s with
  | ret a => exact i
  | draw l k ih => exact fun b _ => ih b i
  | ask x k ih => exact (hh x g s i).seq fun r s i => ih r.1 i
/-- A loop, where `I k` holds before the pass `k` and each pass keeps what the earlier ones gave. -/
theorem Runs.each {n : ℕ} {f : Fin n → Prog Q V α} {I : ℕ → σ → Prop} {G : Fin n → α → σ → Prop} {K : σ → σ → Prop} (trans : ∀ a b c, K a b → K b c → K a c)
    (refl : ∀ a, K a a) (keep : ∀ k a s s', K s s' → G k a s → G k a s') (step : ∀ (k : Fin n) s, I k s → Runs J₀ J₁ S (f k) s fun a s' => I (k + 1) s' ∧ G k a s' ∧ K s s')
    (i : I 0 s) : Runs J₀ J₁ S (each n f) s fun v s' => I n s' ∧ (∀ k, G k (v k) s') ∧ K s s' := by
  induction n generalizing I s with
  | zero => exact ⟨i, fun k => k.elim0, refl _⟩
  | succ n ih =>
    refine (step 0 s i).seq fun a s₁ h₁ => (ih (I := fun k => I (k + 1)) (G := fun k => G k.succ) (fun k => keep k.succ) (fun k => step k.succ) h₁.1).seq
      fun v s₂ h₂ => ⟨h₂.1, fun k => ?_, trans _ _ _ h₁.2.2 h₂.2.2⟩
    cases k using Fin.cases
    exacts [keep _ _ _ _ h₂.2.2 h₁.2.1, h₂.2.1 _]
end Runs

/-! ## What a run can reach -/
section Reach
variable {Q α β σ : Type} {V : Q → Type} (W : Host V σ)
def Reach (p : Prog Q V α) (s : σ) (P : α → σ → Prop) : Prop := ∀ r, .inr r ∈ (ends W p s).support → P r.1 r.2
variable {W} {p : Prog Q V α} {s : σ} {P P' : α → σ → Prop}
theorem ends_seq (p : Prog Q V α) (f : α → Prog Q V β) (s : σ) :
    ends W (p >>= f) s = (ends W p s).bind fun r => r.elim (fun b => .pure (.inl b)) fun r => ends W (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (.inr (a, s)) fun r : Bool ⊕ α × σ => r.elim (fun b => .pure (.inl b)) fun r => ends W (f r.1) r.2).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih =>
    refine .trans ?_ (PMF.bind_bind ..).symm
    exact congrArg (W x s).bind (funext fun r => by cases r <;> [simp only [Sum.elim_inl, PMF.pure_bind]; exact ih ..])
theorem Reach.pure {a : α} (h : P a s) : Reach W (pure a) s P := fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact h
theorem Reach.seq {f : α → Prog Q V β} {P' : β → σ → Prop} (h : Reach W p s P) (hf : ∀ a s, P a s → Reach W (f a) s P') : Reach W (p >>= f) s P' := fun r hr => by
  rw [ends_seq] at hr
  obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rcases y with b | y
  · cases (PMF.mem_support_pure_iff ..).1 hb
  · exact hf _ _ (h y hy) r hb
theorem Reach.map {f : α → β} {P : β → σ → Prop} (h : Reach W p s fun a s => P (f a) s) : Reach W (f <$> p) s P := h.seq fun _ _ => .pure
theorem Reach.mono (h : Reach W p s P) (i : ∀ a s, P a s → P' a s) : Reach W p s P' := fun r hr => i _ _ (h r hr)
theorem Reach.and (h : Reach W p s P) (h' : Reach W p s P') : Reach W p s fun a s => P a s ∧ P' a s := fun r hr => ⟨h r hr, h' r hr⟩
theorem Reach.sample {l : PMF α} (h : ∀ a, P a s) : Reach W (sample l) s P := fun r hr => by
  obtain ⟨a, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases (PMF.mem_support_pure_iff ..).1 hb; exact h a
theorem Reach.call {y : Q} {P : V y → σ → Prop} (h : ∀ r, .inr r ∈ (W y s).support → P r.1 r.2) : Reach W (call y) s P := fun r hr => by
  obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rcases a with b | a <;> cases (PMF.mem_support_pure_iff ..).1 hb
  exact h _ ha
/-- A relation of states that each call of the program keeps. -/
theorem Reach.calls {o : Q → Bool} {K : σ → σ → Prop} (refl : ∀ a, K a a) (trans : ∀ a b c, K a b → K b c → K a c)
    (hW : ∀ y s r, ¬ o y → .inr r ∈ (W y s).support → K s r.2) (hp : p.Calls o 0) (s : σ) : Reach W p s fun _ s' => K s s' := by
  induction p generalizing s with
  | ret a => exact .pure (refl s)
  | draw l k ih => exact (Reach.sample (P := fun _ s' => s' = s) fun _ => rfl).seq fun b _ e => e ▸ ih b (hp b) s
  | ask y k ih =>
    have e : ¬ o y := fun e => by simpa [e] using hp.1
    exact (Reach.call (P := fun _ s' => K s s') fun r => hW y s r e).seq fun a s₁ h₁ =>
      (ih a (by simpa using hp.2 a) s₁).mono fun _ _ h₂ => trans _ _ _ h₁ h₂
theorem Reach.any : Reach W p s fun _ _ => True := fun _ _ => trivial
end Reach

/-! ## The safe -/
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
  {E σ α : Type} {RE : E → Type} {H : (x : E) → σ → PMF (RE x × σ)}
abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
/-- The entries stay. -/
def Grows (T T' : Table π Γ R₀) : Prop := ∀ y v, T y = some v → T' y = some v
theorem Grows.refl (T : Table π Γ R₀) : Grows T T := fun _ _ h => h
theorem Grows.trans {T T' T'' : Table π Γ R₀} (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun _ _ h => b _ _ (a _ _ h)
theorem ro_grows {y} {T : Table π Γ R₀} {r} (hr : r ∈ (ro Low.law y T).support) : Grows T r.2 ∧ r.2 y = some r.1 := by
  rcases e : T y with _ | v
  · rw [ro_none _ e] at hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun y' v' h => (update_of_ne (fun c => by subst c; simp [e] at h) ..).trans h, update_self y (some v) T⟩
  · rw [ro_some _ e] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨.refl _, e⟩
def isPut : Sub π Γ E → Bool | .safe (.put ..) => true | _ => false
theorem world_grows {y : Sub π Γ E} {s r} (h : ¬ isPut y) (hr : .inr r ∈ (world C k z u H y s).support) : Grows s.1.2 r.2.1.2 := by
  rcases y with y | x | v
  · simp only [world] at hr; split at hr
    · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases e
      have run (p : OnLow π Γ R₀ (y.Ans × Notes π Γ.ρ)) (h : a ∈ ((lawWith (ro Low.law) p s.1.2).map fun r => (r.1.1, r.1.2, r.2)).support) : Grows s.1.2 a.2.2 := by
        obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
        exact lawWith_inv (h := ro Low.law) (Inv := Grows s.1.2) (fun x T i r hr => i.trans (ro_grows (y := x) hr).1) p (.refl _) c hc
      cases y with
      | put => exact (h rfl).elim
      | peek => cases (PMF.mem_support_pure_iff ..).1 ha; exact .refl _
      | _ => exact run _ ha
    · cases (PMF.mem_support_pure_iff ..).1 hr
  · obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e; exact .refl _
  · cases (PMF.mem_support_pure_iff ..).1 hr
theorem grows {p : Prog (Sub π Γ E) (Sub.Ans RE) α} (hp : p.Calls isPut 0) (s) : Reach (world C k z u H) p s fun _ s' => Grows s.1.2 s'.1.2 :=
  Reach.calls (K := fun s s' => Grows s.1.2 s'.1.2) (fun _ => .refl _) (fun _ _ _ => .trans) (fun _ _ _ => world_grows) hp s
theorem world_pub (y : Ora₅ π Γ.ρ) (s : Safe π Γ R₀ × σ) :
    world C k z u H (.safe (.pub y)) s = (ro Low.law (.pub y) s.1.2).map fun r => .inr (r.1, (s.1.1, r.2), s.2) := by
  simp only [world, Notes.Open, if_true, step, code, low, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem reach_pub (y : Ora₅ π Γ.ρ) (s : Safe π Γ R₀ × σ) : Reach (world C k z u H) (call (R := Sub.Ans RE) (.safe (.pub y))) s
    fun a s' => Grows s.1.2 s'.1.2 ∧ s'.1.2 (.pub y) = some a := .call fun r hr => by
  rw [world_pub] at hr
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e; exact ro_grows ha
/-- A point that holds a value is read at no cost. -/
theorem ends_pub {y : Ora₅ π Γ.ρ} {v} {s : Safe π Γ R₀ × σ} (h : s.1.2 (.pub y) = some v) (f : y.Ans → Prog (Sub π Γ E) (Sub.Ans RE) α) :
    ends (world C k z u H) (call (R := Sub.Ans RE) (.safe (.pub y)) >>= f) s = ends (world C k z u H) (f v) s := by
  refine (congrArg (PMF.bind · _) (world_pub y s)).trans ?_
  rw [ro_some _ h, PMF.pure_map, PMF.pure_bind]; rfl
theorem reach_peek (s : Safe π Γ R₀ × σ) : Reach (world C k z u H) (call (R := Sub.Ans RE) (.safe .peek)) s fun a s' => s' = s ∧ a = shown s.1.2 :=
  .call fun r hr => by
    simp only [world, Notes.Open, if_true, step, PMF.pure_map] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
theorem reach_stop (v : Bool) (s : Safe π Γ R₀ × σ) {P} : Reach (world C k z u H) (Empty.elim <$> call (R := Sub.Ans RE) (.stop v) : Prog _ _ α) s P :=
  .map (.call fun r _ => r.1.elim)

end Glaze.Game.Generated.Plants.Order
