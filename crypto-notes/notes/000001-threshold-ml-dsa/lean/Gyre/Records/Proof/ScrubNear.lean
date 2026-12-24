import Gyre.Records.Proof.Hosted
/-! # Programs on the tables that no later test tells apart -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The mean of a test of the result. -/
def val (c : Tabs p π α) (φ : α → ℝ≥0∞) (T : Tables p π) : ℝ≥0∞ := mean (runs c T) fun r => φ r.1
theorem val_seq (c : Tabs p π α) (f : α → Tabs p π β) (φ : β → ℝ≥0∞) (T) :
    val (c >>= f) φ T = mean (runs c T) fun r => val (f r.1) φ r.2 := mean_lawWith_seq ..
theorem val_le_one (c : Tabs p π α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) (T) : val c φ T ≤ 1 := mean_le_one _ fun _ => h _
def Near (ε : ℝ≥0∞) (c c' : Tabs p π α) (T : Tables p π) : Prop :=
  ∀ (β : Type) (K : α → Tabs p π β) (φ : β → ℝ≥0∞), (∀ b, φ b ≤ 1) → val (c >>= K) φ T ≤ val (c' >>= K) φ T + ε
variable {ε ε' : ℝ≥0∞} {c c' c'' : Tabs p π α} {T : Tables p π}
theorem Near.refl (c : Tabs p π α) (ε T) : Near ε c c T := fun _ _ _ _ => le_self_add
theorem Near.trans (h : Near ε c c' T) (h' : Near ε' c' c'' T) : Near (ε' + ε) c c'' T := fun β K φ h1 =>
  (h β K φ h1).trans (by rw [← add_assoc]; gcongr; exact h' β K φ h1)
theorem Near.left (h : Near ε c c' T) (f : α → Tabs p π β) : Near ε (c >>= f) (c' >>= f) T := fun γ K φ h1 => by
  rw [bind_assoc, bind_assoc]; exact h γ _ φ h1
theorem Near.right {f f' : α → Tabs p π β} (h : ∀ r ∈ (runs c T).support, Near ε (f r.1) (f' r.1) r.2) :
    Near ε (c >>= f) (c >>= f') T := fun γ K φ h1 => by
  rw [bind_assoc, bind_assoc, val_seq, val_seq, ← mean_const (runs c T) ε, ← mean_add]
  exact mean_mono _ fun r hr => h r hr γ K φ h1
theorem upd_ne {a x : In p π ⊕ In p π} (e : a ≠ x) (U : Tables p π) (v) :
    @update _ _ (fun a b => propDecidable (a = b)) U x v a = U a := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
/-- A run that calls only points in `P` fills the table only there. -/
theorem fills {P : In p π ⊕ In p π → Prop} {ans post} (hc : Path P ans post c) (ha : ∀ x r, ans x r) (hT : ∀ a, T a ≠ none → P a) :
    ∀ r ∈ (runs c T).support, post r.1 ∧ ∀ a, r.2 a ≠ none → P a :=
  Path.holds (Inv := fun T : Tables p π => ∀ a, T a ≠ none → P a) (fun x U hx hU r hr => ⟨ha .., fun a h => by
    by_cases e : a = x
    · exact e ▸ hx
    · rw [(mem_ro _ hr).1, upd_ne e] at h; exact hU a h⟩) hc hT
/-- A guess at a value that the table lacks. -/
theorem near_guess (k sid i l y) (a : Key) (f : Prop → α) (h : T (.inr (.tag k sid i l y)) = none) :
    Near (2 ^ 256)⁻¹ ((fun (b : Key) => f (a = b)) <$> priv (.tag k sid i l y)) (pure (f False)) T := fun β K φ h1 => by
  rw [pure_bind, val_seq, priv, runs, lawWith_map, lawWith_call, ro_none _ h, mean_map, mean_map]
  have e := ro_early laws (.inr (.tag k sid i l y)) (K (f False)) T h (φ := fun r => φ r.1) fun _ _ _ => rfl
  rw [val, e]
  have g : mean (unif Key) (fun v => ind (v ∈ ({a} : Set Key))) ≤ (2 ^ 256)⁻¹ := by
    refine (mean_ind_mem_le (unif Key) (ε := (2 ^ 256)⁻¹) (fun v => ?_) {a} 1 (by simp)).trans (by simp)
    simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
    norm_num
  refine le_trans ?_ (add_le_add le_rfl g)
  refine le_trans (mean_mono _ fun v _ => ?_) (mean_add (unif Key) _ _).le
  by_cases hv : a = v
  · exact (val_le_one _ h1 _).trans (by rw [ind_pos (show v ∈ ({a} : Set Key) from hv.symm)]; exact le_add_self)
  · dsimp only; rw [eq_false hv]; exact le_self_add
theorem near_each {Q σ : Type} {R : Q → Type} (K : (x : Q) → σ → Tabs p π (R x × σ)) {n : ℕ} (f f' : Fin n → Prog Q R α)
    (pt : Fin n → Option (In p π ⊕ In p π)) (hn : ∀ i a, pt i = some a → ∀ b T, T a = none → Near ε ((f i).serve K b) ((f' i).serve K b) T)
    (he : ∀ i, pt i = none → f i = f' i)
    (hp : ∀ i j a b, i ≠ j → pt j = some a → Path (· ≠ a) (fun _ _ => True) (fun _ => True) ((f' i).serve K b))
    (b : σ) (T : Tables p π) (hT : ∀ i a, pt i = some a → T a = none) :
    Near (n * ε) ((each n f).serve K b) ((each n f').serve K b) T := by
  induction n generalizing b T with
  | zero => exact Near.refl _ _ _
  | succ n ih =>
    simp only [each, serve_seq]
    have h0 : Near ε ((f 0).serve K b) ((f' 0).serve K b) T := by
      cases e : pt 0 with
      | none => rw [he 0 e]; exact Near.refl _ _ _
      | some a => exact hn 0 a e b T (hT 0 a e)
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (h0.left _).trans (Near.right fun r hr => Near.left ?_ _)
    refine ih _ _ (fun i => pt i.succ) (fun i => hn i.succ) (fun i => he i.succ)
      (fun i j a b h => hp i.succ j.succ a b fun e => h (Fin.succ_injective _ e)) _ _ fun i a e => ?_
    by_contra h
    exact (fills (hp 0 i.succ a b (Fin.succ_ne_zero i).symm e) (fun _ _ => trivial)
      (fun x hx ex => hx (ex ▸ hT _ a e)) r hr).2 a h rfl

variable (g : Stage) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def Mem.first : Mem p π := ⟨⟨[], [], [], []⟩, .empty, [], 0, 0⟩
theorem Fine.first (keys : ℕ → Party p → Key) : Fine keys (Mem.first (p := p) (π := π)).state := .empty keys
/-- The chance of a win on given seeds, keys and polynomials. It is zero if two link keys are equal. -/
def winsAt (NG N : ℕ) (𝒜 : Adversary p π) (z : Seeds p.N π) (keys : Fin p.procs → Party p → Key) (ω : Coins p) : ℝ≥0∞ :=
  val ((𝒜 z.public).serve (host g z (nth keys) ω enc Γ H E) Mem.first) (fun y => ind (z.Apart ∧ Wins H E NG N y.1 y.2.state)) fun _ => none
theorem wins_eq (NG N : ℕ) (𝒜 : Adversary p π) : wins g enc Γ H E NG N 𝒜 = (mean (Env.closed.law (seeds π)) fun z =>
    mean (unif _) fun keys => mean (unif _) fun ω => winsAt g enc Γ H E NG N 𝒜 z keys ω).toReal := by
  have hl (ν) (e : ν = laws) (c : Tabs p π ((Label p π × Bytes × Sig) × Mem p π)) (φ) :
      mean ((Env.random ν).law c) φ = val c φ fun _ => none := by subst e; rw [Env.mean_law]; exact mean_pure ..
  unfold wins
  rw [Env.pr_eq_mean, Env.mean_law]
  refine congrArg _ (congrArg _ (funext fun s => ?_))
  rw [mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  simp only [mean_lawWith_sample_seq, mean_lawWith_pure]
  exact congrArg _ (funext fun keys => congrArg _ (funext fun ω => hl _ (by funext x; cases x <;> rfl) _ _))
end Gyre.Records.Shape
