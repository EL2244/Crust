import Indifferentiability.IdealWorld
import Indifferentiability.SharpTheorem
import Indifferentiability.Plan
import Indifferentiability.Witness
/-! The summation: Theorem 1 and Corollary 2. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt del)

section close
variable {A B B' Ω Ω' : Type} [Fintype A] [Fintype B] [Fintype B'] [Fintype Ω] [Fintype Ω'] {ρ ρ' : Matrix A A ℂ} {δ δ' : ℝ}
theorem nm_inner (v : B → ℂ) : ∑ b, v b * star (v b) = ((nm v ^ 2 : ℝ) : ℂ) := by
  rw [nm_sq]; push_cast; exact sum_congr rfl fun b _ => Complex.mul_conj' _
theorem nm_of_inner {v : B → ℂ} {u : B' → ℂ} (h : ∑ b, v b * star (v b) = ∑ b, u b * star (u b)) : nm v = nm u := by
  rw [nm_inner, nm_inner, Complex.ofReal_inj] at h; exact (sq_eq_sq₀ (nm0 _) (nm0 _)).1 h
theorem Close.mono (h : Close ρ ρ' δ) (l : δ ≤ δ') : Close ρ ρ' δ' := by
  obtain ⟨P, _, Ψ, Ψ', a, b, c⟩ := h; exact ⟨P, _, Ψ, Ψ', a, b, c.trans l⟩
theorem Purifies.pr {Ψ : A × B → ℂ} (h : Purifies Ψ ρ) (E : A → Prop) : pr ρ E = nm (cut (E ·.1) Ψ) ^ 2 := by
  rw [nm_sq, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : E a
  · simp only [cut, if_pos c, ← h a a, Complex.re_sum]
    exact sum_congr rfl fun b _ => by rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · simp [cut, c]
theorem cut_sub (S : B → Prop) (v u : B → ℂ) : cut S (v - u) = cut S v - cut S u := by
  funext b; simp only [cut, Pi.sub_apply]; split_ifs <;> simp
theorem nm_abs (v u : B → ℂ) : |nm v - nm u| ≤ nm (v - u) := by
  have a := nm_tri v u 0
  have b := nm_tri u v 0
  rw [sub_zero, sub_zero] at a b; rw [nm_rev u] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem nm_two (S : B → Prop) (v : B → ℂ) : nm (cut S v) ^ 2 + nm (cut (¬ S ·) v) ^ 2 = nm v ^ 2 := by
  simp only [nm_sq, ← sum_add_distrib, cut]
  exact sum_congr rfl fun b _ => by by_cases c : S b <;> simp [c]
theorem Close.sqrt (h : Close ρ ρ' δ) (E : A → Prop) : |√(pr ρ E) - √(pr ρ' E)| ≤ δ := by
  obtain ⟨P, _, Ψ, Ψ', a, b, c⟩ := h
  rw [a.pr, b.pr, Real.sqrt_sq (nm0 _), Real.sqrt_sq (nm0 _)]
  exact (nm_abs _ _).trans (cut_sub _ Ψ Ψ' ▸ (nm_cut _ _).trans c)
theorem Close.adv (h : Close ρ ρ' δ) (u : pr ρ (fun _ => True) = 1) (u' : pr ρ' (fun _ => True) = 1) (E : A → Prop) :
    |pr ρ E - pr ρ' E| ≤ δ := by
  obtain ⟨P, _, Ψ, Ψ', a, b, c⟩ := h
  have t : ∀ v : A × P → ℂ, cut (fun _ => True) v = v := fun v => funext fun _ => if_pos trivial
  rw [a.pr, t] at u; rw [b.pr, t] at u'
  have p := nm_two (E ·.1) Ψ
  have p' := nm_two (E ·.1) Ψ'
  have d := nm_two (E ·.1) (Ψ - Ψ')
  have x := nm_abs (cut (E ·.1) Ψ) (cut (E ·.1) Ψ')
  have y := nm_abs (cut (¬ E ·.1) Ψ) (cut (¬ E ·.1) Ψ')
  rw [cut_sub, cut_sub] at d
  rw [a.pr, b.pr]
  refine le_trans (abs_le_of_sq_le_sq ?_ (nm0 _)) c
  rw [← d]
  rw [u] at p; rw [u'] at p'
  have x2 := sq_le_sq' (abs_le.1 x).1 (abs_le.1 x).2
  have y2 := sq_le_sq' (abs_le.1 y).1 (abs_le.1 y).2
  generalize nm (cut (E ·.1) Ψ) = m at *
  generalize nm (cut (E ·.1) Ψ') = m' at *
  generalize nm (cut (¬ E ·.1) Ψ) = n at *
  generalize nm (cut (¬ E ·.1) Ψ') = n' at *
  have e : 4 * (m ^ 2 - m' ^ 2) ^ 2 + ((m - m') * (n + n') + (n - n') * (m + m')) ^ 2
      = ((m - m') ^ 2 + (n - n') ^ 2) * (4 - ((m - m') ^ 2 + (n - n') ^ 2)) := by
    rw [show 4 * (m ^ 2 - m' ^ 2) ^ 2 = ((m - m') * (m + m') - (n - n') * (n + n')) ^ 2 by
      rw [show (m - m') * (m + m') - (n - n') * (n + n') = 2 * (m ^ 2 - m' ^ 2) by linarith]; ring,
      show 4 - ((m - m') ^ 2 + (n - n') ^ 2) = (m + m') ^ 2 + (n + n') ^ 2 by linarith]; ring
  nlinarith [sq_nonneg ((m - m') * (n + n') + (n - n') * (m + m')), sq_nonneg ((m - m') ^ 2 + (n - n') ^ 2)]
/-- The purification that keeps ω. -/
def keep (φ : Ω → A × B → ℂ) (x : A × (Ω × B)) : ℂ := (((√(Fintype.card Ω))⁻¹ : ℝ) : ℂ) * φ x.2.1 (x.1, x.2.2)
theorem keep_pur (φ : Ω → A × B → ℂ) : Purifies (keep φ) (dens φ) := fun a a' => by
  simp only [keep, dens, of_apply, Fintype.sum_prod_type, star_mul', Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm _ (φ _ _),
    ← mul_sum]
  rw [← Complex.ofReal_mul, ← sq, QuantumRewinding.inv_sqrt_sq' (Nat.cast_nonneg _)]
  push_cast; rw [div_eq_inv_mul]
theorem keep_nm [Nonempty Ω] {φ : Ω → A × B → ℂ} (h : ∀ ω, nm (φ ω) = 1) : nm (keep φ) = 1 := by
  have k : ∀ ω, ∑ a, ∑ b, ‖φ ω (a, b)‖ ^ 2 = 1 := fun ω => by rw [← Fintype.sum_prod_type', ← nm_sq, h, one_pow]
  rw [← sq_eq_sq₀ (nm0 _) one_pos.le, nm_sq]
  simp only [keep, Fintype.sum_prod_type, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    QuantumRewinding.inv_sqrt_sq' (Nat.cast_nonneg _), ← mul_sum]
  rw [sum_comm]; simp [k]
theorem dens_one [Nonempty Ω] {φ : Ω → A × B → ℂ} (h : ∀ ω, nm (φ ω) = 1) : pr (dens φ) (fun _ => True) = 1 := by
  rw [(keep_pur φ).pr, show cut (fun _ => True) (keep φ) = keep φ from funext fun _ => if_pos trivial, keep_nm h, one_pow]
end close

section plan
variable {A B B' Q Ω Ω' : Type} [Fintype A] [Fintype B] [Fintype B'] [Fintype Ω] [Fintype Ω'] {n : ℕ} {x y : Fin n → ℝ} {a b : ℝ}
  {K : Fin n → Matrix A A ℂ}
/-- The vector x has length at most a. -/
def Le2 (x : Fin n → ℝ) (a : ℝ) : Prop := 0 ≤ a ∧ ∑ i, x i ^ 2 ≤ a ^ 2
theorem Le2.add (h : Le2 x a) (k : Le2 y b) : Le2 (fun i => x i + y i) (a + b) := by
  refine ⟨add_nonneg h.1 k.1, ?_⟩
  have : ∑ i, x i * y i ≤ a * b := le_trans (le_abs_self _) (abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ x y).trans (by
    rw [mul_pow]; exact mul_le_mul h.2 k.2 (by positivity) (sq_nonneg _))) (mul_nonneg h.1 k.1))
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]; linarith [h.2, k.2]
theorem Le2.mul (h : Le2 x a) (b0 : 0 ≤ b) : Le2 (fun i => x i * b) (a * b) :=
  ⟨mul_nonneg h.1 b0, by simp only [mul_pow, ← sum_mul]; exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)⟩
theorem Le2.mono (h : Le2 x a) (l : a ≤ b) : Le2 x b := ⟨h.1.trans l, h.2.trans (pow_le_pow_left₀ h.1 l 2)⟩
/-- The branches of K share out the squared length. -/
def Parts (K : Fin n → Matrix A A ℂ) : Prop := ∀ v, ∑ i, nm (K i *ᵥ v) ^ 2 = nm v ^ 2
theorem parts_of (u : ∑ i, (K i)ᴴ * K i = 1) : Parts K := fun v => by
  have e : ∀ w : A → ℂ, ((nm w ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by rw [← nm_inner]; exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [← Complex.ofReal_inj, Complex.ofReal_sum]
  simp only [e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, u, one_mulVec]
theorem Parts.lft (h : Parts K) : Parts fun i => (lft (K i) : Matrix (A × B) _ ℂ) := fun v => by
  have e : ∀ w : A × B → ℂ, nm w ^ 2 = ∑ b, nm (fun a => w (a, b)) ^ 2 := fun w => by
    simp only [nm_sq, Fintype.sum_prod_type]; exact sum_comm
  simp only [e]; rw [sum_comm]
  exact sum_congr rfl fun b _ => (sum_congr rfl fun i _ => congrArg (nm · ^ 2) (funext fun a => lft_mv _ _ _ _)).trans (h fun a => v (a, b))
theorem Parts.le (h : Parts K) {v : A → ℂ} (l : nm v ≤ a) : Le2 (fun i => nm (K i *ᵥ v)) a :=
  ⟨(nm0 _).trans l, (h v).trans_le (pow_le_pow_left₀ (nm0 _) l 2)⟩
theorem Parts.av [Nonempty Ω] (h : Parts K) {f : Ω → A → ℂ} (l : Av a f) : ∃ x, Le2 x a ∧ ∀ i, Av (x i) fun ω => K i *ᵥ f ω := by
  have c : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun i => √((∑ ω, nm (K i *ᵥ f ω) ^ 2) / Fintype.card Ω), ⟨l.1, ?_⟩, fun i => ⟨Real.sqrt_nonneg _, ?_⟩⟩
  · rw [sum_congr rfl fun i _ => Real.sq_sqrt (by positivity), ← sum_div, sum_comm, div_le_iff₀ c, sum_congr rfl fun ω _ => h (f ω)]
    exact l.2
  · rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ c.ne']
theorem Close.sum {ρ ρ' : Fin n → Matrix A A ℂ} (h : ∀ i, Close (ρ i) (ρ' i) (x i)) (l : Le2 x a) : Close (∑ i, ρ i) (∑ i, ρ' i) a := by
  choose P _ Ψ Ψ' p p' d using h
  refine ⟨Σ i, P i, inferInstance, fun z => Ψ z.2.1 (z.1, z.2.2), fun z => Ψ' z.2.1 (z.1, z.2.2), fun u v => ?_, fun u v => ?_,
    nm_le l.1 (le_trans ?_ ((sum_le_sum fun i _ => pow_le_pow_left₀ (nm0 _) (d i) 2).trans l.2))⟩
  · rw [Fintype.sum_sigma, Matrix.sum_apply]; exact sum_congr rfl fun i _ => p i u v
  · rw [Fintype.sum_sigma, Matrix.sum_apply]; exact sum_congr rfl fun i _ => p' i u v
  · simp only [nm_sq, Fintype.sum_prod_type, Fintype.sum_sigma]; exact sum_comm.le
variable {O : Ω → Q → Matrix (A × B) (A × B) ℂ} {O' : Ω' → Q → Matrix (A × B') (A × B') ℂ}
/-- An invariant G that survives queries, and splits over the outcomes of an instrument, bounds the distance of the final states. -/
theorem Plan.close {G : ℕ → ℝ → (Ω → A × B → ℂ) → (Ω' → A × B' → ℂ) → Prop} {c : Q → ℕ} {s : ℕ}
    (g0 : ∀ t δ φ φ', t ≤ s → G t δ φ φ' → Close (dens φ) (dens φ') δ)
    (g1 : ∀ t δ φ φ' q, t + c q ≤ s → G t δ φ φ' → G (t + c q) δ (fun ω => O ω q *ᵥ φ ω) fun ω => O' ω q *ᵥ φ' ω)
    (g2 : ∀ t δ φ φ' n (K : Fin n → Matrix A A ℂ), Parts K → G t δ φ φ' →
      ∃ x, Le2 x δ ∧ ∀ i, G t (x i) (fun ω => lft (K i) *ᵥ φ ω) fun ω => lft (K i) *ᵥ φ' ω) (p : Plan A Q) :
    ∀ t δ φ φ', t + p.cost c ≤ s → G t δ φ φ' → Close (p.state O φ) (p.state O' φ') δ := by
  induction p with
  | stop => exact g0
  | ask q p ih => exact fun t δ φ φ' l g => ih _ _ _ _ (by rwa [Nat.add_assoc]) (g1 _ _ _ _ q (le_trans (by simp [Plan.cost]) l) g)
  | act n K u p ih =>
    intro t δ φ φ' l g
    obtain ⟨x, a, b⟩ := g2 _ _ _ _ n K (parts_of u) g
    exact Close.sum (fun i => ih i _ _ _ _ (le_trans (Nat.add_le_add_left (le_sup (f := fun i => (p i).cost c) (mem_univ i)) t) l) (b i)) a
theorem Plan.far [Nonempty Ω] [Nonempty Ω'] (u : ∀ ω q v, nm (O ω q *ᵥ v) = nm v) (u' : ∀ ω q v, nm (O' ω q *ᵥ v) = nm v) (p : Plan A Q)
    {φ φ'} (l : ∀ ω, nm (φ ω) = 1) (l' : ∀ ω, nm (φ' ω) = 1) : Close (p.state O φ) (p.state O' φ') 2 := by
  refine Plan.close (c := fun _ => 0) (s := p.cost fun _ => 0) (G := fun _ δ φ φ' => ∃ α β, Av α φ ∧ Av β φ' ∧ α + β ≤ δ)
    (fun _ _ _ _ _ ⟨_, _, a, b, d⟩ => (close_av a b).mono d)
    (fun _ _ _ _ q _ ⟨_, _, a, b, d⟩ => ⟨_, _, a.con fun ω => (u ω q _).le, b.con fun ω => (u' ω q _).le, d⟩)
    (fun _ _ _ _ _ K k ⟨_, _, a, b, d⟩ => ?_) p 0 _ _ _ (Nat.zero_add _).le
    ⟨1, 1, Av.one fun ω => (l ω).le, Av.one fun ω => (l' ω).le, one_add_one_eq_two.le⟩
  obtain ⟨x, x1, x2⟩ := k.lft.av a
  obtain ⟨y, y1, y2⟩ := k.lft.av b
  exact ⟨_, (x1.add y1).mono d, fun i => ⟨_, _, x2 i, y2 i, le_rfl⟩⟩
theorem Plan.trace (u : ∀ ω q v, nm (O ω q *ᵥ v) = nm v) (p : Plan A Q) :
    ∀ φ, pr (p.state O φ) (fun _ => True) = (∑ ω, nm (φ ω) ^ 2) / Fintype.card Ω := by
  induction p with
  | stop => intro φ; rw [Plan.state, pr_dens]; simp [nm_sq]
  | ask q p ih => intro φ; rw [Plan.state, ih]; simp only [u]
  | act n K k p ih =>
    intro φ
    rw [← sum_congr rfl fun ω _ => (parts_of k).lft (φ ω), sum_comm, sum_div, ← sum_congr rfl fun i _ => ih i _]
    simp only [Plan.state, pr, if_true, Matrix.sum_apply, Complex.re_sum]; exact sum_comm
theorem Plan.one [Nonempty Ω] (u : ∀ ω q v, nm (O ω q *ᵥ v) = nm v) (p : Plan A Q) {φ} (l : ∀ ω, nm (φ ω) = 1) :
    pr (p.state O φ) (fun _ => True) = 1 := by rw [Plan.trace u]; simp [l]
theorem ofList_cost (c : Q → ℕ) : ∀ (l : List (Q × Matrix A A ℂ)) u, (Plan.ofList l u).cost c = (l.map fun s => c s.1).sum
  | [], _ => rfl
  | s :: l, u => by simp [Plan.ofList, Plan.cost, ofList_cost c l]
theorem Plan.cost_le {c c' : Q → ℕ} (h : ∀ q, c q ≤ 2 * c' q) (p : Plan A Q) : p.cost c ≤ 2 * p.cost c' := by
  induction p with
  | stop => exact le_rfl
  | ask q p ih => have := h q; simp only [Plan.cost]; omega
  | act n K u p ih => exact Finset.sup_le fun i _ => (ih i).trans (Nat.mul_le_mul_left 2 (le_sup (f := fun i => (p i).cost c') (mem_univ i)))
theorem start_nm {i : A → ℂ} (m : B) {d : ∀ x : A × B, Decidable (x.2 = m)} : nm (fun x : A × B => @ite _ (x.2 = m) (d x) (i x.1) 0) = nm i := by
  rw [show d = fun x => Classical.propDecidable _ from funext fun _ => Subsingleton.elim _ _]
  exact nm_of_inner (by simp [Fintype.sum_prod_type, apply_ite])
section addr
variable {W Z Y M : Type} [Fintype W] [Fintype Z] [Fintype Y] [Fintype M] (ad : W → Q)
theorem atAddr_mul (S S' : Q → Matrix (Z × M) (Z × M) ℂ) :
    (atAddr ad S * atAddr ad S' : Matrix ((W × Z × Y) × M) _ ℂ) = atAddr ad fun q => S q * S' q := by
  let e : (W × Z × Y) × M ≃ (W × Y) × Z × M := ⟨fun x => ((x.1.1, x.1.2.2), x.1.2.1, x.2), fun x => ((x.1.1, x.2.1, x.1.2), x.2.2), fun _ => rfl, fun _ => rfl⟩
  have k : ∀ S : Q → Matrix (Z × M) (Z × M) ℂ, atAddr ad S = (bk fun a : W × Y => S (ad a.1)).submatrix e e := fun S => by
    ext x' x; simp [atAddr, bk, e]
  rw [k, k, k, submatrix_mul_equiv, bk_mul]
theorem atAddr_pm (σ : Q → Z × M → Z × M) : (atAddr ad fun q => pm (σ q) : Matrix ((W × Z × Y) × M) _ ℂ)
    = pm fun x => ((x.1.1, (σ (ad x.1.1) (x.1.2.1, x.2)).1, x.1.2.2), (σ (ad x.1.1) (x.1.2.1, x.2)).2) := by
  ext x' x; simp only [atAddr, pm, of_apply, Prod.ext_iff, ← ite_and]; exact if_congr (by tauto) rfl rfl
theorem atAddr_bk (S : Q → Matrix M M ℂ) : (atAddr ad fun q => bk fun _ => S q : Matrix ((W × Z × Y) × M) _ ℂ) = bk fun a => S (ad a.1) := by
  ext x' x; simp only [atAddr, bk, of_apply, Prod.ext_iff, ← ite_and]; exact if_congr (by tauto) rfl rfl
end addr
end plan

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
variable {W : Type} [Fintype W]
theorem addZ_inj {M : Type} (g : W → R × C) : Function.Injective fun x : Regs W R C ℓ × M => (addZ x.1 (g x.1.1), x.2) :=
  fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h => by
    simp only [addZ, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨rfl, h, k⟩, l⟩ := h; exact ⟨⟨rfl, add_right_cancel h, k⟩, l⟩
section run
variable {M : Type} [Fintype M] (f : Str R ℓ → R) {P : (W → Addr R C) → Matrix (Regs W R C ℓ × M) (Regs W R C ℓ × M) ℂ} (u : ∀ ad, UniM (P ad))
include u
theorem mat_nm (q : Query W R C ℓ) (ψ : Regs W R C ℓ × M → ℂ) : nm (q.mat f P *ᵥ ψ) = nm ψ := by
  refine (uni_gram ?_).nm fun _ _ => trivial
  cases q
  · exact u _
  · exact QueryEngine.pm_uni fun x y h => Prod.ext (addF_inj _ _ f f _ _ (Prod.mk.inj h).1 fun _ => rfl) (Prod.mk.inj h).2
theorem out_nm (A : Dist W R C ℓ) (m : M) : nm (A.out f P m) = 1 := by
  have k : ∀ l, (∀ s ∈ l, UniM s.2) → ∀ ψ, nm (run f P l ψ) = nm ψ := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons s l ih =>
      intro h ψ
      rw [run, ih fun s a => h s (List.mem_cons_of_mem _ a), (lft_gram (h s List.mem_cons_self)).nm fun _ _ => trivial, mat_nm f u]
  rw [Dist.out, k _ A.uni, ← A.unit]
  exact nm_of_inner (by simp [Fintype.sum_prod_type, apply_ite])
end run
def realP (π : Equiv.Perm (R × C)) (ad : W → Addr R C) : Matrix (Regs W R C ℓ × Unit) (Regs W R C ℓ × Unit) ℂ :=
  pm fun x => (addZ x.1 (ans π (ad x.1.1)), x.2)
theorem realP_uni (π : Equiv.Perm (R × C)) (ad : W → Addr R C) : UniM (realP (ℓ := ℓ) π ad) :=
  QueryEngine.pm_uni (addZ_inj fun a => ans π (ad a))
/-- The real state with the work registers at 0. -/
def ext (φ : Regs W R C ℓ × Unit → ℂ) : Ext W R C ℓ → ℂ := pk (fun x => some (x.1, 0)) *ᵥ φ
theorem ext_ap (φ : Regs W R C ℓ × Unit → ℂ) (a : Ext W R C ℓ) : ext φ a = if a.2 = 0 then φ (a.1, ()) else 0 := by
  obtain ⟨a, z⟩ := a
  by_cases c : z = 0 <;> simp [ext, pk, mulVec, dotProduct, Fintype.sum_prod_type, c, eq_comm (a := (0 : Fin ℓ → R × C))]
theorem ext_nm (φ : Regs W R C ℓ × Unit → ℂ) : nm (ext φ) = nm φ :=
  (pk_gram (S := fun _ => True) fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1 rfl).nm fun _ _ => trivial
theorem ext_pm (σ : Regs W R C ℓ → Regs W R C ℓ) (τ : Ext W R C ℓ → Ext W R C ℓ) (h : ∀ a, τ (a, 0) = (σ a, 0)) (φ : Regs W R C ℓ × Unit → ℂ) :
    pm τ *ᵥ ext φ = ext (pm (fun x => (σ x.1, x.2)) *ᵥ φ) := by
  simp only [ext, mulVec_mulVec, pm_pk, pk_mul, Option.bind_some, h]
theorem ext_lft (v : Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ) (φ : Regs W R C ℓ × Unit → ℂ) : lft v *ᵥ ext φ = ext (lft v *ᵥ φ) := by
  funext a
  rw [ext_ap]
  by_cases c : a.2 = 0 <;> simp [mulVec, dotProduct, ext_ap, lft, Fintype.sum_prod_type (α₂ := Unit),
    Fintype.sum_prod_type (α₂ := Fin ℓ → R × C), c]
/-- After queries of cost t, both worlds are near one vector on collision-free records; α and β bound the lengths. -/
def J (α β ε₁ ε₂ : ℝ) (t : ℕ) (φ : Equiv.Perm (R × C) → Regs W R C ℓ × Unit → ℂ) (φ' : (Str R ℓ → R) → Regs W R C ℓ × Mem R C ℓ → ℂ) : Prop :=
  Av α (fun π => ext (φ π)) ∧ (∀ F, On (·.2.2.2 = 0) (φ' F)) ∧ ∃ ψ, Rel t ε₁ (fun π => ext (φ π)) ψ ∧
    On (fun x => x.1.2 = 0 ∧ CF ℓ x.2 ∧ x.2.card ≤ t) ψ ∧ nm ψ ≤ β ∧ nm (emb φ' - TA *ᵥ ψ) ≤ ε₂
variable {t s : ℕ} {α β ε₁ ε₂ : ℝ} {φ : Equiv.Perm (R × C) → Regs W R C ℓ × Unit → ℂ} {φ' : (Str R ℓ → R) → Regs W R C ℓ × Mem R C ℓ → ℂ}
theorem J.act (j : J α β ε₁ ε₂ t φ φ') {n : ℕ} {K : Fin n → Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ} (u : Parts K) :
    ∃ a b x y, Le2 a α ∧ Le2 b β ∧ Le2 x ε₁ ∧ Le2 y ε₂ ∧
      ∀ i, J (a i) (b i) (x i) (y i) t (fun π => lft (K i) *ᵥ φ π) fun F => lft (K i) *ᵥ φ' F := by
  obtain ⟨a, b, ψ, r, o, n, e⟩ := j
  have u' := u.lft (B := Fin ℓ → R × C)
  obtain ⟨a', a1, a2⟩ := u'.av a
  obtain ⟨d, d1, d2⟩ := r.act
  refine ⟨a', _, _, _, a1, u'.lft.le n, u'.lft.le d1, u'.lft.le e, fun i => ⟨by simpa only [ext_lft] using a2 i,
    fun F => lft_keeps (K i) (fun m : Mem R C ℓ => m.2.2 = 0) _ (b F), lft (lft (K i)) *ᵥ ψ, by simpa only [ext_lft] using d2 (lft (K i)),
    keeps_of (fun x x' c z => ?_) _ o, le_rfl, le_of_eq ?_⟩⟩
  · simp only [lft, of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at z
    rw [z.1, z.2.1]; exact c
  · rw [← emb_unit, mulVec_mulVec, TA, bk_lft, ← mulVec_mulVec, ← mulVec_sub]
theorem J.query [Nonempty W] (j : J α β ε₁ ε₂ t φ φ') (z : ∀ i < s, zeta C i ≤ 1 / 2) (h : 2 * s + 1 < Fintype.card (R × C)) (q : Query W R C ℓ)
    (l : t + q.cost ≤ s) : J α β (ε₁ + ∑ i ∈ Ico t (t + q.cost), e₃ R C α β i) (ε₂ + (∑ i ∈ Ico t (t + q.cost), e₂ C i) * β) (t + q.cost)
      (fun π => q.mat (sponge π) (realP π) *ᵥ φ π) fun F => q.mat F (sim F) *ᵥ φ' F := by
  obtain ⟨a, b, ψ, r, o, n, e⟩ := j
  refine ⟨a.con fun π => by rw [ext_nm, ext_nm, mat_nm _ (realP_uni π)], ?_⟩
  obtain ad | ⟨k, str, short, sel⟩ := q
  · simp only [Query.cost, Query.mat, Nat.Ico_succ_singleton, sum_singleton] at l ⊢
    have z0 : ∀ a : Ext W R C ℓ, (primCall ad).act a 0 = a := fun a => by simp [primCall, addZ]
    have kz : Keeps (fun x => x.1.2 = 0) (fun x => x.1.2 = 0) ((primCall ad : Call (Ext W R C ℓ) _).sw Fresh) := bk_keeps fun a v o D z => by
      obtain ⟨E, -, k⟩ := mv_nz z; exact o E k
    have o' : On (fun x => CF ℓ x.2 ∧ x.2.card ≤ t) ψ := o.mono fun _ c => c.2
    refine ⟨fun F => sim_zero F ad _ (b F), HX (primCall ad) ℓ *ᵥ ψ, ?_, fun x c => ⟨?_, HX_keeps _ ψ o' x c⟩,
      (HX_con _ _ fun _ _ => trivial).trans n, ?_⟩
    · convert (rel_H (ℓ := ℓ) r a (by omega) (z t l) (primCall ad) fun a _ => z0 a).mono le_rfl
        (show _ ≤ _ + e₃ R C α β t from add_le_add le_rfl (le_add_of_nonneg_right (mul_nonneg (by positivity) ((nm0 _).trans n)))) using 1
      funext π
      refine (ext_pm (fun a => addZ a (ans π (ad a.1))) _ (fun a => ?_) _).symm
      simp only [primCall]
      rcases ad a.1 with _ | ⟨_ | _, x⟩ <;> simp [ans, answer, addZ]
    · refine (kz.mul (look_keeps fun a D a' c k => ?_)).mul kz ψ (o.mono fun _ c => c.1) x c
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 k; exact c
    · have p := prim_step (primCall ad) (z t l) ψ o'
      have p' := SX_con (primCall ad) (emb φ' - TA *ᵥ ψ) fun _ _ => trivial
      rw [← mulVec_mulVec, ← mulVec_mulVec] at p
      rw [mulVec_sub] at p'
      rw [← emb_prim ad b]
      exact (nm_tri _ _ _).trans (add_le_add (p'.trans e) (p.trans (mul_le_mul_of_nonneg_left n (by positivity))))
  · simp only [Query.cost, Query.mat] at l ⊢
    have k1 : 1 ≤ k := (len_pos _).trans_le (short (Classical.arbitrary W))
    obtain ⟨χ, r', o', n', e'⟩ := cons_step str sel k1 short l z h r a (fun π x c => by
      rw [ext_ap] at c; exact (ite_ne_right_iff.1 c).1) o n
    have p' := XF_con str sel (emb φ' - TA *ᵥ ψ) fun _ _ => trivial
    rw [mulVec_sub] at p'
    refine ⟨fun F => keeps_of (fun x x' c z => ?_) _ (b F), χ, ?_, o', n', ?_⟩
    · rw [pm_pk] at z; rw [← Option.some.inj (pk_nz z)]; exact c
    · convert r' using 1
      funext π
      exact (ext_pm (addF (sponge π) str sel) _ (fun _ => rfl) _).symm
    · rw [← emb_cons]
      exact (nm_tri _ _ _).trans (add_le_add (p'.trans e) e')
theorem J.init {i : Regs W R C ℓ → ℂ} (hi : nm i = 1) :
    J 1 1 0 0 0 (fun _ x => if x.2 = () then i x.1 else 0) fun _ x => if x.2 = mem0 then i x.1 else 0 := by
  have k : ∀ a : Ext W R C ℓ, ext (fun x => if x.2 = () then i x.1 else 0) a = if a.2 = 0 then i a.1 else 0 := fun a => by simp [ext_ap]
  have n : nm (ext fun x : Regs W R C ℓ × Unit => if x.2 = () then i x.1 else 0) = 1 := by rw [ext_nm, start_nm, hi]
  refine ⟨Av.one fun _ => n.le, fun F x c => by beta_reduce; rw [(ite_ne_right_iff.1 c).1]; rfl, _, rel_init _, fun x c => ?_, ?_, ?_⟩
  · obtain ⟨a, c⟩ := ite_ne_right_iff.1 c
    rw [k] at c; rw [a]; exact ⟨(ite_ne_right_iff.1 c).1, cf_empty, le_rfl⟩
  · rw [← n]; exact (nm_of_inner (by simp [Fintype.sum_prod_type (α₂ := Rc (R × C)), apply_ite])).le
  · rw [emb_init, funext k, sub_self, nm_zero]
/-- T on records and the identity elsewhere, with the work registers in the purifying system. -/
def JT (u : Ext W R C ℓ × Rc (R × C) → ℂ) (x : Regs W R C ℓ × ((Fin ℓ → R × C) × Ideal R C ℓ ⊕ (Fin ℓ → R × C) × Rc (R × C))) : ℂ :=
  x.2.elim (fun p => (TA *ᵥ cut (Mt univ univ ·.2) u) ((x.1, p.1), p.2)) fun p => cut (¬ Mt univ univ ·.2) u ((x.1, p.1), p.2)
theorem JT_inner (u : Ext W R C ℓ × Rc (R × C) → ℂ) (a a' : Regs W R C ℓ) :
    ∑ p, JT u (a, p) * star (JT u (a', p)) = ∑ z, ∑ D, u ((a, z), D) * star (u ((a', z), D)) := by
  have o : ∀ b, On (Mt univ univ) fun D => cut (Mt univ univ ·.2) u (b, D) := fun b D c => by_contra fun n => c (if_neg n)
  simp only [JT, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type (α₁ := Fin ℓ → R × C), TA, bk_mv,
    (T_gram _).inner (o _) (o _), ← sum_add_distrib]
  exact sum_congr rfl fun z _ => sum_congr rfl fun D _ => by by_cases c : Mt univ univ D <;> simp [cut, c]
theorem J.close (j : J α β ε₁ ε₂ t φ φ') (h : 2 * t + 1 < Fintype.card (R × C)) :
    Close (dens φ) (dens φ') (ε₁ + t / (Fintype.card (R × C) - 2 * t) / 2 * α + ε₂) := by
  obtain ⟨a, b, ψ, r, o, n, e⟩ := j
  obtain ⟨g, g1, g2⟩ := r.pure a h
  refine ⟨_, inferInstance, JT g, fun x => x.2.elim (fun p => emb φ' ((x.1, p.1), p.2)) 0, fun a a' => ?_, fun a a' => ?_,
    (nm_tri _ (JT ψ) _).trans (add_le_add (le_trans (le_of_eq ?_) g2) (le_trans (le_of_eq ?_) e))⟩
  · rw [JT_inner]; simp only [g1, ext_ap]
    rw [sum_eq_single 0 (fun z _ c => by simp [c]) (by simp)]; simp [dens]
  · simpa using emb_dens b a a'
  · rw [show JT g - JT ψ = JT (g - ψ) from funext fun ⟨a, p⟩ => by cases p <;> simp [JT, cut_sub, mulVec_sub]]
    exact nm_of_inner (by rw [Fintype.sum_prod_type]; simp only [JT_inner, Fintype.sum_prod_type (α₂ := Rc (R × C)),
      Fintype.sum_prod_type (α₂ := Fin ℓ → R × C)])
  · have c1 : cut (Mt univ univ ·.2) ψ = ψ := funext fun x => ite_eq_left_iff.2 fun c => (by_contra fun k => c (o x k).2.1.1 : ψ x = 0).symm
    have c2 : cut (¬ Mt univ univ ·.2) ψ = 0 := funext fun x => by_contra fun k =>
      (On.cut o _ x k).2 (On.cut o _ x k).1.2.1.1
    rw [nm_rev (emb φ')]
    refine nm_of_inner ?_
    rw [Fintype.sum_prod_type]
    simp [JT, c1, c2, Fintype.sum_prod_type (α₁ := Fin ℓ → R × C), Fintype.sum_prod_type (α₂ := Ideal R C ℓ),
      Fintype.sum_prod_type (α₂ := Fin ℓ → R × C)]
theorem sum_e {N c : ℝ} (hN : N = Fintype.card (R × C)) (hc : c = Fintype.card C) (l : 36 * s ≤ Fintype.card C) :
    ∑ i ∈ range s, e₁ R C i + s / (N - 2 * s) / 2 + ∑ i ∈ range s, e₂ C i
      ≤ (17 * ∑ i ∈ range s, √(i + 1) + 3 * s) / √c + 9 * √s ^ 3 / √N := by
  have c0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have cN : c ≤ N := by
    rw [hc, hN, Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_left _ Fintype.card_pos
  have l' : 36 * (s : ℝ) ≤ c := by rw [hc]; exact_mod_cast l
  have N1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have r2 : √2 ≤ 1.4143 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have k : ∀ i ∈ range s, e₁ R C i + e₂ C i ≤ (17 * √(i + 1) + 3) * (√c)⁻¹ + (6 * √s + 2) * (√N)⁻¹ := fun i hi => by
    have i1 : (i + 1 : ℝ) ≤ s := by exact_mod_cast mem_range.1 hi
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have a : √(zeta C i) ≤ √2 * ((√c)⁻¹ * √(i + 1)) := Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity), QuantumRewinding.inv_sqrt_sq' c0.le, zeta, ← hc,
        div_eq_inv_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩
    have b : √((((i + 1 : ℕ) : ℝ) + 1) / (N - 2 * (i + 1 : ℕ))) ≤ 1.5 * (√s * (√N)⁻¹) := Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), QuantumRewinding.inv_sqrt_sq' (by linarith), ← div_eq_mul_inv, ← mul_div_assoc]
      push_cast
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith⟩
    have d := mul_le_mul_of_nonneg_right r2 (show 0 ≤ (√c)⁻¹ * √(i + 1) by positivity)
    have d' : 0 ≤ (√c)⁻¹ * √(i + 1) := by positivity
    rw [e₁, e₂, del, ← hN, ← hc]
    linarith
  have f : s / (N - 2 * s) / 2 ≤ s * (√N)⁻¹ := by
    have : √N ≤ N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [div_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  have g : (s : ℝ) ≤ √s ^ 3 ∧ s * √s = √s ^ 3 := by
    have e : s * √s = √s ^ 3 := by rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine ⟨e ▸ ?_, e⟩
    rcases Nat.eq_zero_or_pos s with rfl | p
    · simp
    · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_sqrt.2 (by exact_mod_cast p))
  have := sum_le_sum k
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at this
  have p := mul_le_mul_of_nonneg_right g.1 (show 0 ≤ (√N)⁻¹ by positivity)
  rw [div_eq_mul_inv _ √c, div_eq_mul_inv _ √N]
  rw [mul_right_comm (s : ℝ) 6, g.2] at this
  linarith
theorem sum_root (s : ℕ) : 17 * ∑ i ∈ range s, √((i : ℝ) + 1) + 3 * s ≤ 22 * √s ^ 3 ∧
    (2 ^ 10 ≤ s → 17 * ∑ i ∈ range s, √((i : ℝ) + 1) + 3 * s ≤ 12 * √s ^ 3) := by
  have e := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s)
  have x0 := Real.sqrt_nonneg (s : ℝ)
  constructor
  · have a : ∑ i ∈ range s, √((i : ℝ) + 1) ≤ s * √s := (sum_le_card_nsmul _ _ √s fun i hi =>
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hi))).trans_eq (by simp)
    rcases Nat.eq_zero_or_pos s with rfl | p
    · simp
    have : 1 ≤ √(s : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast p)
    generalize √(s : ℝ) = x at *
    rw [← e] at a ⊢; nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 this)]
  · intro p
    have a := QueryEngine.sqrt_sum s
    have b : ∑ i ∈ range s, √((i : ℝ) + 1) = ∑ i ∈ range s, √(i : ℝ) + √s := by
      rw [← sum_range_succ (fun i => √(i : ℝ)), sum_range_succ']; simp
    have : 32 ≤ √(s : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast p)
    rw [b]
    generalize √(s : ℝ) = x at *
    rw [← e]; nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 this), mul_nonneg x0 (sub_nonneg.2 this)]
theorem real_one (A : Dist W R C ℓ) : pr A.real (fun _ => True) = 1 := dens_one fun π => out_nm _ (realP_uni π) A ()
theorem ideal_one (A : Dist W R C ℓ) : pr A.ideal (fun _ => True) = 1 := dens_one fun F => out_nm _ (sim_uni F) A mem0
theorem plan_indiff (c2 : 2 ≤ Fintype.card C) (p : Plan (Regs W R C ℓ) (Query W R C ℓ)) {i : Regs W R C ℓ → ℂ} (hi : nm i = 1) {k : ℝ} (k12 : 12 ≤ k)
    (hs : p.cost Query.cost = s) (h : 17 * ∑ j ∈ range s, √((j : ℝ) + 1) + 3 * s ≤ k * √s ^ 3) :
    Close (p.state (fun π q => q.mat (sponge π) (realP π)) fun _ x => if x.2 = () then i x.1 else 0)
      (p.state (fun F q => q.mat F (sim F)) fun _ x => if x.2 = mem0 then i x.1 else 0)
      (k * √s ^ 3 / √(Fintype.card C) + 9 * √s ^ 3 / √(Fintype.card (R × C))) := by
  have c0 : 0 < √(Fintype.card C : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  by_cases l : 36 * s ≤ Fintype.card C
  · have cN : Fintype.card C ≤ Fintype.card (R × C) := by rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos
    have : Nonempty W := by
      by_contra c
      rw [show i = 0 from funext fun a => (c ⟨a.1⟩).elim, nm_zero] at hi
      exact zero_ne_one hi
    have z : ∀ j < s, zeta C j ≤ 1 / 2 := fun j hj => by
      have : ((2 * j + 1) * 2 : ℝ) ≤ Fintype.card C := by exact_mod_cast (by omega)
      rw [zeta, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) two_pos]; linarith
    have N : (2 * s : ℝ) < Fintype.card (R × C) := by exact_mod_cast (by omega)
    have η0 : (0 : ℝ) ≤ s / (Fintype.card (R × C) - 2 * s) / 2 := div_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) two_pos.le
    have A0 : ∀ t, 0 ≤ ∑ j ∈ Ico t s, e₃ R C 1 0 j := fun t => sum_nonneg fun j _ => by
      have := QueryEngine.IdealPermModel.del0 (Fintype.card (R × C)) (j + 1)
      unfold e₃; positivity
    have B0 : ∀ t, 0 ≤ ∑ j ∈ Ico t s, (e₃ R C 0 1 j + e₂ C j) := fun t => sum_nonneg fun j _ => by
      rw [e₃, e₂, mul_zero]; positivity
    refine (Plan.close (c := Query.cost) (s := s) (G := fun t δ φ φ' => ∃ α β ε₁ ε₂, J α β ε₁ ε₂ t φ φ' ∧ ε₁ + ε₂ +
      α * (∑ j ∈ Ico t s, e₃ R C 1 0 j + s / (Fintype.card (R × C) - 2 * s) / 2) + β * ∑ j ∈ Ico t s, (e₃ R C 0 1 j + e₂ C j) ≤ δ)
      (fun t δ φ φ' ts ⟨α, β, ε₁, ε₂, j, d⟩ => (j.close (by omega)).mono (le_trans ?_ d))
      (fun t δ φ φ' q ts ⟨α, β, ε₁, ε₂, j, d⟩ => ⟨_, _, _, _, j.query z (by omega) q ts, le_trans (le_of_eq ?_) d⟩)
      (fun t δ φ φ' n K u ⟨α, β, ε₁, ε₂, j, d⟩ => ?_) p 0 _ _ _ (by omega) ⟨1, 1, 0, 0, J.init hi, le_rfl⟩).mono
      (le_trans (le_of_eq ?_) ((sum_e rfl rfl l).trans (add_le_add (div_le_div_of_nonneg_right h c0.le) le_rfl)))
    · have e : ∀ j, e₁ R C j = e₃ R C 1 0 j + e₃ R C 0 1 j := fun j => by unfold e₁ e₃; ring
      simp only [e, sum_add_distrib, range_eq_Ico]; ring
    · have t' : (t : ℝ) ≤ s := by exact_mod_cast ts
      have m : (t : ℝ) / (Fintype.card (R × C) - 2 * t) ≤ s / (Fintype.card (R × C) - 2 * s) :=
        div_le_div₀ (Nat.cast_nonneg _) t' (by linarith) (by linarith)
      obtain ⟨a, -, ψ, -, -, b, -⟩ := j
      linarith [mul_le_mul_of_nonneg_right m a.1, mul_nonneg a.1 (A0 t), mul_nonneg ((nm0 _).trans b) (B0 t)]
    · have e : ∀ j, e₃ R C α β j = α * e₃ R C 1 0 j + β * e₃ R C 0 1 j := fun j => by unfold e₃; ring
      rw [← sum_Ico_consecutive _ (Nat.le_add_right t q.cost) ts, ← sum_Ico_consecutive (fun j => e₃ R C 0 1 j + e₂ C j) (Nat.le_add_right t q.cost) ts,
        sum_congr rfl fun j _ => e j]
      simp only [sum_add_distrib, ← mul_sum]; ring
    · obtain ⟨a, b, x, y, a1, b1, x1, y1, m⟩ := j.act u
      exact ⟨_, (((x1.add y1).add (a1.mul (add_nonneg (A0 t) η0))).add (b1.mul (B0 t))).mono d, fun i => ⟨_, _, _, _, m i, le_rfl⟩⟩
  · refine (Plan.far (fun π => mat_nm _ (realP_uni π)) (fun F => mat_nm _ (sim_uni F)) p (fun _ => (start_nm _).trans hi)
      fun _ => (start_nm _).trans hi).mono (le_add_of_le_of_nonneg ((le_div_iff₀ c0).2 ?_) (by positivity))
    have s1 : 1 ≤ √(s : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega))
    have a : √(Fintype.card C : ℝ) ≤ 6 * √s := Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact_mod_cast (by omega)⟩
    have b : √(s : ℝ) ≤ √s ^ 3 := le_self_pow₀ s1 (by norm_num)
    nlinarith
theorem ofList_state {Ω M : Type} [Fintype Ω] [Fintype M] (f : Ω → Str R ℓ → R) (P : Ω → _) :
    ∀ l u (φ : Ω → Regs W R C ℓ × M → ℂ), (Plan.ofList l u).state (fun ω q => Query.mat (f ω) (P ω) q) φ = dens fun ω => run (f ω) (P ω) l (φ ω)
  | [], _, _ => rfl
  | s :: l, u, φ => by simp only [Plan.ofList, Plan.state, Fintype.sum_unique, ofList_state f P l, run]
theorem indiff (c2 : 2 ≤ Fintype.card C) (A : Dist W R C ℓ) {k : ℝ} (k12 : 12 ≤ k)
    (h : 17 * ∑ i ∈ range A.cost, √((i : ℝ) + 1) + 3 * A.cost ≤ k * √A.cost ^ 3) :
    Close A.real A.ideal (k * √A.cost ^ 3 / √(Fintype.card C) + 9 * √A.cost ^ 3 / √(Fintype.card (R × C))) := by
  have := plan_indiff c2 (.ofList A.prog A.uni) A.unit k12 (ofList_cost _ _ _) h
  rw [ofList_state, ofList_state] at this
  unfold Dist.real Dist.ideal Dist.idealWith Dist.out; convert this <;> rfl
/-! The oracles see only the address, the output register and their own memory. -/
theorem realP_local (π : Equiv.Perm (R × C)) : (realP π : _ → Matrix (Regs W R C ℓ × Unit) _ ℂ) = fun ad => atAddr ad (perm π) :=
  funext fun ad => (atAddr_pm ad fun q x => (x.1 + ans π q, x.2)).symm
/-- The part of the simulator between its two queries. -/
def mid (q : Addr R C) : Matrix ((R × C) × Mem R C ℓ) ((R × C) × Mem R C ℓ) ℂ :=
  bk (fun _ => swp (parM q)) * pm (fun x => (x.1 + (case x.2.1 x.2.2.1 q).val x.2, x.2)) * bk fun _ => swp (parM q)
theorem mid_uni (q : Addr R C) : UniM (mid q : Matrix (_ × Mem R C ℓ) _ ℂ) :=
  have m := @QueryEngine.IdealPermModel.RegisterAdd.mul ((R × C) × Mem R C ℓ) _
  have b := gram_uni (bk_gram (T := fun _ => True) fun _ : R × C => swp_gram (parM_wf (ℓ := ℓ) q))
  m (m b (QueryEngine.pm_uni fun ⟨_, _⟩ ⟨_, _⟩ h => by
    obtain ⟨a, rfl⟩ := Prod.mk.inj h; exact Prod.ext (add_right_cancel a) rfl)) b
theorem mid_none : (mid none : Matrix (_ × Mem R C ℓ) _ ℂ) = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  have b : ∀ v : (R × C) × Mem R C ℓ → ℂ, bk (fun _ => swp (parM none)) *ᵥ v = v := fun v => funext fun ⟨a, s⟩ => by
    rw [bk_mv]; exact congrFun (swp_none _) s
  rw [mid, ← mulVec_mulVec, ← mulVec_mulVec, b, b, one_mulVec, pm_pk]
  simpa [case, Case.val] using pk_one v
theorem sim_local (F : Str R ℓ → R) : (sim F : _ → Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) = fun ad => atAddr ad fun q =>
    query F (fun K O => (case K O q).name) * mid q * query F fun K O => (case K O q).name := funext fun ad => by
  simp only [mid, query, ← atAddr_mul, atAddr_pm, atAddr_bk]; rfl
/-- The simulator as an oracle on the address, the output register and its memory. -/
def simAt (F : Str R ℓ → R) (q : Addr R C) : Matrix ((R × C) × Mem R C ℓ) ((R × C) × Mem R C ℓ) ℂ :=
  query F (fun K O => (case K O q).name) * mid q * query F fun K O => (case K O q).name
theorem world_indiff (c2 : 2 ≤ Fintype.card C) (p : Plan (Regs W R C ℓ) (Query W R C ℓ)) {i : Regs W R C ℓ → ℂ} (hi : nm i = 1) {k : ℝ} (k12 : 12 ≤ k)
    (hs : p.cost Query.cost = s) (h : 17 * ∑ j ∈ range s, √((j : ℝ) + 1) + 3 * s ≤ k * √s ^ 3) :
    Close (world p i sponge perm ()) (world p i (fun F => F) simAt mem0) (k * √s ^ 3 / √(Fintype.card C) + 9 * √s ^ 3 / √(Fintype.card (R × C))) ∧
    pr (world p i sponge perm ()) (fun _ => True) = 1 ∧ pr (world p i (fun F => F) simAt mem0) (fun _ => True) = 1 := by
  have a := plan_indiff c2 p hi k12 hs h
  have b := Plan.one (fun π => mat_nm (sponge π) (realP_uni π)) p (φ := fun _ x => if x.2 = () then i x.1 else 0) fun _ => (start_nm _).trans hi
  have d := Plan.one (fun F => mat_nm F (sim_uni F)) p (φ := fun _ x => if x.2 = mem0 then i x.1 else 0) fun _ => (start_nm _).trans hi
  simp only [realP_local, sim_local] at a b d
  unfold world simAt
  exact ⟨by convert a; simp, by convert b; simp, by convert d⟩
theorem world_ofList (A : Dist W R C ℓ) : A.real = world (.ofList A.prog A.uni) A.init sponge perm () ∧
    A.ideal = world (.ofList A.prog A.uni) A.init (fun F => F) simAt mem0 ∧ ∀ {M : Type} [Fintype M] S (m : M),
      A.idealWith (fun F ad => atAddr ad (S F)) m = world (.ofList A.prog A.uni) A.init (fun F => F) S m := by
  unfold world simAt Dist.real Dist.ideal Dist.idealWith Dist.out
  simp only [ofList_state, ← realP_local, ← sim_local]
  refine ⟨?_, ?_, fun _ _ => ?_⟩ <;> first | trivial | congr

end SpongeIndiff
