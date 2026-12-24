import Quantum.Puncture.Statement
import Quantum.Textbook.Proof.Hiding
import Quantum.Proof.BaseTop
import Quantum.Proof.BaseMean
/-! # Cuts of a vector, forms of watched runs, counts and moves -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset
open Textbook (M M_op M_shift measure measure_keeps)
open scoped ENNReal
variable {Q G α β γ σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-! ## Cuts -/
/-- The part of ψ on the basis states that meet P. -/
def cut (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : S.Basis → ℂ := fun z => if P z then ψ z else 0
theorem test_mulVec (P P' : S.Basis → Prop) (o ψ) :
    test P P' o *ᵥ ψ = cut (fun z => (if P z then 1 else if P' z then 2 else 0 : Fin 3) = o) ψ := by
  funext z; rw [test, mulVec_diagonal, cut]; split_ifs <;> simp
theorem cut_congr {P P' : S.Basis → Prop} (h : ∀ z, P z ↔ P' z) (ψ) : cut P ψ = cut P' ψ :=
  funext fun z => by simp only [cut, h z]
theorem test_zero (P P' : S.Basis → Prop) (ψ) : test P P' 0 *ᵥ ψ = cut (fun z => ¬ P z ∧ ¬ P' z) ψ := by
  rw [test_mulVec]; exact cut_congr (fun z => by split_ifs <;> simp [*]) ψ
theorem test_one (P P' : S.Basis → Prop) (ψ) : test P P' 1 *ᵥ ψ = cut P ψ := by
  rw [test_mulVec]; exact cut_congr (fun z => by split_ifs <;> simp [*]) ψ
theorem test_two (P P' : S.Basis → Prop) (ψ) : test P P' 2 *ᵥ ψ = cut (fun z => ¬ P z ∧ P' z) ψ := by
  rw [test_mulVec]; exact cut_congr (fun z => by split_ifs <;> simp [*]) ψ
theorem test_keeps (P P' : S.Basis → Prop) : ∑ o, (test P P' o)ᴴ * test P P' o = 1 := by
  simp only [test, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext z z'
  rw [Matrix.sum_apply]
  by_cases e : z = z'
  · subst e; simp [apply_ite star]
  · simp [diagonal_apply_ne _ e, one_apply_ne e]
theorem mass_cut (P : S.Basis → Prop) (ψ) : mass (cut P ψ) = ∑ z, if P z then ‖ψ z‖ ^ 2 else 0 :=
  Finset.sum_congr rfl fun z _ => by unfold cut; split_ifs <;> simp
theorem mass_cut_mono {P P' : S.Basis → Prop} (h : ∀ z, P z → P' z) (ψ) : mass (cut P ψ) ≤ mass (cut P' ψ) := by
  rw [mass_cut, mass_cut]
  exact Finset.sum_le_sum fun z _ => by
    by_cases a : P z
    · simp [a, h z a]
    · rw [if_neg a]; split_ifs <;> positivity
theorem mass_cut_add (P : S.Basis → Prop) (ψ) : mass (cut P ψ) + mass (cut (¬ P ·) ψ) = mass ψ := by
  rw [mass_cut, mass_cut, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by by_cases a : P z <;> simp [a]
theorem cut_sub (P : S.Basis → Prop) (u w) : cut P (u - w) = cut P u - cut P w :=
  funext fun z => by simp only [cut, Pi.sub_apply]; split_ifs <;> simp
theorem cut_true (ψ : S.Basis → ℂ) {P : S.Basis → Prop} (h : ∀ z, P z) : cut P ψ = ψ := funext fun z => if_pos (h z)
/-- Layers that agree on the slots of a cut move the cut alike. -/
theorem shift_cut {l} {v v' : S.X → S.V} {P : (Fin S.K → S.X) → Prop} (h : ∀ y, P y → ∀ i ∈ l, v (y i) = v' (y i)) (ψ) :
    shift l v (cut (fun z => P z.1) ψ) = shift l v' (cut (fun z => P z.1) ψ) := funext fun z => by
  by_cases a : P z.1
  · exact shift_apply_congr l v _ (h _ a)
  · simp only [shift, cut, a, if_false]
theorem not_meets_none (l) (f : S.X → Prog Q R S.V) (s : σ) (z) : ¬ Meets (none' s) l f z :=
  fun ⟨_, _, _, _, _, e⟩ => e
theorem meets_iff {P P' : Q → Prop} (h : ∀ x, P x ↔ P' x) (l) (f : S.X → Prog Q R S.V) (z) : Meets P l f z ↔ Meets P' l f z := by
  rw [show P = P' from funext fun x => propext (h x)]
theorem meets_or (P P' : Q → Prop) (l) (f : S.X → Prog Q R S.V) (z) :
    Meets (fun x => P x ∨ P' x) l f z ↔ Meets P l f z ∨ Meets P' l f z :=
  ⟨fun ⟨u, hu, x, k, e, h⟩ => h.imp (fun a => ⟨u, hu, x, k, e, a⟩) fun a => ⟨u, hu, x, k, e, a⟩,
    fun h => h.elim (fun ⟨u, hu, x, k, e, a⟩ => ⟨u, hu, x, k, e, .inl a⟩) fun ⟨u, hu, x, k, e, a⟩ => ⟨u, hu, x, k, e, .inr a⟩⟩
/-- A routine of one call that stays off P is served alike by hosts that agree off P. -/
theorem serve_congr {h h' : (x : Q) → σ → Prog G RG (R x × σ)} {P : Q → Prop} {s : σ} (e : ∀ x, ¬ P x → h' x s = h x s)
    {o} {f : Prog Q R β} (u : Law.Plain o f 1) (n : ¬ Asks P f) : f.serve h' s = f.serve h s := by
  cases f with
  | ret b => rfl
  | draw p k => exact u.elim
  | ask x k =>
    rw [Prog.serve, Prog.serve, e x fun a => n ⟨x, k, rfl, a⟩]
    refine congrArg _ (funext fun r => ?_)
    have := u.2.2 r.1
    cases hk : k r.1 with
    | ret b => rfl
    | draw p k => rw [hk] at this; exact this.elim
    | ask y k' => rw [hk] at this; exact absurd this.2.1 (by simp)

/-! ## Forms -/
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
/-- The quadratic form of a tree, for a weight on its output. -/
def fm (T : Tree S G RG β) (φ : β → ℝ≥0∞) (ψ : S.Basis → ℂ) (e : ε) : ℝ≥0∞ := T.form E val (fun y => φ y.1) ψ e
theorem fm_ret (b : β) (φ ψ e) : fm E val (.ret b) φ ψ e = φ b * M ψ := rfl
theorem fm_draw (p : PMF γ) (k : γ → Tree S G RG β) (φ ψ e) : fm E val (.draw p k) φ ψ e = ∑' b, p b * fm E val (k b) φ ψ e := rfl
theorem fm_act (m op) (k : Fin (m + 1) → Tree S G RG β) (φ ψ e) :
    fm E val (.act m op k) φ ψ e = ∑ o, fm E val (k o) φ (op o *ᵥ ψ) e := rfl
theorem fm_layer (l f) (k : Tree S G RG β) (φ ψ e) :
    fm E val (.layer l f k) φ ψ e = fm E val k φ (shift l (fun x => val e (f x)) ψ) e := rfl
theorem fm_after (p : Prog G RG γ) (k : γ → Tree S G RG β) (φ ψ e) :
    fm E val (after p k) φ ψ e = ∑' r, lawWith E p e r * fm E val (k r.1) φ ψ r.2 := by
  induction p generalizing e with
  | ret b => exact (tsum_pure_mul' (b, e) fun r => fm E val (k r.1) φ ψ r.2).symm
  | draw p f ih => rw [after_draw, fm_draw, lawWith, tsum_bind_mul']; exact tsum_congr fun b => by rw [ih]
  | ask x f ih =>
    rw [lawWith, tsum_bind_mul']
    exact tsum_congr fun r => congrArg (E x e r * ·) (ih r.1 r.2)
theorem fm_le {T : Tree S G RG β} {o ok q d n} (c : T.Caps o ok q d n) {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) (ψ e) :
    fm E val T φ ψ e ≤ M ψ := form_le_mass E val c (fun y => hφ y.1) ψ e
theorem fm_add (T : Tree S G RG β) (φ φ' : β → ℝ≥0∞) (ψ e) :
    fm E val T (fun b => φ b + φ' b) ψ e = fm E val T φ ψ e + fm E val T φ' ψ e := form_add_fun E val T _ _ ψ e
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
/-- The values that a layer adds under the host h. -/
abbrev adds (f : S.X → Prog Q R S.V) (s : σ) (e : ε) : S.X → S.V := fun x => val e (Prod.fst <$> (f x).serve h s)
theorem fm_watch_layer (mine rest : σ → Q → Prop) (l f) (k : Tree S Q R α) (s φ ψ e) :
    fm E val (watch h fin mine rest (.layer l f k) s) φ ψ e =
      fm E val (watch h fin mine rest k s) φ
        (shift l (adds val h f s e) (cut (fun z => ¬ Meets (mine s) l f z ∧ ¬ Meets (rest s) l f z) ψ)) e +
      φ (.found true) * M (cut (Meets (mine s) l f) ψ) +
      φ .stopped * M (cut (fun z => ¬ Meets (mine s) l f z ∧ Meets (rest s) l f z) ψ) := by
  rw [watch, fm_act, Fin.sum_univ_three, test_zero, test_one, test_two]; rfl

/-! ## Counts -/
theorem caps_watch (mine rest : σ → Q → Prop) {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s) : (watch h fin mine rest t s).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n with
  | ret a => exact caps_after_none fun _ => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    rw [watch]; split_ifs
    · trivial
    · trivial
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih =>
    refine ⟨test_keeps _ _, fun i => ?_⟩
    match i with
    | 0 => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
    | 1 => trivial
    | 2 => trivial
theorem caps_extract (rest : σ → Q → Prop) (c' b) {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s i) : (extract h rest c' b t s i).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s i
  | ask x k ih =>
    rw [extract]; split_ifs
    all_goals first | trivial | exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2 _
  | act m op k ih => exact ⟨ht.1, fun j => ih j (ht.2 j) s i⟩
  | layer l f k ih =>
    rw [extract]; split
    · exact ⟨measure_keeps, fun _ => trivial⟩
    · refine ⟨test_keeps _ _, fun j => ?_⟩
      match j with
      | 0 => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s _⟩
      | 1 => trivial
      | 2 => trivial
end Quantum.Puncture
