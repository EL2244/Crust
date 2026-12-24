import Model.Reject.Hidden
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

noncomputable def sumB : Nat → ((Nat → Bool) → ℝ) → ℝ
  | 0, F => F (fun _ => false)
  | m + 1, F => sumB m (fun b => F (upd b m false) + F (upd b m true))
noncomputable def Epat (p : Nat → ℝ) (F : (Nat → Nat) → (Nat → Bool) → ℝ) : ℝ :=
  Noise.avgVec 𝐏ₙ 4 (fun v => sumB 4 (fun b => prodTo 4 (fun j => if b j then p (v j) else 1 - p (v j)) * F v b))
noncomputable def Lre (h : ℝ) (K : Nat) (ν : Nat → Int) (p : Nat → ℝ) (A : Nat → Nat → (Nat → Int) → ℝ)
    (v : Nat → Nat) (b : Nat → Bool) (y : Nat → ℝ) : ℝ :=
  blockR (fun x => prodTo 4 (fun j =>
    if b j then A j (v j) x / p (v j) * Kb h K j y (ctr ν x) else (1 - A j (v j) x) / (1 - p (v j))))
noncomputable def L0 (h : ℝ) (K : Nat) (b : Nat → Bool) (y : Nat → ℝ) : ℝ :=
  blockR (fun x => prodTo 4 (fun j => if b j then Kb h K j y (xh x) else 1))

noncomputable def delG (τ : ℝ) : ℝ := 10 * τ + 1 / 2 ^ 270
noncomputable def UG (f r s : ℝ) : ℝ := 257 / 10 ^ 14 + 105 / 10000 * f + s + 274 / 100 * r
noncomputable def RG (κ τ f r s : ℝ) (e : Nat) : ℝ :=
  1 + ((e : ℝ) + 2) * (epsW + 10 * τ + 1 / 2 ^ 269)
    + ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + 202 / 100 * κ + 3 / 10 ^ 12) ^ e * (UG f r s * UG f r s) * (1 + 2 * κ)

def GridBound (δ : ℝ) (R : Nat → ℝ) (N : Nat) : Prop :=
  ∀ ν p A ok Cw, Adm ν → TestSide ν p A ok Cw →
    ∃ Lg : (Nat → Nat) → (Nat → Bool) → (Nat → Int) → ℝ,
      (∀ v b k, 0 ≤ Lg v b k) ∧
      (∀ v b k, Noise.InRange 𝐏ₙ 4 v → Lg v b k ≤ Lre (gr.h N) (gr.K N) ν p A v b (pt (gr.h N) k)) ∧
      Epat p (fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => Lre (gr.h N) (gr.K N) ν p A v b (pt (gr.h N) k) - Lg v b k)) ≤ δ ∧
      ∀ e : Nat, Epat p (fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k =>
        Lg v b k ^ (e + 2) / L0 (gr.h N) (gr.K N) b (pt (gr.h N) k) ^ (e + 1))) ≤ R e

namespace Asm

def SPos {α : Type} (E : (α → ℝ) → ℝ) : Prop := ∀ F : α → ℝ, (∀ x, 0 < F x) → 0 < E F

theorem spos_sgn : SPos sgnR := fun F h => by have := h 1; have := h (-1); unfold sgnR; grind
theorem spos_bit : SPos bitR := fun F h => by have := h 0; have := h 1; unfold bitR; grind
theorem SPos.pow {α : Type} {E : (α → ℝ) → ℝ} (h : SPos E) (n : Nat) : SPos (expPow E n) := by
  induction n with
  | zero => intro F hF; unfold expPow; exact hF []
  | succ n ih => intro F hF; unfold expPow; exact h _ (fun x => ih _ (fun l => hF _))
theorem spos_en : SPos enR := fun _ h => spos_bit.pow 7 _ (fun _ => spos_sgn.pow 14 _ (fun _ => h _))
theorem spos_block : SPos blockR := fun _ h => spos_en.pow 11264 _ (fun _ => spos_sgn.pow 11264 _ (fun _ => h _))

end Asm

theorem L0_pos (N : Nat) (b : Nat → Bool) (y : Nat → ℝ) : 0 < L0 (gr.h N) (gr.K N) b y := by
  apply Asm.spos_block; intro x
  apply prodTo_pos; intro j _
  split
  · exact Kb_pos (gr.pos N) _ _ _ _
  · grind

namespace Asm

def PR (p : Nat → ℝ) : Prop := ∀ v, v < 𝐏ₙ → 0 < p v ∧ p v < 1

theorem pos_sumB (m : Nat) : Pos (sumB m) where
  add := by
    induction m with
    | zero => intro F G; rfl
    | succ m ih =>
      intro F G
      show sumB m _ = sumB m _ + sumB m _
      rw [← ih]; congr 1; funext b; grind
  smul := by
    induction m with
    | zero => intro c F; rfl
    | succ m ih =>
      intro c F
      show sumB m _ = c * sumB m _
      rw [← ih]; congr 1; funext b; grind
  mono := by
    induction m with
    | zero => intro F G h; exact h _
    | succ m ih =>
      intro F G h
      exact ih _ _ (fun b => by have := h (upd b m false); have := h (upd b m true); grind)

theorem sumB_prod (m : Nat) (a r : Nat → ℝ) :
    sumB m (fun b => prodTo m (fun j => if b j then a j else r j)) = prodTo m (fun j => a j + r j) := by
  induction m with
  | zero => show prodTo 0 _ = prodTo 0 _; rw [prodTo_zero, prodTo_zero]
  | succ m ih =>
    have e : ∀ (b : Nat → Bool) (t : Bool), prodTo (m + 1) (fun j => if upd b m t j then a j else r j)
        = (if t then a m else r m) * prodTo m (fun j => if b j then a j else r j) := fun b t => by
      rw [prodTo_succ, prodTo_congr (g := fun j => if b j then a j else r j)
        (fun j hj => by simp only [upd, if_neg (show j ≠ m by omega)])]
      simp only [upd, if_true]
      grind
    show sumB m _ = _
    rw [prodTo_succ, ← ih, CommSemiring.mul_comm, ← (pos_sumB m).smul]
    congr 1; funext b
    show prodTo (m + 1) (fun j => if upd b m false j then a j else r j)
      + prodTo (m + 1) (fun j => if upd b m true j then a j else r j) = _
    rw [e, e]; simp only [Bool.false_eq_true, if_false, if_true]; grind

theorem lin_avgVec (N m : Nat) : LinExp (fun F : (Nat → Nat) → ℝ => Noise.avgVec N m F) where
  add := by
    induction m with
    | zero => intro F G; rfl
    | succ m ih =>
      intro F G
      show Noise.avg N _ = Noise.avg N _ + Noise.avg N _
      rw [← Noise.avg_add]
      exact Noise.avg_congr (fun u _ => ih _ _)
  smul c F := Noise.avgVec_mul_left c m F

theorem avgVec_prod (N m : Nat) (f : Nat → Nat → ℝ) :
    Noise.avgVec N m (fun v => prodTo m (fun j => f j (v j))) = prodTo m (fun j => Noise.avg N (f j)) := by
  induction m generalizing f with
  | zero => show prodTo 0 _ = prodTo 0 _; rw [prodTo_zero, prodTo_zero]
  | succ m ih =>
    show Noise.avg N _ = _
    rw [prodTo_succ', ← ih (fun j => f (j + 1)), ← Noise.avg_mul_right]
    apply Noise.avg_congr; intro u _
    rw [← Noise.avgVec_mul_left]
    apply Noise.avgVec_congr; intro U _
    show prodTo (m + 1) (fun j => f j (Noise.vcons u U j)) = _
    rw [prodTo_succ']; rfl

theorem Epat_add (p : Nat → ℝ) (F G : (Nat → Nat) → (Nat → Bool) → ℝ) :
    Epat p (fun v b => F v b + G v b) = Epat p F + Epat p G := by
  unfold Epat
  rw [← (lin_avgVec 𝐏ₙ 4).add]
  apply Noise.avgVec_congr; intro v _
  rw [← (pos_sumB 4).add]; congr 1; funext b; grind
theorem Epat_smul (p : Nat → ℝ) (c : ℝ) (F : (Nat → Nat) → (Nat → Bool) → ℝ) :
    Epat p (fun v b => c * F v b) = c * Epat p F := by
  unfold Epat
  rw [← Noise.avgVec_mul_left]
  apply Noise.avgVec_congr; intro v _
  rw [← (pos_sumB 4).smul]; congr 1; funext b; grind
theorem wt_nonneg {p : Nat → ℝ} (hp : PR p) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool) :
    0 ≤ prodTo 4 (fun j => if b j then p (v j) else 1 - p (v j)) := by
  apply prodTo_nonneg; intro j hj
  have := hp _ (hv j hj)
  split <;> grind

theorem Epat_mono {p : Nat → ℝ} (hp : PR p) {F G : (Nat → Nat) → (Nat → Bool) → ℝ}
    (h : ∀ v b, Noise.InRange 𝐏ₙ 4 v → F v b ≤ G v b) : Epat p F ≤ Epat p G := by
  unfold Epat
  apply Noise.avgVec_le; intro v hv
  exact (pos_sumB 4).mono _ _ (fun b => mul_le_left (wt_nonneg hp hv b) (h v b hv))
theorem Epat_const (p : Nat → ℝ) (c : ℝ) : Epat p (fun _ _ => c) = c := by
  unfold Epat
  rw [Noise.avgVec_congr (G := fun _ => c) 4 (fun v _ => ?_), Noise.avgVec_const (by decide)]
  rw [lin_mul_right (pos_sumB 4).toLinExp, sumB_prod 4 (fun j => p (v j)) (fun j => 1 - p (v j)),
    prodTo_congr (g := fun _ => (1 : ℝ)) (fun j _ => by grind), prodTo_one, Semiring.one_mul]

noncomputable def Lw (h : ℝ) (K : Nat) (ν : Nat → Int) (p : Nat → ℝ) (w : (Nat → Int) → ℝ)
    (a r : Nat → Nat → (Nat → Int) → ℝ) (v : Nat → Nat) (b : Nat → Bool) (y : Nat → ℝ) : ℝ :=
  blockR (fun x => w x * prodTo 4 (fun j =>
    if b j then a j (v j) x / p (v j) * Kb h K j y (ctr ν x) else r j (v j) x / (1 - p (v j))))

theorem wt_cancel {p : Nat → ℝ} (hp : PR p) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool)
    (a r κ : Nat → ℝ) :
    prodTo 4 (fun j => if b j then p (v j) else 1 - p (v j))
        * prodTo 4 (fun j => if b j then a j / p (v j) * κ j else r j / (1 - p (v j)))
      = prodTo 4 (fun j => if b j then a j else r j) * prodTo 4 (fun j => if b j then κ j else 1) := by
  rw [← prodTo_mul, ← prodTo_mul]
  apply prodTo_congr; intro j hj
  have h := hp _ (hv j hj)
  have h1 : p (v j) ≠ 0 := by grind
  have h2 : 1 - p (v j) ≠ 0 := by grind
  cases b j
  · simp only [Bool.false_eq_true, if_false]
    generalize 1 - p (v j) = u at *
    grind
  · simp only [if_true]
    generalize p (v j) = u at *
    grind

theorem mass_one (h : ℝ) (K : Nat) (ν : Nat → Int) {p : Nat → ℝ} (hp : PR p) {w : (Nat → Int) → ℝ}
    {a r : Nat → Nat → (Nat → Int) → ℝ} {G : (Nat → Int) → ℝ} {c : ℝ}
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ j v x, j < 4 → v < 𝐏ₙ → 0 ≤ a j v x ∧ 0 ≤ r j v x) {v : Nat → Nat}
    (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool)
    (hG : ∀ x, Bdd 𝐧 381207552 x →
      EA h K 𝐧 (fun k => G k * prodTo 4 (fun j => if b j then Kb h K j (pt h k) (ctr ν x) else 1)) ≤ c) :
    prodTo 4 (fun j => if b j then p (v j) else 1 - p (v j)) * EA h K 𝐧 (fun k => G k * Lw h K ν p w a r v b (pt h k))
      ≤ blockR (fun x => c * w x * prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x)) := by
  have hE := (mean_EA h K 𝐧).toLinExp
  have e1 : prodTo 4 (fun j => if b j then p (v j) else 1 - p (v j))
        * EA h K 𝐧 (fun k => G k * Lw h K ν p w a r v b (pt h k))
      = EA h K 𝐧 (fun k => blockR (fun x => w x * prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x)
        * (G k * prodTo 4 (fun j => if b j then Kb h K j (pt h k) (ctr ν x) else 1)))) := by
    rw [← hE.smul]; congr 1; funext k
    unfold Lw
    rw [← Semiring.mul_assoc, ← mean_block.smul]; congr 1; funext x
    have := wt_cancel hp hv b (fun j => a j (v j) x) (fun j => r j (v j) x) (fun j => Kb h K j (pt h k) (ctr ν x))
    generalize prodTo 4 (fun j => if b j then p (v j) else 1 - p (v j)) = W at *
    generalize prodTo 4 (fun j => if b j then a j (v j) x / p (v j) * Kb h K j (pt h k) (ctr ν x)
      else r j (v j) x / (1 - p (v j))) = X at *
    generalize prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x) = Y at *
    generalize prodTo 4 (fun j => if b j then Kb h K j (pt h k) (ctr ν x) else 1) = Z at *
    calc W * G k * (w x * X) = w x * G k * (W * X) := by grind
      _ = w x * Y * (G k * Z) := by rw [this]; grind
  rw [e1, ← comm_block _ _ hE]
  apply blockR_mono; intro x hx
  rw [hE.smul]
  have y0 : 0 ≤ prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x) := by
    apply prodTo_nonneg; intro j hj
    have := ha j (v j) x hj (hv j hj)
    split
    · exact this.1
    · exact this.2
  have := mul_le_left (mul_nonneg' (hw x) y0) (hG x hx)
  generalize prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x) = Y at *
  generalize EA h K 𝐧 _ = Z at *
  grind

theorem mass_gen (h : ℝ) (K : Nat) (ν : Nat → Int) {p : Nat → ℝ} (hp : PR p) {w : (Nat → Int) → ℝ}
    {a r : Nat → Nat → (Nat → Int) → ℝ} {B : Nat → (Nat → Int) → ℝ} {G : (Nat → Bool) → (Nat → Int) → ℝ} {c : ℝ}
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ j v x, j < 4 → v < 𝐏ₙ → 0 ≤ a j v x ∧ 0 ≤ r j v x) (hc : 0 ≤ c)
    (hB : ∀ j x, j < 4 → Noise.avg 𝐏ₙ (fun v => a j v x + r j v x) ≤ B j x)
    (hG : ∀ b x, Bdd 𝐧 381207552 x →
      EA h K 𝐧 (fun k => G b k * prodTo 4 (fun j => if b j then Kb h K j (pt h k) (ctr ν x) else 1)) ≤ c) :
    Epat p (fun v b => EA h K 𝐧 (fun k => G b k * Lw h K ν p w a r v b (pt h k)))
      ≤ c * blockR (fun x => w x * prodTo 4 (fun j => B j x)) := by
  have s1 : Epat p (fun v b => EA h K 𝐧 (fun k => G b k * Lw h K ν p w a r v b (pt h k)))
      ≤ Noise.avgVec 𝐏ₙ 4 (fun v => sumB 4 (fun b =>
        blockR (fun x => c * w x * prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x)))) := by
    unfold Epat
    apply Noise.avgVec_le; intro v hv
    exact (pos_sumB 4).mono _ _ (fun b => mass_one h K ν hp hw ha hv b (hG b))
  have s2 : Noise.avgVec 𝐏ₙ 4 (fun v => sumB 4 (fun b =>
        blockR (fun x => c * w x * prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x))))
      = blockR (fun x => c * w x * prodTo 4 (fun j => Noise.avg 𝐏ₙ (fun v => a j v x + r j v x))) := by
    have e : ∀ v : Nat → Nat, sumB 4 (fun b =>
          blockR (fun x => c * w x * prodTo 4 (fun j => if b j then a j (v j) x else r j (v j) x)))
        = blockR (fun x => c * w x * prodTo 4 (fun j => a j (v j) x + r j (v j) x)) := fun v => by
      rw [← comm_block _ _ (pos_sumB 4).toLinExp]
      congr 1; funext x
      rw [(pos_sumB 4).smul, sumB_prod 4 (fun j => a j (v j) x) (fun j => r j (v j) x)]
    rw [Noise.avgVec_congr 4 (fun v _ => e v)]
    have := comm_block _ _ (lin_avgVec 𝐏ₙ 4)
      (fun x (v : Nat → Nat) => c * w x * prodTo 4 (fun j => a j (v j) x + r j (v j) x))
    rw [← this]
    congr 1; funext x
    rw [Noise.avgVec_mul_left, avgVec_prod 𝐏ₙ 4 (fun j u => a j u x + r j u x)]
  rw [s2] at s1
  refine Std.le_trans s1 ?_
  rw [← mean_block.smul]
  apply mean_block.mono; intro x
  have q : prodTo 4 (fun j => Noise.avg 𝐏ₙ (fun v => a j v x + r j v x)) ≤ prodTo 4 (fun j => B j x) := by
    apply prodTo_le
    · intro j hj
      have := Noise.avg_le (N := 𝐏ₙ) (f := fun _ => (0 : ℝ)) (g := fun v => a j v x + r j v x)
        (fun v hv => by have := ha j v x hj hv; grind)
      rwa [Noise.avg_const (by decide)] at this
    · intro j hj; exact hB j x hj
  have := mul_le_left (mul_nonneg' hc (hw x)) q
  rwa [Semiring.mul_assoc c (w x) (prodTo 4 (fun j => B j x))] at this

end Asm

end Rej
