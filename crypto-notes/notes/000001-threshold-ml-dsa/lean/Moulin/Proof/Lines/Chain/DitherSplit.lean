import Moulin.Proof.Gauss.Numbers.Smooth
import Moulin.Proof.Lines.Chain.DitherForm
import Moulin.Proof.Lines.Chain.DitherTry
open Shared.Gauss
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
open Shared.Gauss (Chal)
variable (r : Row) (s : Pair) (A : Mat) (hF : Fits)

def unseen : Kernel := fun _ τ =>
  let fill (u : PMF (ℕ × Fp)) (w : Vec 6 Fq) : PMF Attempt := u.bind fun u =>
    (blur r A (centre r τ) w).map fun y => { τ with gn := u.1, gr := u.2, y := back r τ y }
  let coins : PMF (ℕ × Fp) := (unif (Coin × Fp)).map fun u => (u.1.gn, u.2)
  match τ.stage with
  | .made => (unif (Vec 6 Fq)).bind (fill coins)
  | .opened _ w _ => fill coins w
  | .gated _ w _ c gv => fill ((unif Coin).map fun u => (u.gn, gv - (logRatio r τ.x s c + u.gn))) w
  | .done => PMF.pure τ
def ditherWeight (C : Caps) : Weight := fun n _ => .ofReal dithered ^ (Kit.m * (C.blocks - n))

section
variable {r s A} {i : Slot} {τ : Attempt} (F : Attempt → ℝ≥0∞)
theorem mean_made (h : τ.stage = .made) : mean (unseen r s A i τ) F = mean (unif (Vec 6 Fq)) fun w => mean (unif (Coin × Fp))
    fun u => mean (blur r A (centre r τ) w) fun y => F { τ with gn := u.1.gn, gr := u.2, y := back r τ y } := by
  simp only [unseen, h, mean_bind, mean_map]
theorem mean_opened {mu w p} (h : τ.stage = .opened mu w p) : mean (unseen r s A i τ) F = mean (unif (Coin × Fp))
    fun u => mean (blur r A (centre r τ) w) fun y => F { τ with gn := u.1.gn, gr := u.2, y := back r τ y } := by
  simp only [unseen, h, mean_bind, mean_map]
theorem mean_gated {mu w p c gv} (h : τ.stage = .gated mu w p c gv) : mean (unseen r s A i τ) F = mean (unif Coin) fun u =>
    mean (blur r A (centre r τ) w) fun y => F { τ with gn := u.gn, gr := gv - (logRatio r τ.x s c + u.gn), y := back r τ y } := by
  simp only [unseen, h, mean_bind, mean_map]
theorem mean_done (h : τ.stage = .done) : mean (unseen r s A i τ) F = F τ := by
  simp only [unseen, h, mean_pure]
theorem unseen_support {b} (h : b ∈ (unseen r s A i τ).support) : b.stage = τ.stage ∧ b.e = τ.e := by
  unfold unseen at h
  cases e : τ.stage <;> simp only [e, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
  · obtain ⟨_, -, _, -, _, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, _, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, _, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · rw [h]; exact ⟨e, rfl⟩
end
theorem keeps_unseen (i) : Keeps (unseen r s A i) := fun _ _ h => (unseen_support h).1

theorem mean_each_le {α : Type} {c : ℝ≥0∞} : ∀ {n : ℕ} {P Q : Fin n → PMF α}, (∀ i F, mean (P i) F ≤ c * mean (Q i) F) →
    ∀ F, mean (each n P) F ≤ c ^ n * mean (each n Q) F
  | 0, _, _, _, _ => by rw [pow_zero, one_mul]; exact le_rfl
  | n + 1, P, Q, h, F => by
    rw [Core.Late.mean_succ, Core.Late.mean_succ, pow_succ, mul_assoc]
    refine (mean_mono _ fun a _ => mean_each_le (fun i => h i.succ) _).trans ?_
    rw [mean_mul]; exact mul_le_mul_right (h 0 _) _
variable {A} {cls : Class}
include hF in
theorem block_le (G : Good cls A) (p : Kit.Pub) (a : Slot → Both Fp) (Ψ : (Slot → Attempt) → ℝ≥0∞) : mean (realBlock cls.row p a) Ψ ≤
    .ofReal dithered ^ Kit.m * mean (made p a) fun τ => mean (each Kit.m fun k => unseen cls.row s A k (τ k)) Ψ := by
  let one (b : Kit.Sec) (i : Slot) (u : Coin × Fp) (d : Pair) : Attempt :=
    let e := residue cls.row (modP (Kit.src.nonce p b i) - a i) d
    ⟨Kit.src.nonce p b i, u.1.gn, u.2, a i, e, d + e, .made⟩
  have l : mean (realBlock cls.row p a) Ψ = mean (unif Kit.Sec) fun b =>
      mean (each Kit.m fun i => (unif (Coin × Fp)).bind fun u => (dither cls.row).map (one b i u)) Ψ := by
    rw [realBlock, mean_bind, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [Core.Late.mean_each_two, Core.unif_each]
    exact congrArg _ (funext fun u => mean_map ..)
  have e : (mean (made p a) fun τ => mean (each Kit.m fun k => unseen cls.row s A k (τ k)) Ψ) = mean (unif Kit.Sec) fun b =>
      mean (each Kit.m fun i => (unif (Both Fp)).bind fun e => unseen cls.row s A i (blank (Kit.src.nonce p b i) (a i) e)) Ψ := by
    rw [made, mean_map, mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    rw [Core.each_bind, mean_bind, Core.unif_each]
    rfl
  rw [l, e, ← mean_mul]
  refine mean_mono _ fun b _ => mean_each_le (fun i F => ?_) Ψ
  rw [mean_bind, mean_bind]
  calc _ ≤ mean (unif (Coin × Fp)) fun u => _ := mean_mono _ fun u _ => (mean_map ..).trans_le
        (try_le (Kit.src.nonce p b i) (a i) hF G fun e y => F ⟨Kit.src.nonce p b i, u.1.gn, u.2, a i, e, y, .made⟩)
    _ = _ := by
      rw [mean_mul, mean_comm]
      refine congrArg _ (congrArg _ (funext fun e => ?_))
      rw [mean_made F rfl, mean_comm]
      rfl
include hF in
theorem split_block (G : Good cls A) (C : Caps) (no a) : Step (unseen cls.row s A) stripped (ditherWeight C)
    (onBlock C no (realBlock cls.row · a)) (onBlock C no (made · a)) :=
  step_block (fun p => block_le s hF G p a) (fun _ _ _ h => (unseen_support h).2)
    (fun _ _ h k => by rw [stripped, (made_blank h k).1])
    fun n m l => le_of_eq (by
      rw [ditherWeight, ditherWeight, ← pow_add, show Kit.m + Kit.m * (C.blocks - (n + 1)) = Kit.m * (C.blocks - n) by
        rw [show C.blocks - n = C.blocks - (n + 1) + 1 by omega, Nat.mul_succ, add_comm]])

variable {C : Caps} {g : Bytes → Out} {pk : PK} {n : ℕ} {i : Slot}
include hF in
theorem split_first (m aw sh) : LocLe (unseen cls.row s pk.A i) (stripped i) (ditherWeight C n)
    (first1 C (muOf g pk m) (real1 g cls.row pk m aw sh)) (first1 C (muOf g pk m) (split1 g cls.row pk m aw sh)) := by
  refine le_first (keeps_unseen _ _ _ i) (keeps_stripped i) fun Ψ Ψ' H τ mus set h _ => ?_
  rw [mean_made _ h, stripped, mean_pure, split1, mean_map, ← mean_mul]
  refine mean_mono _ fun w _ => ?_
  have := H (some w) { τ with stage := .opened (muOf g pk m set) w (pickOf g cls.row pk.A set (muOf g pk m set) (digits w aw sh)) }
    (muOf g pk m set :: mus) set
  rw [mean_opened _ rfl, stripped, mean_pure] at this
  refine le_of_eq_of_le (mean_congr _ fun u _ => mean_congr _ fun y hy => ?_) this
  have e : image pk.A (back cls.row τ y) = w := (image_back ..).trans (by_contra fun n => hy (blur_off hF n))
  simp only [real1, mean_pure, e]
  rfl
theorem split_second (c) : LocLe (unseen cls.row s A i) (stripped i) (ditherWeight C n)
    (second c (real2 s cls.row c)) (second c fun _ => unif Fp) := by
  refine le_second (keeps_unseen _ _ _ i) (keeps_stripped i) fun Ψ Ψ' H τ mus set mu w p h => ?_
  rw [mean_opened _ h, stripped, mean_pure, ← mean_mul, mean_unif_prod]
  refine le_of_eq_of_le (mean_congr _ fun u _ =>
    (mean_unif_equiv (Equiv.subRight (logRatio cls.row τ.x s c + u.gn : Fp)) _).symm) ?_
  rw [mean_comm]
  refine mean_mono _ fun gv _ => ?_
  have := H (some gv) { τ with stage := .gated mu w p c gv } mus set
  rw [mean_gated _ rfl, stripped, mean_pure] at this
  refine le_of_eq_of_le (mean_congr _ fun u _ => mean_congr _ fun y _ => ?_) this
  simp only [real2, mean_pure, Equiv.subRight_apply, add_sub_cancel]
  rfl
include hF in
theorem split_third : LocLe (unseen cls.row s pk.A i) (stripped i) (ditherWeight C n)
    (third (real3 s cls.row)) (third (split3 s cls.row pk (image pk.A s))) := by
  refine le_third (keeps_unseen _ _ _ i) (keeps_stripped i) fun Ψ Ψ' H τ mus set mu w p gv h => ?_
  rw [mean_gated _ h, stripped, mean_pure, split3, mean_bind, ← mean_mul, ← Numbers.image_scale]
  refine mean_mono _ fun u _ => ?_
  rw [mean_map, blur_shift hF (v := (scale p.c s.1, scale p.c s.2)), mean_map, ← mean_mul]
  refine mean_mono _ fun y _ => ?_
  have e : modq ((back cls.row τ y).1 + scale p.c s.1) = modq (y + (scale p.c s.1, scale p.c s.2)).1 := funext fun k =>
    (Int.cast_add ..).trans ((congrArg (· + _) (cast_back ..)).trans (Int.cast_add ..).symm)
  have := H (some (if Accepts cls.row gv (gv - (logRatio cls.row τ.x s p.c + u.gn)) then
    some (modq (y + (scale p.c s.1, scale p.c s.2)).1) else none))
    { τ with gn := u.gn, gr := gv - (logRatio cls.row τ.x s p.c + u.gn), y := back cls.row τ y, stage := .done } mus set
  rw [mean_done _ rfl, stripped, mean_pure] at this
  simp only [real3, mean_pure, e]
  exact this
theorem split_step (C : Caps) (g) (cls : Class) (rho A s u) (hF : Fits) (G : Good cls A) :
    Step (unseen cls.row s A) stripped (ditherWeight C) (ans (code C .real s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .split s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u) :=
  let pk : PK := ⟨rho, A, high (image A s)⟩
  step_form (a := ans (code C .real s cls.row pk (image A s)) g) (a' := ans (code C .split s cls.row pk (image A s)) g)
    (real_form C g s _ _ _) (split_form C g s _ _ _)
    (split_block s hF G C) (fun _ m aw sh _ => split_first s hF (pk := pk) m aw sh) (fun _ c _ => split_second s c)
    (fun _ _ => split_third s hF (pk := pk)) u
end Moulin.Proof.Lines.Chain.Dither
