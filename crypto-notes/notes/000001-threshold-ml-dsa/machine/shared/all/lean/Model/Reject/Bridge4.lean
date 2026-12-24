import Model.Reject.Bridge3
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

attribute [local irreducible] blockR
namespace Br
variable {s c : Nat → NP Int} {f : Nat}

noncomputable def push (f N : Nat) (Φ : (Nat → Nat) → (Nat → Bool) → (Nat → Int) → ℝ) (z : Nat → Out) : ℝ :=
  iP * (piP (vOf z) (bOf z) * EA (gr.h N) (gr.K N) 𝐧 (fun k => TT f (gr.h N) z k * Φ (vOf z) (bOf z) k))

theorem range_vOf {z : Nat → Out} (hz : Valid 𝐏ₙ 2816 4 z) : Noise.InRange 𝐏ₙ 4 (vOf z) := fun j hj => (hz.2 j hj).1

theorem push_sum (h1 : 1 ≤ f) (h2 : f ≤ 63) (N : Nat) {Φ : (Nat → Nat) → (Nat → Bool) → (Nat → Int) → ℝ}
    (h0 : ∀ v b k, Noise.InRange 𝐏ₙ 4 v → 0 ≤ Φ v b k) :
    HasSum (Valid 𝐏ₙ 2816 4) (push f N Φ) (Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧 (Φ v b))) := by
  have L := (mean_EA (gr.h N) (gr.K N) 𝐧).toLinExp
  have a := swap_EA (gr.h N) (gr.K N) 𝐧 _ (Valid 𝐏ₙ 2816 4)
    (fun k z => iP * ((piP (vOf z) (bOf z) * Φ (vOf z) (bOf z) k) * TT f (gr.h N) z k))
    (fun k => AV 𝐏ₙ 4 (fun v b => piP v b * Φ v b k))
    (fun k => zsum (N := 𝐏ₙ) (B := 2816) (D := fun i => TK f i (gr.h N * (k i : ℝ))) (fun i => TK_sum h1 h2 i _) 4
      (fun v b => piP v b * Φ v b k) (fun v b hv => mul_nonneg' (piP_nonneg v b) (h0 v b k hv)))
  rw [AV_comm (comm_EA _ _ _)] at a
  have e : AV 𝐏ₙ 4 (fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => piP v b * Φ v b k))
      = Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧 (Φ v b)) := by
    rw [show (fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => piP v b * Φ v b k))
      = fun v b => piP v b * EA (gr.h N) (gr.K N) 𝐧 (Φ v b) from funext (fun v => funext (fun b => L.smul _ _))]
    rfl
  rw [e] at a
  refine a.congr (fun _ => Iff.rfl) (fun z _ => ?_)
  unfold push
  rw [← L.smul, ← L.smul]
  congr 1; funext k; grind

theorem pos_TT (h1 : 1 ≤ f) (h2 : f ≤ 63) (N : Nat) (z : Nat → Out) :
    Pos (fun F : (Nat → Int) → ℝ => EA (gr.h N) (gr.K N) 𝐧 (fun k => TT f (gr.h N) z k * F k)) :=
  (Pos.of_mean (mean_EA _ _ _)).weight (fun k => Std.le_of_lt (TT_pos h1 h2 _ z k))

theorem push_mono (h1 : 1 ≤ f) (h2 : f ≤ 63) (N : Nat) {Φ Ψ : (Nat → Nat) → (Nat → Bool) → (Nat → Int) → ℝ} {z : Nat → Out}
    (h : ∀ k, Φ (vOf z) (bOf z) k ≤ Ψ (vOf z) (bOf z) k) : push f N Φ z ≤ push f N Ψ z :=
  mul_le_left (Std.le_of_lt iP_pos) (mul_le_left (piP_nonneg _ _) ((pos_TT h1 h2 N z).mono _ _ h))

theorem push_nonneg (h1 : 1 ≤ f) (h2 : f ≤ 63) (N : Nat) {Φ : (Nat → Nat) → (Nat → Bool) → (Nat → Int) → ℝ} {z : Nat → Out}
    (h : ∀ k, 0 ≤ Φ (vOf z) (bOf z) k) : 0 ≤ push f N Φ z :=
  mul_nonneg' (Std.le_of_lt iP_pos) (mul_nonneg' (piP_nonneg _ _) ((pos_TT h1 h2 N z).nonneg h))

def PRange : Prop := ∀ v, v < 𝐏ₙ → 1 / 2 ≤ pv v ∧ pv v ≤ pmax

theorem piP_pos (hp : PRange) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool) : 0 < piP v b :=
  prodTo_pos (fun j hj => by
    have := hp _ (hv j hj); unfold pmax at this
    split <;> grind)

theorem push_pos (h1 : 1 ≤ f) (h2 : f ≤ 63) (hp : PRange) (N : Nat) {Φ : (Nat → Nat) → (Nat → Bool) → (Nat → Int) → ℝ}
    {z : Nat → Out} (hz : Valid 𝐏ₙ 2816 4 z) (h : ∀ k, 0 < Φ (vOf z) (bOf z) k) : 0 < push f N Φ z :=
  mul_pos' iP_pos (mul_pos' (piP_pos hp (range_vOf hz) _) (EA_pos _ _ _ (fun k => mul_pos' (TT_pos h1 h2 _ z k) (h k))))

theorem push_holder (h1 : 1 ≤ f) (h2 : f ≤ 63) (N b : Nat) {Φ Ψ : (Nat → Nat) → (Nat → Bool) → (Nat → Int) → ℝ}
    (z : Nat → Out) (h0 : ∀ v b k, 0 ≤ Φ v b k) (hq : ∀ v b k, 0 < Ψ v b k) :
    push f N Φ z ^ (b + 1) ≤ push f N (fun v β k => Φ v β k ^ (b + 1) / Ψ v β k ^ b) z * push f N Ψ z ^ b := by
  have a := (pos_TT h1 h2 N z).holder b (h0 (vOf z) (bOf z)) (hq (vOf z) (bOf z))
  have w0 := mul_nonneg' (Std.le_of_lt iP_pos) (piP_nonneg (vOf z) (bOf z))
  unfold push
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc iP, ← Semiring.mul_assoc iP]
  generalize iP * piP (vOf z) (bOf z) = w at *
  have := mul_le_left (pow_nonneg' w0 (b + 1)) a
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow, Semiring.pow_succ w b] at *
  generalize w ^ b = W at *
  grind

noncomputable def KK (N : Nat) (b : Nat → Bool) (c : Nat → ℝ) (k : Nat → Int) : ℝ :=
  prodTo 4 (fun j => if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) c else 1)

theorem KK_nonneg (N : Nat) (b : Nat → Bool) (c : Nat → ℝ) (k : Nat → Int) : 0 ≤ KK N b c k :=
  prodTo_nonneg (fun j _ => by
    split
    · exact Std.le_of_lt (Kb_pos (gr.pos N) _ _ _ _)
    · grind)

theorem pi_Lre (hp : PRange) (N : Nat) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool) (k : Nat → Int) :
    piP v b * Lre (gr.h N) (gr.K N) (nuV s c) pv (accA s c) v b (pt (gr.h N) k)
      = blockR (fun x => aP s c x v b * KK N b (ctr (nuV s c) x) k) := by
  unfold Lre
  rw [← mean_block.smul]
  refine congrArg blockR (funext fun x => ?_)
  unfold piP aP KK
  rw [← prodTo_mul, ← prodTo_mul]
  refine prodTo_congr (fun j hj => ?_)
  have := hp _ (hv j hj); unfold pmax at this
  have n1 : pv (v j) ≠ 0 := by grind
  have n2 : 1 - pv (v j) ≠ 0 := by grind
  split <;> grind

theorem swap_block (N : Nat) (F : (Nat → Int) → (Nat → Int) → ℝ) :
    EA (gr.h N) (gr.K N) 𝐧 (fun k => blockR (fun x => F x k)) = blockR (fun x => EA (gr.h N) (gr.K N) 𝐧 (F x)) :=
  (comm_block _ _ (mean_EA _ _ _).toLinExp F).symm

theorem mix_le (h1 : 1 ≤ f) (h2 : f ≤ 63) (N : Nat) (z : Nat → Out) (w : (Nat → Int) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ce : (Nat → Int) → Nat → ℝ) (hc : ∀ x i, ∃ ci : Int, ce x i = gr.h N * (ci : ℝ)) :
    iP * EA (gr.h N) (gr.K N) 𝐧 (fun k => TT f (gr.h N) z k * blockR (fun x => w x * KK N (bOf z) (ce x) k))
      ≤ k2 ^ 𝐧 * blockR (fun x => iP * (w x * prodTo 4 (fun j => Dz 2816 (DC f (ce x)) j (z j).2))) := by
  have L := (mean_EA (gr.h N) (gr.K N) 𝐧).toLinExp
  rw [show (fun k => TT f (gr.h N) z k * blockR (fun x => w x * KK N (bOf z) (ce x) k))
    = fun k => blockR (fun x => w x * (KK N (bOf z) (ce x) k * TT f (gr.h N) z k)) from funext (fun k => by
      rw [← mean_block.smul]; congr 1; funext x; grind), swap_block, ← mean_block.smul, ← mean_block.smul]
  refine mean_block.mono _ _ (fun x => ?_)
  have a := mul_le_left (mul_nonneg' (Std.le_of_lt iP_pos) (hw x)) (block_kernel h1 h2 N (ce x) (hc x) z)
  rw [L.smul]
  unfold KK
  generalize k2 ^ 𝐧 = κ at *
  grind

theorem real_le (h1 : 1 ≤ f) (h2 : f ≤ 63) (hp : PRange) (N : Nat) {z : Nat → Out} (hz : Valid 𝐏ₙ 2816 4 z) :
    push f N (fun v b k => Lre (gr.h N) (gr.K N) (nuV s c) pv (accA s c) v b (pt (gr.h N) k)) z ≤ k2 ^ 𝐧 * D0 s c f z := by
  refine Std.le_trans ?_ (mix_le h1 h2 N z (fun x => aP s c x (vOf z) (bOf z)) (fun x => aP_nonneg _ _ _ _ _)
    (ctr (nuV s c)) (fun x i => ⟨_, ctr_grid N _ x i⟩))
  unfold push
  rw [← (mean_EA (gr.h N) (gr.K N) 𝐧).toLinExp.smul]
  rw [show (fun k => piP (vOf z) (bOf z) * (TT f (gr.h N) z k *
      Lre (gr.h N) (gr.K N) (nuV s c) pv (accA s c) (vOf z) (bOf z) (pt (gr.h N) k)))
    = fun k => TT f (gr.h N) z k * blockR (fun x => aP s c x (vOf z) (bOf z) * KK N (bOf z) (ctr (nuV s c) x) k) from
      funext (fun k => by rw [← pi_Lre hp N (range_vOf hz)]; grind)]
  exact Std.le_refl _

theorem sim_le (h1 : 1 ≤ f) (h2 : f ≤ 63) (N : Nat) (z : Nat → Out) :
    push f N (fun _ b k => L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)) z ≤ k2 ^ 𝐧 * S0 f z := by
  refine Std.le_trans ?_ (mix_le h1 h2 N z (fun _ => piP (vOf z) (bOf z)) (fun _ => piP_nonneg _ _)
    xh (fun x i => ⟨_, xh_grid N x i⟩))
  unfold push
  rw [← (mean_EA (gr.h N) (gr.K N) 𝐧).toLinExp.smul]
  rw [show (fun k => piP (vOf z) (bOf z) * (TT f (gr.h N) z k * L0 (gr.h N) (gr.K N) (bOf z) (pt (gr.h N) k)))
    = fun k => TT f (gr.h N) z k * blockR (fun x => piP (vOf z) (bOf z) * KK N (bOf z) (xh x) k) from
      funext (fun k => by rw [mean_block.smul]; unfold L0 KK; grind)]
  exact Std.le_refl _

theorem real_mass (hp : PRange) (N : Nat) {ε : ℝ}
    (hm : ∀ b x, Bdd 𝐧 381207552 x → 1 - ε ≤ EA (gr.h N) (gr.K N) 𝐧 (KK N b (ctr (nuV s c) x))) :
    1 - ε ≤ Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧
      (fun k => Lre (gr.h N) (gr.K N) (nuV s c) pv (accA s c) v b (pt (gr.h N) k))) := by
  have L := (mean_EA (gr.h N) (gr.K N) 𝐧).toLinExp
  have a : AV 𝐏ₙ 4 (fun v b => blockR (fun x => (1 - ε) * aP s c x v b)) = 1 - ε := by
    rw [← AV_comm comm_block 𝐏ₙ 4 (fun x v b => (1 - ε) * aP s c x v b), ← mean_block.const (1 - ε)]
    congr 1; funext x
    have := (lin_AV 𝐏ₙ 4).smul (1 - ε) (fun p => aP s c x p.1 p.2)
    rw [show AV 𝐏ₙ 4 (fun v b => aP s c x (v, b).1 (v, b).2) = 1 from AV_one (by decide) 4 (fun j u => accA s c j u x),
      Semiring.mul_one] at this
    rw [mean_block.const]; exact this
  rw [← a]
  refine AV_mono (G := fun v b => piP v b * EA (gr.h N) (gr.K N) 𝐧
      (fun k => Lre (gr.h N) (gr.K N) (nuV s c) pv (accA s c) v b (pt (gr.h N) k))) (fun v b hv => ?_)
  rw [← L.smul, funext (pi_Lre hp N hv b), swap_block]
  refine blockR_mono (fun x hx => ?_)
  rw [L.smul, CommSemiring.mul_comm]
  exact mul_le_left (aP_nonneg _ _ _ _ _) (hm b x hx)

end Br
end Rej
