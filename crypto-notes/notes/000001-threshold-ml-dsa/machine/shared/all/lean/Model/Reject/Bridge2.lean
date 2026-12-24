import Model.Reject.Bridge1
import Model.Reject.Laws
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

set_option exponentiation.threshold 600
namespace Br

def ql (i : Nat) : Int := 𝐪 * E2E.lam (i % 2816)
noncomputable def sc (i : Nat) : ℝ := (ql i : ℝ) * sv
noncomputable def t0 (f i : Nat) : ℝ := tE f (i % 2816) - sc i * sc i * bb
noncomputable def TK (f i : Nat) (y : ℝ) (Z : Int) : ℝ := DG (t0 f i) (sc i * y) Z
noncomputable def DC (f : Nat) (c : Nat → ℝ) (i : Nat) (Z : Int) : ℝ := DG (tE f (i % 2816)) (sc i * c i) Z
noncomputable def k2 : ℝ := 1 + 1 / 2 ^ 511
noncomputable def k3 : ℝ := 1 + 1 / 2 ^ 200

theorem ql_cases (i : Nat) : (i % 2816 < 1280 ∧ ql i = 1647657025536) ∨ (¬ i % 2816 < 1280 ∧ ql i = 411914256384) := by
  unfold ql E2E.lam; split
  · exact Or.inl ⟨‹_›, rfl⟩
  · exact Or.inr ⟨‹_›, rfl⟩

theorem tEq_ge {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) :
    (if n < 1280 then 35 * 10 ^ 33 else 8883 * 10 ^ 29 : Rat) ≤ tEq f n := by
  refine Rat.le_trans ?_ (tE_range h1 h2 n).1
  unfold partOf; split <;> decide +kernel

theorem tE_ge {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) :
    (if n < 1280 then 35 * 10 ^ 33 else 8883 * 10 ^ 29 : ℝ) ≤ tE f n := by
  have a := Real.ofRat_le.2 (tEq_ge h1 h2 n)
  unfold tE
  split <;> rename_i c
  · rw [if_pos c, Real.ofRat_mul, Real.ofRat_pow] at a; exact a
  · rw [if_neg c, Real.ofRat_mul, Real.ofRat_pow] at a; exact a

theorem sc_facts (i : Nat) : 0 < (ql i : ℝ) ∧ (ql i : ℝ) ≤ 1647657025536 ∧ 2 ≤ sc i * sc i * bb ∧
    sc i * sc i * bb + 19 ≤ (if i % 2816 < 1280 then 35 * 10 ^ 33 else 8883 * 10 ^ 29 : ℝ) := by
  have s := sv_sq
  have e : sc i * sc i * bb = (ql i : ℝ) * (ql i : ℝ) * (sv * sv) * (1 / 92) := by unfold sc bb; grind
  rw [e, s]
  rcases ql_cases i with ⟨c, q⟩ | ⟨c, q⟩
  · rw [q, if_pos c, show ((1647657025536 : Int) : ℝ) = 1647657025536 from Ring.intCast_ofNat _]; grind
  · rw [q, if_neg c, show ((411914256384 : Int) : ℝ) = 411914256384 from Ring.intCast_ofNat _]; grind

theorem t0_ge {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (i : Nat) : 19 ≤ t0 f i := by
  have := tE_ge h1 h2 (i % 2816); have := (sc_facts i).2.2.2
  unfold t0; grind

theorem sc_pos (i : Nat) : 0 < sc i := mul_pos' (sc_facts i).1 sv_pos

theorem TK_pos {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (i : Nat) (y : ℝ) (Z : Int) : 0 < TK f i y Z :=
  DG_pos (by have := t0_ge h1 h2 i; grind) _ _
theorem TK_sum {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (i : Nat) (y : ℝ) : HasSum All (TK f i y) 1 :=
  DG_hasSum (by have := t0_ge h1 h2 i; grind) _
theorem DC_pos (f : Nat) (c : Nat → ℝ) (i : Nat) (Z : Int) : 0 < DC f c i Z := DG_pos (tE_pos _ _) _ _
theorem DC_sum (f : Nat) (c : Nat → ℝ) (i : Nat) : HasSum All (DC f c i) 1 := DG_hasSum (tE_pos _ _) _

theorem eps_small' {t : ℝ} (h : 19 ≤ t) : eps t ≤ 1 / 2 ^ 513 := by
  have a := eps_le_pow (t := t) 19 (by decide) (by rw [Noise.cast_lit 19]; exact h)
  rw [Semiring.natCast_pow, Noise.cast_lit 2, show 27 * 19 = 513 from rfl] at a
  have p : (0 : ℝ) < 2 ^ 513 := Noise.pow_pos' (by grind) _
  apply Noise.le_of_mul_le p
  generalize (2 : ℝ) ^ 513 = X at *
  have : X * (1 / X) = 1 := by have : X ≠ 0 := by grind
                               grind
  grind

theorem hZ_le (N i : Nat) : sc i * gr.h N ≤ 1 / 900 := by
  have q := sc_facts i
  have n0 := Noise.cast_nonneg (K := ℝ) N
  have s0 := sv_pos
  have d0 : 0 < sv * (91 * 16476570255360) * ((N : ℝ) + 1) := mul_pos' (mul_pos' s0 (by grind)) (by grind)
  show (ql i : ℝ) * sv * (1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1))) ≤ 1 / 900
  apply Noise.le_of_mul_le d0
  have e : sv * (91 * 16476570255360) * ((N : ℝ) + 1) * ((ql i : ℝ) * sv * (1 / (sv * (91 * 16476570255360) * ((N : ℝ) + 1))))
      = (ql i : ℝ) * sv := by
    generalize sv * (91 * 16476570255360) * ((N : ℝ) + 1) = d at *
    have : d ≠ 0 := by grind
    grind
  rw [e]
  have a := mul_le_right (Std.le_of_lt s0) q.2.1
  have b := mul_nonneg' (Std.le_of_lt s0) n0
  grind

theorem coord {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (N i : Nat) (ci Z : Int) :
    E1 (gr.h N) (gr.K N) (fun a => ker (gr.h N) (gr.K N) (gr.h N * (a : ℝ)) (gr.h N * (ci : ℝ)) * TK f i (gr.h N * (a : ℝ)) Z)
      ≤ k2 * DG (tE f (i % 2816)) (sc i * (gr.h N * (ci : ℝ))) Z := by
  have h0 := gr.pos N
  have s0 := sc_pos i
  have hz := mul_pos' s0 h0
  have hz1 := hZ_le N i
  have s2 := (sc_facts i).2.2.1
  have tg := t0_ge h1 h2 i
  generalize gr.h N = h at *
  generalize gr.K N = K at *
  have big : 19 ≤ sc i * sc i * bb * t0 f i / (sc i * sc i * bb + t0 f i) / (sc i * h * (sc i * h)) := by
    generalize sc i * sc i * bb = s at *
    generalize t0 f i = t at *
    generalize sc i * h = z at *
    have zz := mul_pos' hz hz
    have z1 := Noise.mul_le_mul4 (Std.le_of_lt hz) hz1 (Std.le_of_lt hz) hz1
    have st := mul_nonneg' (a := s - 1) (b := t - 2) (by grind) (by grind)
    have a : 1 / 1 ≤ s * t / (s + t) := kn_div_le (by grind) (by grind) (by grind)
    have b : 19 / 1 ≤ s * t / (s + t) / (z * z) := kn_div_le (by grind) zz (by grind)
    grind
  have bl := blur_le_DG (s := sc i * sc i * bb) (t := t0 f i) (by grind) (by grind) hz (e := 1 / 2 ^ 513)
    (by grind) (eps_small' tg) (eps_small' big) (sc i * (h * (ci : ℝ))) Z
  have hs := ((blurThen_hasSum (s := sc i * sc i * bb) (t := t0 f i) (by grind) (by grind) hz (sc i * (h * (ci : ℝ))) Z).ub.inj
    (T := All) (fun a : Int => a - ci) (fun _ _ => trivial) (fun _ _ _ _ e => by omega)).symSum_le K
  have e1 : sc i * sc i * bb / (sc i * h * (sc i * h)) = bb / (h * h) := by
    have : sc i ≠ 0 := by grind
    have : h ≠ 0 := by grind
    grind
  have e2 : E1 h K (fun a => ker h K (h * (a : ℝ)) (h * (ci : ℝ)) * TK f i (h * (a : ℝ)) Z)
      = symSum K (fun a => DG (sc i * sc i * bb / (sc i * h * (sc i * h))) 0 (a - ci) *
          DG (t0 f i) (sc i * (h * (ci : ℝ)) + sc i * h * ((a - ci : Int) : ℝ)) Z) := by
    unfold E1 symSum
    rw [Field.div_eq_mul_inv, ← sumTo_mul_right]
    refine sumTo_congr (fun n _ => ?_)
    generalize (n : Int) - K = a
    dsimp only
    rw [e1, ← weight_ker h0 K a ci, Ring.intCast_sub,
      show sc i * (h * (ci : ℝ)) + sc i * h * ((a : ℝ) - (ci : ℝ)) = sc i * (h * (a : ℝ)) by grind, Field.div_eq_mul_inv]
    unfold TK; grind
  rw [e2]
  refine Std.le_trans hs ?_
  rw [show sc i * sc i * bb + t0 f i = tE f (i % 2816) by unfold t0; grind] at bl
  have dp := DG_pos (tE_pos f (i % 2816)) (sc i * (h * (ci : ℝ))) Z
  generalize DG (tE f (i % 2816)) (sc i * (h * (ci : ℝ))) Z = d at *
  generalize blurThen _ _ _ _ _ = w at *
  apply Noise.le_of_mul_le (c := (1 : ℝ) - 1 / 2 ^ 513) (by grind)
  unfold k2
  grind

noncomputable def TT (f : Nat) (h : ℝ) (z : Nat → Out) (k : Nat → Int) : ℝ :=
  prodTo 4 (fun j => Dz 2816 (fun i => TK f i (h * (k i : ℝ))) j (z j).2)
theorem TT_pos {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (h : ℝ) (z : Nat → Out) (k : Nat → Int) : 0 < TT f h z k :=
  prodTo_pos (fun _ _ => Dz_pos (fun _ _ => TK_pos h1 h2 _ _ _) _ _)

theorem one_le_k2 : 1 ≤ k2 := by unfold k2; grind

theorem block_kernel {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (N : Nat) (c : Nat → ℝ) (hc : ∀ i, ∃ ci : Int, c i = gr.h N * (ci : ℝ))
    (z : Nat → Out) :
    EA (gr.h N) (gr.K N) 𝐧 (fun k => prodTo 4 (fun j => if bOf z j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) c else 1)
      * TT f (gr.h N) z k) ≤ k2 ^ 𝐧 * prodTo 4 (fun j => Dz 2816 (DC f c) j (z j).2) := by
  let fk : Nat → Int → ℝ := fun i a => match (z (i / 2816)).2 with
    | some Z => ker (gr.h N) (gr.K N) (gr.h N * (a : ℝ)) (c i) * TK f i (gr.h N * (a : ℝ)) (Z (i % 2816))
    | none => 1
  have e : ∀ k : Nat → Int, prodTo 4 (fun j => if bOf z j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) c else 1)
      * TT f (gr.h N) z k = prodTo 𝐧 (fun i => fk i (k i)) := fun k => by
    refine Eq.trans ?_ (Dz_flat (B := 2816) (by decide) 4
      (fun i Z => ker (gr.h N) (gr.K N) (gr.h N * (k i : ℝ)) (c i) * TK f i (gr.h N * (k i : ℝ)) Z) z)
    unfold TT
    rw [← prodTo_mul]
    refine prodTo_congr (fun j _ => ?_)
    unfold bOf
    cases (z j).2 with
    | none => exact Semiring.mul_one _
    | some Z => exact (prodTo_mul _ _ _).symm
  rw [funext e, Dz_flat (B := 2816) (by decide) 4, ← prodTo_const, show 4 * 2816 = 𝐧 from rfl, ← prodTo_mul]
  unfold EA
  rw [vecE_prod (mean_E1 _ _).toLinExp 0 𝐧 fk]
  refine prodTo_le (fun i _ => ?_) (fun i _ => ?_)
  · refine (Pos.of_mean (mean_E1 _ _)).nonneg (fun a => ?_)
    dsimp only [fk]
    cases (z (i / 2816)).2 with
    | none => show (0 : ℝ) ≤ 1; grind
    | some Z => exact Std.le_of_lt (mul_pos' (ker_pos (gr.pos N) _ _ _) (TK_pos h1 h2 _ _ _))
  · dsimp only [fk]
    cases (z (i / 2816)).2 with
    | none =>
      show E1 _ _ (fun _ => 1) ≤ k2 * 1
      rw [(mean_E1 _ _).const]; have := one_le_k2; grind
    | some Z =>
      obtain ⟨ci, hci⟩ := hc i
      show E1 _ _ (fun a : Int => ker (gr.h N) (gr.K N) (gr.h N * (a : ℝ)) (c i) * TK f i (gr.h N * (a : ℝ)) (Z (i % 2816)))
        ≤ k2 * DG (tE f (i % 2816)) (sc i * c i) (Z (i % 2816))
      rw [hci]; exact coord h1 h2 N i ci _

theorem sc_xh (x : Nat → Int) (i : Nat) : sc i * xh x i = ((ql i * x i : Int) : ℝ) := by
  have := sv_pos
  have : sv ≠ 0 := by grind
  unfold sc xh; rw [Ring.intCast_mul]; grind

theorem sc_ctr (s c : Nat → NP Int) (x : Nat → Int) {j t : Nat} (hj : j < 4) (ht : t < 2816) :
    sc (2816 * j + t) * ctr (nuV s c) x (2816 * j + t)
      = ((𝐪 * E2E.lam t * x (2816 * j + t) + 𝐏 * (c j * s (t / 256)).coeff (t % 256) : Int) : ℝ) := by
  have m : (2816 * j + t) % 2816 = t := by omega
  have nv : nuV s c (2816 * j + t) = 2 * part 5 20 (t / 256) * (c j * s (t / 256)).coeff (t % 256) := by
    unfold nuV
    rw [if_pos (by omega), m, show (2816 * j + t) / 2816 = j by omega, show (2816 * j + t) % 256 = t % 256 by omega, nu_coeff]
  have g : ql (2816 * j + t) * (2 * part 5 20 (t / 256)) = 16476570255360 := by
    rcases ql_cases (2816 * j + t) with ⟨a, q⟩ | ⟨a, q⟩ <;> rw [q] <;> unfold part
    · rw [if_pos (by omega)]; rfl
    · rw [if_neg (by omega)]; rfl
  have g' := congrArg (fun z : Int => (z : ℝ)) g
  have s0 := sv_pos
  have s1 : sv ≠ 0 := by grind
  unfold ctr
  rw [Semiring.left_distrib, sc_xh, Ring.intCast_add, show 𝐪 * E2E.lam t = ql (2816 * j + t) by unfold ql; rw [m]]
  congr 1
  unfold sc dh r2
  rw [nv]
  simp only [Ring.intCast_mul] at g' ⊢
  rw [show ((16476570255360 : Int) : ℝ) = 16476570255360 from Ring.intCast_ofNat _] at g'
  rw [show ((16476570255361 : Int) : ℝ) = 16476570255361 from Ring.intCast_ofNat _]
  generalize ((ql (2816 * j + t) : Int) : ℝ) = Q at *
  generalize (((c j * s (t / 256)).coeff (t % 256) : Int) : ℝ) = w at *
  generalize ((2 : Int) : ℝ) * ((part 5 20 (t / 256) : Int) : ℝ) = G at *
  have : Q * sv * (91 / 92 * (G * w * (16476570255361 / 16476570255360) / (sv * (91 / 92))))
      = (Q * G) * w * (16476570255361 / 16476570255360) := by grind
  rw [this, g']; grind

theorem DG_int (t : ℝ) (ht : 0 < t) (c Z : Int) : DG t (c : ℝ) Z = DG t 0 (Z - c) := by
  have := DG_shift ht 0 (Z - c) c
  rwa [show (0 : ℝ) + c = c by grind, show Z - c + c = Z by omega] at this

theorem DG_le_rat {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) {k : Int} (hk : k.natAbs ≤ 2 ^ 72) :
    DG (tE f n) 0 k ≤ k3 * pm (ratGauss (1 / (2 * tEq f n)) (2 ^ 72)) k := by
  have g : (8883 * 10 ^ 29 : Rat) ≤ tEq f n := Rat.le_trans (by split <;> decide +kernel) (tEq_ge h1 h2 n)
  have big : (2 ^ 100 : Rat) ≤ 2 * tEq f n := by
    have : (2 ^ 100 : Rat) ≤ 8883 * 10 ^ 29 := by decide +kernel
    have : (0 : Rat) ≤ 8883 * 10 ^ 29 := by decide +kernel
    grind
  have p100 : (2 : Rat) ≤ 2 ^ 100 := by decide +kernel
  have one : 2 * tEq f n * (1 / (2 * tEq f n)) = 1 := by
    have : 2 * tEq f n ≠ 0 := by grind
    grind
  have x0 : 0 < 1 / (2 * tEq f n) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.2 (by grind)
  generalize hx : 1 / (2 * tEq f n) = x at *
  have x1 : 2 ^ 100 * x ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right big (Rat.le_of_lt x0); grind
  have x2 : 2 * x ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right p100 (Rat.le_of_lt x0); grind
  have a := DG_le_ratGauss (t := tE f n) x0 x2 (by
    have := congrArg ofRat one
    rw [Real.ofRat_mul, Real.ofRat_mul] at this; exact this) (2 ^ 72) hk
  refine Std.le_trans a (mul_le_right (pm_nonneg _ _) ?_)
  have X0 : (0 : ℝ) < ofRat x := Real.ofRat_lt.2 x0
  have X1 := Real.ofRat_le.2 x1
  rw [Real.ofRat_mul, Real.ofRat_pow] at X1
  rw [Real.ofRat_add, Real.ofRat_mul]
  show 1 + ofRat x * ofRat x ≤ k3
  have X2 : ofRat x ≤ 1 / 2 ^ 100 := by
    have e : ofRat 2 = (2 : ℝ) := rfl
    have e1 : ofRat 1 = (1 : ℝ) := rfl
    rw [e, e1] at X1; grind
  have := Noise.mul_le_mul4 (Std.le_of_lt X0) X2 (Std.le_of_lt X0) X2
  unfold k3; grind

end Br
end Rej
