import Model.Reject.Assemble2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub EA blockR
set_option exponentiation.threshold 400
namespace Asm
open Classical

noncomputable def e0 : ℝ := 1 / 2 ^ 280

structure At {κ τ f r s : ℝ} (PS : PolySide κ τ f r s) (N : Nat) : Prop where
  tail : ∀ j, j < PS.J → gr.E 𝐧 N (fun y => PS.F j N y ^ (2 * PS.q j)) ≤ PS.T j * PS.t j ^ (2 * PS.q j)
  l2 : gr.E 𝐧 N (fun y => (LL (gr.h N) (gr.K N) y - 1) ^ 2) ≤ f ^ 2
  rest : gr.E 𝐧 N (fun y => sumTo (PS.J - PS.J0) (fun j => PS.F (PS.J0 + j) N y) ^ 2) ≤ r ^ 2
  shift : ∀ ν b, Adm ν → gr.E 𝐧 N (fun y => (sumTo PS.J0 (fun j => PS.F j N (fun i => y i - shR ν b i))
    - sumTo PS.J0 (fun j => PS.F j N y)) ^ 2) ≤ s ^ 2
  hid : HidAt N e0
  mass : ∀ ν b x (θ : ℝ), Adm ν → Bdd 𝐧 381207552 x → θ = 0 ∨ θ = 1 →
    1 - e0 ≤ EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * prodTo 4 (fun j =>
      if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (fun i => xh x i + θ * (r2 * dh ν i)) else 1)) ∧
    gr.E 𝐧 N (fun y => prodTo 4 (fun j =>
      if b j then Kb (gr.h N) (gr.K N) j y (fun i => xh x i + θ * (r2 * dh ν i)) else 1)) ≤ 1
  mt : ∀ ν b, Adm ν →
    gr.E 𝐧 N (fun y => iv (8 < Mv 𝐧 (shR ν b) y) * Mv 𝐧 (shR ν b) y) ≤ 1 / 2 ^ 279 ∧
    gr.E 𝐧 N (fun y => iv (8 < Mv 𝐧 (shR ν b) y) * (Mv 𝐧 (shR ν b) y * Mv 𝐧 (shR ν b) y)) ≤ 1 / 2 ^ 276 ∧
    gr.E 𝐧 N (fun y => iv (3 < Mv 𝐧 (shR ν b) y) * Mv 𝐧 (shR ν b) y) ≤ 1 / 2 ^ 77

theorem e0_pos : 0 < e0 := by unfold e0; grind
theorem e0_le : e0 ≤ 1 / 10 ^ 18 := by unfold e0; grind

theorem ev_at {κ τ f r s : ℝ} (PS : PolySide κ τ f r s) : Ev (At PS) :=
  (PS.tail.and (PS.l2.and (PS.rest.and (PS.shift.and ((hidden e0_pos).and ((masses e0_pos).and M_tails)))))).mono
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)

theorem E_def (N : Nat) (F : (Nat → ℝ) → ℝ) : gr.E 𝐧 N F = EA (gr.h N) (gr.K N) 𝐧 (fun k => F (pt (gr.h N) k)) := rfl

noncomputable def sub (ν : Nat → Int) (b : Nat → Bool) (y : Nat → ℝ) : Nat → ℝ := fun i => y i - shR ν b i

theorem translate {N : Nat} {ν : Nat → Int} (hν : Adm ν) (b : Nat → Bool) {Φ : (Nat → ℝ) → ℝ} (h : ∀ y, 0 ≤ Φ y) :
    EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * Φ (sub ν b (pt (gr.h N) k)))
      ≤ gr.E 𝐧 N (fun y => Mv 𝐧 (shR ν b) y * Φ y) := by
  have a := EA_translate (gr.h N) (gr.K N) 𝐧 (shI N ν b)
    (fun i hi => by unfold shI; rw [hν.1.1 i hi]; split <;> simp) (Φ := fun k => Φ (pt (gr.h N) k)) (fun _ => h _)
  rw [pt_shI] at a
  have e : ∀ k : Nat → Int, pt (gr.h N) (fun i => k i - shI N ν b i) = sub ν b (pt (gr.h N) k) := fun k => by
    funext i
    have := congrFun (pt_shI N ν b) i
    unfold sub; rw [← this]; unfold pt; rw [Ring.intCast_sub]; grind
  simp only [e] at a
  exact a

theorem inI_01 (N : Nat) (ν : Nat → Int) (b : Nat → Bool) (k : Nat → Int) : inI N ν b k = 0 ∨ inI N ν b k = 1 := by
  unfold inI iv; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem iv_cases (p : Prop) : (¬ p ∧ (iv p : ℝ) = 0) ∨ (p ∧ (iv p : ℝ) = 1) := by
  by_cases h : p
  · exact Or.inr ⟨h, iv_true h⟩
  · exact Or.inl ⟨h, iv_false h⟩

theorem Mv_nonneg (n : Nat) (s y : Nat → ℝ) : 0 ≤ Mv n s y := Std.le_of_lt (exp_pos _)

variable {κ τ f r s : ℝ} {PS : PolySide κ τ f r s} {N : Nat}

def g0 (PS : PolySide κ τ f r s) (N : Nat) (b : Nat → Bool) (y : Nat → ℝ) : Prop :=
  good0 (gr.E 𝐧 N) (vis b) PS.J (fun j => PS.F j N) PS.t y
noncomputable def X0 (PS : PolySide κ τ f r s) (N : Nat) (b : Nat → Bool) (y : Nat → ℝ) : ℝ :=
  Xs (gr.E 𝐧 N) (vis b) PS.J (fun j => PS.F j N) PS.t y
noncomputable def gg (PS : PolySide κ τ f r s) (N : Nat) (ν : Nat → Int) (b : Nat → Bool) (k : Nat → Int) : ℝ :=
  iv (g0 PS N b (sub ν b (pt (gr.h N) k))) * iv (g0 PS N b (pt (gr.h N) k))
noncomputable def Fm (PS : PolySide κ τ f r s) (N : Nat) (y : Nat → ℝ) : ℝ := sumTo PS.J0 (fun j => PS.F j N y)
noncomputable def Fr (PS : PolySide κ τ f r s) (N : Nat) (y : Nat → ℝ) : ℝ :=
  sumTo (PS.J - PS.J0) (fun j => PS.F (PS.J0 + j) N y)

theorem FF_eq (PS : PolySide κ τ f r s) (N : Nat) : FF N = fun y => sumTo PS.J (fun j => PS.F (0 + j) N y) := by
  funext y; unfold FF; rw [PS.split]; simp only [Nat.zero_add]; grind

theorem FF_split (PS : PolySide κ τ f r s) (N : Nat) (y : Nat → ℝ) : FF N y = Fm PS N y + Fr PS N y := by
  unfold FF Fm Fr
  rw [PS.split, ← sumTo_split PS.J0 (PS.J - PS.J0) (fun j => PS.F j N y),
    show PS.J0 + (PS.J - PS.J0) = PS.J by have := PS.hJ; omega]
  grind

namespace At
variable (H : At PS N)
include H

theorem pcs (b : Nat → Bool) : Pcs (gr.E 𝐧 N) (vis b) PS.J (fun j => PS.F j N) PS.q PS.t PS.T κ τ :=
  ⟨gr.mean_E 𝐧 N, gr.E_merge 𝐧 N (vis b), PS.hq, PS.ht, PS.hT, PS.sum_t, PS.sum_T, H.tail⟩

theorem Ga_FF (b : Nat → Bool) (y : Nat → ℝ) : Ga (gr.E 𝐧 N) (vis b) (FF N) y ≤ κ + X0 PS N b y := by
  rw [FF_eq PS]; exact (H.pcs b).Ga_part (a := 0) (by omega) y

theorem Ga_Fr (b : Nat → Bool) (y : Nat → ℝ) : Ga (gr.E 𝐧 N) (vis b) (Fr PS N) y ≤ κ + X0 PS N b y :=
  (H.pcs b).Ga_part (a := PS.J0) (m := PS.J - PS.J0) (by have := PS.hJ; omega) y

variable {ν : Nat → Int} (hν : Adm ν) (b : Nat → Bool)
include hν

theorem bad_mass : EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * (1 - gg PS N ν b k)) ≤ 9 * τ + 1 / 2 ^ 279 := by
  have M := mean_EA (gr.h N) (gr.K N) 𝐧
  have a := M.mono (fun k => inI N ν b k * (1 - gg PS N ν b k))
    (fun k => inI N ν b k * (1 - iv (g0 PS N b (sub ν b (pt (gr.h N) k)))) + (1 - iv (g0 PS N b (pt (gr.h N) k))))
    (fun k => by
      unfold gg
      rcases inI_01 N ν b k with e | e <;> rcases iv_cases (g0 PS N b (sub ν b (pt (gr.h N) k))) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
        rcases iv_cases (g0 PS N b (pt (gr.h N) k)) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e, e1, e2] <;> grind)
  rw [M.add] at a
  have t := translate (N := N) hν b (Φ := fun y => 1 - iv (g0 PS N b y)) (fun y => by have := (iv_01 (g0 PS N b y)).2; grind)
  have c := (H.pcs b).EM_bad (Mv_nonneg 𝐧 (shR ν b)) (H.mt ν b hν).1
  have d := (H.pcs b).E_bad
  rw [E_def] at d
  unfold g0 at *
  grind

theorem X_mass : EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * X0 PS N b (sub ν b (pt (gr.h N) k)))
    ≤ κ * (17 / 2 * τ + 1 / 2 ^ 277) := by
  have t := translate (N := N) hν b (Φ := X0 PS N b) (H.pcs b).Xs_nonneg
  have c := (H.pcs b).EM_Xs (Mv_nonneg 𝐧 (shR ν b)) (H.mt ν b hν).2.1
  unfold X0 at *
  grind

theorem sq_mass (hκ : κ ≤ 1 / 256) (G : (Nat → ℝ) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hG : ∀ y, Ga (gr.E 𝐧 N) (vis b) G y ≤ κ + X0 PS N b y) (h2 : gr.E 𝐧 N (fun y => G y * G y) ≤ a * a) :
    EA (gr.h N) (gr.K N) 𝐧 (fun k => (inI N ν b k * (iv (g0 PS N b (sub ν b (pt (gr.h N) k)))
      * Ga (gr.E 𝐧 N) (vis b) G (sub ν b (pt (gr.h N) k)))) ^ (2 * 1)) ≤ (17321 / 10000 * a + 11 / 10 ^ 15) ^ (2 * 1) := by
  have t := translate (N := N) hν b (Φ := fun y => iv (g0 PS N b y) * (Ga (gr.E 𝐧 N) (vis b) G y * Ga (gr.E 𝐧 N) (vis b) G y))
    (fun y => mul_nonneg' (iv_01 _).1 (sq_nn _))
  have c := (H.pcs b).EM_sq (Mv_nonneg 𝐧 (shR ν b)) (H.mt ν b hν).2.2 G hG
  have e : (fun k => (inI N ν b k * (iv (g0 PS N b (sub ν b (pt (gr.h N) k)))
      * Ga (gr.E 𝐧 N) (vis b) G (sub ν b (pt (gr.h N) k)))) ^ (2 * 1))
      = fun k => inI N ν b k * (iv (g0 PS N b (sub ν b (pt (gr.h N) k))) * (Ga (gr.E 𝐧 N) (vis b) G (sub ν b (pt (gr.h N) k))
        * Ga (gr.E 𝐧 N) (vis b) G (sub ν b (pt (gr.h N) k)))) := by
    funext k; rw [pow21]
    rcases inI_01 N ν b k with e | e <;> rcases iv_cases (g0 PS N b (sub ν b (pt (gr.h N) k))) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rw [e, e1] <;> grind
  rw [e, pow21]
  have k0 := (H.pcs b).kap_nonneg
  have k1 := Noise.mul_le_mul4 k0 hκ k0 hκ
  have s2 := sq_nn a
  unfold g0 at *
  generalize gr.E 𝐧 N (fun y => G y * G y) = z at *
  generalize κ * κ = kk at *
  grind

theorem Lup_le {p : Nat → ℝ} {A : Nat → Nat → (Nat → Int) → ℝ} {ok : Nat → (Nat → Int) → Prop} {Cw : Nat → ℝ}
    (hT : TestSide ν p A ok Cw) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (y : Nat → ℝ) :
    Lup N ν p A ok v b y ≤ 1 + 254 / 10 ^ 14 + 100606 / 10 ^ 5 * (κ + X0 PS N b (sub ν b y)) := by
  have a := (le_ab _).1 |> Std.le_trans <| Lup_near H.hid e0_le hν hT hv b y
  have c := (le_ab _).1 |> Std.le_trans <| ab_ER_le (vs := vis b) (gr.mean_E 𝐧 N) (FF N) (sub ν b y)
  have d := H.Ga_FF b (sub ν b y)
  unfold sub at *
  grind

omit hν in
theorem L0_le (y : Nat → ℝ) : L0 (gr.h N) (gr.K N) b y ≤ 1 + e0 + κ + X0 PS N b y ∧
    1 - e0 - κ - X0 PS N b y ≤ L0 (gr.h N) (gr.K N) b y := by
  have a := L0_near H.hid b y
  have a1 := Std.le_trans (le_ab _).1 a
  have a2 := Std.le_trans (le_ab _).2 a
  have c := ab_ER_le (vs := vis b) (gr.mean_E 𝐧 N) (FF N) y
  have c1 := Std.le_trans (le_ab _).1 c
  have c2 := Std.le_trans (le_ab _).2 c
  have d := H.Ga_FF b y
  grind

theorem Q_good (hκ : κ ≤ 1 / 256) :
    1 - (10 * τ + 1 / 2 ^ 269) ≤ EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * gg PS N ν b k * L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)) := by
  have M := mean_EA (gr.h N) (gr.K N) 𝐧
  have m1 : 1 - e0 ≤ EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)) := by
    have e : (fun k => inI N ν b k * L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)) = fun k => blockR (fun x => inI N ν b k *
        prodTo 4 (fun j => if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (xh x) else 1)) := by
      funext k; unfold L0; rw [mean_block.smul]
    rw [e, comm_EA (gr.h N) (gr.K N) 𝐧 _ blockR mean_block.toLinExp, ← mean_block.const (1 - e0)]
    apply blockR_mono; intro x hx
    have := (H.mass ν b x 0 hν hx (Or.inl rfl)).1
    have e2 : (fun i => xh x i + 0 * (r2 * dh ν i)) = xh x := by funext i; grind
    rwa [e2] at this
  have a := M.mono (fun k => inI N ν b k * L0 (gr.h N) (gr.K N) b (pt (gr.h N) k))
    (fun k => inI N ν b k * gg PS N ν b k * L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)
      + ((1 + e0 + κ) * (inI N ν b k * (1 - gg PS N ν b k)) + X0 PS N b (pt (gr.h N) k))) (fun k => by
      have l := (H.L0_le b (pt (gr.h N) k)).1
      have x0 : 0 ≤ X0 PS N b (pt (gr.h N) k) := (H.pcs b).Xs_nonneg _
      unfold gg
      rcases inI_01 N ν b k with e | e <;> rcases iv_cases (g0 PS N b (sub ν b (pt (gr.h N) k))) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
        rcases iv_cases (g0 PS N b (pt (gr.h N) k)) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e, e1, e2] <;> grind)
  rw [M.add, M.add, M.smul] at a
  have k0 := (H.pcs b).kap_nonneg
  have t0 := (H.pcs b).tau_nonneg
  have c := mul_le_left (c := 1 + e0 + κ) (by have := e0_pos; grind) (H.bad_mass hν b)
  have d := (H.pcs b).E_Xs
  rw [E_def] at d
  have d' := mul_le_right t0 hκ
  have d2 := mul_le_right t0 e0_le
  have d3 := mul_le_right (Std.le_of_lt e0_pos) hκ
  have d4 := mul_le_right (Std.le_of_lt e0_pos) e0_le
  have e1 : (1 : ℝ) / 2 ^ 279 = 2 * e0 := by unfold e0; grind
  have e2 : (1 : ℝ) / 2 ^ 269 = 2048 * e0 := by unfold e0; grind
  rw [e1] at c; rw [e2]
  have := e0_pos
  unfold X0 at a
  generalize EA _ _ _ _ = z1 at *
  generalize EA _ _ _ _ = z2 at *
  generalize EA _ _ _ _ = z3 at *
  generalize EA _ _ _ _ = z4 at *
  generalize e0 = ε at *
  grind

theorem P_bad (hκ : κ ≤ 1 / 256) {p : Nat → ℝ} {A : Nat → Nat → (Nat → Int) → ℝ} {ok : Nat → (Nat → Int) → Prop}
    {Cw : Nat → ℝ} (hT : TestSide ν p A ok Cw) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) :
    EA (gr.h N) (gr.K N) 𝐧 (fun k => inI N ν b k * (1 - gg PS N ν b k) * Lup N ν p A ok v b (pt (gr.h N) k))
      ≤ 10 * τ + 4 * e0 := by
  have M := mean_EA (gr.h N) (gr.K N) 𝐧
  have k0 := (H.pcs b).kap_nonneg
  have t0 := (H.pcs b).tau_nonneg
  have a := M.mono (fun k => inI N ν b k * (1 - gg PS N ν b k) * Lup N ν p A ok v b (pt (gr.h N) k))
    (fun k => 101 / 100 * (inI N ν b k * (1 - gg PS N ν b k))
      + 101 / 100 * (inI N ν b k * X0 PS N b (sub ν b (pt (gr.h N) k)))) (fun k => by
      have l := H.Lup_le hν b hT hv (pt (gr.h N) k)
      have x0 : 0 ≤ X0 PS N b (sub ν b (pt (gr.h N) k)) := (H.pcs b).Xs_nonneg _
      unfold gg
      rcases inI_01 N ν b k with e | e <;> rcases iv_cases (g0 PS N b (sub ν b (pt (gr.h N) k))) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
        rcases iv_cases (g0 PS N b (pt (gr.h N) k)) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e, e1, e2] <;> grind)
  rw [M.add, M.smul, M.smul] at a
  have c := H.bad_mass hν b
  have d := H.X_mass hν b
  have e1 : (1 : ℝ) / 2 ^ 279 = 2 * e0 := by unfold e0; grind
  have e2 : (1 : ℝ) / 2 ^ 277 = 8 * e0 := by unfold e0; grind
  rw [e1] at c; rw [e2] at d
  have d' := mul_le_right t0 hκ
  have d3 := mul_le_right (Std.le_of_lt e0_pos) hκ
  have := e0_pos
  generalize EA _ _ _ _ = z1 at *
  generalize EA _ _ _ _ = z2 at *
  generalize EA _ _ _ _ = z3 at *
  generalize e0 = ε at *
  grind

end At
end Asm
end Rej
