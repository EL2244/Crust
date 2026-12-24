import Model.Smooth.Mean
/-! The share of matrices that send a vector to zero, for any k and l. -/
set_option linter.unusedSectionVars false
namespace Lighter.Sm2
open Lean.Grind Sig Sig.Exp Sm Sm.MeanAux
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo Noise.avgVec
open Sig.Assemble (Rq ofInts toq)

def mv (l : Nat) (A : Nat → Nat → Rq) (v : Nat → Rq) (i : Nat) : Rq := sumTo l fun c => A i c * v c
/-- [A | I] y modulo q, as a flat vector. -/
def phiG (k l : Nat) (A : Nat → Nat → Rq) (y : Nat → Int) : Nat → Fq := fun m =>
  if m < k * 256 then (mv l A (polyQ y) (m / 256) + polyQ y (l + m / 256)).coeff (m % 256) else 0
def matG (l : Nat) (v : Nat → Nat) : Nat → Nat → Rq := fun r c => ofInts fun j => v (256 * (l * r + c) + j)
def tvG (l : Nat) (t₁ t₂ : ℝ) : Nat → ℝ := fun i => if i < l * 256 then t₁ else t₂
open Classical in
noncomputable def zs (l : Nat) (y : Nat → Int) : Nat → Nat := fun k =>
  if k < 256 ∧ ∀ j, j < l → ev k (blk 256 j y) = 0 then 1 else 0

variable {k l : Nat}

theorem ix_div {a c : Nat} (hc : c < l) : (l * a + c) / l = a := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
theorem ix_mod {a c : Nat} (hc : c < l) : (l * a + c) % l = c := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
theorem ix_lt {a c n : Nat} (ha : a < n) (hc : c < l) : l * a + c < n * l := by
  have := Nat.mul_le_mul_left l (show a + 1 ≤ n from ha)
  rw [Nat.mul_succ, Nat.mul_comm l n] at this; omega
theorem ix_q {n m : Nat} (h : n < m * l) : n / l < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
theorem ix_r {n m : Nat} (h : n < m * l) : n % l < l :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by rw [e] at h; omega)

theorem slot_countG {p : Nat} [NeZero p] [PrimeMod p] (u : Nat) (a : Nat → ZP p) (b : ZP p) (z : Prop) [Decidable z]
    (hz : z ↔ ∀ c, c < u + 1 → a c = 0) :
    HasSum (fun x : Nat → ZP p => Supp (u + 1) x ∧ All x) (fun x => (iv (sumTo (u + 1) (fun c => x c * a c) + b = 0) : ℝ))
      ((p : ℝ) ^ u * (if z then (p : ℝ) * iv (b = 0) else 1)) := by
  have hp := cast_pos' (p := p)
  by_cases h : z
  · have := lin_count_zero a b (hz.1 h)
    rw [Semiring.pow_succ, Semiring.mul_assoc] at this
    rw [if_pos h]; exact this
  · have : ∃ c, c < u + 1 ∧ a c ≠ 0 := Classical.byContradiction fun hc =>
      h (hz.2 fun c hl => Classical.byContradiction fun hn => hc ⟨c, hl, hn⟩)
    obtain ⟨c, hk, hn⟩ := this
    have := lin_count_ne hk a b hn
    rw [Semiring.pow_succ, Semiring.mul_assoc, Field.mul_inv_cancel (a := (p : ℝ)) (by grind)] at this
    rw [if_neg h]; exact this

theorem phiG_zero_iff (A : Nat → Nat → Rq) (y : Nat → Int) :
    (phiG k l A y = fun _ => 0) ↔ ∀ i, i < k → mv l A (polyQ y) i + polyQ y (l + i) = 0 := by
  constructor
  · intro h i hi
    apply NP.ext_coeff; intro j hj
    have := congrFun h (256 * i + j)
    unfold phiG at this
    rw [if_pos (by omega), show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this
    rw [this, coeff_zero]
  · intro h
    funext m
    unfold phiG
    split
    · rw [h _ (by omega), coeff_zero]
    · rfl

theorem zs_iff (y : Nat → Int) {a : Nat} (hk : a < 256) :
    zs l y a = 1 ↔ ∀ c, c < l → NP.slot Stock.ζ a (polyQ y c) = 0 := by
  unfold zs
  split
  · next h => exact ⟨fun _ c hl => by rw [← ev_blk]; exact h.2 c hl, fun _ => rfl⟩
  · next h => exact ⟨fun e => absurd e (by decide), fun e => absurd ⟨hk, fun c hl => by rw [ev_blk]; exact e c hl⟩ h⟩

theorem zs_sub (y : Nat → Int) : IsSub (zs l y) := by
  refine ⟨fun i hi => ?_, fun i _ => ?_⟩
  · unfold zs; rw [if_neg (fun h => by omega)]
  · unfold zs; split <;> decide

def RowG (l : Nat) (y : Nat → Int) (i : Nat) (u : Nat → Nat) : Prop :=
  sumTo l (fun c => rowOf u c * polyQ y c) + polyQ y (l + i) = 0
def toRowG (l : Nat) (W : Nat → Fq) (n : Nat) : Nat :=
  if n < l * 256 then ((NP.interp Stock.ζ fun a => W (l * a + n / 256)).coeff (n % 256)).val else 0

theorem rowOf_toRowG (W : Nat → Fq) {c : Nat} (hl : c < l) :
    rowOf (toRowG l W) c = NP.interp Stock.ζ fun a => W (l * a + c) :=
  NP.ext_coeff (fun j hj => by
    unfold rowOf ofInts
    rw [NP.coeff_ofCoeffs _ hj]
    unfold toRowG
    dsimp only
    rw [if_pos (by omega), show (256 * c + j) / 256 = c by omega, show (256 * c + j) % 256 = j by omega]
    exact ZP.intCast_val _)

theorem slot_toRowG (W : Nat → Fq) {c a : Nat} (hl : c < l) (hk : a < 256) :
    NP.slot Stock.ζ a (rowOf (toRowG l W) c) = W (l * a + c) := by
  rw [rowOf_toRowG W hl]
  exact NP.slot_interp Stock.ζ_pow_256 MeanAux.zeta_ord ne256 _ hk

theorem toRowG_mem (W : Nat → Fq) : Supp (l * 256) (toRowG l W) ∧ Noise.InRange 𝐪ₙ (l * 256) (toRowG l W) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · unfold toRowG; rw [if_neg (by omega)]
  · unfold toRowG; rw [if_pos hi]; exact ZP.val_lt _

theorem toRowG_inj {W W' : Nat → Fq} (h : Supp (256 * l) W) (h' : Supp (256 * l) W') (e : toRowG l W = toRowG l W') : W = W' := by
  refine h.ext h' (fun n hn => ?_)
  have a := slot_toRowG W (c := n % l) (a := n / l) (ix_r hn) (ix_q hn)
  have b := slot_toRowG W' (c := n % l) (a := n / l) (ix_r hn) (ix_q hn)
  rw [Nat.div_add_mod] at a b
  rw [← a, ← b, e]

theorem toRowG_surj {u : Nat → Nat} (h : Supp (l * 256) u) (hr : Noise.InRange 𝐪ₙ (l * 256) u) :
    ∃ W : Nat → Fq, Supp (256 * l) W ∧ toRowG l W = u := by
  refine ⟨cut (256 * l) (fun n => NP.slot Stock.ζ (n / l) (rowOf u (n % l))), supp_cut _ _, ?_⟩
  refine (toRowG_mem _).1.ext h (fun n hn => ?_)
  have hc : n / 256 < l := by omega
  have e : rowOf (toRowG l (cut (256 * l) (fun n => NP.slot Stock.ζ (n / l) (rowOf u (n % l))))) (n / 256)
      = rowOf u (n / 256) :=
    NP.ext_slot Stock.ζ_pow_256 MeanAux.zeta_ord ne256 (fun a hk => by
      rw [slot_toRowG _ hc hk, cut_lt _ (ix_lt hk hc), ix_div hc, ix_mod hc])
  have e2 := congrArg (fun a => Assemble.coef a (n % 256)) e
  have r1 := (toRowG_mem (l := l) (cut (256 * l) (fun n => NP.slot Stock.ζ (n / l) (rowOf u (n % l))))).2 n hn
  have r2 := hr n hn
  generalize toRowG l _ = u' at *
  unfold rowOf at e2
  have e3 : ((u' (256 * (n / 256) + n % 256) : Nat) : Int) % 𝐪 = ((u (256 * (n / 256) + n % 256) : Nat) : Int) % 𝐪 :=
    (Assemble.coef_ofInts _ (Nat.mod_lt n (by decide))).symm.trans
      (e2.trans (Assemble.coef_ofInts _ (Nat.mod_lt n (by decide))))
  rw [show 256 * (n / 256) + n % 256 = n by omega] at e3
  omega

theorem rowG_iff (y : Nat → Int) (i : Nat) (W : Nat → Fq) :
    RowG l y i (toRowG l W) ↔ ∀ a, a < 256 →
      sumTo l (fun c => blk l a W c * NP.slot Stock.ζ a (polyQ y c)) + NP.slot Stock.ζ a (polyQ y (l + i)) = 0 := by
  have hs : ∀ a, a < 256 → NP.slot Stock.ζ a (sumTo l (fun c => rowOf (toRowG l W) c * polyQ y c) + polyQ y (l + i))
      = sumTo l (fun c => blk l a W c * NP.slot Stock.ζ a (polyQ y c)) + NP.slot Stock.ζ a (polyQ y (l + i)) := by
    intro a hk
    have H := NP.isHom_slot Stock.ζ_pow_256 a
    rw [H.map_add, H.map_sumTo]
    congr 1
    exact sumTo_congr (fun c hl => by rw [H.map_mul, slot_toRowG W hl hk, blk_lt a W hl])
  unfold RowG
  constructor
  · intro h a hk
    rw [← hs a hk, h]; exact (NP.isHom_slot Stock.ζ_pow_256 a).map_zero
  · intro h
    exact NP.ext_slot Stock.ζ_pow_256 MeanAux.zeta_ord ne256 (fun a hk => by
      rw [hs a hk, h a hk]; exact (NP.isHom_slot Stock.ζ_pow_256 a).map_zero.symm)

open Classical in
theorem row_countG (u : Nat) (y : Nat → Int) (i : Nat) :
    HasSum (fun v : Nat → Nat => Supp ((u + 1) * 256) v ∧ Noise.InRange 𝐪ₙ ((u + 1) * 256) v) (fun v => (iv (RowG (u + 1) y i v) : ℝ))
      (((𝐪ₙ : ℝ) ^ u) ^ 256 * ((𝐪ₙ : ℝ) ^ ones 256 (zs (u + 1) y) * iv (InI (zs (u + 1) y) (blk 256 (u + 1 + i) y)))) := by
  have h1 := hasSum_blocks (α := Fq) 256 (u + 1) (S := fun _ => All)
    (F := fun a x => (iv (sumTo (u + 1) (fun c => x c * NP.slot Stock.ζ a (polyQ y c))
      + NP.slot Stock.ζ a (polyQ y (u + 1 + i)) = 0) : ℝ))
    (s := fun a => (𝐪ₙ : ℝ) ^ u * (if zs (u + 1) y a = 1 then (𝐪ₙ : ℝ) * iv (NP.slot Stock.ζ a (polyQ y (u + 1 + i)) = 0) else 1))
    (fun a hk => slot_countG u _ _ _ (zs_iff y hk))
  have e1 : prodTo 256 (fun a => if zs (u + 1) y a = 1 then (𝐪ₙ : ℝ) * iv (NP.slot Stock.ζ a (polyQ y (u + 1 + i)) = 0) else 1)
      = (𝐪ₙ : ℝ) ^ ones 256 (zs (u + 1) y) * iv (InI (zs (u + 1) y) (blk 256 (u + 1 + i) y)) :=
    prod_ones 256 (zs (u + 1) y) (zs_sub y).2 (𝐪ₙ : ℝ)
      ⟨fun h a hk hz => (ev_blk a (u + 1 + i) y).symm.trans (h a hk hz), fun h a hk hz => (ev_blk a (u + 1 + i) y).trans (h a hk hz)⟩
  rw [prodTo_mul, prodTo_const, e1] at h1
  refine (hasSum_bij (S := fun v : Nat → Nat => Supp ((u + 1) * 256) v ∧ Noise.InRange 𝐪ₙ ((u + 1) * 256) v)
    (f := fun v => (iv (RowG (u + 1) y i v) : ℝ)) (T := Supp (256 * (u + 1))) (toRowG (u + 1)) (fun W _ => toRowG_mem W)
    (fun W W' h h' e => toRowG_inj h h' e) (fun v hu => toRowG_surj hu.1 hu.2)).1 ?_
  refine h1.congr (fun W => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => trivial⟩⟩) (fun W _ => ?_)
  exact iv_all 256 (rowG_iff y i W)

theorem matG_row (v : Nat → Nat) (y : Nat → Int) (i : Nat) :
    mv l (matG l v) (polyQ y) i = sumTo l (fun c => rowOf (blk (l * 256) i v) c * polyQ y c) := by
  unfold mv
  refine sumTo_congr (fun c hl => ?_)
  have : matG l v i c = rowOf (blk (l * 256) i v) c := Assemble.ofInts_congr (fun j hj => by
    rw [blk_lt i v (show 256 * c + j < l * 256 by omega), show l * 256 * i + (256 * c + j) = 256 * (l * i + c) + j by
      rw [Nat.mul_right_comm]; omega])
  rw [this]

theorem phiG_hom (A : Nat → Nat → Rq) : Hom (k * 256) (phiG k l A) := by
  refine ⟨fun y m hm => ?_, fun y z => ?_⟩
  · unfold phiG; rw [if_neg (by omega)]
  · funext m
    unfold phiG
    split
    · have e : mv l A (polyQ fun i => y i - z i) (m / 256)
          = mv l A (polyQ y) (m / 256) - mv l A (polyQ z) (m / 256) := by
        unfold mv
        rw [← sumTo_sub]
        exact sumTo_congr (fun c _ => by rw [polyQ_sub]; grind)
      rw [e, polyQ_sub, ← coeff_sub]
      congr 1; grind
    · grind

open Classical in
theorem share_kernelG (hl : 0 < l) (y : Nat → Int) :
    (𝐪ₙ : ℝ) ^ (k * 256) * Noise.avgVec 𝐪ₙ (k * (l * 256)) (fun v => (iv (phiG k l (matG l v) y = fun _ => 0) : ℝ))
      = prodTo k (fun i => (𝐪ₙ : ℝ) ^ ones 256 (zs l y) * iv (InI (zs l y) (blk 256 (l + i) y))) := by
  obtain ⟨u, rfl⟩ : ∃ u, l = u + 1 := ⟨l - 1, by omega⟩
  have h1 := hasSum_avgVec (N := 𝐪ₙ) (by decide) (k * ((u + 1) * 256))
    (F := fun v => (iv (phiG k (u + 1) (matG (u + 1) v) y = fun _ => 0) : ℝ)) (fun _ _ => iv_nn _)
  have h2 := hasSum_blocks (α := Nat) k ((u + 1) * 256) (S := fun _ => Noise.InRange 𝐪ₙ ((u + 1) * 256))
    (F := fun i v => (iv (RowG (u + 1) y i v) : ℝ)) (fun i _ => row_countG u y i)
  have h3 := h2.congr (S' := fun U : Nat → Nat => Supp (k * ((u + 1) * 256)) U ∧ Noise.InRange 𝐪ₙ (k * ((u + 1) * 256)) U)
    (g := fun v => (iv (phiG k (u + 1) (matG (u + 1) v) y = fun _ => 0) : ℝ))
    (fun U => ⟨fun h => ⟨h.1, fun n hn => by
        have := h.2 (n / ((u + 1) * 256)) (ix_q hn) (n % ((u + 1) * 256)) (ix_r hn)
        rwa [blk_lt _ U (ix_r hn), Nat.div_add_mod] at this⟩,
      fun h => ⟨h.1, fun j hj i hi => by rw [blk_lt j U hi]; exact h.2 _ (ix_lt hj hi)⟩⟩)
    (fun v _ => iv_all k (by
      rw [phiG_zero_iff]
      exact ⟨fun h i hi => by have := h i hi; rw [matG_row] at this; exact this,
        fun h i hi => by rw [matG_row]; exact h i hi⟩))
  have e := h1.unique h3
  rw [prodTo_mul, prodTo_const, pow_split _ u 256 k (k * 256) (k * ((u + 1) * 256)) (by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm k (u * 256), Nat.one_mul])] at e
  have hq : (0 : ℝ) < (((𝐪ₙ : ℝ) ^ u) ^ 256) ^ k :=
    Noise.pow_pos' (Noise.pow_pos' (Noise.pow_pos' (Noise.cast_pos (by decide)) _) _) _
  exact cancel hq e
end Lighter.Sm2
