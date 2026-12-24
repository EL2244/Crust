import Refine.RimeWider.Proof.Piece
import Common.Tools.RingConj
/-! # The shift of a rest by a challenge -/
noncomputable section
namespace Refine.RimeWider.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range sum_range_succ sum_congr)
open AllLive.Tie (vec_index fill_held)
open Refine.Mldsa (read_spec set_get)

/-- Word j of a polynomial. -/
def lv (x : Long) (j : ℕ) : ℤ := (x.val[j]!).val
/-- Coefficient k of X^e f. -/
def turn (f : ℕ → ℤ) (e k : ℕ) : ℤ := if e ≤ k then f (k - e) else -f (k + 256 - e)
theorem lv_set (x : Long) (i : Usize) (v : I64) (j : ℕ) (h : i.val < 256) : lv (x.set i v) j = if j = i.val then v.val else lv x j := by
  unfold lv; rw [set_get x i v j h]; split_ifs <;> rfl
theorem co_at {ty : IScalarTy} (v : List (Array (IScalar ty) 256#usize)) (l : ℕ) {j : ℕ} (hj : j < 256) :
    co v (256 * l + j) = ((v[l]!).val[j]!).val := by
  rw [co, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]

theorem scale_turn {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) (f : ℕ → ℤ) (p : Fin (n * 256))
    (h : ∀ j : Fin 256, v (finProdFinEquiv (p.divNat, j)) = f j.val) :
    scale c v p = ∑ e ∈ range 256, c (.ofNat 256 e) * turn f e (p.val % 256) := by
  rw [scale, Negacyclic.ringMul_eq, Negacyclic.mul_comm', Negacyclic.mul, ← Fin.sum_univ_eq_sum_range fun e => c (.ofNat 256 e) * turn f e _]
  refine sum_congr rfl fun e _ => ?_
  have k : p.modNat.val = p.val % 256 := rfl
  have hk := p.modNat.isLt
  have he := e.isLt
  rw [mul_comm, Int.cast_id, show Fin.ofNat 256 e.val = e from Fin.ext (Nat.mod_eq_of_lt he), turn, ← k]
  simp only [Negacyclic.elt, h, Fin.le_def, Fin.sub_def]
  split_ifs with g
  · congr 2; omega
  · congr 3; omega
theorem coef_shift (c : Fin 256 → ℤ) (r : Pair) {p : ℕ} (hp : p < 2816) :
    coef (shift c r) p = ∑ e ∈ range 256, c (.ofNat 256 e) * turn (fun j => coef r (256 * (p / 256) + j)) e (p % 256) := by
  unfold coef shift
  split_ifs with h1 h2
  · refine scale_turn c r.1 _ ⟨p, h1⟩ fun j => ?_
    have := j.isLt
    have e : 256 * (p / 256) + j.val < 5 * 256 := by omega
    rw [dif_pos e]; exact congrArg r.1 (Fin.ext (by show j.val + 256 * (p / 256) = 256 * (p / 256) + j.val; omega))
  · obtain ⟨u, rfl⟩ : ∃ u, p = 1280 + u := ⟨p - 1280, by omega⟩
    have hu : u < 6 * 256 := by omega
    rw [show (1280 + u) % 256 = u % 256 by omega, show (⟨1280 + u - 1280, h2⟩ : Fin (6 * 256)) = ⟨u, hu⟩ from Fin.ext (by simp)]
    refine scale_turn c r.2 _ ⟨u, hu⟩ fun j => ?_
    have := j.isLt
    have e : 256 * ((1280 + u) / 256) + j.val - 1280 = j.val + 256 * (u / 256) := by omega
    have e1 : ¬ 256 * ((1280 + u) / 256) + j.val < 5 * 256 := by omega
    have e2 : 256 * ((1280 + u) / 256) + j.val - 1280 < 6 * 256 := by rw [e]; omega
    rw [dif_neg e1, dif_pos e2]
    exact congrArg r.2 (Fin.ext e.symm)
  · omega

theorem add_shifted_spec (out x : Long) (e : Usize) (sign : I64) (he : e.val < 256) (hs : |sign.val| ≤ 1) {A B : ℤ}
    (hx : ∀ j < 256, |lv x j| ≤ B) (ho : ∀ j < 256, |lv out j| ≤ A) (h : A + B < 2 ^ 62) :
    piece.add_shifted out x e sign ⦃ y => ∀ k < 256, lv y k = lv out k + sign.val * turn (lv x) e.val k ⦄ := by
  have term (j) (hj : j < 256) : |sign.val * lv x j| ≤ B := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hx j hj)
  have A0 := (abs_nonneg _).trans (ho 0 (by omega))
  have B0 := (abs_nonneg _).trans (hx 0 (by omega))
  unfold piece.add_shifted piece.add_shifted_loop0 piece.add_shifted_loop1
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun i (y : Long) => ∀ k < 256, lv y k =
    lv out k + if e.val ≤ k ∧ k < e.val + i then sign.val * turn (lv x) e.val k else 0)
    (fun y => ∀ k < 256, lv y k = lv out k + if e.val ≤ k then sign.val * turn (lv x) e.val k else 0) _ _ _ (by simp)
    (fun k _ => by rw [if_neg (by simp), add_zero]) ?_ ?_) fun y hy => ?_
  · intro j it it' y hj nx hy
    simp only [piece.add_shifted_loop0.body, nx, bind_tc_ok]
    refine spec_bind (read_spec x j (show j.val < 256 by omega)) fun a ha => ?_
    have t := abs_le.1 (term j.val (by omega))
    rw [lv, ← ha] at t
    refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun b hb => ?_
    step as ⟨i, hi⟩
    refine spec_bind (read_spec y i (show i.val < 256 by omega)) fun d hd => ?_
    have hd : d.val = lv out i.val := by rw [hd, ← lv, hy _ (by omega), if_neg (by omega), add_zero]
    have u := abs_le.1 (ho i.val (by omega))
    refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun s hs => ?_
    refine spec_bind (Array.update_spec y i s (by simp; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    rw [hz, lv_set _ _ _ _ (by omega)]
    split_ifs with c1 c2 c2
    · rw [hs, hd, hb, ha, c1, turn, if_pos (by omega), show i.val - e.val = j.val by omega]; rfl
    · omega
    · rw [hy k hk, if_pos (by omega)]
    · rw [hy k hk, if_neg (by omega)]
  · intro it it' y nx hy
    simp only [piece.add_shifted_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => by rw [hy k hk]; congr 1; exact if_congr (by omega) rfl rfl⟩
  step as ⟨m, hm⟩
  refine index_loop _ (fun i (z : Long) => m.val ≤ i ∧ ∀ k < 256, lv z k =
    lv out k + if e.val ≤ k ∨ k + 256 < e.val + i then sign.val * turn (lv x) e.val k else 0) _ _ _ _ (by simp; omega)
    ⟨le_rfl, fun k hk => by rw [hy k hk]; congr 1; exact if_congr (by omega) rfl rfl⟩ ?_ ?_
  · rintro j it it' z hj nx ⟨h0, hz⟩
    have hj : j.val < 256 := hj
    simp only [piece.add_shifted_loop1.body, nx, bind_tc_ok]
    refine spec_bind (read_spec x j hj) fun a ha => ?_
    have t := abs_le.1 (term j.val hj)
    rw [lv, ← ha] at t
    refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun b hb => ?_
    step as ⟨i', hi'⟩
    step as ⟨i, hi⟩
    refine spec_bind (read_spec z i (show i.val < 256 by omega)) fun d hd => ?_
    have hd : d.val = lv out i.val := by rw [hd, ← lv, hz _ (by omega), if_neg (by omega), add_zero]
    have u := abs_le.1 (ho i.val (by omega))
    refine spec_bind (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun s hs => ?_
    refine spec_bind (Array.update_spec z i s (by simp; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by omega, fun k hk => ?_⟩
    rw [hw, lv_set _ _ _ _ (by omega)]
    split_ifs with c1 c2 c2
    · rw [hs, hd, hb, ha, c1, turn, if_neg (by omega), show i.val + 256 - e.val = j.val by omega, lv.eq_1 x]; ring
    · omega
    · rw [hz k hk, if_pos (by omega)]
    · rw [hz k hk, if_neg (by omega)]
  · rintro it it' z nx ⟨-, hz⟩
    simp only [piece.add_shifted_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => by rw [hz k hk, if_pos (by simp; omega)]⟩

theorem shift_poly_spec (c : Poly) (x out : Long) (hc : Red c) (h1 : ∀ k, |chal c k| ≤ 1) (hx : ∀ j < 256, |lv x j| ≤ 2 ^ 30)
    (ho : ∀ j < 256, lv out j = 0) : piece.shift_poly c x out
      ⦃ y => ∀ k < 256, lv y k = ∑ e ∈ range 256, chal c (.ofNat 256 e) * turn (lv x) e k ⦄ := by
  have tb (e k) (he : e < 256) (hk : k < 256) : |turn (lv x) e k| ≤ 2 ^ 30 := by
    unfold turn; split_ifs
    · exact hx _ (by omega)
    · rw [abs_neg]; exact hx _ (by omega)
  unfold piece.shift_poly piece.shift_poly_loop
  refine index_loop _ (fun i (y : Long) => ∀ k < 256, lv y k = ∑ e ∈ range i, chal c (.ofNat 256 e) * turn (lv x) e k ∧
    |lv y k| ≤ i * 2 ^ 30) _ _ _ _ (by simp) (fun k hk => by simp [ho k hk]) ?_ ?_
  · intro e it it' y he nx hy
    have he : e.val < 256 := he
    have next (z : Long) (hz : ∀ k < 256, lv z k = lv y k + chal c (.ofNat 256 e.val) * turn (lv x) e.val k) : ∀ k < 256,
        lv z k = ∑ e ∈ range (e.val + 1), chal c (.ofNat 256 e) * turn (lv x) e k ∧ |lv z k| ≤ (e.val + 1 : ℕ) * 2 ^ 30 := fun k hk => by
      refine ⟨by rw [hz k hk, (hy k hk).1, sum_range_succ], ?_⟩
      have := (mul_le_of_le_one_left (abs_nonneg _) (h1 (.ofNat 256 e.val))).trans (tb e.val k he hk)
      rw [hz k hk]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; have := (hy k hk).2; push_cast; linarith
    have ec : chal c (.ofNat 256 e.val) = modpm (c.val[e.val]!).val q := by rw [chal]; simp [Nat.mod_eq_of_lt he]
    have small := h1 (.ofNat 256 e.val)
    have red : (c.val[e.val]!).val < q := hc _ he
    have room : (e.val : ℤ) * 2 ^ 30 + 2 ^ 30 < 2 ^ 62 := by omega
    simp only [piece.shift_poly_loop.body, nx, bind_tc_ok]
    refine spec_bind (read_spec c e he) fun a ha => ?_
    rw [← ha] at ec red
    rw [ec, abs_le] at small
    split_ifs with g
    · refine spec_bind (add_shifted_spec y x e _ he (by simp) hx (fun k hk => (hy k hk).2) room) fun z hz => ?_
      exact (spec_ok _).2 ⟨_, rfl, next z fun k hk => by rw [hz k hk, ec, g]; rfl⟩
    · refine spec_bind (read_spec c e he) fun b hb => ?_
      obtain rfl : b = a := hb.trans ha.symm
      have g1 : b.val ≠ 1 := fun k => g (by scalar_tac)
      split_ifs with g'
      · have g0 : b.val ≠ 0 := fun k => by simp at g'; exact g' (by scalar_tac)
        have : modpm b.val q = -1 := by unfold modpm at small ⊢; unfold q at *; split_ifs at small ⊢ <;> omega
        refine spec_bind (add_shifted_spec y x e _ he (by simp) hx (fun k hk => (hy k hk).2) room) fun z hz => ?_
        exact (spec_ok _).2 ⟨_, rfl, next z fun k hk => by rw [hz k hk, ec, this]; rfl⟩
      · have g0 : b.val = 0 := by simp at g'; scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, next y fun k hk => by rw [ec, g0]; simp [modpm]⟩
  · intro it it' y nx hy
    simp only [piece.shift_poly_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => (hy k hk).1⟩

theorem shift_spec (c : Poly) (x : alloc.vec.Vec Long) {r : Pair} (hc : Red c) (h1 : ∀ k, |chal c k| ≤ 1) (hx : IsVec x.val r)
    (hr : Small (2 ^ 30) r) : piece.shift c x ⦃ v => IsVec v.val (shift (chal c) r) ⦄ := by
  unfold piece.shift piece.shift_loop
  refine spec_bind zero_long_spec fun z hz => ?_
  have hl : (alloc.vec.Vec.len x).val = 11 := by simpa using hx.1
  refine spec_mono (fill_held (fun s : alloc.vec.Vec Long => s.val) (fun _ => True) id _ (fun l (u : Long) => ∀ k < 256,
    lv u k = ∑ e ∈ range 256, chal c (.ofNat 256 e) * turn (lv x.val[l]!) e k) _ z (hl.trans hz.1.symm) trivial ?_ ?_) ?_
  · intro l it it' s hi e ls _ same
    simp only [piece.shift_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_index x l (by rw [hx.1]; omega)) fun a ha => ?_
    step as ⟨b, back, hb, hback⟩
    rw [← getElem!_pos, same] at hb
    refine spec_bind (shift_poly_spec c a b hc h1 (fun j hj => ?_) fun j hj => ?_) fun u hu => ?_
    · rw [lv, ha, ← co_at _ _ hj, hx.2 _ (by omega)]; exact hr _
    · rw [lv, hb, ← co_at _ _ hj, hz.2 _ (by omega)]; unfold coef; split_ifs <;> rfl
    · exact (spec_ok _).2 ⟨back u, u, ha ▸ hu, by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [piece.shift_loop.body, e]
  · rintro _ ⟨v, rfl, -, l1, k1⟩
    refine ⟨l1.trans hl, fun p hp => ?_⟩
    rw [coef_shift _ _ hp]
    refine (k1 (p / 256) (by omega) (p % 256) (by omega)).trans ?_
    refine sum_congr rfl fun e he => ?_
    have := Finset.mem_range.1 he
    unfold turn
    split_ifs <;> rw [lv, ← co_at _ _ (by omega), hx.2 _ (by omega)]
end Refine.RimeWider.Check
