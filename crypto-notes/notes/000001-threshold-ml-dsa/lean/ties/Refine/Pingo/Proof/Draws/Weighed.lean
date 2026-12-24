import Refine.Pingo.Proof.Draws.Adjoint
import Refine.Pingo.Proof.Rows
/-! # The draw, weighed by the rest -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
open Finset Sq
abbrev Zero' := @zeroize.Zeroizing

theorem spin_le {x y : Fin 256 → ℤ} {A B : ℤ} (hx : ∀ i, |x i| ≤ A) (hy : ∀ i, |y i| ≤ B) (k) : |spin x y k| ≤ 256 * (A * B) := by
  rw [spin_ext]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (A * B) fun i _ => ?_).trans (by simp))
  rw [abs_mul]; exact mul_le_mul (hx _) (ext_le hy _) (abs_nonneg _) ((abs_nonneg _).trans (hx 0))
theorem div_le {a d c : ℤ} (hd : 0 < d) (h : |a| ≤ c * d) : |a / d| ≤ c := by
  rw [abs_le] at h ⊢
  exact ⟨(Int.le_ediv_iff_mul_le hd).2 (by linarith), Int.ediv_le_of_le_mul hd h.2⟩
theorem adjoint_le {x : Fin 256 → ℤ} {B : ℤ} (h : ∀ i, |x i| ≤ B) (i) : |adjoint x i| ≤ B := by
  unfold adjoint; split_ifs; exacts [h _, by rw [abs_neg]; exact h _]
theorem at_fin (x : Fin 256 → ℤ) (j : ℕ) (h : j < 256) : atN x j = x ⟨j, h⟩ := by rw [atN]; congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)
theorem adjoint_spec (c : Ints) {y} (hc : IntsAre c.val y) (hy : ∀ k, |y k| < 2 ^ 29) : glaze.ring.adjoint_int c ⦃ r => IntsAre r.val (adjoint y) ⦄ := by
  have hN : glaze.ring.N = 256#usize := by simp [glaze.ring.N]
  unfold glaze.ring.adjoint_int glaze.ring.adjoint_int_loop
  step with get_spec c 0#usize (by simp) as ⟨u, eu⟩
  step with upd_spec (Array.repeat 256#usize 0#i64) 0#usize u (by simp) as ⟨a, ea⟩
  rw [hN]
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = -atN y (256 - j)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' z h1 hi e _ _
    have h1 : 1 ≤ i.val := h1
    have hi : i.val < 256 := by simpa using hi
    simp only [glaze.ring.adjoint_int_loop.body, e, bind_tc_ok, hN]
    step as ⟨n, en, _⟩
    step with get_spec c n (by simp; omega) as ⟨w, ew⟩
    have vw : w.val = atN y (256 - i.val) := by rw [ew, ints_at hc _ (by omega), en]
    have : |w.val| < 2 ^ 29 := by rw [vw]; exact hy _
    rw [abs_lt] at this
    step as ⟨v, ev⟩
    step with upd_spec z i v (by simpa using hi) as ⟨t, et⟩
    exact ⟨v, by rw [ev, vw], by rw [et]⟩
  · intro it it' z e; simp [glaze.ring.adjoint_int_loop.body, e]
  · rintro r ⟨h1, h2⟩
    refine ints_of (by simp) fun m => ?_
    have := m.2
    unfold adjoint
    split
    · rename_i c0
      subst c0
      rw [h2 _ (.inl (by simp)), ea, set_get _ _ _ _ (by simp), if_pos (by simp), eu]; exact ints_at hc 0 (by omega)
    · rename_i c0
      have c0 : m.val ≠ 0 := fun h => c0 (Fin.ext h)
      rw [h1 _ (by simp; omega) (by simp), at_fin _ _ (by omega)]; congr 2
      exact Fin.ext (by rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)])
theorem L_eq : params.L = ok 5#usize := by simp [params.L, params.FORMAT, glaze.params.Format.l, glaze.params.Format.set, mldsa.params.Set.params]
theorem K_eq : params.K = ok 6#usize := by simp [params.K, params.FORMAT, glaze.params.Format.k, glaze.params.Format.set, mldsa.params.Set.params]

variable {s : shape.Shape} (X N : ℕ → Fin 256 → ℤ) (D : ℤ) (n0 : Slice Ints) (ls : s.rest.val.length = 11) (ln : n0.val.length = 11)
  (hX : ∀ j < 11, IntsAre (s.rest.val[j]!).val (X j)) (hN : ∀ j < 11, IntsAre (n0.val[j]!).val (N j))
  (bX : ∀ j t, |X j t| < 2 ^ 29 ∧ |X j t| ≤ 2 ^ 11 * D) (bN : ∀ j t, |N j t| < 2 ^ 21)
def partSum (a b : ℕ) (t : Fin 256) : ℤ := ∑ j ∈ Ico a b, spin (adjoint (X j)) (N j) t
include bX bN in
theorem partSum_le (a b : ℕ) (h : b ≤ a + 6) (t) : |partSum X N a b t| ≤ 6 * 2 ^ 58 ∧ |partSum X N a b t| ≤ 2 ^ 43 * D := by
  have one (A : ℤ) (hA : ∀ j t, |X j t| ≤ A) : |partSum X N a b t| ≤ 6 * (256 * (A * 2 ^ 21)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => spin_le (adjoint_le (hA j)) (fun i => (bN j i).le) t).trans ?_)
    have := (abs_nonneg _).trans (hA 0 0)
    rw [nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have := (abs_nonneg _).trans (bX 0 0).2
  exact ⟨(one _ fun j t => (bX j t).1.le).trans (by norm_num), (one _ fun j t => (bX j t).2).trans (by linarith)⟩
include ls ln hX hN bX bN in
theorem part_spec (a b : Usize) (hab : a.val ≤ b.val) (h6 : b.val ≤ a.val + 6) (hb : b.val ≤ 11) :
    nonce.centres_loop0_loop0 ⟨a, b⟩ s n0 ⟨Array.repeat 256#usize 0#i64⟩ ⦃ s' r => s' = s ∧ IntsAre r.val.val (partSum X N a b) ⦄ := by
  unfold nonce.centres_loop0_loop0
  refine index_loop _ (fun k (r : Zero' Ints) => a.val ≤ k ∧ IntsAre r.val.val (partSum X N a k)) _ _ _ _ hab
    ⟨le_rfl, ints_of (Array.repeat 256#usize 0#i64).property fun k => by rw [rep_get _ _ k.2, partSum, Ico_self]; rfl⟩ ?_ ?_
  · rintro j it it' ⟨z⟩ hj e ⟨ha, h⟩
    simp only [nonce.centres_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨x, hx⟩
    rw [← getElem!_pos s.rest.val _ (by omega)] at hx
    step with adjoint_spec x (hx ▸ hX j (by omega)) (fun k => (bX _ k).1) as ⟨y, hy⟩
    step as ⟨m, hm⟩
    rw [← getElem!_pos n0.val _ (by omega)] at hm
    step with add_small_spec y m z _ (N j) _ hy (hm ▸ hN j (by omega)) h (fun i => (adjoint_le (B := 2 ^ 29 - 1) (fun k => by have := (bX j k).1; omega) i).trans_lt (by norm_num))
      (fun i => (bN j i).le.trans (by norm_num)) (fun k => by
        have := (partSum_le X N D bX bN a (j + 1) (by omega) k).1
        rw [partSum, sum_Ico_succ_top ha] at this; exact this.trans_lt (by norm_num)) as ⟨r, hr⟩
    refine ⟨_, rfl, by omega, ?_⟩
    convert hr using 2
    rw [partSum, sum_Ico_succ_top ha, partSum]
  · rintro it it' z e ⟨-, h⟩
    simp only [nonce.centres_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

theorem divide_loop (sum : Ints) (σ w0 : Fin 256 → ℤ) (hs : IntsAre sum.val σ) (x : wide.Divisor) (d : ℤ) (hd : Divides x d) (d1 : d ≤ 2 ^ 59)
    (b1 : ∀ t, |σ t| ≤ 6 * 2 ^ 58) (b2 : ∀ t, |σ t| ≤ 2 ^ 19 * d) (w : Std.Array I128 256#usize) (hw : IntsAre w.val w0) (bw : ∀ t, |w0 t| ≤ 2 ^ 115) :
    nonce.centres_loop0_loop1 ⟨0#usize, 256#usize⟩ ⟨w⟩ ⟨sum⟩ x ⦃ r => IntsAre r.val.val fun t => w0 t + σ t * 2 ^ 96 / d ⦄ := by
  unfold nonce.centres_loop0_loop1
  have d0 : 0 < d := by have := hd.1; omega
  refine index_loop _ (fun k (r : Zero' (Std.Array I128 256#usize)) => ∀ i < 256,
    (r.val.val[i]!).val = atN w0 i + if i < k then atN σ i * 2 ^ 96 / d else 0) _ _ _ _ (by simp) (fun i hi => by simpa using ints_at hw i hi) ?_ ?_
  · rintro i it it' ⟨z⟩ hi e h
    have hi : i.val < 256 := by simpa using hi
    simp only [nonce.centres_loop0_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with get_spec sum i (by simpa using hi) as ⟨u, hu⟩
    have vu : u.val = atN σ i := by rw [hu, ints_at hs _ hi]
    have c1 : |u.val| ≤ 6 * 2 ^ 58 := vu ▸ b1 _
    have c2 : |u.val| ≤ 2 ^ 19 * d := vu ▸ b2 _
    step as ⟨v, hv⟩
    have bv : |u.val * 2 ^ 48| < 2 ^ 124 := by rw [abs_mul, abs_of_pos (a := (2 : ℤ) ^ 48) (by norm_num)]; linarith
    have hv : v.val = u.val * 2 ^ 48 := by rw [hv, up128]; exact Glaze.Rotation.shl128 (k := 48) (by linarith)
    step with divide_spec hd v (hv ▸ bv) as ⟨q, r, hq, hr⟩
    have bq : |q.val| ≤ 2 ^ 67 := hq ▸ div_le d0 (by rw [hv, abs_mul, abs_of_pos (a := (2 : ℤ) ^ 48) (by norm_num)]; linarith)
    have r0 : 0 ≤ r.val := hr ▸ Int.emod_nonneg _ d0.ne'
    have r1 : r.val < d := hr ▸ Int.emod_lt_of_pos _ d0
    step as ⟨q', hq'⟩
    have hq' : q'.val = q.val * 2 ^ 48 := by
      rw [hq']; exact Glaze.Rotation.shl128 (k := 48) (by rw [abs_mul, abs_of_pos (a := (2 : ℤ) ^ 48) (by norm_num)]; linarith)
    step as ⟨r', hr'⟩
    have hr' : r'.val = r.val * 2 ^ 48 := by rw [hr']; exact Glaze.Rotation.shl128 (k := 48) (by rw [abs_of_nonneg (by positivity)]; linarith)
    step with divide_spec hd r' (by rw [hr', abs_of_nonneg (by positivity)]; linarith) as ⟨p, p', hp, _⟩
    have whole : q'.val + p.val = u.val * 2 ^ 96 / d := by
      have : u.val * 2 ^ 96 = r.val * 2 ^ 48 + q.val * 2 ^ 48 * d := by
        have := Int.emod_add_mul_ediv v.val d; rw [← hq, ← hr, hv] at this; linear_combination -(2 ^ 48) * this
      rw [this, Int.add_mul_ediv_right _ _ d0.ne', hp, hr', hq', add_comm]
    have bz : |u.val * 2 ^ 96 / d| ≤ 2 ^ 115 := div_le d0 (by rw [abs_mul, abs_of_pos (a := (2 : ℤ) ^ 96) (by norm_num)]; linarith)
    rw [← whole, abs_le] at bz
    step as ⟨t, ht⟩
    step with get_spec z i (by simpa using hi) as ⟨o, ho⟩
    have vo : o.val = atN w0 i := by rw [ho, h _ hi]; simp
    have bo : |o.val| ≤ 2 ^ 115 := by rw [vo]; exact bw _
    rw [abs_le] at bo
    step as ⟨o', ho'⟩
    step with upd_spec z i o' (by simpa using hi) as ⟨z', hz'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [hz', set_get _ _ _ _ (by simpa using hi)]
    split_ifs with e1 e2 e2
    · rw [ho', ht, whole, vo, vu, e1]
    · omega
    · rw [h j hj, if_pos (by omega)]
    · rw [h j hj, if_neg (by omega)]
  · rintro it it' z e h
    simp only [nonce.centres_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ints_of (by simp) fun k => ?_⟩
    rw [h _ k.2, if_pos (by simp), at_fin _ _ k.2, at_fin _ _ k.2]

include ls ln hX hN bX bN in
theorem weighed_spec (v : Std.Array I64 2#usize) (V : ℕ → ℤ) (hv : ∀ p < 2, (v.val[p]!).val = V p) (bV : ∀ p < 2, 2 ^ 24 ≤ V p ∧ V p ≤ 2 ^ 33)
    (hD : s.scale.val = D) (D0 : 1 ≤ D) (D1 : D ≤ 2 ^ 26) :
    nonce.centres_loop0 ⟨0#usize, 2#usize⟩ s v n0 ⟨Array.repeat 256#usize 0#i128⟩ ⦃ s' w => s' = s ∧ ∃ W, IntsAre w.val.val W ∧
      (∀ t, |W t| ≤ 2 ^ 116) ∧ W = fun t => partSum X N 0 5 t * 2 ^ 96 / (D * V 0) + partSum X N 5 11 t * 2 ^ 96 / (D * V 1) ⦄ := by
  let term (p : ℕ) (t) := partSum X N (5 * p) (5 + 6 * p) t * 2 ^ 96 / (D * V p)
  have dv (p) (hp : p < 2) : 2 ^ 24 * D ≤ D * V p ∧ D * V p ≤ 2 ^ 59 := by obtain ⟨a, b⟩ := bV p hp; constructor <;> nlinarith
  have bt (p) (hp : p < 2) (t) : |term p t| ≤ 2 ^ 115 := div_le (by have := dv p hp; omega) (by
    have := (partSum_le X N D bX bN (5 * p) (5 + 6 * p) (by omega) t).2
    rw [abs_mul, abs_of_pos (a := (2 : ℤ) ^ 96) (by norm_num)]; linarith [(dv p hp).1])
  unfold nonce.centres_loop0
  refine index_loop _ (fun k (x : shape.Shape × Zero' (Std.Array I128 256#usize)) => x.1 = s ∧ IntsAre x.2.val.val fun t => ∑ p ∈ range k, term p t)
    _ _ _ _ (by simp) ⟨rfl, ints_of (Array.repeat 256#usize 0#i128).property fun k => by rw [rep_get _ _ k.2]; rfl⟩ ?_ ?_
  · rintro p it it' ⟨s', ⟨w⟩⟩ hp e ⟨rfl, h⟩
    have hp : p.val < 2 := by simpa using hp
    simp only [nonce.centres_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.new, L_eq, K_eq]
    refine spec_bind (Pₘ := fun r => r.1.val = 5 * p.val ∧ r.2.val = 5 + 6 * p.val) ?_ ?_
    · split
      · simp only [spec_ok]; constructor <;> scalar_tac
      · step as ⟨i, hi⟩; constructor <;> scalar_tac
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    dsimp only at ha hb ⊢
    step with part_spec X N D n0 ls ln hX hN bX bN a b (by omega) (by omega) (by omega) as ⟨s1, m, hs', hm⟩
    obtain ⟨m⟩ := m
    subst hs'
    step with get_spec v p (by simpa using hp) as ⟨u, hu⟩
    have vu : u.val = V p := by rw [hu, hv _ hp]
    obtain ⟨d0, d1⟩ := dv p hp
    have dd : s1.scale.val * u.val = D * V p := by rw [hD, vu]
    generalize D * V p = d' at d0 d1 dd
    step as ⟨d, hd⟩
    have hd : d.val = d' := hd.trans dd
    have vd : ((IScalar.hcast .U64 d).val : ℤ) = d' := by
      rw [IScalar.hcast_val_eq, hd, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp)), Int.emod_eq_of_lt (by omega) (by simp; omega)]
    step with divisor_spec (IScalar.hcast .U64 d) (by omega) (by omega) as ⟨x, hx⟩
    replace vd := vd.trans (dd.symm.trans (by rw [hD, vu]))
    rw [vd] at hx
    rw [ha, hb] at hm
    step with divide_loop m _ _ hm x _ hx (dv p hp).2 (fun t => (partSum_le X N D bX bN _ _ (by omega) t).1)
      (fun t => (partSum_le X N D bX bN _ _ (by omega) t).2.trans (by linarith [(dv p hp).1])) w h (fun t => by
        rcases (by omega : p.val = 0 ∨ p.val = 1) with c | c <;> rw [c]
        · simp
        · rw [sum_range_one]; exact bt 0 (by omega) t) as ⟨w', hw'⟩
    exact ⟨_, rfl, rfl, by simpa only [sum_range_succ] using hw'⟩
  · rintro it it' ⟨s', w⟩ e ⟨rfl, h⟩
    simp only [nonce.centres_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, _, h, fun t => ?_, funext fun t => by simp [sum_range_succ, term]⟩
    have := (abs_add_le _ _).trans (add_le_add (bt 0 (by omega) t) (bt 1 (by omega) t))
    simpa [sum_range_succ] using this.trans (by norm_num)
end Dr

end Refine.Pingo
