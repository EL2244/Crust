import Refine.Pingo.Proof.Draws.Centres
import Refine.PingoHelped.Proof.Dealt.Own.Rows
/-! # The centres of a nonce, on the rows for dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Far
open Refine.Pingo hiding up128 set_get
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
open Refine.Pingo.Dr
open Finset Sq

section
variable {s : shape.Shape} (X N : ℕ → Fin 256 → ℤ) (D : ℤ) (n0 : Slice Ints) (ls : s.rest.val.length = 11) (ln : n0.val.length = 11)
  (hX : ∀ j < 11, IntsAre (s.rest.val[j]!).val (X j)) (hN : ∀ j < 11, IntsAre (n0.val[j]!).val (N j))
  (bX : ∀ j t, |X j t| < 2 ^ 29 ∧ |X j t| ≤ 2 ^ 11 * D) (bN : ∀ j t, |N j t| < 2 ^ 21)
include bX bN in
theorem partSum_le' (a b : ℕ) (h : b ≤ a + 6) (t) : |partSum X N a b t| ≤ 6 * 2 ^ 40 * D := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => spin_le (adjoint_le fun t => (bX j t).2) (fun i => (bN j i).le) t).trans ?_)
  have := (abs_nonneg _).trans (bX 0 0).2
  rw [nsmul_eq_mul, Nat.card_Ico]
  have c : ((b - a : ℕ) : ℤ) ≤ 6 := by omega
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by linarith)
include ls ln hX hN bX bN in
theorem weighed_spec' (v : Std.Array I64 2#usize) (V : ℕ → ℤ) (hv : ∀ p < 2, (v.val[p]!).val = V p) (bV : ∀ p < 2, 3 * 2 ^ 22 ≤ V p ∧ V p ≤ 2 ^ 33)
    (hD : s.scale.val = D) (D0 : 1 ≤ D) (D1 : D ≤ 2 ^ 26) :
    nonce.centres_loop0 ⟨0#usize, 2#usize⟩ s v n0 ⟨Array.repeat 256#usize 0#i128⟩ ⦃ s' w => s' = s ∧ ∃ W, IntsAre w.val.val W ∧
      (∀ t, |W t| ≤ 2 ^ 116) ∧ W = fun t => partSum X N 0 5 t * 2 ^ 96 / (D * V 0) + partSum X N 5 11 t * 2 ^ 96 / (D * V 1) ⦄ := by
  let term (p : ℕ) (t) := partSum X N (5 * p) (5 + 6 * p) t * 2 ^ 96 / (D * V p)
  have dv (p) (hp : p < 2) : 3 * 2 ^ 22 * D ≤ D * V p ∧ D * V p ≤ 2 ^ 59 := by obtain ⟨a, b⟩ := bV p hp; constructor <;> nlinarith
  have bt (p) (hp : p < 2) (t) : |term p t| ≤ 2 ^ 115 := div_le (by have := dv p hp; omega) (by
    have := partSum_le' X N D bX bN (5 * p) (5 + 6 * p) (by omega) t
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
      (fun t => (partSum_le' X N D bX bN _ _ (by omega) t).trans (by linarith [(dv p hp).1])) w h (fun t => by
        rcases (by omega : p.val = 0 ∨ p.val = 1) with c | c <;> rw [c]
        · simp
        · rw [sum_range_one]; exact bt 0 (by omega) t) as ⟨w', hw'⟩
    exact ⟨_, rfl, rfl, by simpa only [sum_range_succ] using hw'⟩
  · rintro it it' ⟨s', w⟩ e ⟨rfl, h⟩
    simp only [nonce.centres_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, _, h, fun t => ?_, funext fun t => by simp [sum_range_succ, term]⟩
    have := (abs_add_le _ _).trans (add_le_add (bt 0 (by omega) t) (bt 1 (by omega) t))
    simpa [sum_range_succ] using this.trans (by norm_num)
end

theorem row_spec (n0 : Slice Ints) (j : Usize) (lj : j.val < n0.val.length) (N C : Fin 256 → ℤ) (hN : IntsAre (n0.val[j.val]!).val N)
    (bN : ∀ t, |N t| < 2 ^ 21) (x : wide.Divisor) (D : ℤ) (hd : Divides x D) (D0 : 2 ≤ D) (sums : Std.Array Quad 256#usize) (c : Fin 256 → ℕ → ℤ)
    (hc : ∀ a < 4, ∀ k : Fin 256, (cell sums k.val a).val = c k a ∧ |c k a| ≤ 2 ^ 63) (hC : ∀ k, C k = ∑ a ∈ range 4, c k a * 2 ^ (26 * a))
    (bC : ∀ k, |C k| < 2 ^ 126) (out : alloc.vec.Vec Longs) (lo : j.val < out.val.length) :
    nonce.centres_loop2_loop0 ⟨0#usize, 256#usize⟩ n0 x ⟨out⟩ ⟨sums⟩ j ⦃ r => r.val.val.length = out.val.length ∧
      (∀ i, i ≠ j.val → r.val.val[i]! = out.val[i]!) ∧ ∀ k : Fin 256, ((r.val.val[j.val]!).val[k.val]!).val = N k * 2 ^ 64 + C k / (D * 2 ^ 16) ⦄ := by
  unfold nonce.centres_loop2_loop0
  refine index_loop _ (fun n (r : Zero' (alloc.vec.Vec Longs)) => r.val.val.length = out.val.length ∧ (∀ i, i ≠ j.val → r.val.val[i]! = out.val[i]!) ∧
    ∀ k : Fin 256, k.val < n → ((r.val.val[j.val]!).val[k.val]!).val = N k * 2 ^ 64 + C k / (D * 2 ^ 16)) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, fun _ c => absurd c (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' ⟨z⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := by simpa using hi
    dsimp only at h1 h2 h3
    simp only [nonce.centres_loop2_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with gather_spec sums i hi (c ⟨i.val, hi⟩) (fun a ha => (hc a ha ⟨i.val, hi⟩).1) (fun a ha => (hc a ha ⟨i.val, hi⟩).2) (hC _ ▸ bC _) as ⟨s, hs⟩
    rw [← hC] at hs
    step as ⟨m, hm⟩
    rw [← getElem!_pos n0.val _ lj] at hm
    step with get_spec m i (by simpa using hi) as ⟨u, hu⟩
    have vu : u.val = N ⟨i.val, hi⟩ := by rw [hu, hm, ints_at hN _ hi, at_fin]
    have bu := abs_lt.1 (vu ▸ bN ⟨i.val, hi⟩)
    have bs := abs_lt.1 (hs ▸ bC ⟨i.val, hi⟩)
    step as ⟨u', hu'⟩
    have hu' : u'.val = u.val * 2 ^ 64 := by rw [hu', up128]; exact Glaze.Rotation.shl128 (k := 64) (by rw [abs_lt]; constructor <;> linarith)
    step as ⟨s', hs'⟩
    have hs' : s'.val = s.val / 2 ^ 16 := by rw [hs', Int.shiftRight_eq_div_pow]; rfl
    have b1 : |s'.val| ≤ 2 ^ 110 := hs' ▸ div_le (by norm_num) (by rw [abs_le]; constructor <;> linarith)
    step with divide_spec hd s' (b1.trans_lt (by norm_num)) as ⟨q, q', hq, _⟩
    have b2 : |q.val| ≤ 2 ^ 110 := hq ▸ div_le (by omega) (b1.trans (by linarith))
    rw [abs_le] at b2
    step as ⟨a1, back, ha1, hback⟩
    rw [← getElem!_pos z.val _ (by omega)] at ha1
    step with upd_spec a1 i _ (by simpa using hi) as ⟨a2, ha2⟩
    have g (n : ℕ) : (back a2).val[n]! = if n = j.val then a2 else z.val[n]! := by
      rw [hback, alloc.vec.Vec.set_val_eq]; split_ifs with c1
      · rw [c1, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
      · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c1)]
    refine ⟨_, rfl, by rw [hback]; simpa using h1, fun n hn => by rw [g, if_neg hn, h2 n hn], fun k hk => ?_⟩
    dsimp only
    rw [g, if_pos rfl, ha2, set_get _ _ _ _ (by simpa using hi), ha1]
    split_ifs with c1
    · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext c1
      rw [add128 _ _ (by rw [hu', abs_lt]; constructor <;> linarith), hu', hq, hs', vu, hs, Int.ediv_ediv_of_nonneg (by norm_num), mul_comm D]
    · exact h3 k (by omega)
  · rintro it it' z e ⟨h1, h2, h3⟩
    simp only [nonce.centres_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, fun k => h3 k (by simp)⟩

theorem variance_mem {d r} (hr : OnRow d r) (p : Bool) : 3 * 2 ^ 22 ≤ variance r p ∧ variance r p ≤ 2 ^ 33 := by
  have : ∀ r ∈ Far.rows, ∀ p, 3 * 2 ^ 22 ≤ variance r p ∧ variance r p ≤ 2 ^ 33 := by decide +kernel
  exact this r hr.2 p

theorem centres_spec (hw : Words64) {d r} (hr : OnRow d r) {s S} (hs : IsShape s r S) (v : Std.Array I64 2#usize)
    (hv : ints v.val = [variance r false, variance r true]) (g0 : Slice I128) (g) (hg : ints g0.val = (List.ofFn g).take 256)
    (bg : ∑ k : Fin 257, g k ^ 2 < 2 ^ 170) (n0 : Slice Ints) (ln : n0.length = 11) (hn : InRange r (joined n0.val))
    (bn : ∀ i, |joined n0.val i| < 2 ^ 21) : nonce.centres s v g0 n0 ⦃ c => c.val.length = 11 ∧
      joined c.val.val = centreBy r S g (joined n0.val) ∧ ∀ i, |joined c.val.val i| < 2 ^ 101 ⦄ := by
  obtain ⟨⟨hD, ls, hx, hi, hp⟩, ⟨⟨D0, D1⟩, bx', bi⟩, short⟩ := hs
  have bx (j t) : |S.x j t| < 2 ^ 29 ∧ |S.x j t| ≤ 2 ^ 11 * S.D := by have := bx' j t; split_ifs at this <;> constructor <;> omega
  have sh := short g _ bg hn
  generalize hn' : joined n0.val = n at sh bn
  let X (j : ℕ) := S.x (.ofNat 11 j)
  let N (j : ℕ) (e : Fin 256) := n (finProdFinEquiv (.ofNat 11 j, e))
  have fin (j : Fin 11) : Fin.ofNat 11 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  have hX : ∀ j < 11, IntsAre (s.rest.val[j]!).val (X j) := fun j hj => by simp only [X]; rw [fin ⟨j, hj⟩]; exact hx ⟨j, hj⟩
  have hN : ∀ j < 11, IntsAre (n0.val[j]!).val (N j) := fun j hj => ints_of (by simp) fun e => by
    have := e.2
    simp only [N, ← hn', joined, finProdFinEquiv_apply_val, Fin.ofNat]
    rw [show (e.val + 256 * (j % 11)) / 256 = j by omega, show (e.val + 256 * (j % 11)) % 256 = e.val by omega]
  have bg' (e : Fin 256) : |g e.castSucc| ≤ 2 ^ 85 := Glaze.Rotation.abs_of_sq (by norm_num)
    (((single_le_sum (fun _ _ => sq_nonneg _) (mem_univ e.castSucc)).trans bg.le).trans (by norm_num))
  have hg' : IntsAre g0.val fun e : Fin 256 => g e.castSucc := by
    rw [IntsAre, hg, List.ofFn_succ', List.concat_eq_append, List.take_left' (List.length_ofFn)]
  have v0 : ∀ p < 2, (v.val[p]!).val = variance r (decide (p = 1)) := fun p hp => by
    obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show v.val.length = 2 by simp)
    rw [e] at hv ⊢
    simp only [ints, List.map_cons, List.map_nil, List.cons.injEq] at hv
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp [hv.1, hv.2.1]
  unfold nonce.centres
  simp only [zeroize.Zeroizing.new, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, L_eq, K_eq]
  step with weighed_spec' X N S.D n0 ls ln hX hN (fun j t => bx _ t) (fun j t => bn _) v (fun p => variance r (decide (p = 1))) v0
    (fun p _ => variance_mem hr _) hD (by omega) (by omega) as ⟨s1, w, e1, W, hW, bW, eW⟩
  subst e1
  have eW : W = weighed r S n := eW.trans (funext fun t => by
    have one (p : Bool) (a c : ℕ) (h : ∀ j < 11, (decide (5 ≤ j) = p ↔ a ≤ j ∧ j < c)) (hc : c ≤ 11) : partSum X N a c t =
        ∑ j : Fin 11 with decide (5 ≤ j.val) = p, spin (adjoint (S.x j)) (fun e => n (finProdFinEquiv (j, e))) t := by
      refine (sum_bij' (fun j _ => j.val) (fun j hj => ⟨j, by rw [mem_Ico] at hj; omega⟩) ?_ ?_ ?_ ?_ ?_).symm
      · intro j hj; exact mem_Ico.2 ((h j j.2).1 (mem_filter.1 hj).2)
      · intro j hj; rw [mem_Ico] at hj; exact mem_filter.2 ⟨mem_univ _, (h j (by omega)).2 hj⟩
      · intro _ _; rfl
      · intro _ _; rfl
      · intro j _; simp only [X, N, fin]
    rw [weighed, Fintype.sum_bool, add_comm, one true 5 11 (by decide) le_rfl, one false 0 5 (by decide) (by omega)]; rfl)
  subst eW
  step with long_spec s1.inverse.to_slice g0 S.inv _ (by rw [to_slice_val]; exact hi) hg' (fun i => (bi i).1) (fun i => (bg' i).trans (by norm_num)) as ⟨head, l1, h1⟩
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  step with long_spec s1.phi.to_slice w.val.to_slice S.phi _ (by rw [to_slice_val]; exact hp) (by rw [to_slice_val]; exact hW) (fun i => (bi i).2) bW as ⟨tail, l2, h2⟩
  step with pulled_spec head tail _ _ l1 l2 (fun k w h => (h1 k w h).1) (fun k w h => (h2 k w h).1)
    (fun k => (spin_le (whole_le fun i => (bi i).1) bg' k).trans (by norm_num)) (pulled r S g n) (fun _ => rfl) (fun k => (sh k).1) as ⟨p, hp'⟩
  have vd : ((IScalar.hcast .U64 s1.scale).val : ℤ) = S.D := by
    rw [IScalar.hcast_val_eq, hD, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp)), Int.emod_eq_of_lt (by omega) (by simp; omega)]
  step with divisor_spec (IScalar.hcast .U64 s1.scale) (by omega) (by omega) as ⟨x, hx'⟩
  rw [vd] at hx'
  simp only [eleven, bind_tc_ok]
  have cl (a : Longs) : (core.clone.CloneArray 256#usize core.clone.CloneI128).clone a = ok a := by
    obtain ⟨a', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI128 a (fun _ _ => rfl))
    exact e.trans (h ▸ rfl)
  refine spec_bind (alloc.vec.from_elem_spec _ _ 11#usize (cl _)) fun o ⟨_, lo⟩ => ?_
  have lo : o.val.length = 11 := lo
  unfold nonce.centres_loop2
  refine index_loop _ (fun k (y : Zero' (alloc.vec.Vec Longs) × Zero' (Std.Array Quad 256#usize)) => y.1.val.val.length = 11 ∧ ∀ j < k, ∀ t : Fin 256,
    ((y.1.val.val[j]!).val[t.val]!).val = N j t * 2 ^ 64 + spin (X j) (pulled r S g n) t / (S.D * 2 ^ 16)) _ _ _ _ (by simp) ⟨lo, by simp⟩ ?_ ?_
  · rintro j it it' ⟨⟨z⟩, ⟨q⟩⟩ hj e ⟨l, h⟩
    have hj : j.val < 11 := hj
    obtain ⟨p⟩ := p
    simp only [nonce.centres_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    have ls' : j.val < s1.rest.val.length := by have : s1.rest.val.length = 11 := ls
                                                omega
    step as ⟨a, ha⟩
    rw [← getElem!_pos s1.rest.val _ ls'] at ha
    step with four_small_spec a p q (X j) (fun a i => quarter a (pulled r S g n i)) (ha ▸ hX j hj) hp' (fun i => (bx _ i).1)
      (fun a _ i => quarter_le a (sh i).1) as ⟨q', hq⟩
    step with row_spec n0 j (by scalar_tac) (N j) (spin (X j) (pulled r S g n)) (hN j hj) (fun t => bn _) x S.D hx' D0 q'
      (fun k a => spin (X j) (fun i => quarter a (pulled r S g n i)) k) (fun a ha k => hq a ha k) (spin_quarter _ _)
      (fun k => ((sh k).2 _).trans_lt (by omega)) z (by dsimp only at l; omega) as ⟨z', z1, z2, z3⟩
    refine ⟨_, rfl, z1.trans l, fun i hi t => ?_⟩
    by_cases c : i = j.val
    · rw [c]; exact z3 t
    · dsimp only; rw [z2 i c]; exact h i (by omega) t
  · rintro it it' ⟨z, q⟩ e ⟨l, h⟩
    simp only [nonce.centres_loop2.body, e, bind_tc_ok]
    have all : joined z.val.val = centreBy r S g n := funext fun i => by
      have := i.2
      have e1 : Fin.ofNat 11 (i.val / 256) = i.divNat := Fin.ext (by simp only [Fin.ofNat, Fin.coe_divNat]; omega)
      have := h (i.val / 256) (show _ < 11 by omega) i.modNat
      simp only [X, N, e1] at this
      rw [show finProdFinEquiv (i.divNat, i.modNat) = i from finProdFinEquiv.apply_symm_apply i] at this
      exact this
    refine (spec_ok _).2 ⟨_, rfl, l, all, fun i => ?_⟩
    have a1 := abs_lt.1 (bn i)
    have a2 : |spin (S.x i.divNat) (pulled r S g n) i.modNat / (S.D * 2 ^ 16)| ≤ 2 ^ 100 :=
      div_le (by omega) (((sh _).2 _).trans (by linarith))
    rw [all, centreBy, abs_lt]; rw [abs_le] at a2; constructor <;> linarith
end Dr

end Refine.PingoHelped.Far
