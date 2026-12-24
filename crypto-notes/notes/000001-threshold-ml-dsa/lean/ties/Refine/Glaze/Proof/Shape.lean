import Refine.Glaze.Statement.GameShape
import Refine.Glaze.Proof.Shape.Load
import Refine.Glaze.Proof.Listed.Taken
import Refine.Glaze.Proof.KeyCheck.Rows
import Refine.Glaze.Proof.Game.Sharp
import Refine.Glaze.Proof.Game.Programs
/-! # key::shape -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (par set_get read_spec)
open _root_.Glaze _root_.Glaze.Proof _root_.Glaze.Game.Fixed.Newton
open _root_.Glaze.Game (Starts)
open _root_.Glaze.Game.Spec (wide less inverted rooted nearest)
open Nonce (Wide wideOf fraction restOf fits128 shl_spec get_fin)
/-- The two calls return, and give these values. -/
def Answers [glaze.Ext] (reciprocal root : Start) : Prop := ∀ a,
  key.start_reciprocal a ⦃ r => ((wideOf r)[·]) = reciprocal ((wideOf a)[·]) ⦄ ∧ key.start_root a ⦃ r => ((wideOf r)[·]) = root ((wideOf a)[·]) ⦄
theorem serve (h : Glaze.Start.Sharp) : StartsServe := fun a n j =>
  ⟨(h a).1 (fun j => ⟨(n j).1, (n j).2.1⟩) j, (h a).2 (fun j => ⟨le_trans (by norm_num) (n j).1, (n j).2.1⟩) j⟩
namespace Steps

theorem vars_spec (d : params.Derived) (h : ∀ v ∈ pairs [d.var1, d.var2, d.var0], |v.1| < 2 ^ 50 ∧ |v.2| < 2 ^ 50) :
    ∃ a w y, key.draw_variances d = ok a ∧ key.three_variances d = ok w ∧ Array.index_usize w 1#usize = ok y ∧
      pairs (a.val ++ [y]) = (pairs [d.var1, d.var2, d.var0]).map fun v => (v.1 - 16 ^ 2 * v.2, v.2) := by
  have h1 := h (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have h2 := h (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  have h0 := h (d.var0.1.val, d.var0.2.val) (by simp [pairs])
  simp only [abs_lt] at h1 h2 h0
  have two : key.draw_variances d ⦃ a => pairs a.val = (pairs [d.var1, d.var2]).map fun v => (v.1 - 16 ^ 2 * v.2, v.2) ⦄ := by
    unfold key.draw_variances
    generalize d.var1 = u at *
    generalize d.var2 = v at *
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    dsimp only at h1 h2
    step as ⟨r, er⟩
    have er' : r.val = 256 := by simpa using er
    step as ⟨a, ea⟩
    rw [er'] at ea
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    rw [er'] at ec
    step as ⟨d, ed⟩
    simp [pairs, eb, ed, ea, ec]
  obtain ⟨a, ea, ha⟩ := spec_imp_exists two
  have three : key.three_variances d ⦃ w => (w.val[1]!).1.val = d.var0.1.val - 16 ^ 2 * d.var0.2.val ∧ (w.val[1]!).2 = d.var0.2 ⦄ := by
    unfold key.three_variances
    rw [ea, bind_tc_ok]
    generalize d.var0 = u at *
    obtain ⟨u1, u2⟩ := u
    dsimp only at h0
    step as ⟨p, ep⟩
    step as ⟨r, er⟩
    have er' : r.val = 256 := by simpa using er
    step as ⟨x, e1⟩
    rw [er'] at e1
    step as ⟨b, e2⟩
    step as ⟨p1, ep1⟩
    simp [e2, e1]
  obtain ⟨w, ew, w1, w2⟩ := spec_imp_exists three
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (read_spec w 1#usize (by simp))
  refine ⟨a, w, y, ea, ew, ey, ?_⟩
  have : y = w.val[1]! := hy
  simp only [pairs, List.map_append, List.map_cons, List.map_nil] at ha ⊢
  rw [ha, this, w1, w2]; rfl

theorem kappa_loop (i : I128) (κ : Ints) (hi : |i.val| ≤ 2 ^ 109) (h : KeyCheck.K1 (ip κ)) :
    key.shape_loop0 ⟨0#usize, ring.N⟩ i κ (Array.repeat 256#usize 0#i128) ⦃ r =>
      fn r = fun e => nearest ((ip κ)[e] * 2 ^ 40 * i.val) 70 ⦄ := by
  have hN := N_val
  unfold key.shape_loop0
  refine spec_mono (fill_loop _ (fun j (v : I128) => v.val = rounded ((κ.val[j]!).val * 2 ^ 40 * i.val) 70) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
    fun r hr => fn_ext fun t => ?_
  · intro j it it' y _ hj e _ _
    have hj : j.val < 256 := hN ▸ hj
    have e1 : params.INVERSE_BITS.val = 126 := by simp [params.INVERSE_BITS]
    have e2 : ring.WIDE.val = 96 := by simp [ring.WIDE]
    have b := h.le j hj
    simp only [key.shape_loop0.body, e, lift, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨s, es⟩
    have es : s.val = 70 := by rw [es, ea, e1, e2]
    step with read_spec κ j (by simpa using hj) as ⟨x, ex⟩
    rw [← ex] at b ⊢
    have b' := abs_le.1 b
    step as ⟨z, ez⟩
    have ez : z.val = x.val * 2 ^ 40 := by
      rw [ez, KeyCheck.wide, Int.shiftLeft_eq, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]
      exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    have n := abs_le.1 (rounded_near (z.val * i.val) 70 (by norm_num))
    have m : |z.val * i.val| ≤ 2 ^ 55 * 2 ^ 109 := by
      rw [abs_mul]; exact mul_le_mul (by rw [ez, abs_le]; omega) hi (abs_nonneg _) (by norm_num)
    have m := abs_le.1 m
    step with mul_shift_spec z i s (by omega) (by omega) (by rw [es, abs_lt]; omega) as ⟨v, ev⟩
    step as ⟨y', ey⟩
    exact ⟨v, by rw [ev, es, ez], by rw [ey]⟩
  · intro it it' y e; simp [key.shape_loop0.body, e]
  · rw [hr.1 t (by simp) (by simp [hN]), get_fin, ip_get! _ _ t.isLt]; rfl
theorem neg_loop (b : Wide) (h : ∀ t, |fn b t| ≤ 2 ^ 30 * 2 ^ 96) :
    key.shape_loop2 ⟨0#usize, ring.N⟩ b ⦃ r => ∀ t, fn r t = -fn b t ⦄ := by
  have hN := N_val
  unfold key.shape_loop2
  refine spec_mono (fill_loop _ (fun j (v : I128) => v.val = -(b.val[j]!).val) _ _ _ (by simp) (by simp [hN]) ?_ ?_) fun r hr t => ?_
  · intro j it it' y _ hj e _ same
    have hj : j.val < 256 := hN ▸ hj
    simp only [key.shape_loop2.body, e, bind_tc_ok]
    step with read_spec y j (by simpa using hj) as ⟨x, ex⟩
    rw [ex, same _ (.inr le_rfl)]
    step with neg_ok b h le_rfl j hj as ⟨v, ev⟩
    step as ⟨y', ey⟩
    exact ⟨v, ev, by rw [ey]⟩
  · intro it it' y e; simp [key.shape_loop2.body, e]
  · rw [fn_val, fn_val, hr.1 t (by simp) (by simp [hN])]
theorem scale_loop (a p : Wide) (c : I128) (hc : |c.val| ≤ 2 ^ 96) (ha : ∀ t, |fn a t| ≤ 2 ^ 30 * 2 ^ 96) (hp : ∀ t, |fn p t| ≤ 2 ^ 30 * 2 ^ 96) :
    key.shape_loop5 ⟨0#usize, ring.N⟩ a p c ⦃ x y => (fn x = fun t => nearest (fn a t * c.val) 96) ∧ fn y = fun t => nearest (fn p t * c.val) 96 ⦄ := by
  have hN := N_val
  have e2 : ring.WIDE.val = 96 := by simp [ring.WIDE]
  have one (u : I128) (hu : |u.val| ≤ 2 ^ 30 * 2 ^ 96) : fixed.mul_shift u c ring.WIDE ⦃ v => v.val = nearest (u.val * c.val) 96 ⦄ := by
    have n := abs_le.1 (rounded_near (u.val * c.val) 96 (by norm_num))
    have m : |u.val * c.val| ≤ 2 ^ 30 * 2 ^ 96 * 2 ^ 96 := by rw [abs_mul]; exact mul_le_mul hu hc (abs_nonneg _) (by norm_num)
    have m := abs_le.1 m
    exact spec_mono (mul_shift_spec u c _ (by omega) (by omega) (by rw [e2, abs_lt]; omega)) fun v e => by rw [e, e2]; rfl
  unfold key.shape_loop5
  refine index_loop _ (fun k (s : Wide × Wide) => ∀ t : Fin 256, fn s.1 t = (if t.val < k then nearest (fn a t * c.val) 96 else fn a t) ∧
    fn s.2 t = if t.val < k then nearest (fn p t * c.val) 96 else fn p t) _ _ _ _ (by simp) (fun t => by simp) ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e hs
    have hj : j.val < 256 := hN ▸ hj
    have at' := hs ⟨j, hj⟩
    simp only [lt_irrefl, if_false, fn_val] at at'
    simp only [key.shape_loop5.body, e, bind_tc_ok]
    step with read_spec x j (by simpa using hj) as ⟨u, eu⟩
    step with one u (by rw [eu, at'.1]; exact fn_val a ⟨j, hj⟩ ▸ ha ⟨j, hj⟩) as ⟨u', eu'⟩
    step as ⟨x', ex⟩
    step with read_spec y j (by simpa using hj) as ⟨v, ev⟩
    step with one v (by rw [ev, at'.2]; exact fn_val p ⟨j, hj⟩ ▸ hp ⟨j, hj⟩) as ⟨v', ev'⟩
    step as ⟨y', ey⟩
    refine ⟨_, rfl, fun t => ?_⟩
    have := hs t
    simp only [fn_val] at this ⊢
    rw [ex, ey, set_get x j u' t (by simpa using hj), set_get y j v' t (by simpa using hj)]
    by_cases c : t.val = j.val
    · simp only [c, if_true, Nat.lt_succ_self, eu', ev', eu, ev, at'.1, at'.2, and_self]
    · rw [if_neg c, if_neg c, this.1, this.2]
      have : t.val < j.val + 1 ↔ t.val < j.val := by omega
      simp only [this, and_self]
  · rintro it it' ⟨x, y⟩ e hs
    simp only [key.shape_loop5.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, funext fun t => (hs t).1.trans (if_pos (by simp [hN])), funext fun t => (hs t).2.trans (if_pos (by simp [hN]))⟩

theorem kappa_near' {κ : R} {I : ℤ} {S : ℝ} (h : KeyCheck.K1 κ) (hS : |I - 2 ^ 126 / S| ≤ 2) (j : Fin 256) :
    ‖at96 (fun e => nearest (κ[e] * 2 ^ 40 * I) 70) j - value (Nonce.real κ S) j‖ ≤ 2⁻¹ ^ 88 := by
  refine (at96_near (b := 1) (fun t => ?_) j).trans (by norm_num)
  have c : |((κ[t] : ℤ) : ℝ)| ≤ 29524 := by
    by_cases z : t = 0
    · subst z; exact_mod_cast h.1
    · exact_mod_cast (h.2 t z).trans (by norm_num)
  have m : |((κ[t] : ℤ) : ℝ) * (I - 2 ^ 126 / S)| ≤ 29524 * 2 := by rw [abs_mul]; exact mul_le_mul c hS (abs_nonneg _) (by norm_num)
  have m := abs_le.1 m
  have n := abs_le.1 (Glaze.Game.Fixed.Centre.nearest_near (κ[t] * 2 ^ 40 * I) 69)
  rw [show 69 + 1 = 70 from rfl, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at n
  rw [Nonce.real, div_eq_mul_inv]
  rw [div_eq_mul_inv _ S] at m
  exact abs_le.2 ⟨by linarith [m.1, n.1], by linarith [m.2, n.2]⟩
theorem kappa_le {κ : R} {S : ℝ} (h : KeyCheck.K1 κ) (hS : 2 ^ 18 ≤ S) (j : Fin 256) : ‖value (Nonce.real κ S) j‖ ≤ 1 := by
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_pow, norm_root, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, Nonce.real, abs_div, abs_of_pos S0]
  rw [← sum_div, div_le_one S0, ← add_sum_erase _ _ (mem_univ 0)]
  have a : |((κ[(0 : Fin 256)] : ℤ) : ℝ)| ≤ 29524 := by exact_mod_cast h.1
  have b := sum_le_card_nsmul (univ.erase (0 : Fin 256)) (fun t => |((κ[t] : ℤ) : ℝ)|) 364 fun t ht => by
    exact_mod_cast h.2 t (ne_of_mem_erase ht)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at b
  exact (add_le_add a b).trans (le_trans (by norm_num) hS)
theorem inverted_loop {reciprocal : Start} {a x : Wide} (e : fn x = reciprocal (fn a)) (h1 : Bd (fn a) 3)
    (h2 : Bd (reciprocal (fn a)) (2 ^ 11)) (h3 : Bd (wide (reciprocal (fn a)) (less 2 (wide (fn a) (reciprocal (fn a))))) (2 ^ 11)) :
    key.shape_loop1 ⟨0#i32, 2#i32⟩ a x ⦃ r => fn r = inverted (fn a) (reciprocal (fn a)) ⦄ := by
  rw [← e] at h2 h3 ⊢
  exact twice (ring.inverse_step_wide a) _ (fun _ _ _ _ e => by simp only [key.shape_loop1.body, e, bind_tc_ok]; rfl)
    (fun _ _ _ e => by simp only [key.shape_loop1.body, e, bind_tc_ok]; rfl) x (inverse_step a x h1 h2) fun z ez =>
    spec_mono (inverse_step a z h1 (by rw [ez]; exact h3)) fun r er => by rw [er, ez]; rfl
theorem rooted_loop {root : Start} {b z0 : Wide} (e : fn z0 = root (fn b)) (r1 : Bd (fn b) 2) (r2 : Bd (root (fn b)) 9)
    (r3 : Bd (half (fn b) (root (fn b))) 9) :
    key.shape_loop3 ⟨0#i32, 2#i32⟩ b z0 ⦃ r => fn r = rooted (fn b) (root (fn b)) ⦄ := by
  rw [← e] at r2 r3 ⊢
  exact twice (ring.inverse_sqrt_step_wide b) _ (fun _ _ _ _ e => by simp only [key.shape_loop3.body, e, bind_tc_ok]; rfl)
    (fun _ _ _ e => by simp only [key.shape_loop3.body, e, bind_tc_ok]; rfl) z0 (root_step b z0 r1 r2) fun z ez =>
      spec_mono (root_step b z r1 (by rw [ez]; exact r3)) fun r er => by rw [er, ez]; rfl

theorem code [glaze.Ext] {reciprocal root row d κ a w y L G K k ld} {rest : key.Rest} {n : ℕ} (ans : Answers reciprocal root)
    (ea : key.draw_variances d = ok a) (ew : key.three_variances d = ok w) (ey : Array.index_usize w 1#usize = ok y)
    (eL : params.Format.l d.format = ok L) (en : rest.scale.val = n) (s1 : 1 ≤ n) (s2 : n ≤ 2 ^ 12)
    (hG : ∀ c : I128, c.val = rest.scale.val ^ 2 → key.weigh_rest L rest.x.deref rest.x.deref a y c ⦃ r => fn r = G ⦄)
    (hK : key.shape_loop0 ⟨0#usize, ring.N⟩ d.inverse_scale κ (Array.repeat 256#usize 0#i128) ⦃ r => fn r = K ⦄)
    (C : Chain reciprocal root G K k ld) : key.shape row d rest κ ⦃ T => ∃ x φ,
      T = ⟨rest, κ, x, φ, a, y, row.number, (d.m0, d.b), L⟩ ∧ (fn x, fn φ) = newton reciprocal root G K n ⦄ := by
  obtain ⟨⟨f1, f2, f3⟩, ⟨i1, -⟩, g1, ⟨⟨r1, r2, r3, r4⟩, ⟨u1, u2, u3⟩, u4, -⟩, -⟩ := C
  unfold key.shape newton
  simp only [ea, ew, ey, eL, lift, bind_tc_ok]
  have sc := KeyCheck.wide rest.scale
  generalize IScalar.cast IScalarTy.I128 rest.scale = c at sc
  have := fits128 (x := c.val * c.val) (by rw [sc, en, abs_lt]; constructor <;> nlinarith)
  step as ⟨c2, ec⟩
  refine spec_bind (hG c2 (by rw [ec, sc, pow_two])) fun g eg => ?_
  step with shl_wide 1#i128 (by decide) as ⟨one, eo⟩
  refine spec_bind hK fun kr ek => ?_
  subst eg ek
  refine spec_bind (ans kr).1 fun x0 e0 => ?_
  refine spec_bind (inverted_loop e0 f1 f2 f3) fun x ex => ?_
  rw [← ex] at i1 r1 r2 r3 r4 u1 u2 u3 u4 ⊢
  refine spec_bind (mulw x x i1 i1 (by norm_num)) fun sq' es => ?_
  have q1 := i1.wide i1
  rw [← es] at q1 r1 r2 r3 r4 u1 u2 u3 u4 ⊢
  refine spec_bind (mulw g sq' g1 q1 (by norm_num)) fun b eb => ?_
  have q2 := (g1.wide q1).int (c := 2 ^ 30) (by norm_num)
  rw [← eb] at q2 r1 r2 r3 r4 u1 u2 u3 u4 ⊢
  refine spec_bind (neg_loop b q2) fun b' eb' => ?_
  rw [← bind_assoc, ← bind_assoc]
  refine spec_bind (Pₘ := fun r => fn r = less 1 (fn b)) (by rw [bind_assoc]; exact lifted b' (fn b) 1 (by norm_num) one eo eb' (q2 0))
    fun bb ebb => ?_
  rw [← ebb] at r1 r2 r3 r4 u1 u2 u3 u4 ⊢
  refine spec_bind (ans bb).2 fun z0 ez0 => ?_
  refine spec_bind (rooted_loop ez0 r1 r2 r3) fun z ez => ?_
  rw [← ez] at r4 u1 u2 u3 u4 ⊢
  refine spec_bind (mulw bb z r1 r4 (by norm_num)) fun o eo' => ?_
  have q3 := (r1.wide r4).int (c := 2 ^ 30) (by norm_num)
  rw [← eo'] at q3 u1 u2 u3 u4 ⊢
  rw [← bind_assoc, ← bind_assoc]
  refine spec_bind (Pₘ := fun r => fn r = less 1 (-fn o)) (by
    rw [bind_assoc]; exact lifted o (-fn o) 1 (by norm_num) one eo (fun t => by rw [Pi.neg_apply, neg_neg]) (by rw [Pi.neg_apply, abs_neg]; exact q3 0)) fun os eos => ?_
  rw [← eos] at u1 u2 u3 u4 ⊢
  refine spec_bind (ans os).1 fun y0 ey0 => ?_
  rw [show @key.shape_loop4 = key.shape_loop1 from rfl]
  refine spec_bind (inverted_loop ey0 u1 u2 u3) fun u eu => ?_
  rw [← eu] at u4 ⊢
  refine spec_bind (mulw sq' u q1 u4 (by norm_num)) fun φ eφ => ?_
  have q4 := (q1.wide u4).int (c := 2 ^ 30) (by norm_num)
  rw [← eφ] at q4 ⊢
  split
  · rename_i ne
    have ne : n ≠ 1 := fun z => by simp [IScalar.eq_equiv, sc, en, z] at ne
    step with shl_wide 1#i128 (by decide) as ⟨one', eo⟩
    step as ⟨rc, erc⟩
    have erc : rc.val = 2 ^ 96 / n := by
      rw [erc, eo, sc, en, Int.tdiv_eq_ediv_of_nonneg (by decide)]; rfl
    step with scale_loop x φ rc (by
      rw [erc, abs_of_nonneg (by positivity)]; exact Int.ediv_le_self _ (by positivity)) (i1.int (by norm_num)) q4 as ⟨x', φ', h1, h2⟩
    exact ⟨x', φ', rfl, by simp only [h1, h2, erc, if_neg ne, and_self]⟩
  · rename_i e
    have e : n = 1 := by simp [IScalar.eq_equiv, sc, en] at e; omega
    refine (spec_ok _).2 ⟨x, φ, rfl, ?_⟩
    simp only [e, if_true, and_self]
end Steps
open Steps

theorem shapes_of [glaze.Ext] (reciprocal root row d rest κ M) (_ : Words64) (ans : Answers reciprocal root) (st : Starts reciprocal root)
    (P : Passed row d rest κ M) : key.shape row d rest κ ⦃ T => Keeps reciprocal root row d rest κ T ∧
      Nonce.KeyIn (par (setOf d.format)).l (par (setOf d.format)).k (restOf T) ∧ Newton M (restOf T) ⦄ := by
  obtain ⟨⟨D, S⟩, ⟨len, s1, s2⟩, k1, ⟨eκ, eB, rd⟩, rng, hω, τ, A, D₀, tau, A0, pass⟩ := P
  have v1 := S.draw.2 (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have v2 := S.draw.2 (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  obtain ⟨fp, w1, w2, w3, w4, -⟩ := S.wide
  have vs := D.variances
  have vw := D.wide
  have sg := S.signers
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at vs vw
  dsimp only at v1 v2
  obtain ⟨a, w, y, ea, ew, ey, ev⟩ := vars_spec d fun v hv => by
    simp only [pairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [abs_lt] <;> omega
  obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  have ev' := ev
  simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at ev'
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := ev'
  obtain ⟨L, eL, hL⟩ := spec_imp_exists (format_l_spec d.format)
  let l := (par (setOf d.format)).l
  let k := (par (setOf d.format)).k
  let t (u v : R) : Nonce.Rest := ⟨rest.x.val.map ip, rest.scale.val, u, v, fraction a.val[0]!, fraction a.val[1]!, fraction y⟩
  have kl : l + k ≤ 15 ∧ 1 ≤ k := by simp only [l, k]; cases d.format <;> decide
  have B : M.len ≤ 0.171 := by
    have b : (row.b.val : ℝ) ≤ 1709 := by
      have := D.scale.1; have := S.scaled.2.2
      unfold multiplier at *
      exact_mod_cast (by omega : row.b.val ≤ 1709)
    rw [eB]; linarith [(abs_le.1 S.length).2]
  have ln (j) : 0 ≤ M.load j := sum_nonneg fun _ _ => by positivity
  have seen (u v) : Seen (l := l) (k := k) (t u v) M := by
    refine ⟨⟨by simpa [t] using len, kl⟩, ⟨s1, s2⟩, fun v hv => ?_, fun j => ⟨?_, ?_⟩, ?_⟩
    · simp only [t, ap, fraction, List.mem_cons, List.not_mem_nil, or_false, List.getElem!_cons_zero, List.getElem!_cons_succ] at hv
      rcases hv with rfl | rfl | rfl <;> dsimp only <;> omega
    · rw [(rd j).1]; simp only [t]; rw [Nonce.map_ip _ _ (j.isLt.trans_eq len.symm)]
    · have cast (x : ℤ) (h : 0 < x) : ((x.toNat : ℕ) : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg h.le
      rw [(rd j).2]
      simp only [t, ap, fraction, Nonce.Rest.var, List.getElem!_cons_zero, List.getElem!_cons_succ]
      split_ifs <;> rw [cast _ (by omega), cast _ (by omega)] <;> simp only [a1, a2, b1, b2, c1, c2] <;> push_cast <;> norm_num
    · have m0 := avg_nonneg ln
      have := pass.2.2.2.2
      have b2 : M.len ^ 2 ≤ 0.171 ^ 2 := pow_le_pow_left₀ rng.2.2.2 B 2
      have sd0 : 0 ≤ A * sd M.load := mul_nonneg A0 (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg D₀, mul_le_mul_of_nonneg_right tau m0]
  let kk := fun j => (value M.kappa j).re
  have real (j) : value M.kappa j = kk j := (Complex.conj_eq_iff_re.1 (conj_value pass.1 j)).symm
  have ky (j) : 2⁻¹ ^ 10 ≤ kk j ∧ kk j ≤ 1 ∧ 0 ≤ M.load j ∧ 0.128 ^ 2 ≤ 1 - M.load j / kk j ^ 2 := by
    have kp : 0 < kk j := lt_of_lt_of_le (by positivity) (pass.2.1 j)
    have := (div_le_iff₀' (pow_pos kp 2)).2 ((div_le_iff₀ (sub_pos.2 rng.2.2.1)).1 (pass.2.2.1 j))
    exact ⟨pass.2.1 j, (Complex.re_le_norm _).trans (by rw [eκ]; exact kappa_le k1 S.scale.1 j), ln j, by linarith⟩
  have C := chain st ky (fun j => by rw [← real j, eκ]; exact kappa_near' k1 S.scale.2.1 j) (seen default default).gamma
  have hI : |d.inverse_scale.val| ≤ 2 ^ 109 := by
    have a := abs_le.1 S.scale.2.1
    have b : 2 ^ 126 / realScale d ≤ 2 ^ 126 / 2 ^ 18 := div_le_div_of_nonneg_left (by positivity) (by positivity) S.scale.1
    have c : 0 ≤ 2 ^ 126 / realScale d := div_nonneg (by positivity) (le_trans (by positivity) S.scale.1)
    have : |(d.inverse_scale.val : ℝ)| ≤ 2 ^ 109 := abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩
    exact_mod_cast this
  obtain ⟨n, en⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ rest.scale.val by omega)
  refine spec_mono (code ans ea ew ey eL en (by omega) (by omega) (fun c hc => spec_mono (Nonce.weigh_rest_any L rest.x.deref rest.x.deref a y c hL
    (by simp [t]) (by simp [t]) hc rfl rfl rfl (seen default default).weighs) fun r e => congrArg (fun z : R => (z[·] : Fin 256 → ℤ)) e)
    (kappa_loop d.inverse_scale κ hI k1) C) ?_
  rintro T ⟨x', φ', eT, h⟩
  subst eT
  set T : key.Tested := ⟨rest, κ, x', φ', a, y, row.number, (d.m0, d.b), L⟩
  have m2 (j) : kk j ^ 2 * (1 + √(1 - M.load j / kk j ^ 2)) ≤ 2 := (mul_le_mul (pow_le_one₀ (le_trans (by positivity) (ky j).1) (ky j).2.1)
    (add_le_add le_rfl (Real.sqrt_le_one.2 (sub_le_self _ (div_nonneg (ln j) (sq_nonneg _))))) (by positivity) zero_le_one).trans (by norm_num)
  have near : Newton M (restOf T) := fun j => by
    change ‖_ * value (fun e => rest.scale.val * Steps.fn x' e / 2 ^ 96) j - 1‖ ≤ _ ∧ ‖_ * value (fun e => rest.scale.val * Steps.fn φ' e / 2 ^ 96) j - 1‖ ≤ _ ∧
      _ * ‖_ * value (fun e => rest.scale.val * Steps.fn φ' e / 2 ^ 96) j - 1‖ ≤ _
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, en, Int.cast_natCast]
    refine ⟨(scaled_near' (by omega) (by omega) (le_trans (by positivity) (ky j).1) (C.inverse.2 j)).trans (by linarith only [(ky j).2.1]),
      (scaled_near' (by omega) (by omega) (by positivity) (C.rest.2.2.2 j)).trans (by linarith only [m2 j]), ?_⟩
    have s0 := Real.sqrt_nonneg (1 - M.load j / kk j ^ 2)
    have s1 := Real.sqrt_le_one.2 (sub_le_self 1 (div_nonneg (ln j) (sq_nonneg (kk j))))
    refine (mul_le_mul_of_nonneg_left (scaled_near' (by omega) (by omega) (by positivity) le_rfl) (sub_nonneg.2 s1)).trans ?_
    have := mul_le_mul (show 1 - √(1 - M.load j / kk j ^ 2) ≤ 1 by linarith) (m2 j) (by positivity) zero_le_one
    rw [mul_add]
    refine (add_le_add (C.fine j) le_rfl).trans ?_
    nlinarith only [this, s0]
  have sn := seen (wideOf x') (wideOf φ')
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, hL⟩, ev, ?_⟩, ⟨sn.length.1, ⟨s1, by show rest.scale.val < _; omega⟩, ?_, fun v hv => ⟨(sn.vars v hv).2.1,
    (sn.vars v hv).2.2.2.1⟩, sn.rest, sn.load.trans (by have := sq_nonneg ((rest.scale.val : ℤ) : ℝ); show _ ≤ ((rest.scale.val : ℤ) : ℝ) ^ 2 / _; linarith),
    stored (A := 2 ^ 11) (by norm_num) fun j => of_near (lt_of_lt_of_le (by positivity) (ky j).1) (near j).1 (by linarith [(ky j).1]),
    stored (A := 9 * 2 ^ 17) (by norm_num) fun j => of_near ?_ (near j).2.1 ?_, .inr ⟨?_, kl.2⟩⟩, near⟩
  · have e : Nonce.weighed l k { restOf T with scale := (restOf T).scale ^ 2 } (restOf T).x =
        Nonce.weighed l k { t default default with scale := (t default default).scale ^ 2 } (t default default).x := by
      unfold Nonce.weighed Nonce.cut Nonce.part; rfl
    intro t' P
    rw [e, show t'.scale.toNat = n by show rest.scale.val.toNat = n; omega]
    exact h
  · have := S.draw.1
    rw [← D.format.1] at this
    simpa only [restOf, T, ap, fraction, List.getElem!_cons_zero, List.getElem!_cons_succ, a1, a2, b1, b2] using this
  · have := (ky j).1; positivity
  · have := pow_le_pow_left₀ (by positivity) (ky j).1 2
    nlinarith [Real.sqrt_nonneg (1 - M.load j / kk j ^ 2), sq_nonneg (kk j)]
  · simpa only [restOf, T, fraction, c1, c2] using fp

theorem shapes (h : Glaze.Start.Claim) : Shapes := fun row d rest κ M hw P => shapes_of _ _ row d rest κ M hw (h.1) (serve h.2) P

theorem passed_of (hP : Listed.Passes) (hR : Listed.AtRows) {r d} {rest : key.Rest} {κ y} (hr : IsRow r ∨ IsListed r) (D : Derives r d) (S : Sized r d)
    (ok : Listed.verdict d rest = .ok (ip κ, y)) : KeyCheck.K3 (KeyCheck.rowOf d) (ip κ) ∧ (∃ h, ip κ = KeyCheck.selfAdjoint h) ∧
    Passed r d rest κ (Listed.model (Listed.rowOf d) (rest.x.val.map ip) rest.scale.val (ip κ) (realScale d)) := by
  obtain ⟨rin, n1, n2, ω⟩ := hR r d hr D
  rw [Listed.verdict] at ok
  split at ok
  swap
  · cases ok
  rename_i sz
  obtain ⟨k1, k3, rng, pass⟩ := hP _ _ _ _ y (realScale d) rin (by simpa using sz.1) (by have := sz.2.1; omega) ok n1 n2
  refine ⟨k3, ?_, ?_⟩
  · simp only [Listed.check] at ok
    split_ifs at ok
    exact ⟨_, (Prod.mk.inj (Except.ok.inj ok)).1.symm⟩
  refine ⟨⟨D, S⟩, ⟨sz.1, sz.2.1, sz.2.2.trans (by norm_num)⟩, k1, ⟨rfl, rfl, fun j => ⟨?_, ?_⟩⟩, rng, ω _ _ _, _, _, _, ?_, ?_, pass⟩
  · exact congrArg (Nonce.real · _) (Nonce.map_ip _ _ (j.isLt.trans_eq sz.1.symm))
  · have pos (v) (hv : v ∈ [(Listed.rowOf d).v₁, (Listed.rowOf d).v₀, (Listed.rowOf d).v₂]) : (0 : ℝ) ≤ (v.1 : ℤ) / (v.2 : ℤ) := by
      have := rin.variances v hv
      exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ v.1)) (by exact_mod_cast this.1.le)
    change (if j.val < (par (setOf d.format)).l then √(_ / _) else if j.val = (par (setOf d.format)).l then √(_ / _) else √(_ / _)) ^ 2 = _
    by_cases c : j.val < (par (setOf d.format)).l
    · rw [if_pos c, if_pos c, Real.sq_sqrt (pos _ (by simp))]; simp only [Listed.rowOf, KeyCheck.rowOf]; push_cast; norm_num
    by_cases c' : j.val = (par (setOf d.format)).l
    · rw [if_neg c, if_neg c, if_pos c', if_pos c', Real.sq_sqrt (pos _ (by simp))]; simp only [Listed.rowOf]; push_cast; norm_num
    · rw [if_neg c, if_neg c, if_neg c', if_neg c', Real.sq_sqrt (pos _ (by simp))]
      simp only [Listed.rowOf, KeyCheck.rowOf]; push_cast; norm_num
  · have : (49 : ℤ) ≤ (Listed.rowOf d).tau := by show _ ≤ ((par (setOf d.format)).tau : ℤ); cases d.format <;> decide
    exact_mod_cast this
  · have : (0 : ℝ) ≤ (Listed.rowOf d).spread := by exact_mod_cast le_trans (by norm_num) rin.sizes.2.2.2.2.1
    positivity

theorem half_back (h : List ℤ) (hl : h.length = 128) : (KeyCheck.selfAdjoint h).toList.take 128 = h :=
  List.ext_getElem (by rw [List.length_take, Vector.length_toList, hl]; rfl) fun i _ h2 => by
    have e : (KeyCheck.selfAdjoint h)[i]'(by omega) = h[i]! := by
      rw [KeyCheck.selfAdjoint, Vector.getElem_ofFn]; exact if_pos (show i < 128 by omega)
    simp only [List.getElem_take, Vector.getElem_toList, e, getElem!_pos h i h2]
theorem tests (hS : Shapes) (hT : Listed.Tests) (hP : Listed.Passes) (hR : Listed.AtRows) : Tests := by
  intro _ row d rest κ g hw hr D ok M
  have S := sized (rows_hold hr) D
  obtain ⟨rowin, -⟩ := KeyCheck.atRows.2 row d hr D
  have plain := KeyCheck.plain d rowin
  have n0 : row.number.val = 0 ∧ row.dev0.val = 0 := by have := rows_plain hr; tauto
  have sz : KeyCheck.Sized row d rest := by
    by_contra c
    rw [Listed.designed, if_neg c] at ok
    cases ok
  have ok' := ok
  rw [Listed.designed, if_pos sz] at ok'
  obtain ⟨k3, ⟨half, eκ⟩, P⟩ := passed_of hP hR (.inl hr) D S ok'
  have k1 := P.short
  have S0 : 0 < realScale d := lt_of_lt_of_le (by positivity) S.scale.1
  obtain ⟨-, -, _, _, _, -, -, pass⟩ := P.passes
  obtain ⟨T, eT, keeps, kin, nr⟩ := spec_imp_exists (hS row d rest κ M hw P)
  have inj {a b : Ints} (h : ip a = ip b) : a = b := Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 _ => by
    have hi : i < 256 := by simpa using h1
    have := congrArg (·[i]!) h
    simp only [ip_get! _ _ hi] at this
    rw [← getElem!_pos, ← getElem!_pos]
    exact IScalar.eq_of_val_eq this)
  have t := hT row d rest (hR row d (.inl hr) D).1
  rw [ok] at t
  obtain ⟨κ', e', t⟩ := t
  obtain rfl := inj e'
  refine ⟨T, by rw [t, eT, bind_tc_ok]; rfl, keeps, keeps.copied.2.1 ▸ eκ ▸ (KeyCheck.fits _ half plain (eκ ▸ k1) (eκ ▸ k3)).1, kin, P, nr, fun h ek ⟨a, ha, a0⟩ => ?_⟩
  have f := Taken.fromDealer row d rest h T.variances T.bound 1#u8 (hR row d (.inl hr) D).1
  have v := keeps.variances
  obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
  have half : (ip κ').toList.take 128 = ints h.val := (congrArg (·.toList.take 128) ek).symm.trans (half_back _ (by simp [ints]))
  have filled : Taken.Filled rest := ⟨ip a, List.mem_map_of_mem ha, a0⟩
  dsimp only at f
  rw [if_pos ⟨rfl, sz, n0.1, by
    simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at v ⊢
    exact ⟨v.1, v.2.1⟩, keeps.copied.2.2.2.1⟩, if_pos filled, ok'] at f
  dsimp only at f
  rw [if_pos half] at f
  obtain ⟨κ'', e', f⟩ := f
  obtain rfl := inj e'
  rw [f, eT, bind_tc_ok]; rfl

theorem printed_holds (tabled : Tabled) : Printed := by
  refine fun reciprocal root ρ => ⟨?_, fun hρ st => ?_⟩
  · rintro row d rest κ T x h fm keeps ⟨hx, hs, h1, h2, h0⟩ eκ eI
    have := keeps.steps
    rw [fm] at this
    change _ = newton _ _ ((Nonce.weighed 5 6 _ _)[·]) _ _ at this
    generalize restOf T = t at *
    have e2 : (fun e : Fin 256 => (Nonce.weighed 5 6 { t with scale := t.scale ^ 2 } t.x)[e]) = fun e => ∑ b : Bool,
        ((∑ p ∈ univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = b, JointTest.polyMul (JointTest.conjugate
          (Game.Spec.poly (Game.Spec.flat x) p)) (Game.Spec.poly (Game.Spec.flat x) p) e) * ((Game.Spec.variance ρ b).2 * 2 ^ 96)).tdiv
          ((Game.Spec.variance ρ b).1 * ρ.D ^ 2) := by
      rw [Nonce.weighed, fn_ofFn]
      funext e
      rw [Fintype.sum_bool, add_comm, if_pos h0, Nonce.cut, Nonce.cut,
        part_eq (t := { t with scale := t.scale ^ 2 }) hx hx 0 5 (univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = false) (by decide),
        part_eq (t := { t with scale := t.scale ^ 2 }) hx hx 5 (5 + 6) (univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = true) (by decide)]
      dsimp only
      rw [hs, h1, h2]
    have e : ((t.inverse[·]), (t.phi[·])) = Game.Spec.shape ρ reciprocal root x h := by
      refine this.trans ?_
      rw [e2, eκ, eI, hs, Int.toNat_natCast]
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
      rfl
    rw [shapeOf, ← e]
    exact Prod.ext (Vector.ext fun i hi => by simp) (Vector.ext fun i hi => by simp)
  · have s : (shapeOf reciprocal root ρ).Sharp ρ := fun x κ pass j => by
      simpa only [series, shapeOf, Fin.getElem_fin, Vector.getElem_ofFn] using Game.Fixed.newtonSteps ρ hρ reciprocal root st x κ pass j
    exact ⟨s, tabled ρ hρ _ s⟩

end Refine.Glaze.Play
