import Refine.GlazeJoined.Proof.Keys.Answers
import Refine.GlazeJoined.Proof.Keys.Seen
import Refine.Glaze.Proof.KeyCheck.Design
/-! # The code of key::shape

A copy of the first part of Refine.Glaze.Proof.Shape on the centred game. -/
noncomputable section
namespace Refine.Glaze.Play.Steps
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (par set_get read_spec)
open _root_.Glaze _root_.Glaze.Proof _root_.Glaze.Game.Fixed.Newton
open _root_.Glaze.Game.Spec (wide less inverted rooted nearest)
open Nonce (Wide wideOf fraction restOf fits128 shl_spec get_fin)
open GlazeJoined (Start Answers newton)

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
  obtain ⟨⟨f1, f2, f3⟩, ⟨i1, -⟩, g1, ⟨r1, r2, r3, r4⟩, ⟨u1, u2, u3⟩, u4, -⟩ := C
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

end Refine.Glaze.Play.Steps
