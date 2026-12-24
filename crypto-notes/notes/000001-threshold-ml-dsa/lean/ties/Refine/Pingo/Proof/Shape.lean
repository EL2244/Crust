import Refine.Pingo.Proof.Shape.Design
import Refine.Pingo.Proof.Shape.Short
/-! # The key check -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open _root_.Pingo _root_.Pingo.Squares
open _root_.Pingo.Relation (spin adjoint)
open Finset Sq Dr Wd
set_option linter.unusedSimpArgs false
namespace Sh
variable {r : Coin.Row} {x : Fin 11 → Fin 256 → ℤ} {κ : Fin 128 → ℤ}
theorem checked_ok (h : checked r x = .ok κ) : κ = shaped r x (scaleOf r) ∧ Ranged r x ∧ (∀ t, |κ t| ≤ 2 ^ 18) ∧ Spread r κ := by
  unfold checked at h
  dsimp only at h
  split_ifs at h with c1 c2
  cases h
  push Not at c1
  exact ⟨rfl, c1.1, c1.2, c2⟩

theorem last_loop {K γ} (h : Near r x (scaleOf r) κ K γ) (g v a b : Zero' Half) (hg : Has g.val (gAt r x (scaleOf r)))
    (hv : Has v.val fun k => atRoots κ k / 2 ^ 24) : shape.shape_loop0 ⟨0#usize, 128#usize⟩ g v a b ⦃ i p =>
      Has i.val (Scores.inverseAt κ) ∧ Has p.val (phiAt r x (scaleOf r) κ) ⦄ := by
  unfold shape.shape_loop0
  refine index_loop _ (fun n (z : Zero' Half × Zero' Half) => ∀ k : Fin 128, k.val < n → (z.1.val.val[k.val]!).val = Scores.inverseAt κ k ∧
    (z.2.val.val[k.val]!).val = phiAt r x (scaleOf r) κ k) _ _ _ _ (by simp) (fun _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · rintro k it it' ⟨⟨a⟩, ⟨b⟩⟩ hk e q
    have hk : k.val < 128 := by simpa using hk
    obtain ⟨⟨v0, v1⟩, ⟨i0, i1⟩, g1, g2, p1⟩ := h.ints ⟨_, hk⟩
    simp only [shape.shape_loop0.body, e, bind_tc_ok, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
    have un : shape.UNIT.val = 479417659432418521236688814732512927 := by simp [shape.UNIT]
    step as ⟨w, hw⟩
    step with up_spec w 96#u32 (by simp) (by rw [hw, un]; norm_num) as ⟨w1, h1⟩
    step with get_spec v.val k (by simpa using hk) as ⟨u, hu⟩
    have vu : ((IScalar.hcast .U128 u).val : ℤ) = atRoots κ ⟨_, hk⟩ / 2 ^ 24 := by
      rw [h128, hu, hv ⟨_, hk⟩]; exact Int.emod_eq_of_lt (by linarith) (by linarith)
    have ei : wv w1 / (IScalar.hcast .U128 u).val = Scores.inverseAt κ ⟨_, hk⟩ := by rw [h1, hw, un, vu, Scores.inverseAt, unit_eq]
    step with over_spec w1 _ (by rw [h1, hw, un]; norm_num) (by zify; rw [vu]; linarith) (by rw [ei]; linarith) as ⟨i, hi⟩
    rw [ei] at hi
    step with upd_spec a k i (by simpa using hk) as ⟨a', ha⟩
    step with get_spec a' k (by simpa using hk) as ⟨j, hj⟩
    step with get_spec a' k (by simpa using hk) as ⟨j', hj'⟩
    rw [ha, set_get _ _ _ _ (by simpa using hk), if_pos rfl] at hj hj'
    subst j j'
    step as ⟨w2, h2⟩
    have es : wv w2 / 2 ^ 96 = sqAt κ ⟨_, hk⟩ := by rw [h2, hi, sqAt, sq]
    have s0 : 0 ≤ sqAt κ ⟨_, hk⟩ := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
    have s1 : sqAt κ ⟨_, hk⟩ ≤ 2 ^ 117 := Int.ediv_le_of_le_mul (by norm_num) ((pow_le_pow_left₀ i0 i1 2).trans (by norm_num))
    step with down_spec w2 96#u32 (by simp) (by simp) (by show |wv w2 / 2 ^ 96| < _; rw [es, abs_lt]; constructor <;> linarith) as ⟨s, hs⟩
    have hs : s.val = sqAt κ ⟨_, hk⟩ := hs.trans es
    step with one_shl 96#i32 96 rfl (by omega) as ⟨o, ho⟩
    step with get_spec g.val k (by simpa using hk) as ⟨y, hy⟩
    have vy : y.val = gAt r x (scaleOf r) ⟨_, hk⟩ := by rw [hy]; exact hg ⟨_, hk⟩
    step as ⟨w3, h3⟩
    rw [vy, hs] at h3
    have bq : |wv w3 / 2 ^ 120| ≤ 2 ^ 111 := div_le (by norm_num) (by
      rw [h3, abs_mul, abs_of_nonneg s0]; exact (mul_le_mul g1 s1 s0 (by norm_num)).trans (by norm_num))
    step with down_spec w3 120#u32 (by simp) (by simp) (bq.trans_lt (by norm_num)) as ⟨m, hm⟩
    have hm : m.val = wv w3 / 2 ^ 120 := hm
    rw [← h3, ← hm] at g2; rw [← hm, abs_le] at bq
    step as ⟨n, hn⟩
    have n0 : 0 ≤ n.val ∧ n.val ≤ 2 ^ 112 := ⟨by linarith, by linarith [bq.1]⟩
    step as ⟨w4, h4⟩
    step with up_spec w4 96#u32 (by simp) (by rw [h4]; show |n.val * 2 ^ 96| < _; rw [abs_lt]; constructor <;> linarith [n0.1, n0.2]) as ⟨w5, h5⟩
    have h5 : wv w5 = n.val * 2 ^ 96 := by rw [h5, h4]
    have b5 : 0 ≤ wv w5 ∧ wv w5 ≤ 2 ^ 208 := ⟨by linarith [n0.1], by linarith [n0.2]⟩
    step with Dr.root_spec w5 b5.1 (b5.2.trans_lt (by norm_num)) as ⟨ρ, hρ⟩
    have r0 : 0 ≤ ρ.val ∧ ρ.val < 2 ^ 110 := by
      have : Nat.sqrt (wv w5).toNat < 2 ^ 110 := Nat.sqrt_lt'.2 ((Int.toNat_lt b5.1).2 (b5.2.trans_lt (by norm_num)))
      rw [hρ, isqrt, Int.sqrt]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast this⟩
    step as ⟨w6, h6⟩
    step with up_spec w6 96#u32 (by simp) (by rw [h6, hs]; show |_ * (2 : ℤ) ^ 96| < _; rw [abs_lt]; constructor <;> linarith) as ⟨w7, h7⟩
    step with one_shl 96#i32 96 rfl (by omega) as ⟨o', ho'⟩
    step as ⟨t, ht⟩
    have vt : ((IScalar.hcast .U128 t).val : ℤ) = 2 ^ 96 + ρ.val := by rw [h128, ht, ho']; exact Int.emod_eq_of_lt (by linarith [r0.1]) (by linarith [r0.2])
    have ep : wv w7 / (IScalar.hcast .U128 t).val = phiAt r x (scaleOf r) κ ⟨_, hk⟩ := by rw [h7, h6, hs, vt, hρ, h5, hn, ho, hm, h3, phiAt]
    step with over_spec w7 _ (by rw [h7, h6, hs]; exact mul_nonneg s0 (by norm_num)) (by zify; rw [vt]; linarith [r0.1]) (by rw [ep]; linarith [(abs_le.1 p1).2]) as ⟨f, hf⟩
    step with upd_spec b k f (by simpa using hk) as ⟨b', hb⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [ha, hb, set_get _ _ _ _ (by simpa using hk), set_get _ _ _ _ (by simpa using hk)]
    split_ifs with c
    · obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext c
      exact ⟨hi, hf.trans ep⟩
    · exact q j (by omega)
  · rintro it it' ⟨a, b⟩ e q
    simp only [shape.shape_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k => (q k (by simp)).1, fun k => (q k (by simp)).2⟩
end Sh
open Sh

theorem shapes : Shapes := by
  intro hw d r h D x hD
  refine ⟨fun rest hl hr => ?_, fun s hx hs => ?_⟩
  · unfold shape.shape checked
    step with design_spec h rest hl hr D hD as ⟨y, hy⟩
    split_ifs at hy ⊢ with c1 c2
    rotate_left
    · obtain ⟨g, k, rfl, hg, hk⟩ := hy
      obtain ⟨D0, D1, -⟩ := row_facts r h.2
      push Not at c1
      obtain ⟨K, γ, near⟩ := near_of (List.mem_of_mem_take h.2) (by omega) c2
      set κ := shaped r x (scaleOf r)
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, kappa_val]
      step with roots_spec hk c1.2 (by norm_num) 24#u32 (by simp) (by simp) (fun j => by
        obtain ⟨⟨a, b⟩, -⟩ := near.ints j
        exact abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) a, b.trans_lt (by norm_num)⟩) as ⟨v, hv⟩
      step with last_loop near g v _ _ hg hv as ⟨i, p, hi, hp⟩
      step as ⟨u, hu⟩
      · intro y _
        obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 y fun _ _ => rfl)
        exact e
      have bi (t) : |Scores.inverseAt κ t| ≤ 2 ^ 107 := by obtain ⟨-, ⟨a, b⟩, -⟩ := near.ints t; rw [abs_le]; constructor <;> omega
      have bp (t) : |phiAt r x (scaleOf r) κ t| ≤ 2 ^ 116 := (near.ints t).2.2.2.2.trans (by norm_num)
      have ci (t) : |Scores.inv κ t| ≤ 2 ^ 116 := (div_le (by norm_num) (fromRoots_le bi t)).trans (by norm_num)
      have cp (t) : |Scores.phi r (scaleOf r) x κ t| ≤ 2 ^ 116 := div_le (by norm_num) (fromRoots_le bp t)
      step with back_spec hi bi (by norm_num) wide.Wide.ZERO (by rw [zero_wv]; norm_num) 127#u32 (by simp) (by simp)
        (fun t => by rw [zero_wv, add_zero]; exact (ci t).trans_lt (by norm_num)) as ⟨z, hz⟩
      step with whole_spec (f := Scores.inv κ) (fun t => by rw [hz t, zero_wv]; beta_reduce; rw [add_zero]; rfl) ci (by norm_num) as ⟨a, ha⟩
      step with back_spec hp bp (by norm_num) wide.Wide.ZERO (by rw [zero_wv]; norm_num) 127#u32 (by simp) (by simp)
        (fun t => by rw [zero_wv, add_zero]; exact (cp t).trans_lt (by norm_num)) as ⟨z', hz'⟩
      step with whole_spec (f := Scores.phi r (scaleOf r) x κ) (fun t => by rw [hz' t, zero_wv]; beta_reduce; rw [add_zero]; rfl) cp (by norm_num) as ⟨b, hb⟩
      step with whole_spec hk c1.2 (by norm_num) as ⟨f, hf⟩
      have hN : glaze.ring.N = 256#usize := by simp [glaze.ring.N]
      have cut : shape.shape_loop1 ⟨0#usize, 256#usize⟩ (Array.repeat 256#usize 0#i64) ⟨f⟩ ⦃ o => IntsAre o.val (Relation.whole κ) ⦄ := by
        unfold shape.shape_loop1
        refine index_loop _ (fun n (o : Ints) => ∀ t : Fin 256, t.val < n → (o.val[t.val]!).val = Relation.whole κ t) _ _ _ _ (by simp)
          (fun _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
        · intro i it it' o hi e q
          have hi : i.val < 256 := by simpa using hi
          simp only [shape.shape_loop1.body, e, bind_tc_ok, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new]
          step with get_spec f i (by simpa using hi) as ⟨u, hu⟩
          step with upd_spec o i (IScalar.cast .I64 u) (by simpa using hi) as ⟨o', ho⟩
          refine ⟨_, rfl, fun t ht => ?_⟩
          rw [ho, set_get _ _ _ _ (by simpa using hi)]
          split_ifs with c
          · obtain rfl : t = ⟨_, hi⟩ := Fin.ext c
            have vu : u.val = Relation.whole κ ⟨_, hi⟩ := by rw [hu]; exact has_of hf ⟨_, hi⟩
            rw [cast64 _ (by rw [vu]; exact (Dr.whole_le c1.2 _).trans_lt (by norm_num)), vu]
          · exact q t (by omega)
        · intro it it' o e q
          simp only [shape.shape_loop1.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, ints_of o.property fun t => q t (by simp)⟩
      rw [hN]
      step with cut as ⟨o, ho⟩
      subst hu
      refine ⟨ho, ⟨hD, hl, hr, ha, hb⟩, ⟨D0, D1.trans (by norm_num), fun j t => ?_, fun t => ⟨ci t, cp t⟩⟩, fun g n hg hn t => short h.2 near g n hg hn t⟩
      have := c1.1 j t
      dsimp only [shapeOf]
      split_ifs at this <;> constructor <;> omega
    all_goals
      subst hy
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · unfold shape.check_squares checked
    step with get_spec s 0#usize (by simp) as ⟨a, ha⟩
    step with get_spec s 1#usize (by simp) as ⟨b, hb⟩
    step with after_spec h hx (first := a) (second := b) D hD (by rw [ha]; exact has_of (hs false)) (by rw [hb]; exact has_of (hs true)) as ⟨y, hy⟩
    simp only [hx, not_true, false_or]
    split_ifs at hy ⊢
    rotate_left
    · obtain ⟨g, k, rfl, -⟩ := hy
      simp [core.result.Result.Insts.CoreOpsTry.branch, Except.isOk, Except.toBool]
    all_goals
      subst hy
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        Except.isOk, Except.toBool]

theorem roomy : Roomy := by
  intro r hr x κ h
  obtain ⟨rfl, -, -, hs⟩ := checked_ok h
  obtain ⟨D0, D1, -⟩ := row_facts r hr
  have hr := List.mem_of_mem_take hr
  obtain ⟨a, -, b, -⟩ := shaped_proof r x (scaleOf r) 0 (Scores.Proof.tuned_of hr).deviation (rowsWide_proof r hr).1 (by omega)
  exact ⟨b (by omega) (rowsWide_proof r hr).2 hs, (room_proof r _ (a.1 hs)).2.1⟩

end Refine.Pingo
