import Refine.Glaze.Proof.Steer.Near
import Refine.Glaze.Proof.Steer.Admit
/-! # The choice among 64 strings -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)

theorem gamma_spec : steer.GAMMA2 ⦃ r => r.val = 261888 ⦄ := by
  have := Q_val
  unfold steer.GAMMA2
  step as ⟨i, e⟩
  step as ⟨j, e'⟩
  rw [e', e, this]; decide
theorem gamma_eq (f : params.Format) : ((par (setOf f)).gamma2 : ℤ) = 261888 := by cases f <;> decide
/-- The cost of one coefficient. -/
def cost (r y : ℤ) : ℤ := if 0 ≤ 261888 - |y| then max (r - abs (261888 - |y|)) 0 ^ 2 else 2 * r ^ 2 - max (r - abs (261888 - |y|)) 0 ^ 2
theorem cost_le {r : ℤ} (h0 : 0 ≤ r) (h : r < 2 ^ 19) (y : ℤ) : 0 ≤ max (r - |y|) 0 * max (r - |y|) 0 ∧
    max (r - |y|) 0 * max (r - |y|) 0 ≤ r * r ∧ r * r ≤ 2 ^ 38 := by
  have := abs_nonneg y
  have a : 0 ≤ max (r - |y|) 0 := le_max_right _ _
  have b : max (r - |y|) 0 ≤ r := max_le (by omega) h0
  exact ⟨mul_self_nonneg _, mul_self_le_mul_self a b, by norm_num at h ⊢; nlinarith⟩

theorem cost_row (r2 : I64) (h0 : 0 ≤ r2.val) (h : r2.val < 2 ^ 19) (v m : Vec Ints) (k : Usize) (ct0 : Ints) (s : I128) (lo mv : ℕ → ℤ)
    (l1 : k.val < v.val.length) (l2 : k.val < m.val.length) (hv : ∀ i < 256, ((v.val[k.val]!).val[i]!).val = lo i ∧ |lo i| < 2 ^ 30)
    (hm : ∀ i < 256, ((m.val[k.val]!).val[i]!).val = mv i ∧ |mv i| ≤ 1) (hc : Small 49 (ip ct0)) (hs : 0 ≤ s.val ∧ s.val ≤ 2 ^ 60) :
    steer.choose_loop1_loop1_loop0 ⟨0#usize, 256#usize⟩ r2 v m s k ct0 ⦃ s' => s'.val = s.val +
      ∑ i ∈ range 256, cost r2.val (lo i - 2 * 261888 * mv i + (ip ct0)[i]!) ∧ s.val ≤ s'.val ∧ s'.val ≤ s.val + 2 ^ 47 ⦄ := by
  unfold steer.choose_loop1_loop1_loop0
  refine index_loop _ (fun n (t : I128) => t.val = s.val + ∑ i ∈ range n, cost r2.val (lo i - 2 * 261888 * mv i + (ip ct0)[i]!) ∧
    s.val ≤ t.val ∧ t.val ≤ s.val + n * 2 ^ 39) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' t hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := hi
    simp only [steer.choose_loop1_loop1_loop0.body, e, bind_tc_ok, lift]
    obtain ⟨v1, v2⟩ := hv _ hi
    obtain ⟨m1, m2⟩ := hm _ hi
    have c2 := hc.get _ hi
    rw [abs_lt] at v2 c2
    rw [abs_le] at m2
    step with vec_read v k l1 as ⟨a, ea⟩
    step with Mldsa.read_spec a i hi as ⟨i1, e1⟩
    step with vec_read m k l2 as ⟨a1, ea1⟩
    step with Mldsa.read_spec a1 i hi as ⟨i2, e2⟩
    rw [← ea, ← e1] at v1
    rw [← ea1, ← e2] at m1
    step as ⟨i3, e3⟩
    step with gamma_spec as ⟨i4, e4⟩
    have : -2 ^ 20 ≤ i3.val * i4.val ∧ i3.val * i4.val ≤ 2 ^ 20 := by rw [e4]; omega
    step as ⟨i5, e5⟩
    rw [e4] at e5
    step as ⟨i6, e6⟩
    step with Mldsa.read_spec ct0 i hi as ⟨i7, e7⟩
    rw [← e7] at c2
    step as ⟨x, ex⟩
    have xv : x.val = lo i.val - 2 * 261888 * mv i.val + (ip ct0)[i.val]! := by rw [ip_get! _ _ hi, ← e7]; omega
    step with abs_spec x (by omega) as ⟨i8, e8⟩
    have xb : |x.val| < 2 ^ 51 := by rw [abs_lt]; omega
    have x0 := abs_nonneg x.val
    step with gamma_spec as ⟨i9, e9⟩
    step as ⟨g, eg⟩
    step with abs_spec g (by omega) as ⟨i10, e10⟩
    have gb : |g.val| < 2 ^ 52 := by rw [abs_lt]; omega
    have g0 := abs_nonneg g.val
    step as ⟨i11, e11⟩
    step with max_spec as ⟨i12, e12⟩
    have cl : (IScalar.cast IScalarTy.I128 i12).val = i12.val := by scalar_tac
    have cr : (IScalar.cast IScalarTy.I128 r2).val = r2.val := by scalar_tac
    generalize IScalar.cast IScalarTy.I128 i12 = close at cl ⊢
    generalize IScalar.cast IScalarTy.I128 r2 = R2 at cr ⊢
    obtain ⟨b1, b2, b3⟩ := cost_le h0 h g.val
    have ec : close.val = max (r2.val - |g.val|) 0 := by rw [cl, e12, e11, e10]
    rw [← ec] at b1 b2
    have gv : g.val = 261888 - |x.val| := by omega
    refine spec_bind (?_ : WP.spec _ fun y : I128 => y.val = cost r2.val x.val ∧ 0 ≤ y.val ∧ y.val ≤ 2 ^ 39) ?_
    · split
      · rename_i d
        have d : 0 ≤ g.val := d
        step as ⟨y, ey⟩
        exact ⟨by rw [cost, ← gv, if_pos d, ← ec, ey, _root_.sq], by omega, by omega⟩
      · rename_i d
        have d : ¬ 0 ≤ g.val := d
        step as ⟨i15, e15⟩
        have p : i15.val * R2.val = 2 * (r2.val * r2.val) := by rw [e15, cr]; ring
        step as ⟨i17, e17⟩
        step as ⟨i18, e18⟩
        step as ⟨y, ey⟩
        exact ⟨by rw [cost, ← gv, if_neg d, ← ec, ey, e17, p, e18, _root_.sq, _root_.sq], by omega, by omega⟩
    rintro y ⟨y1, y2, y3⟩
    step as ⟨t', et⟩
    exact ⟨_, rfl, by rw [sum_range_succ, et, h1, y1, xv, add_assoc], by omega, by push_cast; omega⟩
  · rintro it it' t e ⟨h1, h2, h3⟩
    simp only [steer.choose_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3.trans (by norm_num)⟩

theorem move_le (S lo ch k i) : |move S lo ch k i| ≤ 1 := by unfold move; split_ifs <;> decide
theorem hint_spec {T S} (h : TableIs T S) (v m : Vec Ints) (lo : ℕ → ℕ → ℤ) (ch : ℕ) (hv : Has i64 v.val S.P.k lo)
    (hb : ∀ k i, |lo k i| < 2 ^ 30) (hm : Has i64 m.val S.P.k (move S lo ch)) (c : Ints) (hc : Small 1 (ip c)) (n : Usize)
    (hn : n.val = S.P.k) : steer.choose_loop1_loop1 ⟨0#usize, n⟩ T.t0 T.reach.2 v m c 0#i128 ⦃ s => s.val = hintScore S lo ch (ip c) ⦄ := by
  have k8 := h.k.2
  obtain ⟨-, -, -, r1, r2, r3⟩ := h.reach
  unfold steer.choose_loop1_loop1
  refine index_loop _ (fun k (s : I128) => s.val = ∑ k ∈ range k, ∑ i ∈ range 256,
    cost (reach' S) (lo k i - 2 * 261888 * move S lo ch k i + (intProduct S.t0[k]! (ip c))[i]!) ∧ 0 ≤ s.val ∧ s.val ≤ k * 2 ^ 47)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' s hk e ⟨h1, h2, h3⟩
    have hk : k.val < S.P.k := hn ▸ hk
    have lt : k.val < T.t0.val.length := hk.trans_le h.t0.2.1
    simp only [steer.choose_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step with mul_sparse_spec c a hc (h.t0.2.2 _ (ea ▸ List.getElem_mem _)) as ⟨ct0, e1, e2⟩
    step with cost_row T.reach.2 (r1 ▸ r2) (r1 ▸ r3) v m k ct0 s (lo k.val) (move S lo ch k.val) (hv.1 ▸ hk) (hm.1 ▸ hk)
      (fun i hi => ⟨hv.2 _ hk i hi, hb _ _⟩) (fun i hi => ⟨hm.2 _ hk i hi, move_le ..⟩) e2 ⟨h2, by omega⟩ as ⟨s', a1, a2, a3⟩
    refine ⟨_, rfl, ?_, by omega, by push_cast; omega⟩
    rw [sum_range_succ, a1, h1, r1, e1, ← h.t0.1, Rules.map_get ip lt, ea]
  · rintro it it' s e ⟨h1, -⟩
    simp only [steer.choose_loop1_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1, hn, hintScore, h.format.1, gamma_eq]
    rfl

/-- The pick of a choice. -/
def pickAt (S : Steering.Key) (hi lo : ℕ → ℕ → ℤ) (mu : Bytes) (o : ℕ × ℕ) (ch : ℕ) (X : Fips204.Xof := real) : Pick :=
  ⟨(o.2, o.1), (w1 S hi lo ch).toList, commitment S mu (w1 S hi lo ch) X, challenge S (commitment S mu (w1 S hi lo ch) X) X, none⟩
/-- The admissible choices below n. -/
def passing (S : Steering.Key) (hi lo : ℕ → ℕ → ℤ) (mu : Bytes) (n : ℕ) (X : Fips204.Xof := real) : List ℕ :=
  (List.range n).filter fun ch => Admits S (challenge S (commitment S mu (w1 S hi lo ch) X) X)
theorem choose_spec {T S} (h : TableIs T S) (mu) (n b e : Usize) (hn : n.val = S.P.k) (u : Vec Poly) (v : Vec Ints) (hi lo : ℕ → ℕ → ℤ)
    (hu : Has u32 u.val S.P.k hi) (hr : ∀ k i, 0 ≤ hi k i ∧ hi k i < 16) (hv : Has i64 v.val S.P.k lo) (hb : ∀ k i, |lo k i| < 2 ^ 30)
    (a : Std.Array (Usize × Usize) 6#usize) (ha : ∀ j < 6, place a.val[j]! = (near S lo 6)[j]!) (first : Bool) :
    steer.choose_loop1 ⟨0#i32, 64#i32⟩ T.format T.t0 T.reach.2 mu first e b n u v a none 0#i128 ⦃ r => r.map pickOf =
      (if first then (passing S hi lo (bytes mu.val) 64).head? else (passing S hi lo (bytes mu.val) 64).argmin fun ch =>
        hintScore S lo ch (pickAt S hi lo (bytes mu.val) (b.val, e.val) ch).c).map (pickAt S hi lo (bytes mu.val) (b.val, e.val)) ⦄ := by
  set pk := pickAt S hi lo (bytes mu.val) (b.val, e.val)
  set sc := fun ch => hintScore S lo ch (pk ch).c
  set ad := passing S hi lo (bytes mu.val)
  have snoc (k : ℕ) : ad (k + 1) = ad k ++ if Admits S (pk k).c then [k] else [] := by
    simp only [ad, passing, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true_eq]; rfl
  unfold steer.choose_loop1
  refine signed_loop steps32 _ (fun k (s : Bool × Option steer.Pick × I128) => s.1 = first ∧
    if first then ad k = [] ∧ s.2.1 = none else s.2.1.map pickOf = ((ad k).argmin sc).map pk ∧ ∀ y ∈ (ad k).argmin sc, s.2.2.val = sc y)
    _ 64 _ rfl ?_ ?_ _ rfl _ ⟨rfl, by split <;> simp [ad, passing]⟩
  · rintro k c it it' ⟨f, best, least⟩ hc hk en ⟨rfl, inv⟩
    dsimp only at inv
    have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneU32) u = ok u := by
      obtain ⟨w, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := u.slice) fun x _ => clone_array core.clone.CloneU32 (fun _ => rfl) x)
      simp [alloc.vec.CloneVec.clone, e, ← h]
    simp only [steer.choose_loop1.body, en, cl, bind_tc_ok]
    step with rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 n as ⟨m, lm, zm⟩
    step with moves_spec (h.k.1.trans' (by decide)) v hv a ha c k hc hk hi hr u hu m
      ⟨hn ▸ lm, fun x hx y hy => by rw [zm x (hn ▸ hx) y hy]; rfl⟩ as ⟨w', m', hw', hm'⟩
    have wg : ∀ x < S.P.k, ∀ y < 256, ((w1 S hi lo k)[x]!)[y]! = (hi x y + move S lo k x y) % 16 := fun x hx y hy => by
      rw [getElem!_pos (w1 S hi lo k) x hx, getElem!_pos _ y hy]; simp only [w1, Vector.getElem_ofFn]
    step with challenge_spec T.format S h.format.1 mu (alloc.vec.Vec.deref w') (w1 S hi lo k)
      ⟨by rw [deref_val]; exact hw'.1, fun x hx y hy => by rw [deref_val]; exact (hw'.2 x hx y hy).trans (wg x hx y hy).symm⟩
      (fun x hx y hy => by rw [wg x hx y hy]; omega) as ⟨ct, cc, e1, e2⟩
    have ep : pickOf ⟨(e, b), none, w', ct, cc⟩ = pk k := by
      simp only [pickOf, pk, pickAt, e2, e1, Pick.mk.injEq, Option.map_none, and_true, true_and]
      refine List.ext_getElem (by simp [hw'.1]) fun x h1 h2 => ?_
      have hx : x < S.P.k := by simpa using h2
      rw [List.getElem_map, Vector.getElem_toList, ← getElem!_pos w'.val x (hw'.1 ▸ hx)]
      refine Mldsa.ri_ext fun y hy => (hw'.2 x hx y hy).trans ?_
      simp only [w1, Vector.getElem_ofFn]
    have ec : ip cc = (pk k).c := by rw [← ep]; rfl
    have sm : Small 1 (ip cc) := by rw [e2, challenge, h.format.1]; exact ball_small _ _ _ (tau_le _) _
    step with admissible_spec T.format S h.format cc sm as ⟨ok1, eo⟩
    rw [ec] at eo
    split
    · rename_i g
      have nx := snoc k
      rw [if_pos (eo.1 g)] at nx
      split
      · rename_i d
        rw [if_pos d] at inv
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        obtain ⟨j, ej⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ 64 from hk)
        have : (ad 64).head? = some k := by
          have pre : ad 64 = ad (k + 1) ++ ((List.range j).map (k + 1 + ·)).filter fun ch => Admits S (pk ch).c := by
            simp only [ad, passing]; rw [congrArg List.range ej, List.range_add, List.filter_append]; rfl
          rw [pre, nx, inv.1]; rfl
        rw [this, Option.map_some, Option.map_some, ep]
      · rename_i d
        rw [if_neg d] at inv
        step with hint_spec h v m' lo k hv hb hm' cc sm n hn as ⟨s, es⟩
        have es' : s.val = sc k := by rw [es, ec]
        have d' : false = f := by simpa using d
        cases ea : (ad k).argmin sc with
        | none =>
          rw [ea] at inv
          obtain rfl : best = none := by simpa using inv.1
          refine (spec_ok _).2 (.inl ⟨_, rfl, d', ?_⟩)
          rw [nx, List.argmin_concat, ea]
          exact ⟨congrArg some ep, fun y hy => by cases hy; exact es'⟩
        | some y =>
          rw [ea] at inv
          obtain ⟨p, rfl⟩ : ∃ p, best = some p := by cases best with | none => cases inv.1 | some p => exact ⟨p, rfl⟩
          have ly := inv.2 y rfl
          simp only [Option.isNone_some, Bool.false_eq_true, if_false]
          split
          · rename_i l
            have l : sc k < sc y := by rw [← es', ← ly]; exact l
            refine (spec_ok _).2 (.inl ⟨_, rfl, d', ?_⟩)
            rw [nx, List.argmin_concat, ea]
            simp only [if_pos l]
            exact ⟨congrArg some ep, fun z hz => by cases hz; exact es'⟩
          · rename_i l
            have l : ¬ sc k < sc y := by rw [← es', ← ly]; exact l
            refine (spec_ok _).2 (.inl ⟨_, rfl, d', ?_⟩)
            rw [nx, List.argmin_concat, ea]
            simp only [if_neg l]
            exact inv
    · rename_i g
      have nx := snoc k
      rw [if_neg (fun x => g (eo.2 x)), List.append_nil] at nx
      exact (spec_ok _).2 (.inl ⟨_, rfl, rfl, by rw [nx]; exact inv⟩)
  · rintro it it' ⟨f, best, least⟩ en ⟨rfl, inv⟩
    simp only [steer.choose_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at inv ⊢
    split at inv <;> rename_i d
    · rw [if_pos d, inv.2]; exact congrArg (fun l : List ℕ => l.head?.map pk) inv.1.symm
    · rw [if_neg d]; exact inv.1

end Refine.Glaze.Steer
