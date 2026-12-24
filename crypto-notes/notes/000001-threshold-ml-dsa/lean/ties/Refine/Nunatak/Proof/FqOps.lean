import Refine.Nunatak.Statement.KeygenValues
import Refine.Nunatak.Proof.FqMath
import Refine.Nunatak.Proof.Gf
import Refine.Mldsa.Proof.Scalar
/-! # The arithmetic of Fq11 on canonical values -/
noncomputable section
namespace Refine.Nunatak.Keygen.Eleven
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Finset
open nunatak nunatak.field.Fq11.Insts.NunatakFieldFieldU32
open Refine.Nunatak.Gf (bang set_bang)

abbrev Words := Std.Array U32 11#usize
/-- Coefficient i. -/
def co (x : Words) (i : ℕ) : Fq := (x.val[i]!).val
theorem fq_ev (x : field.Fq11) : fq x = ev (co x) := rfl
theorem degree : field.DEGREE.val = 11 := by unfold field.DEGREE; rfl
theorem degree_eq : field.DEGREE = 11#usize := by unfold field.DEGREE; rfl
theorem fq_inj {a b : field.Fq11} (ha : Canonical a) (hb : Canonical b) (h : fq a = fq b) : a = b := by
  have la : a.val.length = 11 := a.property
  have lb : b.val.length = 11 := b.property
  refine Std.Array.ext _ _ (List.ext_getElem (la.trans lb.symm) fun i x y => ?_)
  have hi : i < 11 := la ▸ x
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (ev_inj (a := co a) (b := co b) h i hi)
  rw [Nat.mod_eq_of_lt (ha i hi), Nat.mod_eq_of_lt (hb i hi)] at this
  rw [bang, bang]; exact UScalar.eq_of_val_eq this
theorem read11 (x : Words) (i : Usize) (h : i.val < 11) : Array.index_usize x i ⦃ v => v = x.val[i.val]! ⦄ := by
  step as ⟨v, e⟩
  rw [e, bang]
theorem ret {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) : (do let c ← x; ok c) ⦃ P ⦄ :=
  spec_bind h fun _ p => by simpa only [spec_ok] using p
/-- A loop over the 11 coefficients that writes coefficient i in its turn i. -/
theorem fill11 {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (arr : σ → Words) (J : ℕ → σ → Prop)
    (P : ℕ → U32 → Prop) (post : β → Prop) (s : σ) (h0 : J 0 s)
    (hs : ∀ (i : Usize) it it' s, i.val < 11 → nextOf it = ok (some i, it') → J i.val s →
      body (it, s) ⦃ r => ∃ s' v, r = cont (it', s') ∧ J (i.val + 1) s' ∧ P i.val v ∧ arr s' = (arr s).set i v ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → J 11 s → (∀ j < 11, P j (arr s).val[j]!) →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#usize, field.DEGREE⟩, s) ⦃ post ⦄ := by
  rw [degree_eq]
  refine index_loop body (fun k s => J k s ∧ ∀ j < k, P j (arr s).val[j]!) post _ _ s (by simp) ⟨h0, by simp⟩ ?_
    fun it it' s e h => hd it it' s e h.1 h.2
  rintro i it it' s hi e ⟨j, p⟩
  refine spec_mono (hs i it it' s hi e j) ?_
  rintro _ ⟨s', v, rfl, j', pv, ea⟩
  refine ⟨_, rfl, j', fun k hk => ?_⟩
  rw [ea, set_bang _ _ _ _ hi]
  split
  · subst_vars; exact pv
  · exact p k (by omega)
/-- The word is canonical and stands for y. -/
def IsFq (y : Fq) (v : U32) : Prop := v.val < q ∧ (v.val : Fq) = y
theorem of_is {x : field.Fq11} {c : ℕ → Fq} (h : ∀ j < 11, IsFq (c j) x.val[j]!) : Canonical x ∧ fq x = ev c :=
  ⟨fun j hj => (h j hj).1, (fq_ev x).trans (ev_congr (a := co x) fun j hj => (h j hj).2)⟩

@[step] theorem fq_zero_spec : zero ⦃ x => Canonical x ∧ fq x = 0 ⦄ := by
  unfold zero
  simp only [spec_ok]
  rw [← ev_zero]
  refine of_is fun j hj => ?_
  interval_cases j <;> simp [IsFq, q]
@[step] theorem fq_embed_spec (b : U32) (hb : b.val < q) : embed b ⦃ x => Canonical x ∧ fq x = ι b.val ⦄ := by
  unfold embed
  step*
  rw [← ev_const, c1_post]
  refine of_is fun j hj => ?_
  rw [set_bang _ _ _ _ (by simp)]
  interval_cases j
  · exact ⟨hb, rfl⟩
  all_goals simp [IsFq, q]
@[step] theorem fq_one_spec : one ⦃ x => Canonical x ∧ fq x = 1 ⦄ := by
  unfold one
  exact spec_mono (fq_embed_spec 1#u32 (by simp [q])) fun x h => ⟨h.1, by simpa using h.2⟩
@[step] theorem fq_add_spec (a b : field.Fq11) (ha : Canonical a) (hb : Canonical b) :
    add a b ⦃ x => Canonical x ∧ fq x = fq a + fq b ⦄ := by
  unfold add add_loop
  refine ret ?_
  refine fill11 (σ := field.Fq11 × field.Fq11 × Words) _ (·.2.2) (fun _ s => s.1 = a ∧ s.2.1 = b) (fun j => IsFq (co a j + co b j)) _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, _, c⟩ hi e ⟨rfl, rfl⟩
    simp only [add_loop.body, e, bind_tc_ok]
    step with read11 as ⟨x, ex⟩
    step with read11 as ⟨y, ey⟩
    have := ha _ hi; have := hb _ hi
    subst ex ey
    step as ⟨v, v1, v2⟩
    step as ⟨w, ew⟩
    exact ⟨_, v, rfl, rfl, rfl, ⟨v1, v2⟩, ew⟩
  · rintro it it' ⟨_, _, c⟩ e ⟨rfl, rfl⟩ h
    simp only [add_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, (of_is h).1, (of_is h).2.trans (ev_add _ _)⟩
@[step] theorem fq_sub_spec (a b : field.Fq11) (ha : Canonical a) (hb : Canonical b) :
    sub a b ⦃ x => Canonical x ∧ fq x = fq a - fq b ⦄ := by
  unfold sub sub_loop
  refine ret ?_
  refine fill11 (σ := field.Fq11 × field.Fq11 × Words) _ (·.2.2) (fun _ s => s.1 = a ∧ s.2.1 = b) (fun j => IsFq (co a j - co b j)) _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, _, c⟩ hi e ⟨rfl, rfl⟩
    simp only [sub_loop.body, e, bind_tc_ok]
    step with read11 as ⟨x, ex⟩
    step with read11 as ⟨y, ey⟩
    have := ha _ hi; have := hb _ hi
    subst ex ey
    step as ⟨v, v1, v2⟩
    step as ⟨w, ew⟩
    exact ⟨_, v, rfl, rfl, rfl, ⟨v1, v2⟩, ew⟩
  · rintro it it' ⟨_, _, c⟩ e ⟨rfl, rfl⟩ h
    simp only [sub_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, (of_is h).1, (of_is h).2.trans (ev_sub _ _)⟩
@[step] theorem fq_neg_spec (a : field.Fq11) (ha : Canonical a) : neg a ⦃ x => Canonical x ∧ fq x = - fq a ⦄ := by
  unfold neg
  step as ⟨z, z1, z2⟩
  step as ⟨x, x1, x2⟩
  exact ⟨x1, by rw [x2, z2, zero_sub]⟩
@[step] theorem fq_scale_spec (a : field.Fq11) (b : U32) (ha : Canonical a) (hb : b.val < q) :
    scale a b ⦃ x => Canonical x ∧ fq x = fq a * ι b.val ⦄ := by
  unfold field.Fq11.Insts.NunatakFieldFieldU32.scale scale_loop
  refine ret ?_
  refine fill11 (σ := field.Fq11 × Words) _ (·.2) (fun _ s => s.1 = a) (fun j => IsFq (co a j * b.val)) _ _ rfl ?_ ?_
  · rintro i it it' ⟨_, c⟩ hi e rfl
    simp only [scale_loop.body, e, bind_tc_ok]
    step with read11 as ⟨x, ex⟩
    have := ha _ hi
    subst ex
    step as ⟨v, v1, v2⟩
    step as ⟨w, ew⟩
    exact ⟨_, v, rfl, rfl, ⟨v1, v2⟩, ew⟩
  · rintro it it' ⟨_, c⟩ e rfl h
    simp only [scale_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, (of_is h).1, (of_is h).2.trans (ev_scale _ _)⟩
@[step] theorem fq_node_spec (i : U32) : node i ⦃ x => Canonical x ∧ fq x = ι i.val ⦄ := by
  unfold node
  have := i.hBounds
  step as ⟨a, ea⟩
  have ea' : a.val = i.val := by rw [ea, U32.cast_U64_val_eq]
  have : a.val < 2 ^ 52 := by rw [ea']; scalar_tac
  step with Mldsa.reduce_spec as ⟨b, eb⟩
  have hb : b.val < q := eb ▸ Nat.mod_lt _ (by norm_num [q])
  step as ⟨x, x1, x2⟩
  exact ⟨x1, by rw [x2, eb, ea', ZMod.natCast_mod]⟩

/-! ## Products -/

theorem mul_wrapped (b w : Words) (hb : Canonical b) : mul_loop0 ⟨0#usize, field.DEGREE⟩ b w ⦃ r =>
    ∀ j < 11, IsFq (2 * co b j) r.val[j]! ⦄ := by
  unfold mul_loop0
  refine fill11 _ id (fun _ _ => True) (fun j => IsFq (2 * co b j)) _ _ trivial ?_ ?_
  · rintro i it it' c hi e -
    simp only [mul_loop0.body, e, bind_tc_ok]
    step with read11 as ⟨x, ex⟩
    have := hb _ hi
    have r : field.ROOT.val = 2 := by unfold field.ROOT; rfl
    subst ex
    have : field.ROOT.val < q := by rw [r]; norm_num [q]
    step with Mldsa.mul_spec as ⟨v, v1, v2⟩
    step as ⟨w, ew⟩
    exact ⟨_, v, rfl, ⟨v1, by rw [v2, r]; rfl⟩, ew⟩
  · rintro it it' c e - h
    simp only [mul_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem term (x y : U32) (s : U64) (n : ℕ) (hx : x.val < q) (hy : y.val < q) (hs : s.val ≤ n * 2 ^ 46) (hn : n < 11) :
    let r := core.num.U64.wrapping_add s (core.num.U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))
    r.val ≤ (n + 1) * 2 ^ 46 ∧ (r.val : Fq) = s.val + x.val * y.val := by
  have p : x.val * y.val ≤ 2 ^ 46 := (Nat.mul_le_mul hx.le hy.le).trans (by norm_num [q])
  have e : (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))).val =
      s.val + x.val * y.val := by
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U32.cast_U64_val_eq, U32.cast_U64_val_eq,
      Mldsa.size64, Nat.mod_eq_of_lt (a := _ * _) (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [e]; omega, by rw [e]; push_cast; rfl⟩
theorem mul_low (a b : Words) (k n : Usize) (ha : Canonical a) (hb : Canonical b) (hk : k.val < 11) (hn : n.val = k.val + 1) :
    mul_loop1_loop0 ⟨0#usize, n⟩ a b k 0#u64 ⦃ s => s.val ≤ (k.val + 1) * 2 ^ 46 ∧
      (s.val : Fq) = ∑ i ∈ range (k.val + 1), co a i * co b (k.val - i) ⦄ := by
  unfold mul_loop1_loop0
  refine index_loop _ (fun m s => s.val ≤ m * 2 ^ 46 ∧ (s.val : Fq) = ∑ i ∈ range m, co a i * co b (k.val - i)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨s1, s2⟩
    simp only [mul_loop1_loop0.body, e, bind_tc_ok, lift]
    step with read11 as ⟨x, ex⟩
    step as ⟨d, ed⟩
    step with read11 as ⟨y, ey⟩
    obtain ⟨t1, t2⟩ := term x y s i.val (ex ▸ ha _ (by omega)) (ey ▸ hb _ (by omega)) s1 (by omega)
    exact ⟨_, rfl, t1, by rw [t2, s2, sum_range_succ, ex, ey, ed]; rfl⟩
  · rintro it it' s e h
    simp only [mul_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hn ▸ h⟩
theorem mul_high (a w : Words) (b : ℕ → Fq) (k n : Usize) (s : U64) (ha : Canonical a) (hw : ∀ j < 11, IsFq (2 * b j) w.val[j]!)
    (hk : k.val < 11) (hn : n.val = k.val + 1) (hs : s.val ≤ (k.val + 1) * 2 ^ 46) :
    mul_loop1_loop1 ⟨n, field.DEGREE⟩ a w k s ⦃ r => r.val ≤ 11 * 2 ^ 46 ∧
      (r.val : Fq) = s.val + ∑ i ∈ Ico (k.val + 1) 11, co a i * (2 * b (k.val + 11 - i)) ⦄ := by
  unfold mul_loop1_loop1
  have := degree
  refine index_loop _ (fun m r => k.val + 1 ≤ m ∧ r.val ≤ m * 2 ^ 46 ∧
    (r.val : Fq) = s.val + ∑ i ∈ Ico (k.val + 1) m, co a i * (2 * b (k.val + 11 - i))) _ _ _ _ (by omega)
    ⟨hn.ge, hn ▸ hs, by simp [hn]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨s0, s1, s2⟩
    simp only [mul_loop1_loop1.body, e, bind_tc_ok, lift]
    step with read11 as ⟨x, ex⟩
    step as ⟨d, ed⟩
    step as ⟨d', ed'⟩
    step with read11 as ⟨y, ey⟩
    have hy := hw d'.val (by omega)
    obtain ⟨t1, t2⟩ := term x y r i.val (ex ▸ ha _ (by omega)) (ey ▸ hy.1) s1 (by omega)
    refine ⟨_, rfl, by omega, t1, ?_⟩
    rw [t2, s2, sum_Ico_succ_top s0, ex, ey, hy.2, ed', ed, degree, add_assoc]; rfl
  · rintro it it' r e h
    simp only [mul_loop1_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, degree ▸ h.2⟩
@[step] theorem fq_mul_spec (a b : field.Fq11) (ha : Canonical a) (hb : Canonical b) :
    mul a b ⦃ x => Canonical x ∧ fq x = fq a * fq b ⦄ := by
  unfold mul
  step with mul_wrapped as ⟨w, hw⟩
  unfold mul_loop1
  refine ret ?_
  refine fill11 _ id (fun _ _ => True) (fun k => IsFq (∑ i ∈ range (k + 1), co a i * co b (k - i) +
    ∑ i ∈ Ico (k + 1) 11, co a i * (2 * co b (k + 11 - i)))) _ _ trivial ?_ ?_
  · rintro k it it' c hk e -
    simp only [mul_loop1.body, e, bind_tc_ok]
    step as ⟨n, en⟩
    step with mul_low a b k n ha hb hk en as ⟨s, s1, s2⟩
    step as ⟨m, em⟩
    step with mul_high a w (co b) k m s ha hw hk em s1 as ⟨r, r1, r2⟩
    step with Mldsa.reduce_spec as ⟨v, ev⟩
    step as ⟨u, eu⟩
    exact ⟨_, v, rfl, ⟨ev ▸ Nat.mod_lt _ (by norm_num [q]), by rw [ev, ZMod.natCast_mod, r2, s2]⟩, eu⟩
  · rintro it it' c e - h
    simp only [mul_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, (of_is h).1, (of_is h).2.trans (ev_mul _ _)⟩

/-! ## Inverses -/

@[step] theorem power_spec (x e : U32) (hx : x.val < q) : field.power x e ⦃ r => r.val < q ∧ (r.val : Fq) = x.val ^ e.val ⦄ := by
  unfold field.power field.power_loop
  refine loop.spec_decr_nat (fun s : U32 × U32 × U32 => s.2.2.val)
    (fun s => s.1.val < q ∧ s.2.1.val < q ∧ (s.1.val : Fq) * s.2.1.val ^ s.2.2.val = x.val ^ e.val) _ _ _ ?_
    ⟨by simp [q], hx, by simp⟩
  rintro ⟨r, b, n⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [field.power_loop.body, lift, bind_tc_ok]
  split
  · rename_i pos
    have pos : 0 < n.val := pos
    have bit : (n &&& 1#u32).val = n.val % 2 := by rw [UScalar.val_and]; exact Nat.and_one_is_mod _
    have split (r' : Fq) (h : r' = r.val * b.val ^ (n.val % 2)) : r' * (b.val * b.val) ^ (n.val / 2) = x.val ^ e.val := by
      rw [← h3, h, ← pow_two, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]
    split
    · rename_i o
      have o : n.val % 2 = 1 := by rw [← bit, o]; rfl
      step as ⟨r', a1, a2⟩
      step as ⟨b', b1, b2⟩
      step as ⟨n', e1⟩
      have e2 : n'.val = n.val / 2 := by rw [e1, Nat.shiftRight_eq_div_pow]
      exact ⟨a1, b1, by rw [b2, e2]; exact split _ (by rw [a2, o, pow_one]), by omega⟩
    · rename_i o
      have o : n.val % 2 = 0 := by
        by_contra z
        exact o (UScalar.eq_of_val_eq (by rw [bit]; show _ = 1; omega))
      simp only [bind_tc_ok]
      step as ⟨b', b1, b2⟩
      step as ⟨n', e1⟩
      have e2 : n'.val = n.val / 2 := by rw [e1, Nat.shiftRight_eq_div_pow]
      exact ⟨h1, b1, by rw [b2, e2]; exact split _ (by rw [o, pow_zero, mul_one]), by omega⟩
  · rename_i z
    have z : n.val = 0 := by scalar_tac
    simp only [spec_ok]
    exact ⟨h1, by rw [← h3, z, pow_zero, mul_one]⟩
@[step] theorem frobenius_spec (a : field.Fq11) (j : Usize) (ha : Canonical a) (hj : j.val < 11) :
    field.Fq11.frobenius a j ⦃ x => Canonical x ∧ fq x = fq a ^ q ^ j.val ⦄ := by
  unfold field.Fq11.frobenius
  have z : field.ZETA.val = 4690951 := by unfold field.ZETA; rfl
  step as ⟨i, ei⟩
  have ei' : i.val = j.val := by rw [ei]; scalar_tac
  have : field.ZETA.val < q := by rw [z]; norm_num [q]
  step with power_spec as ⟨s, s1, s2⟩
  rw [z, ei', Nat.cast_ofNat] at s2
  unfold field.Fq11.frobenius_loop
  refine ret ?_
  refine fill11 (σ := field.Fq11 × U32 × Words) _ (·.2.2) (fun k t => t.1 = a ∧ IsFq ((4690951 ^ j.val) ^ k) t.2.1)
    (fun k => IsFq (co a k * (4690951 ^ j.val) ^ k)) _ _ ⟨rfl, by simp [IsFq, q]⟩ ?_ ?_
  · rintro i it it' ⟨_, f, c⟩ hi e ⟨rfl, f1, f2⟩
    dsimp only at f1 f2
    simp only [field.Fq11.frobenius_loop.body, e, bind_tc_ok]
    step with read11 as ⟨x, ex⟩
    have := ha _ hi
    subst ex
    step as ⟨v, v1, v2⟩
    step as ⟨w, ew⟩
    step as ⟨g, g1, g2⟩
    exact ⟨_, v, rfl, rfl, ⟨g1, by rw [g2, f2, s2, pow_succ]⟩, ⟨v1, by rw [v2, f2]; rfl⟩, ew⟩
  · rintro it it' ⟨_, f, c⟩ e ⟨rfl, -⟩ h
    simp only [field.Fq11.frobenius_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, (of_is h).1, (of_is h).2.trans (ev_frob _ _)⟩
theorem inv_rest (a one : field.Fq11) (ha : Canonical a) (h : Canonical one ∧ fq one = 1) :
    inv_loop ⟨1#usize, field.DEGREE⟩ a one ⦃ r => Canonical r ∧ fq r = ∏ j ∈ Ico 1 11, fq a ^ q ^ j ⦄ := by
  unfold inv_loop
  have := degree
  refine index_loop _ (fun m r => 1 ≤ m ∧ Canonical r ∧ fq r = ∏ j ∈ Ico 1 m, fq a ^ q ^ j) _ _ _ _ (by simp [this])
    ⟨le_rfl, h.1, by simpa using h.2⟩ ?_ ?_
  · rintro i it it' r hi e ⟨s0, s1, s2⟩
    simp only [inv_loop.body, e, bind_tc_ok]
    step as ⟨f, f1, f2⟩
    step as ⟨g, g1, g2⟩
    exact ⟨_, rfl, by omega, g1, by rw [g2, s2, f2, prod_Ico_succ_top s0]⟩
  · rintro it it' r e h
    simp only [inv_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, degree ▸ h.2⟩
@[step] theorem fq_inv_spec (a : field.Fq11) (ha : Canonical a) : inv a ⦃ x => Canonical x ∧ fq x = (fq a)⁻¹ ⦄ := by
  unfold inv
  step as ⟨o, o1, o2⟩
  step with inv_rest a o ha ⟨o1, o2⟩ as ⟨r, r1, r2⟩
  step as ⟨f, f1, f2⟩
  step with read11 as ⟨n, en⟩
  have := Mldsa.Q_val
  step as ⟨i, ei⟩
  have hn : n.val < q := en ▸ f1 0 (by norm_num)
  step as ⟨p, p1, p2⟩
  step as ⟨x, x1, x2⟩
  refine ⟨x1, ?_⟩
  rw [x2, r2, p2, ei, this, en]
  exact norm_inv (fq a) (n := co f) (by rw [← r2, ← f2]; rfl)

end Refine.Nunatak.Keygen.Eleven
