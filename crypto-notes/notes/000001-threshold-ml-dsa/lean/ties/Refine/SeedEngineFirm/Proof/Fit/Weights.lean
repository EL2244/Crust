import Refine.SeedEngineFirm.Proof.Fit.Rows
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Short
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Gr
/-! # Points and weights -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
variable {σ β : Type} {t : keys.Terms}

/-- The same loop over all holders. -/
theorem each_loop (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : List ℕ → σ → Prop) (post : β → Prop) {H : ℕ} {all : List Usize}
    (ha : nats all = listed H) (b : Usize) (hb : b.val = all.length) (s : σ) (h0 : I [] s)
    (hs : ∀ (i : Usize) it it' x l, i.val < all.length → (all[i.val]!).val = (listed H)[i.val]! → i.val < (listed H).length →
      (all[i.val]!).val ∈ members H → nextOf it = ok (some i, it') → I l x →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ I (l ++ [(all[i.val]!).val]) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → I (listed H) x → body (it, x) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ :=
  part_loop body I post ha subset_rfl b hb s h0 (fun i it it' x l h1 h2 h3 h4 _ e h =>
    spec_mono (hs i it it' x l h1 h2 h3 h4 e h) fun r hr => by rwa [if_pos (mem_members.1 h4).2]) hd
theorem prod_listed {M : Type} [CommMonoid M] (U : ℕ) (g : ℕ → M) : ((listed U).map g).prod = ∏ j ∈ members U, g j := by
  rw [← listed_toFinset, List.prod_toFinset _ (listed_nodup U)]

/-- The point is that of a holder or of a slot, or of the slot after the last if far holds. -/
def Reads (t : keys.Terms) (far : Prop) : At → Prop
  | .Holder v => v.val < t.n.val
  | .Slot s => s.val < t.slots.val ∨ far ∧ s.val = t.slots.val
theorem Reads.near {far a} (h : Reads t far a) (no : ¬ far) : Reads t False a := by
  cases a
  exacts [h, h.imp_right fun k => absurd k.1 no]
/-- A product in E returns on all bytes. -/
theorem mul_any {e m} (he : IsSmall e m) (a b : U8) : small.Small.mul e a b ⦃ r => ∀ x y, IsE m a x → IsE m b y → IsE m r (x * y) ⦄ := by
  have hb := he.1.bounds
  have hm := he.2.1
  have double (a : U8) : small.Small.double e a ⦃ _ => True ⦄ := by
    unfold small.Small.double
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have : i2.val = 2 ^ m := by
      have : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hb.2.1
      rw [h2, hm, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
    have := Nat.two_pow_pos m
    step*
  have total : small.Small.mul e a b ⦃ _ => True ⦄ := by
    unfold small.Small.mul small.Small.mul_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · rintro c it it' ⟨out, p⟩ hc n -
      simp only [small.Small.mul_loop.body, n, bind_tc_ok]
      step as ⟨i2, e2⟩
      simp only [Std.lift, bind_tc_ok]
      split <;> rw [bind_tc_ok] <;> exact spec_bind (double p) fun q _ => (spec_ok _).2 ⟨_, rfl⟩
    · rintro it it' ⟨out, p⟩ n -
      simp [small.Small.mul_loop.body, n]
  obtain ⟨r, e', -⟩ := spec_imp_exists total
  rw [e', spec_ok]
  intro x y ha hb
  simpa only [e', spec_ok] using mulE_spec e a b he ha hb
theorem sizes (h : Valid t) : t.n.val ≤ 31 ∧ t.n.val < 2 ^ degreeOf t ∧ 2 ^ degreeOf t ≤ 256 ∧ t.slots.val ≤ 16 ∧ 2 * t.f.val < t.n.val := by
  have d := degree_of h
  have : 2 ^ degreeOf t ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) d.1.bounds.2.1
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := h
  omega
theorem cast8 {ty} {x : UScalar ty} (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem cast32 {ty} {x : UScalar ty} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem cast64 {ty} {x : UScalar ty} (h : x.val < 2 ^ 64) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem isQ_zero : IsQ 0#u32 0 := ⟨by decide, by simp [res]⟩

theorem point_spec (h : Valid t) {far} (a : At) (ha : Reads t far a) : firm.fit.point t a ⦃ x y z =>
    (Reads t False a → IsE (degreeOf t) x (pointAt t a).k) ∧ IsQ y (pointAt t a).q ∧ IsS z (pointAt t a).s ⦄ := by
  have s := sizes h
  unfold firm.fit.point
  cases a <;> rename_i v <;> simp only [Reads] at ha <;> simp only [Std.lift, bind_tc_ok]
  · have c8 := cast8 (x := v) (by omega)
    have c32 := cast32 (x := v) (by omega)
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨fun _ => isE_point s.2.1 ha (by omega), Residue.isQ_of_val (by omega) (by show _ < 8380417; omega), isS_of_val (by omega) (by omega)⟩
  · have c32 := cast32 (x := v) (by omega)
    have slot : keys.Terms.slot t v ⦃ x => v.val < t.slots.val → IsE (degreeOf t) x (slotE t v.val) ⦄ := by
      by_cases c : v.val < t.slots.val
      · exact spec_mono (slot_spec t v h c) fun _ k _ => k
      · have := @usize_big
        unfold keys.Terms.slot
        split <;> step*
    step with slot as ⟨x, hx⟩
    step with subQ_spec _ _ isQ_zero (Residue.isQ_of_val c32 (by show _ < 8380417; omega)) as ⟨y, hy⟩
    step with fp.sub_spec _ _ isS_zero (isS_of_val c32 (by omega)) as ⟨z, hz⟩
    exact ⟨fun k => hx (by simpa [Reads] using k), by rwa [zero_sub] at hy, by rwa [zero_sub] at hz⟩
theorem weight_spec (h : Valid t) (U : U32) (j : Usize) {far} (a : At) (ha : Reads t far a) (hU : U.val < 2 ^ t.n.val) (hj : j.val < t.n.val) :
    firm.fit.weight t U j a ⦃ x y z => (Reads t False a → IsE (degreeOf t) x (share (pointE (degreeOf t)) (members U.val) (pointAt t a).k j.val)) ∧
      IsQ y (share pointQ (members U.val) (pointAt t a).q j.val) ∧ IsS z (share pointS (members U.val) (pointAt t a).s j.val) ⦄ := by
  have s := sizes h
  unfold firm.fit.weight firm.fit.weight_loop
  step as ⟨e, he⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨V, hV⟩
  have hV := without_eq (U := U) (by omega) hb hc hV
  step as ⟨all, hall⟩
  step with point_spec h a ha as ⟨p, hx, hy, hz⟩
  obtain ⟨x, y, z⟩ := p
  let g {R : Type} [CommRing R] (p : ℕ → R) (z : R) (L : List ℕ) := (L.map fun l => (z - p l) * Ring.inverse (p j.val - p l)).prod
  refine each_loop _ (fun L (w : U8 × U32 × U32) => (Reads t False a → IsE (degreeOf t) w.1 (g (pointE (degreeOf t)) (pointAt t a).k L)) ∧
    IsQ w.2.1 (g pointQ (pointAt t a).q L) ∧ IsS w.2.2 (g pointS (pointAt t a).s L)) _ hall _ (by simp) _ ⟨fun _ => isE_one he.1, Residue.isQ_one, isS_one⟩ ?_ ?_
  · rintro i it it' ⟨u, v, w⟩ L hi - - m nx ⟨h1, h2, h3⟩
    have lt := members_lt hU (mem_of_mem_erase (hV ▸ m))
    simp only [firm.fit.weight_loop.body, nx, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i hi, Std.lift]
    generalize all.val[i.val]! = l at lt ⊢
    have c1 := cast32 (x := l) (by omega)
    have c2 := cast32 (x := j) (by omega)
    step as ⟨p, hp⟩
    step as ⟨o, ho⟩
    have ep : IsE (degreeOf t) (UScalar.cast .U8 p) (pointE _ l.val) := isE_point s.2.1 lt (by rw [cast8 (by omega)]; omega)
    have lo : (o ^^^ p).val < 2 ^ degreeOf t := by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (by omega) (by omega)
    have eo : IsE (degreeOf t) (UScalar.cast .U8 (o ^^^ p)) (pointE (degreeOf t) j.val - pointE (degreeOf t) l.val) := by
      rw [IsE, cast8 (by omega), CharTwo.sub_eq_add, UScalar.val_xor, Rings.inE_xor, ho, hp, c1, c2]
      exact ⟨by simpa [ho, hp, c1, c2] using lo, rfl⟩
    have qp : IsQ p (pointQ l.val) := Residue.isQ_of_val (by omega) (by show _ < 8380417; omega)
    have qo : IsQ o (pointQ j.val) := Residue.isQ_of_val (by omega) (by show _ < 8380417; omega)
    have sp : IsS p (pointS l.val) := isS_of_val (by omega) (by omega)
    have so : IsS o (pointS j.val) := isS_of_val (by omega) (by omega)
    step with inverseE_spec e _ he eo as ⟨a1, k1⟩
    step with mul_any he as ⟨a2, k2⟩
    step with mul_any he as ⟨a3, k3⟩
    replace k3 := fun near => k3 _ _ (h1 near) (k2 _ _ ((hx near).xor ep) k1)
    step with subQ_spec _ _ hy qp as ⟨b1, l1⟩
    step with subQ_spec _ _ qo qp as ⟨b2, l2⟩
    step with inverseQ_spec _ l2.1 as ⟨b3, l3⟩
    step with mulQ_spec _ _ l1 l3 as ⟨b4, l4⟩
    step with mulQ_spec _ _ h2 l4 as ⟨b5, l5⟩
    step with fp.sub_spec _ _ hz sp as ⟨d1, m1⟩
    step with fp.sub_spec _ _ so sp as ⟨d2, m2⟩
    step with fp.inverse_spec _ m2 as ⟨d3, m3⟩
    step with fp.mul_spec _ _ m1 m3 as ⟨d4, m4⟩
    step with fp.mul_spec _ _ h3 m4 as ⟨d5, m5⟩
    rw [l2.2] at l5
    rw [← CharTwo.sub_eq_add (pointAt t a).k] at k3
    simp only [g, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    exact ⟨_, rfl, k3, l5, m5⟩
  · rintro it it' ⟨u, v, w⟩ nx h
    simp only [firm.fit.weight_loop.body, nx, bind_tc_ok]
    simp only [g, prod_listed, hV] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem point_wide_spec (h : Valid t) (a : At) (ha : Reads t False a) : firm.fit.point_wide t a ⦃ x y => x.val < 2 ^ degreeOf t ∧
    (∀ n, digits (zetaL (degreeOf t) n) x.val = (pointAt t a).l n) ∧ Large.IsP y (pointAt t a).g ⦄ := by
  have s := sizes h
  have big : 40 < Large.P := by decide
  unfold firm.fit.point_wide
  cases a <;> rename_i v <;> simp only [Reads, false_and, or_false] at ha <;> simp only [Std.lift, bind_tc_ok]
  · have c8 := cast8 (x := v) (by omega)
    have c64 := cast64 (x := v) (by omega)
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    exact ⟨by omega, fun n => by rw [hx, c8]; rfl, Large.isP_of_val (by omega) (by omega)⟩
  · have c64 := cast64 (x := v) (by omega)
    step as ⟨x, hx⟩
    step with Large.subP _ _ Large.isP_zero (Large.isP_of_val c64 (by omega)) as ⟨y, hy⟩
    refine ⟨hx.1, fun n => ?_, by rwa [zero_sub] at hy⟩
    have d := degree_of h
    have e := hx.2
    show _ = slotZ t n v.val
    unfold slotE at e
    unfold slotZ
    split at e <;> rename_i c
    · rw [if_pos c, inE_inj d.1 hx.1 (b := 0) (by positivity) (e.trans (digits_zero _).symm), digits_zero]
    · rw [if_neg c, inE_inj d.1 hx.1 (by omega) e]
theorem weight_large_spec (U : U32) (j : Usize) (x : U64) {y} (hx : Large.IsP x y) (hj : j.val < 32) :
    firm.fit.weight_large U j x ⦃ r => Large.IsP r (share Large.pointP (members U.val) y j.val) ⦄ := by
  have big : 40 < Large.P := by decide
  unfold firm.fit.weight_large
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨V, hV⟩
  have hV := without_eq (U := U) hj hb hc hV
  step as ⟨all, hall⟩
  have main : firm.fit.weight_large_loop ⟨0#usize, all.len⟩ j x all 1#u64 1#u64 ⦃ a b =>
      Large.IsP a (∏ l ∈ members V.val, (y - Large.pointP l)) ∧ Large.IsP b (∏ l ∈ members V.val, (Large.pointP j.val - Large.pointP l)) ⦄ := by
    unfold firm.fit.weight_large_loop
    refine each_loop _ (fun L (w : U64 × U64) => Large.IsP w.1 (L.map fun l => y - Large.pointP l).prod ∧
      Large.IsP w.2 (L.map fun l => Large.pointP j.val - Large.pointP l).prod) _ hall _ (by simp) _ ⟨Large.isP_one, Large.isP_one⟩ ?_ ?_
    · rintro i it it' ⟨u, v⟩ L hi - - m nx ⟨h1, h2⟩
      have lt := (mem_members.1 m).1
      simp only [firm.fit.weight_large_loop.body, nx, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i hi, Std.lift]
      generalize all.val[i.val]! = l at lt ⊢
      have c1 := cast64 (x := l) (by omega)
      have c2 := cast64 (x := j) (by omega)
      step as ⟨p, hp⟩
      step with Large.subP _ _ hx (Large.isP_of_val (a := p) (n := l.val + 1) (by omega) (by omega)) as ⟨a1, k1⟩
      step with Large.mulP _ _ h1 k1 as ⟨a2, k2⟩
      step with Large.subP _ _ (Large.isP_of_val c2 (by omega)) (Large.isP_of_val c1 (by omega)) as ⟨b1, l1⟩
      step with Large.mulP _ _ h2 l1 as ⟨b2, l2⟩
      exact ⟨_, rfl, by simpa [Large.pointP] using k2, by simpa [Large.pointP] using l2⟩
    · rintro it it' ⟨u, v⟩ nx h
      simp only [firm.fit.weight_large_loop.body, nx, bind_tc_ok]
      simp only [prod_listed] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with main as ⟨o, u, ho, hu⟩
  step with Large.inverseP_spec _ hu.1 as ⟨v, hv⟩
  refine spec_mono (Large.mulP _ _ ho hv) fun r hr => ?_
  rwa [hu.2, inverse_prod, ← prod_mul_distrib, hV] at hr
/-- The weight in the Galois ring, read in the check ring. -/
theorem lagrange_wide (h : Valid t) {e} (he : IsSmall e (degreeOf t)) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 64) (U : U32) (j : Usize) (a : U8)
    (ha : a.val < 2 ^ degreeOf t) (hU : U.val < 2 ^ t.n.val) (hj : j.val < t.n.val) : gr.lagrange e U j a ⦃ r =>
      intoL _ n (elG (degreeOf t) n r) = share (pointZ (degreeOf t) n) (members U.val) (digits (zetaL (degreeOf t) n) a.val) j.val ⦄ := by
  have s := sizes h
  refine spec_mono (Gr.lagrange_spec hn he _ U j a s.2.1 hU ha hj (by omega)) fun r hr => ?_
  rw [← embedL_eq he.1 h1, Gr.elG_eq, hr.2, embedL_weight he.1 h1 s.2.1 hU hj, embedL_digits]; rfl

end Refine.SeedEngineFirm.Proof.Fit
