import Refine.Glaze.Proof.Base
/-! # The link: sums and products in the cubic field -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Polynomial in
theorem coords_symm (a : Fin 3 → F) : Moulin.coords.symm a = ∑ l, a l • AdjoinRoot.root (X ^ 3 - C 7 : F[X]) ^ l.val := by
  rw [show Moulin.coords.symm a = Moulin.basis.equivFun.symm a from rfl, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Moulin.basis, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl
open Polynomial in
theorem symm_mul (a b : Fin 3 → F) : Moulin.coords.symm a * Moulin.coords.symm b = Moulin.coords.symm
    ![a 0 * b 0 + 7 * (a 1 * b 2 + a 2 * b 1), a 0 * b 1 + a 1 * b 0 + 7 * (a 2 * b 2), a 0 * b 2 + a 1 * b 1 + a 2 * b 0] := by
  have hY : AdjoinRoot.root (X ^ 3 - C 7 : F[X]) ^ 3 = 7 := by
    rw [root_X_pow_sub_C_pow]; exact map_ofNat _ 7
  simp only [coords_symm, Fin.sum_univ_three, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two]
  generalize algebraMap F Moulin.F = f
  generalize AdjoinRoot.root (X ^ 3 - C 7 : F[X]) = Y at *
  linear_combination (f (a 1) * f (b 2) + f (a 2) * f (b 1) + f (a 2) * f (b 2) * Y) * hY

theorem three_list {N : Usize} (a : Std.Array Fp N) (h : N.val = 3) : ∃ x y z, a.val = [x, y, z] :=
  List.length_eq_three.1 (a.property.trans h)
theorem three_three (x y z : F) : three [x, y, z] = Moulin.coords.symm ![x, y, z] := by
  unfold three; congr 1; funext j; fin_cases j <;> rfl
theorem threeOf_eq {a : Std.Array Fp 3#usize} {x y z} (h : a.val = [x, y, z]) :
    threeOf a = Moulin.coords.symm ![fp x, fp y, fp z] := by rw [threeOf, h]; exact three_three _ _ _
theorem canons_three {x y z : Fp} : Canons [x, y, z] ↔ Canon x ∧ Canon y ∧ Canon z := by simp [Canons]

@[step] theorem link_add_spec (a b) (ha : Canons a.val) (hb : Canons b.val) :
    link.add a b ⦃ r => Canons r.val ∧ threeOf r = threeOf a + threeOf b ⦄ := by
  obtain ⟨a0, a1, a2, ea⟩ := three_list a (by simp)
  obtain ⟨b0, b1, b2, eb⟩ := three_list b (by simp)
  rw [threeOf_eq ea, threeOf_eq eb]
  rw [eb, canons_three] at hb
  obtain ⟨_, _, _⟩ := hb
  rw [ea, canons_three] at ha
  obtain ⟨_, _, _⟩ := ha
  unfold link.add
  step* <;> simp_all only [List.getElem_cons_zero, List.getElem_cons_succ]
  refine ⟨canons_three.2 ⟨‹_›, ‹_›, ‹_›⟩, ?_⟩
  rw [threeOf_eq rfl, ← map_add]; congr 1; funext j; fin_cases j <;> simp [*]
@[step] theorem link_mul_spec (a b) (ha : Canons a.val) (hb : Canons b.val) :
    link.mul a b ⦃ r => Canons r.val ∧ threeOf r = threeOf a * threeOf b ⦄ := by
  obtain ⟨a0, a1, a2, ea⟩ := three_list a (by simp)
  obtain ⟨b0, b1, b2, eb⟩ := three_list b (by simp)
  rw [threeOf_eq ea, threeOf_eq eb]
  rw [eb, canons_three] at hb
  obtain ⟨_, _, _⟩ := hb
  rw [ea, canons_three] at ha
  obtain ⟨_, _, _⟩ := ha
  unfold link.mul
  step* <;> simp_all only [List.getElem_cons_zero, List.getElem_cons_succ]
  refine ⟨canons_three.2 ⟨‹_›, ‹_›, ‹_›⟩, ?_⟩
  rw [threeOf_eq rfl, symm_mul]; congr 1; funext j; fin_cases j <;> simp [*]
@[step] theorem link_scale_spec (a x) (ha : Canons a.val) (hx : Canon x) :
    link.scale a x ⦃ r => Canons r.val ∧ threeOf r = fp x • threeOf a ⦄ := by
  obtain ⟨a0, a1, a2, ea⟩ := three_list a (by simp)
  rw [threeOf_eq ea]
  rw [ea, canons_three] at ha
  obtain ⟨_, _, _⟩ := ha
  unfold link.scale
  step* <;> simp_all only [List.getElem_cons_zero, List.getElem_cons_succ]
  refine ⟨canons_three.2 ⟨‹_›, ‹_›, ‹_›⟩, ?_⟩
  rw [threeOf_eq rfl, ← map_smul]; congr 1; funext j; fin_cases j <;> simp [*, mul_comm]

theorem Canons.get {l : List Fp} (h : Canons l) {i : ℕ} (hi : i < l.length) : Canon l[i] := h _ (List.getElem_mem hi)
theorem Canons.get! {l : List Fp} (h : Canons l) {i : ℕ} (hi : i < l.length) : Canon l[i]! := by
  rw [getElem!_pos l i hi]; exact h.get hi
theorem Canons.of {l : List Fp} (h : ∀ i < l.length, Canon l[i]!) : Canons l := fun w hw => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [← getElem!_pos l i hi]; exact h i hi
theorem map_fp_inj {l m : List Fp} (hl : Canons l) (hm : Canons m) : l.map fp = m.map fp ↔ l = m :=
  ((Holds.of hl).inj (Holds.of hm)).symm
theorem ofFn_coords (a : Std.Array Fp 3#usize) : List.ofFn (Moulin.coords (threeOf a)) = a.val.map fp := by
  obtain ⟨x, y, z, e⟩ := three_list a (by simp)
  rw [threeOf_eq e, e, LinearEquiv.apply_symm_apply]; rfl
theorem fourOf_get (a : Std.Array Fp 4#usize) (j : Fin 4) : fourOf a j = fp a.val[j.val]! := by
  simp [fourOf, four, getElem!_pos]
theorem ofFn_fourOf (a) : List.ofFn (fourOf a) = a.val.map fp := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, fourOf_get, List.getElem_map, getElem!_pos]
theorem putF3_of (a) : putF3 (threeOf a) = putF (a.val.map fp) := by rw [putF3, ofFn_coords]
theorem threeOf_inj {a b} (ha : Canons a.val) (hb : Canons b.val) : threeOf a = threeOf b ↔ a = b :=
  ⟨fun h => (Array.eq_iff _ _).2 ((map_fp_inj ha hb).1 (by rw [← ofFn_coords, ← ofFn_coords, h])), fun h => h ▸ rfl⟩
theorem fourOf_inj {a b} (ha : Canons a.val) (hb : Canons b.val) : fourOf a = fourOf b ↔ a = b :=
  ⟨fun h => (Array.eq_iff _ _).2 ((map_fp_inj ha hb).1 (by rw [← ofFn_fourOf, ← ofFn_fourOf, h])), fun h => h ▸ rfl⟩
/-- Three words that hold zero hold the zero of the cubic field. -/
theorem threeOf_repeat (f : Fp) (h : fp f = 0) : threeOf (Array.repeat 3#usize f) = 0 := by
  rw [threeOf_eq (x := f) (y := f) (z := f) rfl, h, LinearEquiv.map_eq_zero_iff]
  funext j; fin_cases j <;> rfl

theorem CoinWords.e {c} (h : CoinWords c) : Canon c.e := h _ (by simp)
theorem CoinWords.mu {c} (h : CoinWords c) : Canons c.mu.val := fun w hw => h w (by simp [hw])
theorem CoinWords.key {c} (h : CoinWords c) : Canons c.key.val := fun w hw => h w (by simp [hw])
theorem CoinWords.macs {c} (h : CoinWords c) : Rows c.macs.val := fun a ha w hw => h w (by
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap]; exact .inr ⟨a, ha, hw⟩)

@[step] theorem share_spec (c lambda) (hc : CoinWords c) (hl : Canons lambda.val) :
    link.share c lambda ⦃ r => Canons r.val ∧ fourOf r = (coinOf c).link (fourOf lambda) ⦄ := by
  unfold link.share link.share_loop
  step as ⟨z, _, _⟩
  refine spec_mono (fill_loop _ (fun j v => Canon v ∧ fp v = fp c.mu.val[j]! + fp lambda.val[j]! * fp c.e) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 4 := hi
    have h1 := hc.mu.get (i := i.val) (by simpa using hi)
    have h2 := hl.get (i := i.val) (by simpa using hi)
    have h3 := hc.e
    simp only [link.share_loop.body, e, bind_tc_ok]
    rw [getElem!_pos c.mu.val _ (by simpa using hi), getElem!_pos lambda.val _ (by simpa using hi)]
    step* <;> simp_all only []
    exact ⟨f3, f3_post, f3_post1, rfl⟩
  · intro it it' x e
    simp [link.share_loop.body, e]
  · rintro r ⟨h, -⟩
    refine ⟨.of fun i hi => (h i (by simp) (by simpa using hi)).1, funext fun j => ?_⟩
    rw [fourOf_get, (h j (by simp) (by simp)).2]
    simp only [Coin.link, coinOf, fourOf_get]

@[step] theorem shares_spec (coins : Slice session.Coin) (lambda) (hc : ∀ c ∈ coins.val, CoinWords c) (hl : Canons lambda.val) :
    link.shares coins lambda ⦃ r => Rows r.val ∧ r.val.map fourOf = (coins.val.map coinOf).map (·.link (fourOf lambda)) ⦄ := by
  unfold link.shares link.shares_loop
  refine index_loop _ (fun k o => Rows o.val ∧ o.val.map fourOf = ((coins.val.take k).map coinOf).map (·.link (fourOf lambda)))
    _ _ _ _ (by simp) ⟨by simp [Rows], by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < coins.val.length := by simpa using hi
    have hn : o.val.length = i.val := by simpa [hi.le] using congrArg List.length h2
    have := coins.property
    simp only [link.shares_loop.body, e, bind_tc_ok]
    step as ⟨c, ec⟩
    have := hc c (ec ▸ List.getElem_mem hi)
    step as ⟨a, a1, a2⟩
    step as ⟨o', eo⟩
    refine ⟨o', rfl, ?_, ?_⟩
    · intro x hx
      rw [eo, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (h1 x) (· ▸ a1)
    · rw [eo, List.map_append, h2, List.take_succ_eq_append_getElem hi, ← ec]; simp [a2]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [link.shares_loop.body, e, bind_tc_ok]
    exact ⟨o, rfl, h1, by simpa using h2⟩

/-- One term of the check share. -/
def term (coins : List Coin) (lambda : Four) (links : List Four) (rho : List F3) (k : ℕ) (j : Fin 4) : F3 :=
  rho[4 * k + j.val]! * (coins[k]!.macs j.succ + lambda j • coins[k]!.macs 0 - links[k]! j • coins[k]!.key)
theorem map_get {α β : Type} [Inhabited β] (f : α → β) (l : List α) {i : ℕ} (h : i < l.length) : (l.map f)[i]! = f l[i] := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_map]

theorem check_row_spec (coins : Slice session.Coin) (lambda) (links : Slice (Std.Array Fp 4#usize))
    (rho : Slice (Std.Array Fp 3#usize)) (hc : ∀ c ∈ coins.val, CoinWords c) (hl : Canons lambda.val) (h1 : Rows links.val)
    (h2 : Rows rho.val) (n1 : links.length = coins.length) (n2 : rho.length = 4 * coins.length) (sum) (hs : Canons sum.val)
    (k : Usize) (hk : k.val < coins.length) :
    link.check_share_loop0_loop0 ⟨0#usize, 4#usize⟩ coins lambda links rho sum k ⦃ r => Canons r.val ∧ threeOf r = threeOf sum +
      ∑ j : Fin 4, term (coins.val.map coinOf) (fourOf lambda) (links.val.map fourOf) (rho.val.map threeOf) k.val j ⦄ := by
  unfold link.check_share_loop0_loop0
  let T : ℕ → F3 := fun j => term (coins.val.map coinOf) (fourOf lambda) (links.val.map fourOf) (rho.val.map threeOf) k.val (.ofNat 4 j)
  refine index_loop _ (fun n x => Canons x.val ∧ threeOf x = threeOf sum + ∑ j ∈ Finset.range n, T j) _ _ _ _ (by simp)
    ⟨hs, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨x1, x2⟩
    have hj : j.val < 4 := hj
    have hr := rho.property
    have hk' : k.val < coins.val.length := hk
    have hk2 : k.val < links.val.length := by simp only [Slice.length] at n1; omega
    have hk3 : 4 * k.val + j.val < rho.val.length := by simp only [Slice.length] at n2; omega
    have w := hc _ (List.getElem_mem hk')
    have w1 := w.macs _ (List.getElem_mem (l := coins.val[k.val].macs.val) (n := j.val + 1) (by simp; omega))
    have w2 := w.macs _ (List.getElem_mem (l := coins.val[k.val].macs.val) (n := 0) (by simp))
    have w3 := w.key
    have w4 := hl.get (i := j.val) (by simpa using hj)
    have w5 := (h1 _ (List.getElem_mem hk2)).get (i := j.val) (by simpa using hj)
    have w6 := h2 _ (List.getElem_mem hk3)
    simp only [link.check_share_loop0_loop0.body, e, bind_tc_ok]
    step* <;> simp_all only []
    refine ⟨sum1, rfl, sum1_post, ?_⟩
    have ej : Fin.ofNat 4 j.val = ⟨j.val, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    rw [sum1_post1, Finset.sum_range_succ, add_assoc]
    congr 2
    simp only [T, Glaze.term, ej, map_get _ _ hk', map_get _ _ hk2, map_get _ _ hk3, fourOf_get, coinOf, Fin.val_succ, Fin.val_zero]
    rw [getElem!_pos _ (j.val + 1) (by simp; omega), getElem!_pos _ 0 (by simp), getElem!_pos lambda.val _ (by simpa using hj),
      getElem!_pos (links.val[k.val]).val _ (by simpa using hj), neg_smul, ← sub_eq_add_neg (threeOf _ + _)]
  · rintro it it' x e ⟨x1, x2⟩
    simp only [link.check_share_loop0_loop0.body, e, bind_tc_ok]
    refine ⟨x, rfl, x1, ?_⟩
    rw [x2, show (4#usize).val = 4 from rfl, ← Fin.sum_univ_eq_sum_range T]
    simp [T]

@[step] theorem check_share_spec (_hw : Words64) (coins : Slice session.Coin) (lambda) (links : Slice (Std.Array Fp 4#usize))
    (rho : Slice (Std.Array Fp 3#usize)) (hc : ∀ c ∈ coins.val, CoinWords c) (hl : Canons lambda.val) (h1 : Rows links.val)
    (h2 : Rows rho.val) (n1 : links.length = coins.length) (n2 : rho.length = 4 * coins.length) :
    link.check_share coins lambda links rho ⦃ r => Canons r.val ∧
      threeOf r = checkShare (coins.val.map coinOf) (fourOf lambda) (links.val.map fourOf) (rho.val.map threeOf) ⦄ := by
  unfold link.check_share link.check_share_loop0
  step as ⟨z, z1, z2⟩
  refine index_loop _ (fun n x => Canons x.val ∧ threeOf x = ∑ k ∈ Finset.range n, ∑ j : Fin 4,
    term (coins.val.map coinOf) (fourOf lambda) (links.val.map fourOf) (rho.val.map threeOf) k j) _ _ _ _ (by simp)
    ⟨fun w hw => by simp at hw; exact hw ▸ z1, by rw [threeOf_repeat z (by simpa using z2)]; simp⟩ ?_ ?_
  · rintro k it it' x hk e ⟨x1, x2⟩
    simp only [link.check_share_loop0.body, e, bind_tc_ok]
    step with check_row_spec coins lambda links rho hc hl h1 h2 n1 n2 x x1 k (by simpa using hk) as ⟨y, y1, y2⟩
    exact ⟨y, rfl, y1, by rw [y2, x2, Finset.sum_range_succ]⟩
  · rintro it it' x e ⟨x1, x2⟩
    simp only [link.check_share_loop0.body, e, bind_tc_ok]
    exact ⟨x, rfl, x1, by rw [x2, checkShare]; simp [term]⟩

@[step] theorem in_window_spec (g) (hg : (setting g).Ok g) (x : Slice Fp) (h : Canons x.val) :
    session.in_window g x ⦃ r => r = true ↔ InWindow (setting g) (x.val.map fp) ⦄ := by
  unfold session.in_window
  step as ⟨z, z1, z2⟩
  have sum : session.in_window_loop ⟨0#usize, x.len⟩ x z ⦃ v => Canon v ∧ fp v = (x.val.map fp).sum ⦄ := by
    unfold session.in_window_loop
    refine index_loop _ (fun n v => Canon v ∧ fp v = ((x.val.take n).map fp).sum) _ _ _ _ (by simp) ⟨z1, by simpa using z2⟩ ?_ ?_
    · rintro i it it' v hi e ⟨v1, v2⟩
      have hi : i.val < x.val.length := by simpa using hi
      have := h.get hi
      simp only [session.in_window_loop.body, e, bind_tc_ok]
      step as ⟨f, ef⟩
      subst ef
      step as ⟨w, w1, w2⟩
      exact ⟨w, rfl, w1, by rw [w2, v2, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]; simp⟩
    · rintro it it' v e ⟨v1, v2⟩
      simp only [session.in_window_loop.body, e, bind_tc_ok]
      exact ⟨v, rfl, v1, by simpa using v2⟩
  step with sum as ⟨v, v1, v2⟩
  step as ⟨n, en⟩
  have hn : n.val < Moulin.P := en ▸ ZMod.val_lt _
  step as ⟨m, em⟩
  have hm : m.val = n.val := by
    rw [em, UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits, Moulin.P] at hn ⊢; omega)
  have hw := hg.window
  simp only [setting] at hw
  unfold InWindow
  rw [← v2, ← en, ← hm]
  simp only [setting]
  split
  · step as ⟨s, es⟩
    scalar_tac
  · simp only [spec_ok]; scalar_tac

end Refine.Glaze
