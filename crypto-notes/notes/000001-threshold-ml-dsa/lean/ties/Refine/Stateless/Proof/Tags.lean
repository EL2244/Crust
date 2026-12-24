import Refine.Stateless.Proof.Pieces
import Refine.Nunatak.Proof.KeyTags
/-! # Tags on single polynomials, through the vector tags of the three-party signer -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (IsPair IsTag IsTags IsChi IsChallenge RustTag slice_read set_at zeros nats_iff below_iff clone32
  vec_zeroize_spec flat_get zero_tag)

theorem bang {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm

/-! ## The rows of χ and a value on one polynomial -/

theorem place_lt (p : Poly) : place p < 11 := by rcases p with p | p <;> have := p.2 <;> simp only [place] <;> omega
theorem div_pair {n : ℕ} (r : Fin n) (e : Fin 256) : (finProdFinEquiv (r, e)).divNat = r :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, e))
theorem mod_pair {n : ℕ} (r : Fin n) (e : Fin 256) : (finProdFinEquiv (r, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, e))
/-- A value by polynomials as a pair of vectors. -/
def pairOf (v : Polys) : Nunatak.Protocol.ModPair := (v.resp, v.low)
/-- χ by rows. -/
def chiOf (χ : Poly → Fin 9 → Fin 256 → Fq) : Nunatak.Protocol.Chi := fun r => pairOf fun p => χ p r
theorem sum_flat {n : ℕ} (f : Fin n → Fin 256 → Fq) : ∑ i : Fin (n * 256), f i.divNat i.modNat = ∑ p, ∑ k, f p k := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp fun i : Fin (n * 256) => f i.divNat i.modNat]
  exact Finset.sum_congr rfl fun ⟨r, e⟩ _ => by rw [div_pair, mod_pair]
theorem apply_one (κ : TagKey) (p : Poly) (v : Fin 256 → Fq) :
    Nunatak.Protocol.applyChi (chiOf κ.1) (pairOf (Pi.single p v)) = applyChi κ p v := by
  funext r
  have : Nunatak.Protocol.applyChi (chiOf κ.1) (pairOf (Pi.single p v)) r =
      ∑ p', ∑ k, κ.1 p' r k * (Pi.single p v : Polys) p' k := by
    rw [Fintype.sum_sum_type, ← sum_flat fun a k => κ.1 (.inl a) r k * (Pi.single p v : Polys) (.inl a) k,
      ← sum_flat fun a k => κ.1 (.inr a) r k * (Pi.single p v : Polys) (.inr a) k]
    rfl
  rw [this, Finset.sum_eq_single p (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp), Pi.single_eq_same]
  rfl
theorem scale_one {n : ℕ} (c : Fin 256 → ℤ) (x y : Vec n Fq) (i : Fin (n * 256))
    (h : ∀ e, x (finProdFinEquiv (i.divNat, e)) = y (finProdFinEquiv (i.divNat, e))) : scale c x i = scale c y i := by
  simp only [scale, ringMul, h]
theorem scale_zero' {n : ℕ} (c : Fin 256 → ℤ) (x : Vec n Fq) (i : Fin (n * 256))
    (h : ∀ e, x (finProdFinEquiv (i.divNat, e)) = 0) : scale c x i = 0 := by
  simp only [scale, ringMul, h, mul_zero, Finset.sum_const_zero]
theorem pair_eta {n : ℕ} (i : Fin (n * 256)) : finProdFinEquiv (i.divNat, i.modNat) = i := finProdFinEquiv.apply_symm_apply i
theorem half {n : ℕ} (c : Fin 256 → ℤ) (emb : Fin n → Poly) (p : Poly) (w : Fin 256 → Fq) (x : Vec n Fq)
    (hx : ∀ r, p = emb r → ∀ k, w k = x (finProdFinEquiv (r, k))) (i : Fin (n * 256)) :
    scale c (fun j : Fin (n * 256) => (Pi.single p w : Polys) (emb j.divNat) j.modNat) i =
      if p = emb i.divNat then scale c x i else 0 := by
  split_ifs with e
  · exact scale_one c _ x i fun k => by rw [div_pair, mod_pair, ← e, Pi.single_eq_same, hx _ e]
  · exact scale_zero' c _ i fun k => by rw [div_pair, Pi.single_eq_of_ne (Ne.symm e)]; rfl
theorem keyPart_one (c : Fin 256 → ℤ) (s : KeyPiece) (p : Poly) :
    Nunatak.Protocol.keyPart c (pairOf (Pi.single p (polys s.1 s.2 p))) = pairOf (Pi.single p (keyPart c s p)) := by
  have h1 := half c .inl p (polys s.1 s.2 p) s.1 fun r e k => by rw [e]; rfl
  have h2 := half c .inr p (polys s.1 s.2 p) s.2 fun r e k => by rw [e]; rfl
  unfold Nunatak.Protocol.keyPart pairOf Polys.resp Polys.low
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only
    rw [Pi.smul_apply, h1 i]
    split_ifs with e
    · simp only [e, Pi.single_eq_same, keyPart, polys, pair_eta, Pi.smul_apply]
    · simp only [Pi.single_eq_of_ne (Ne.symm e), smul_zero, Pi.zero_apply]
  · dsimp only
    rw [Pi.neg_apply, Pi.smul_apply, h2 i]
    split_ifs with e
    · simp only [e, Pi.single_eq_same, keyPart, polys, pair_eta, Pi.smul_apply, Pi.neg_apply]
    · simp only [Pi.single_eq_of_ne (Ne.symm e), smul_zero, neg_zero, Pi.zero_apply]
theorem combine_eq (c : Fin 256 → ℤ) (U : Fin 256 → Tag) : Nunatak.Protocol.combine c U = ∑ k, (c k : Fq) • U k := by
  simp only [Nunatak.Protocol.combine, Int.cast_smul_eq_zsmul]

theorem IsRows.chi {c : nunatak.tags.Chi} {χ} (h : IsRows c.values.val χ) : IsChi c (chiOf χ) := by
  have len : (Nunatak.chiWords (chiOf χ)).length = 9 * 2816 := by
    simp only [Nunatak.chiWords, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_append, List.length_ofFn,
      List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine List.ext_getElem? fun n => ?_
  by_cases hn : n < 9 * 2816
  · obtain ⟨r, j, hj, rfl⟩ : ∃ (r : Fin 9) (j : ℕ), j < 2816 ∧ n = r.val * 2816 + j :=
      ⟨⟨n / 2816, by omega⟩, n % 2816, by omega, by simp only; omega⟩
    have e1 : (nats c.values.val)[r.val * 2816 + j]? = some (c.values.val[r.val * 2816 + j]!).val := by
      rw [nats, List.getElem?_map, List.getElem?_eq_getElem (by rw [h.1]; exact hn), bang]; rfl
    rw [e1, Nunatak.chiWords, flat_get _ (L := 2816) (fun _ => by rw [List.length_append, List.length_ofFn, List.length_ofFn]) r j hj]
    by_cases hl : j < 1280
    · rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hl), List.getElem?_ofFn, dif_pos hl]
      have := h.2 (.inl (⟨j, hl⟩ : Fin (5 * 256)).divNat) r (⟨j, hl⟩ : Fin (5 * 256)).modNat
      simp only [place, Fin.coe_divNat, Fin.coe_modNat] at this
      rw [show r.val * 2816 + j = 2816 * r.val + 256 * (j / 256) + j % 256 by omega, this]; rfl
    · have hr : j - 1280 < 6 * 256 := by omega
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn, List.getElem?_ofFn, dif_pos hr]
      have := h.2 (.inr (⟨j - 1280, hr⟩ : Fin (6 * 256)).divNat) r (⟨j - 1280, hr⟩ : Fin (6 * 256)).modNat
      simp only [place, Fin.coe_divNat, Fin.coe_modNat] at this
      rw [show r.val * 2816 + j = 2816 * r.val + 256 * (5 + (j - 1280) / 256) + (j - 1280) % 256 by omega, this]; rfl
  · rw [List.getElem?_eq_none (by rw [nats_length, h.1]; omega), List.getElem?_eq_none (by rw [len]; omega)]

/-! ## The calls -/

theorem poly_val : tags.POLY.val = 256 := by unfold tags.POLY; rfl
theorem place_spec (out : Slice U32) (a : Usize) (v : Slice U32) (f : Usize) (ha : a.val + 256 ≤ out.val.length)
    (hf : f.val + 256 ≤ v.val.length) : tags.place out a v f ⦃ y => y.val.length = out.val.length ∧
      ∀ j, y.val[j]! = if a.val ≤ j ∧ j < a.val + 256 then v.val[f.val + (j - a.val)]! else out.val[j]! ⦄ := by
  have hp := poly_val
  unfold tags.place tags.place_loop
  refine index_loop _ (fun k (y : Slice U32) => y.val.length = out.val.length ∧
    ∀ j, y.val[j]! = if a.val ≤ j ∧ j < a.val + k then v.val[f.val + (j - a.val)]! else out.val[j]!) _ _ _ _ (by simp)
    ⟨rfl, fun j => by rw [if_neg (by simp)]⟩ ?_ ?_
  · intro i it it' y hi e ⟨ly, hy⟩
    have := out.property; have := v.property
    simp only [tags.place_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step with slice_read as ⟨u, eu⟩
    step as ⟨i2, e2⟩
    step as ⟨s, es⟩
    refine ⟨_, rfl, by rw [es]; simpa using ly, fun j => ?_⟩
    rw [es, Slice.set_val_eq, set_at _ _ _ _ (by omega), hy j]
    split_ifs <;> first | rfl | omega | skip
    rw [eu, e1]; congr 2; omega
  · intro it it' y e h
    simp only [tags.place_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp ▸ h⟩

theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    Std.lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ x, (back x).val = x.val ⦄ :=
  (WP.spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp
theorem alone_spec (p : Usize) (v : Slice U32) (f : Usize) {r : Poly} {w : Fin 256 → Fq} (hp : p.val = place r)
    (hf : f.val + 256 ≤ v.val.length) (hw : ∀ k : Fin 256, (v.val[f.val + k.val]!).val = (w k).val) :
    tags.alone p v f ⦃ x1 x2 => IsPair x1.deref.val x2.deref.val (pairOf (Pi.single r w)) ⦄ := by
  have hn := nonce_len; have hc := commit_len; have hL := L_val; have hP := poly_val
  have zero (n j : ℕ) : ((List.replicate n 0#u32)[j]!).val = 0 := by
    by_cases h : j < n
    · rw [← bang _ _ (by simpa using h), List.getElem_replicate]; rfl
    · rw [getElem!_neg _ _ (by simpa using h)]; rfl
  unfold tags.alone
  step with zeros _ clone32 as ⟨x1, e1⟩
  step with zeros _ clone32 as ⟨x2, e2⟩
  rcases r with r | r
  · have hr := r.2
    simp only [place] at hp
    rw [if_pos (by scalar_tac)]
    step with deref_mut_spec as ⟨s, back, es, eb⟩
    step as ⟨i, ei⟩
    rw [hP] at ei
    step with place_spec s i v f (by rw [es, e1]; simp; omega) hf as ⟨y, ly, hy⟩
    refine ⟨below_iff.2 ⟨by rw [deref_val, eb, ly, es, e1, List.length_replicate, hn], fun j => ?_⟩,
      below_iff.2 ⟨by rw [deref_val, e2, List.length_replicate, hc], fun j => ?_⟩⟩
    · have : (back y).deref.val = y.val := by simp [eb]
      rw [this, hy, es, e1]
      show _ = ((Pi.single (.inl r) w : Polys) (.inl j.divNat) j.modNat).val
      split_ifs with c
      · rw [show j.divNat = r from Fin.ext (by simp only [Fin.coe_divNat]; omega), Pi.single_eq_same, ← hw]
        congr 3; simp only [Fin.coe_modNat]; omega
      · rw [zero, Pi.single_eq_of_ne (fun h => c (by have := congrArg place h; simp only [place, Fin.coe_divNat] at this; omega))]
        rfl
    · have : x2.deref.val = x2.val := by simp
      rw [this, e2, zero]
      show _ = ((Pi.single (.inl r) w : Polys) (.inr j.divNat) j.modNat).val
      rw [Pi.single_eq_of_ne (by simp)]; rfl
  · have hr := r.2
    simp only [place] at hp
    rw [if_neg (by scalar_tac)]
    step with deref_mut_spec as ⟨s, back, es, eb⟩
    step as ⟨i0, e0⟩
    step as ⟨i, ei⟩
    rw [hP] at ei
    step with place_spec s i v f (by rw [es, e2]; simp; omega) hf as ⟨y, ly, hy⟩
    refine ⟨below_iff.2 ⟨by rw [deref_val, e1, List.length_replicate, hn], fun j => ?_⟩,
      below_iff.2 ⟨by rw [deref_val, eb, ly, es, e2, List.length_replicate, hc], fun j => ?_⟩⟩
    · have : x1.deref.val = x1.val := by simp
      rw [this, e1, zero]
      show _ = ((Pi.single (.inr r) w : Polys) (.inl j.divNat) j.modNat).val
      rw [Pi.single_eq_of_ne (by simp)]; rfl
    · have : (back y).deref.val = y.val := by simp [eb]
      rw [this, hy, es, e2]
      show _ = ((Pi.single (.inr r) w : Polys) (.inr j.divNat) j.modNat).val
      split_ifs with c
      · rw [show j.divNat = r from Fin.ext (by simp only [Fin.coe_divNat]; omega), Pi.single_eq_same, ← hw]
        congr 3; simp only [Fin.coe_modNat]; omega
      · rw [zero, Pi.single_eq_of_ne (fun h => c (by have := congrArg place h; simp only [place, Fin.coe_divNat] at this; omega))]
        rfl

/-- The 256 tags of one polynomial. -/
theorem window_spec (u : Slice RustTag) (a b : Usize) {U : Poly → Fin 256 → Tag} {r : Poly} (hu : IsLasting u.val U)
    (ha : a.val = 256 * place r) (hb : b.val = a.val + 256) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ u ⦃ s => IsTags s.val (U r) ⦄ := by
  have := place_lt r
  have l := hu.1
  step as ⟨s, es⟩
  have ls : s.val.length = 256 := by rw [es]; simp [List.slice]; omega
  refine ⟨ls, fun k => ?_⟩
  have := hu.2 r k
  rw [← bang _ _ (by omega)] at this
  rw [← bang _ _ (by omega)]
  simpa [es, List.slice, ha] using this

@[step] theorem poly_tag_spec (c : nunatak.tags.Chi) (p : Usize) (x : Slice U32) {κ : TagKey} {r : Poly} {v : Fin 256 → Fq}
    (hc : IsRows c.values.val κ.1) (hp : p.val = place r) (hx : Below q x.val v) :
    tags.poly_tag c p x ⦃ y => IsTag y (applyChi κ r v) ⦄ := by
  obtain ⟨lx, hx⟩ := below_iff.1 hx
  unfold tags.poly_tag
  refine spec_bind (alone_spec p x 0#usize hp (by simp [lx]) fun k => by simpa using hx k) ?_
  rintro ⟨x1, x2⟩ h
  refine spec_bind (Nunatak.apply_spec c _ _ hc.chi h) fun t ht => ?_
  exact spec_bind (vec_zeroize_spec _ x1) fun _ _ => spec_bind (vec_zeroize_spec _ x2) fun _ _ =>
    (spec_ok _).2 (apply_one κ r v ▸ ht)

theorem listed {l : Slice Usize} {ps : List Poly} (h : nats l.val = ps.map place) : l.val.length = ps.length ∧
    ∀ i (hi : i < ps.length), (l.val[i]!).val = place ps[i] := by
  have e : l.val.length = ps.length := by simpa using congrArg List.length h
  refine ⟨e, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  rw [← bang _ _ (by omega)]
  simpa [nats, hi, e] using this
theorem tag_at {b : List RustTag} {ps : List Poly} {τ : Poly → Tag} (h : List.Forall₂ IsTag b (ps.map τ)) :
    b.length = ps.length ∧ ∀ i (hi : i < ps.length), IsTag b[i]! (τ ps[i]) := by
  have e : b.length = ps.length := by simpa using h.length_eq
  refine ⟨e, fun i hi => ?_⟩
  have := (List.forall₂_iff_get.1 h).2 i (by omega) (by simpa using hi)
  rw [← bang _ _ (by omega)]
  simpa using this
theorem sum_take (ps : List Poly) (f : Poly → Tag) (i : ℕ) (hi : i < ps.length) :
    ((ps.take (i + 1)).map f).sum = ((ps.take i).map f).sum + f ps[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]; simp

@[step] theorem prove_spec (base u : Slice RustTag) (p : Mldsa.Poly) (l : Slice Usize) {c : Fin 256 → ℤ} {ps : List Poly}
    {τ : Poly → Tag} {U : Poly → Fin 256 → Tag} (hc : IsChallenge p c) (hl : nats l.val = ps.map place)
    (hb : List.Forall₂ IsTag base.val (ps.map τ)) (hu : IsLasting u.val U) :
    tags.prove base u p l ⦃ y => IsTag y (ps.map fun r => τ r + ∑ k, (c k : Fq) • U r k).sum ⦄ := by
  obtain ⟨ll, hl⟩ := listed hl
  obtain ⟨lb, hb⟩ := tag_at hb
  have hP := poly_val
  unfold tags.prove tags.prove_loop
  refine index_loop _ (fun k t => IsTag t ((ps.take k).map fun r => τ r + ∑ k, (c k : Fq) • U r k).sum) _ _ _ _ (by simp)
    zero_tag ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < ps.length := by simpa [ll] using hi
    have := place_lt ps[i.val]
    simp only [tags.prove_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨r, er⟩
    have e0 : r.val = place ps[i.val] := er ▸ hl _ hi
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with window_spec u i1 i3 (r := ps[i.val]) hu (by rw [e1, hP, e0]) (by rw [e3, e2, e1, hP]) as ⟨s, hs⟩
    step with Nunatak.combine_spec p s hc hs as ⟨sh, hsh⟩
    step with slice_read as ⟨a, ea⟩
    step with Nunatak.plus_spec a sh (ea ▸ hb _ hi) hsh as ⟨a1, h1⟩
    step with Nunatak.plus_spec t a1 ht h1 as ⟨z, hz⟩
    exact ⟨_, rfl, by rwa [sum_take _ _ _ hi, ← combine_eq]⟩
  · intro it it' t e ht
    simp only [tags.prove_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ll] using ht⟩

theorem blocks_at {α : Type} (g : α → List ℕ) (L : ℕ) (hg : ∀ r, (g r).length = L) (ps : List α) :
    (ps.flatMap g).length = L * ps.length ∧ ∀ i (hi : i < ps.length), ∀ k < L, (ps.flatMap g)[L * i + k]? = (g ps[i])[k]? := by
  induction ps with
  | nil => simp
  | cons r l ih =>
    rw [List.flatMap_cons]
    refine ⟨by rw [List.length_append, hg, ih.1, List.length_cons]; ring, fun i hi k hk => ?_⟩
    cases i with
    | zero => rw [List.getElem?_append_left (by rw [hg]; omega)]; simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hg, Nat.mul_succ]; omega), hg,
        show L * (i + 1) + k - L = L * i + k by rw [Nat.mul_succ]; omega, ih.2 i (by simpa using hi) k hk]
      rfl
theorem values_at {x : List U32} {ps : List Poly} {v : Polys}
    (h : nats x = ps.flatMap (fun r => .ofFn fun k => (v r k).val)) : x.length = 256 * ps.length ∧
    ∀ i (hi : i < ps.length) (k : Fin 256), (x[256 * i + k.val]!).val = (v ps[i] k).val := by
  obtain ⟨l, g⟩ := blocks_at (fun r => List.ofFn fun k => (v r k).val) 256 (fun _ => List.length_ofFn) ps
  rw [← h, nats_length] at l
  refine ⟨l, fun i hi k => ?_⟩
  have := g i hi k k.2
  have lt : 256 * i + k.val < x.length := by have := k.2; omega
  rw [← h, List.getElem?_ofFn, dif_pos k.2, nats, List.getElem?_map, List.getElem?_eq_getElem lt, bang] at this
  exact Option.some.inj this

@[step] theorem expect_spec (χ : nunatak.tags.Chi) (masks u : Slice RustTag) (p : Mldsa.Poly) (l : Slice Usize) (x : Slice U32)
    {c : Fin 256 → ℤ} {ps : List Poly} {κ : TagKey} {τ : Poly → Tag} {v : Polys} (hχ : IsRows χ.values.val κ.1)
    (hu : IsLasting u.val κ.2.1) (hc : IsChallenge p c) (hl : nats l.val = ps.map place)
    (hb : List.Forall₂ IsTag masks.val (ps.map τ)) (hx : nats x.val = ps.flatMap (fun r => .ofFn fun k => (v r k).val)) :
    tags.expect χ masks u p l x ⦃ y =>
      IsTag y (ps.map fun r => applyChi κ r (v r) + τ r + ∑ k, (c k : Fq) • κ.2.1 r k).sum ⦄ := by
  obtain ⟨ll, hl⟩ := listed hl
  obtain ⟨lb, hb⟩ := tag_at hb
  obtain ⟨lx, hx⟩ := values_at hx
  have hP := poly_val
  unfold tags.expect tags.expect_loop
  refine index_loop _ (fun k t => IsTag t
    ((ps.take k).map fun r => applyChi κ r (v r) + τ r + ∑ k, (c k : Fq) • κ.2.1 r k).sum) _ _ _ _ (by simp) zero_tag ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < ps.length := by simpa [ll] using hi
    have := place_lt ps[i.val]
    have := x.property
    simp only [tags.expect_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨r, er⟩
    have e0 : r.val = place ps[i.val] := er ▸ hl _ hi
    step as ⟨f, ef⟩
    rw [hP] at ef
    refine spec_bind (alone_spec r x f e0 (by omega) fun k => by rw [ef]; exact hx _ hi k) ?_
    rintro ⟨x1, x2⟩ h
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with window_spec u i1 i3 (r := ps[i.val]) hu (by rw [e1, hP, e0]) (by rw [e3, e2, e1, hP]) as ⟨s, hs⟩
    step with Nunatak.combine_spec p s hc hs as ⟨sh, hsh⟩
    step with Nunatak.apply_spec χ _ _ hχ.chi h as ⟨a0, h0⟩
    step with slice_read as ⟨a, ea⟩
    step with Nunatak.plus_spec a0 a h0 (ea ▸ hb _ hi) as ⟨a2, h2⟩
    step with Nunatak.plus_spec a2 sh h2 hsh as ⟨a3, h3⟩
    step with Nunatak.plus_spec t a3 ht h3 as ⟨z, hz⟩
    refine spec_bind (vec_zeroize_spec _ x1) fun _ _ => spec_bind (vec_zeroize_spec _ x2) fun _ _ => (spec_ok _).2 ?_
    exact ⟨_, rfl, by rwa [sum_take _ _ _ hi, ← combine_eq, ← apply_one]⟩
  · intro it it' t e ht
    simp only [tags.expect_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ll] using ht⟩

/-- The polynomial at a place. -/
def polyAt (n : ℕ) : Poly := if h : n < 5 then .inl ⟨n, h⟩ else .inr (.ofNat 6 (n - 5))
theorem place_polyAt {n : ℕ} (h : n < 11) : place (polyAt n) = n := by
  unfold polyAt; split <;> simp only [place, Fin.val_ofNat]; omega
theorem polyAt_place (p : Poly) : polyAt (place p) = p := by
  rcases p with p | p <;> fin_cases p <;> rfl
theorem IsPiece.at {x : List U32} {s : KeyPiece} (h : IsPiece x s) : x.length = 2816 ∧
    ∀ p (k : Fin 256), (x[256 * place p + k.val]!).val = (polys s.1 s.2 p k).val := by
  obtain ⟨l1, h1⟩ := below_iff.1 h.1
  obtain ⟨l2, h2⟩ := below_iff.1 h.2
  rw [List.length_take] at l1; rw [List.length_drop] at l2
  refine ⟨by omega, fun p k => ?_⟩
  have := k.2
  rcases p with p | p <;> have := p.2
  · have e := h1 (finProdFinEquiv (p, k))
    rw [← bang _ _ (by rw [List.length_take]; have := (finProdFinEquiv (p, k)).2; omega), List.getElem_take, bang] at e
    rw [show 256 * place (.inl p) + k.val = (finProdFinEquiv (p, k)).val by
      rw [finProdFinEquiv_apply_val]; simp only [place]; omega]
    exact e
  · have e := h2 (finProdFinEquiv (p, k))
    rw [← bang _ _ (by rw [List.length_drop]; have := (finProdFinEquiv (p, k)).2; omega), List.getElem_drop, bang] at e
    rw [show 256 * place (.inr p) + k.val = 1280 + (finProdFinEquiv (p, k)).val by
      rw [finProdFinEquiv_apply_val]; simp only [place]; omega]
    exact e

@[step] theorem key_tags_spec (c : nunatak.tags.Chi) (m : Slice RustTag) (x : Slice U32) {κ : TagKey} {s : KeyPiece}
    (hc : IsRows c.values.val κ.1) (hm : IsLasting m.val κ.2.1) (hx : IsPiece x.val s) :
    tags.key_tags c m x ⦃ u => IsLasting u.val (keyTags κ s) ⦄ := by
  obtain ⟨lx, hx⟩ := hx.at
  have hP := poly_val
  have h11 : params.KEY_POLYS.val = 11 := by unfold params.KEY_POLYS; rfl
  unfold tags.key_tags tags.LASTING tags.key_tags_loop
  step as ⟨n, en⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec RustTag) => y.val.length = 256 * k ∧
    ∀ p (j : Fin 256), place p < k → IsTag y.val[256 * place p + j.val]! (keyTags κ s p j)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' y hi e ⟨ly, hy⟩
    have e0 : i.val = place (polyAt i.val) := (place_polyAt (by omega)).symm
    simp only [tags.key_tags_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    rw [hP] at ef
    rw [h11] at hi
    refine spec_bind (alone_spec i x f (w := polys s.1 s.2 (polyAt i.val)) e0 (by omega) fun k => by
      rw [ef, ← hx, ← e0]) ?_
    rintro ⟨x1, x2⟩ h
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with window_spec m i1 i3 (r := polyAt i.val) hm (by rw [e1, hP, ← e0]) (by rw [e3, e2, e1, hP]) as ⟨w, hw⟩
    step with Nunatak.key_tags_spec c w _ _ (κ := (chiOf κ.1, κ.2.1 (polyAt i.val))) hc.chi hw h as ⟨part, hp⟩
    have dp : part.deref.val = part.val := deref_val part
    have big : 9 * 2816 ≤ Usize.max := hc.1 ▸ c.values.property
    step with extend_spec' (core.clone.CloneArray 9#usize core.clone.CloneU32) (fun a => by
      obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
      exact e) y part.deref (by rw [dp, ly, hp.1]; omega) as ⟨z, ez⟩
    refine spec_bind (vec_zeroize_spec _ x1) fun _ _ => spec_bind (vec_zeroize_spec _ x2) fun _ _ =>
      spec_bind (vec_zeroize_spec _ part) fun _ _ => (spec_ok _).2 ⟨_, rfl, ?_, fun p j hj => ?_⟩
    · rw [ez, dp, List.length_append, ly, hp.1]; ring
    · have := j.2
      have lz : (y.val ++ part.val).length = 256 * i.val + 256 := by rw [List.length_append, ly, hp.1]
      rw [ez, dp, ← bang _ _ (by omega)]
      by_cases c' : place p < i.val
      · rw [List.getElem_append_left (by omega), bang]; exact hy p j c'
      · obtain rfl : p = polyAt i.val := by rw [← polyAt_place p]; congr 1; omega
        rw [List.getElem_append_right (by omega), bang, show 256 * place (polyAt i.val) + j.val - y.val.length = j.val by omega]
        have := hp.2 j
        rwa [Nunatak.Protocol.keyTags, keyPart_one, apply_one] at this
  · rintro it it' y e ⟨ly, hy⟩
    simp only [tags.key_tags_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ly, h11], fun p j => hy p j (h11 ▸ place_lt p)⟩

theorem tags : Tags :=
  ⟨fun c m x _ _ => key_tags_spec c m x, fun c p x _ _ _ => poly_tag_spec c p x,
    fun base u p l _ _ _ _ => prove_spec base u p l,
    fun χ masks u p l x _ _ _ _ _ a b c d e f _ => expect_spec χ masks u p l x a b c d e f⟩

end Refine.Stateless
