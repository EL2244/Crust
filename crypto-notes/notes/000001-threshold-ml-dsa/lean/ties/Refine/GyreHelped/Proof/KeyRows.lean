import Refine.GyreHelped.Proof.Field
import Refine.GyreHelped.Proof.Bridge
/-! # Products with the challenge, and the packed values -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

variable {P : Setting} {p : key.Public}

/-- The row `a` holds the transform of the challenge `c`. -/
def IsHat (a : Array U32 256#usize) (c : Fin 256 → ℤ) : Prop := Holds a.val (ofFn (Fips204.Ntt.ntt fun k => (c k : Fq)))

theorem Holds.len {n : ℕ} {l} {x : Fin n → Fq} (h : Holds l (ofFn x)) : l.length = n := h.length.trans List.length_ofFn
theorem HoldsF.len {n : ℕ} {l} {x : Fin n → F11} (h : HoldsF l (ofFn x)) : l.length = n := (holdsF_iff.1 h).1.trans List.length_ofFn

theorem poly_of_spec {n : ℕ} {x : Vec n Fq} (v : Slice U32) (i : Usize) (j : Fin n) (hv : Holds v.val (ofFn x)) (hi : i.val = j) :
    key.poly_of v i ⦃ r => Row r (elt x j) ⦄ := by
  have hl : v.val.length = n * 256 := hv.len
  have hj := j.isLt
  have hb : v.val.length ≤ Usize.max := v.property
  unfold key.poly_of key.poly_of_loop
  refine spec_mono (fill_loop _ (fun k w => w = v.val[256 * i.val + k]!) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro k it it' y _ hk e _ _
    have hk : k.val < 256 := hk
    simp only [key.poly_of_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rw [hd, hc, getElem!_pos v.val _ (by omega)]
    simp only [hb, ha]
  · intro it it' x e
    simp [key.poly_of_loop.body, e]
  · intro r h
    exact row_of fun k => by rw [h.1 k (by simp) k.isLt, hi]; exact hv.elt j k

theorem read_row {N : Usize} {n : ℕ} {f : Fin n → Fin 256 → Fq} (x : Array Poly N) (i : Usize) (hn : n ≤ N.val) (hi : i.val < n)
    (h : ∀ j : Fin n, Row x.val[j.val]! (f j)) : x.index_usize i ⦃ a => Row a (f ⟨i.val, hi⟩) ⦄ :=
  spec_mono (Mldsa.read_spec x i (by omega)) fun _ e => e ▸ h ⟨i.val, hi⟩
theorem read_is {f} {x : Poly} (i : Usize) (hi : i.val < 256) (h : Row x f) : x.index_usize i ⦃ a => Is a (f ⟨i.val, hi⟩) ⦄ :=
  spec_mono (Mldsa.read_spec x i hi) fun _ e => e ▸ h.is ⟨i.val, hi⟩

theorem ct_spec [Wide] {c} (a) (hp : IsPublic p P) (ha : IsHat a c) : p.ct a ⦃ r => Holds r.val (ofFn (scale c P.t)) ⦄ := by
  have := Wide.max
  unfold key.Public.ct key.Public.ct_loop
  refine spec_mono (rows_loop _ 256 (fun i j w => ∀ hi hj, Is w (elt (scale c P.t) ⟨i, hi⟩ ⟨j, hj⟩)) _ _ ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hi : i.val < 6 := hi
    simp only [key.Public.ct_loop.body, e, bind_tc_ok]
    step with read_row p.t_hat i (by simp) hi hp.tHat.row as ⟨u, hu⟩
    step with product_row ha hu as ⟨v, hv⟩
    step with intt_row hv as ⟨w, hw⟩
    rw [intt_scale] at hw
    step as ⟨s, hs⟩
    simp only [with_capacity_val, List.length_nil] at hx
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) x s (by simp [hs]; omega) as ⟨y, hy⟩
    exact ⟨w.val, y, by simp, fun j hj _ _ => hw.is ⟨j, hj⟩, by simp [hy, hs], rfl⟩
  · intro it it' x e
    simp [key.Public.ct_loop.body, e]
  · rintro r ⟨l, h1, h2, h3⟩
    rw [h1]
    exact holds_rows h2 fun i j => h3 i i.isLt j j.isLt _ _

theorem low_size (t : Vec 6 Fq) : size (low t) ≤ 4096 := size_le_iff.2 fun i => by
  simp only [low_form, modpm]; split_ifs <;> omega
theorem centre_cast {x : ℤ} (h : x.natAbs ≤ 49 * 4096) : modpm ((x : Fq).val : ℤ) q = x := Fips204.modpm_cast x (by omega)
theorem modq_scale {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) : scale c (modq v) = modq (scale c v) := by
  funext i
  simp only [scale, modq, ringMul, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → Fq), Int.cast_neg, Int.cast_id]

theorem ct0_row [Wide] {f : Fin 256 → ℤ} (x : alloc.vec.Vec I32) (w : Poly) (hx : x.val.length ≤ 2000) (hw : Row w fun k => (f k : Fq))
    (hf : ∀ k, (f k).natAbs ≤ 49 * 4096) : key.Public.ct0_loop0_loop0 ⟨0#usize, 256#usize⟩ x w ⦃ r =>
      ∃ l, r.val = x.val ++ l ∧ l.length = 256 ∧ ∀ j (hj : j < 256), l[j]!.val = f ⟨j, hj⟩ ⦄ := by
  have := Wide.max
  unfold key.Public.ct0_loop0_loop0
  refine spec_mono (append_loop _ (fun j v => ∀ hj, v.val = f ⟨j, hj⟩) _ _ ?_ ?_) ?_
  · intro i it it' y hi e hy
    have hi : i.val < 256 := hi
    simp only [key.Public.ct0_loop0_loop0.body, e, bind_tc_ok]
    step with read_is i hi hw as ⟨u, hu⟩
    step with Mldsa.centre_spec u hu.lt as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨v, z, fun _ => by rw [hv, hu]; exact centre_cast (hf _), hz, rfl⟩
  · intro it it' x e
    simp [key.Public.ct0_loop0_loop0.body, e]
  · rintro r ⟨l, h1, h2, h3⟩
    exact ⟨l, h1, h2, fun j hj => h3 j hj hj⟩
theorem ct0_spec [Wide] {o} (a) (hp : IsPublic p P) (ha : IsHat a (sampleInBall o)) :
    p.ct0 a ⦃ r => IntsAre r.val (scale (sampleInBall o) (low P.t)) ⦄ := by
  unfold key.Public.ct0 key.Public.ct0_loop0
  refine spec_mono (rows_loop _ 256 (fun i j w => ∀ hi hj, w.val = elt (scale (sampleInBall o) (low P.t)) ⟨i, hi⟩ ⟨j, hj⟩) _ _ ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hi : i.val < 6 := hi
    simp only [key.Public.ct0_loop0.body, e, bind_tc_ok]
    step with read_row p.t0_hat i (by simp) hi hp.t0Hat.row as ⟨u, hu⟩
    step with product_row ha hu as ⟨v, hv⟩
    step with intt_row hv as ⟨w, hw⟩
    rw [intt_scale, modq_scale] at hw
    simp only [with_capacity_val, List.length_nil] at hx
    step with ct0_row (f := elt (scale (sampleInBall o) (low P.t)) ⟨i.val, hi⟩) x w (by omega) hw
      (fun k => size_le_iff.1 (size_ball o (low_size _)) _) as ⟨l, y, h1, h2, h3⟩
    exact ⟨l, y, h2, fun j hj _ _ => h3 j hj, h1, rfl⟩
  · intro it it' x e
    simp [key.Public.ct0_loop0.body, e]
  · rintro r ⟨l, h1, h2, h3⟩
    simp only [with_capacity_val, List.nil_append] at h1
    have h2 : l.length = 1536 := h2
    rw [h1, IntsAre, ints]
    refine List.ext_getElem (by rw [List.length_map, List.length_ofFn, h2]) fun i g1 g2 => ?_
    have hi : i < 6 * 256 := by rwa [List.length_ofFn] at g2
    have := h3 (i / 256) (by show _ < 6; omega) (i % 256) (by omega) (by omega) (by omega)
    rw [Nat.div_add_mod, getElem!_pos l i (by omega)] at this
    rw [List.getElem_map, List.getElem_ofFn, this]
    exact elt_split _ ⟨i, hi⟩

theorem degree_spec (hp : IsPublic p P) : p.degree ⦃ r => r.val = P.h + P.k - 1 ⦄ := by
  have := hp.shape
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
  have := P.helpers
  have := usize_big
  have : p.corrupt.val + p.lanes.val ≤ Usize.max := by omega
  unfold key.Public.degree
  step as ⟨a, ha⟩
  have : 1 ≤ a.val := by omega
  step as ⟨b, hb⟩
  omega
theorem IsPublic.sizes (hp : IsPublic p P) : p.holders.val = P.N ∧ p.threshold.val = P.T ∧ p.helpers.val = P.m ∧
    p.corrupt.val = P.h ∧ p.lanes.val = P.k ∧ p.level.val = P.level := by
  simpa only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] using hp.shape
theorem mu_spec (hp : IsPublic p P) (m : Slice U8) :
    mldsa.hash.mu_internal p.stock.tr m ⦃ r => bytes r.val = P.mu (bytes m.val) ⦄ := by
  refine spec_mono (Mldsa.mu_internal_spec _ m) fun r h => ?_
  rw [h, hp.stock.2.2.2.2, Setting.mu, H, Fips204.take_out _ (by decide), Fips204.take_out _ (by decide)]

theorem inner_spec {K V : Fin 284 → F11} (k v : Slice (extension.Ext 11#usize)) (hk : HoldsF k.val (ofFn K))
    (hv : HoldsF v.val (ofFn V)) : key.inner k v ⦃ r => IsF r (Layer.dot lock K V) ⦄ := by
  have lk : k.val.length = 284 := hk.len
  have lv : v.val.length = 284 := hv.len
  unfold key.inner key.inner_loop
  have c : ¬ v.len < k.len := by simp [lk, lv]
  simp only [c, if_false, bind_tc_ok]
  let g (i : ℕ) : F11 := if h : i < 284 then K ⟨i, h⟩ * V ⟨i, h⟩ else 0
  refine index_loop _ (fun n s => IsF s (∑ i ∈ range n, g i)) _ _ _ _ (by simp) (by simpa using zero_isF) ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < 284 := by simpa [lk] using hi
    simp only [key.inner_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ha' := hk.ofFn_get ⟨i.val, hi⟩
    have hb' := hv.ofFn_get ⟨i.val, hi⟩
    rw [getElem!_pos _ _ (by simp only; omega)] at ha' hb'
    step with plus_product_spec hs (ha ▸ ha') (hb ▸ hb') as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [sum_range_succ]; simpa only [g, dif_pos hi] using hz⟩
  · intro it it' s e hs
    simp only [key.inner_loop.body, e, bind_tc_ok]
    refine ⟨s, rfl, ?_⟩
    rw [show k.len.val = 284 by simp [lk], ← Fin.sum_univ_eq_sum_range] at hs
    simp only [g, Fin.is_lt, dif_pos] at hs
    exact hs

/-- Elements by slot against a transform. -/
theorem against_spec {S : Fin 256 → F11} {f : Fin 256 → Fq} (s : Slice (extension.Ext 11#usize)) (ch) (hs : HoldsF s.val (ofFn S))
    (hc : Row ch f) : key.against s ch ⦃ r => IsF r (∑ p, f p • S p) ⦄ := by
  have ls : s.val.length = 256 := hs.len
  unfold key.against key.against_loop
  let g (n : ℕ) : F11 := if h : n < 256 then f ⟨n, h⟩ • S ⟨n, h⟩ else 0
  refine index_loop _ (fun n s => IsF s (∑ i ∈ range n, g i)) _ _ _ _ (by simp) (by simpa using zero_isF) ?_ ?_
  · intro n it it' z hn e hz
    have hn : n.val < 256 := hn
    simp only [key.against_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step with read_is n hn hc as ⟨u, hu⟩
    have hb' := hs.ofFn_get ⟨n.val, hn⟩
    rw [getElem!_pos _ _ (by simp only; omega)] at hb'
    step with plus_scaled_spec hz (hb ▸ hb') hu as ⟨z', hz'⟩
    exact ⟨z', rfl, by rw [sum_range_succ]; simpa only [g, dif_pos hn] using hz'⟩
  · intro it it' z e hz
    simp only [key.against_loop.body, e, bind_tc_ok]
    refine ⟨z, rfl, ?_⟩
    rw [show (256#usize).val = 256 from rfl, ← Fin.sum_univ_eq_sum_range] at hz
    simpa only [g, Fin.is_lt, dif_pos] using hz
/-- The holder's share of `σᵢ` against the challenge. -/
theorem sigma_term_spec {y : HolderKey P} {c} (x : sign.Signer) (i : Usize) (j : Fin P.N) (ch) (hk : IsHolderKey x.key y)
    (hi : i.val = j) (hc : IsHat ch c) : x.sigma_term i ch ⦃ r => IsF r (∑ k, c k • y.share.2 j k) ⦄ := by
  obtain ⟨l1, l2⟩ := forall₂_finRange.1 hk.sigma
  have hr := l2 j
  have hj := j.isLt
  unfold sign.Signer.sigma_term
  step as ⟨a, ha⟩
  have ea : a = x.key.sigma.val[j.val]! := by rw [ha, ← hi, getElem!_pos _ _ (by omega)]
  refine spec_mono (against_spec a.deref ch (by rw [deref_val, ea]; exact hr) hc) fun r hs => ?_
  convert hs using 1
  simp only [HolderKey.share, ntt, smul_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  rw [mul_smul, Int.cast_smul_eq_zsmul]

/-! ## Packed values -/
theorem holdsF_ofFn {n : ℕ} {l} {y : Fin n → F11} (hl : l.length = n) (h : ∀ i : Fin n, IsF l[i.val]! (y i)) : HoldsF l (ofFn y) :=
  holdsF_iff.2 ⟨by rw [hl, List.length_ofFn], fun i hi => by
    rw [List.getElem_ofFn]; exact h ⟨i, by rwa [List.length_ofFn] at hi⟩⟩
theorem isF_slot {a : Array U32 11#usize} {c : Fin 11 → Fq} (h : ∀ b : Fin 11, Is a.val[b.val]! (c b)) : IsF a (elem c) :=
  isF_elem (holds_ofFn (by simp) h)
theorem getD_ofFn {n : ℕ} (x : Fin n → Fq) (i : ℕ) (h : i < n) : (ofFn x).getD i 0 = x ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
theorem get_left {T : Type} [Inhabited T] (l l' : List T) {i : ℕ} (h : i < l.length) : (l ++ l')[i]! = l[i]! := by
  rw [getElem!_pos (l ++ l') _ (by rw [List.length_append]; omega), List.getElem_append_left h, ← getElem!_pos l _ h]
theorem get_right {T : Type} [Inhabited T] (l l' : List T) {i : ℕ} (h : l.length ≤ i) : (l ++ l')[i]! = l'[i - l.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]
theorem list_set_get {T : Type} [Inhabited T] (l : List T) {i : ℕ} (j : ℕ) (v : T) (h : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases c : j = i
  · rw [if_pos c, if_pos c.symm, if_pos h]; rfl
  · rw [if_neg c, if_neg fun e => c e.symm]
theorem pack_slot (v : (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) (a : Fin 284) (h : 28 ≤ a.val) : pack v a = elem fun b =>
    if hb : b.val < 5 then ntt (elt v.2.1 ⟨b, hb⟩) ⟨a - 28, by omega⟩ else ntt (elt v.2.2 ⟨b - 5, by omega⟩) ⟨a - 28, by omega⟩ :=
  congrArg elem (funext fun b => by rw [coord, dif_neg (by omega)])
theorem pack_head (v : (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) (a : Fin 284) (h : a.val < 28) :
    pack v a = elem fun b => v.1 ⟨11 * a + b, by omega⟩ :=
  congrArg elem (funext fun b => by rw [coord, dif_pos h])

/-- One turn that transforms element `i` of a flat vector into place `k`. -/
theorem hat_turn {N : Usize} {n : ℕ} {x : Vec n Fq} {β : Type} (f : Array Poly N → β) (hat : Array Poly N) (a : Poly) (k : Usize)
    (j : Fin n) (ha : Row a (elt x j)) (hk : k.val < N.val) :
    (do let hat1 ← Array.update hat k a
        let (a1, back) ← Array.index_mut_usize hat1 k
        let a2 ← mldsa.ring.ntt a1
        ok (f (back a2))) ⦃ r => ∃ w, Row w (ntt (elt x j)) ∧ r = f (hat.set k w) ⦄ := by
  step as ⟨h1, e1⟩
  step as ⟨a1, back, e2, e3⟩
  have : a1 = a := by rw [e2]; simp [e1]
  step with ntt_row (this ▸ ha) as ⟨w, hw⟩
  exact ⟨w, hw, by rw [e3, e1]; congr 1; apply Aeneas.Std.Array.ext; simp⟩

theorem vector_spec {e : Fin 308 → Fq} {x : Vec 5 Fq} {y : Vec 6 Fq} (u v w : Slice U32) (hu : Holds u.val (ofFn e))
    (hv : Holds v.val (ofFn x)) (hw : Holds w.val (ofFn y)) : key.vector u v w ⦃ r => HoldsF r.val (ofFn (pack (e, x, y))) ⦄ := by
  have := usize_big
  have l0 : key.vector_loop0 ⟨0#usize, key.V_E⟩ u (alloc.vec.Vec.with_capacity _ key.V_LEN) ⦃ r => r.val.length = 28 ∧
      ∀ j (hj : j < 28), IsF r.val[j]! (pack (e, x, y) ⟨j, by omega⟩) ⦄ := by
    unfold key.vector_loop0
    have ve : key.V_E.val = 28 := by simp [key.V_E]
    refine spec_mono (push_loop _ (fun j a => ∀ hj : j < 28, IsF a (pack (e, x, y) ⟨j, by omega⟩)) _ _ rfl ?_ ?_) ?_
    · intro i it it' z hi en hz
      simp only [key.vector_loop0.body, en, bind_tc_ok]
      step as ⟨a, ha⟩
      step with at_spec u a hu (by rw [List.length_ofFn]; omega) as ⟨b, hb⟩
      step as ⟨c, hc⟩
      refine ⟨b, c, fun hj => ?_, hc, rfl⟩
      rw [pack_head _ _ hj]
      convert hb using 3 with k
      rw [getD_ofFn _ _ (by omega)]
      simp only [ha]
    · intro it it' x e
      simp [key.vector_loop0.body, e]
    · rintro r ⟨h1, h2⟩
      exact ⟨by omega, fun j hj => h2 j (by omega) hj⟩
  have l1 (s) : key.vector_loop1 ⟨0#usize, 5#usize⟩ v s ⦃ r => ∀ j : Fin 5, Row r.val[j.val]! (ntt (elt x j)) ⦄ := by
    unfold key.vector_loop1
    refine spec_mono (fill_loop _ (fun j a => ∀ hj : j < 5, Row a (ntt (elt x ⟨j, hj⟩))) _ _ s (by simp) (by simp) ?_ ?_) ?_
    · intro i it it' z _ hi en _ _
      have hi : i.val < 5 := hi
      simp only [key.vector_loop1.body, en, bind_tc_ok]
      step with poly_of_spec v i ⟨i.val, hi⟩ hv rfl as ⟨a, ha⟩
      exact spec_mono (hat_turn (fun z => cont (it', z)) z a i _ ha (by simp; omega)) fun _ ⟨w, h1, h2⟩ => ⟨w, fun _ => h1, h2⟩
    · intro it it' x e
      simp [key.vector_loop1.body, e]
    · exact fun r h j => h.1 j (by simp) j.isLt j.isLt
  have l2 (s) : key.vector_loop2 ⟨0#usize, 6#usize⟩ w s ⦃ r => (∀ j : Fin 6, Row r.val[5 + j.val]! (ntt (elt y j))) ∧
      ∀ j < 5, r.val[j]! = s.val[j]! ⦄ := by
    unfold key.vector_loop2
    refine spec_mono (fill_at _ id 5 (fun j a => ∀ hj : j < 6, Row a (ntt (elt y ⟨j, hj⟩))) _ s (by simp) ?_ ?_) ?_
    · intro i it it' z hi en _
      have hi : i.val < 6 := hi
      simp only [key.vector_loop2.body, en, bind_tc_ok]
      step with poly_of_spec w i ⟨i.val, hi⟩ hw rfl as ⟨a, ha⟩
      have ⟨k, e1, e2⟩ := spec_imp_exists (Usize.add_spec (x := 5#usize) (y := i) (by simp; omega))
      simp only [e1, bind_tc_ok]
      exact spec_mono (hat_turn (fun z => cont (it', z)) z a k _ ha (by simp at e2 ⊢; omega)) fun _ ⟨w, h1, h2⟩ =>
        ⟨k, w, by simpa using e2, fun _ => h1, h2⟩
    · intro it it' x e
      simp [key.vector_loop2.body, e]
    · rintro _ ⟨r, rfl, h1, h2⟩
      exact ⟨fun j => h1 j j.isLt j.isLt, fun j hj => h2 j (.inl hj)⟩
  unfold key.vector
  step with l0 as ⟨o1, g1, g2⟩
  step with l1 as ⟨h1, g3⟩
  step with l2 as ⟨h2, g4, g5⟩
  have l3 : key.vector_loop3 ⟨0#usize, 256#usize⟩ o1 h2 ⦃ r => ∃ l, r.val = o1.val ++ l ∧ l.length = 256 ∧
      ∀ j < 256, ∀ hj : j < 256, IsF l[j]! (pack (e, x, y) ⟨28 + j, by omega⟩) ⦄ := by
    unfold key.vector_loop3
    refine append_loop _ (fun j a => ∀ hj : j < 256, IsF a (pack (e, x, y) ⟨28 + j, by omega⟩)) _ _ ?_ ?_
    · intro i it it' z hi en hz
      have hi : i.val < 256 := hi
      simp only [key.vector_loop3.body, en, bind_tc_ok]
      have l4 (s) : key.vector_loop3_loop0 ⟨0#usize, 11#usize⟩ h2 i s ⦃ r => ∀ j < 11, r.val[j]! = (h2.val[j]!).val[i.val]! ⦄ := by
        unfold key.vector_loop3_loop0
        refine spec_mono (fill_loop _ (fun j a => a = (h2.val[j]!).val[i.val]!) _ _ s (by simp) (by simp) ?_ ?_) ?_
        · intro k it it' z _ hk en _ _
          simp only [key.vector_loop3_loop0.body, en, bind_tc_ok]
          step with Mldsa.read_spec h2 k hk as ⟨a, ha⟩
          step with Mldsa.read_spec a i hi as ⟨b, hb⟩
          step as ⟨c, hc⟩
          rw [hc, hb, ha]
        · intro it it' x e
          simp [key.vector_loop3_loop0.body, e]
        · exact fun r h j hj => h.1 j (by simp) hj
      step with l4 as ⟨s, hs⟩
      step as ⟨c, hc⟩
      refine ⟨s, c, fun _ => ?_, hc, rfl⟩
      rw [pack_slot _ _ (by simp)]
      refine isF_slot fun b => ?_
      rw [hs b b.isLt]
      simp only [Nat.add_sub_cancel_left]
      split_ifs with c
      · rw [g5 b c]; exact (g3 ⟨b, c⟩).is ⟨i.val, hi⟩
      · have := (g4 ⟨b - 5, by omega⟩).is ⟨i.val, hi⟩
        rwa [show 5 + (b.val - 5) = b by omega] at this
    · intro it it' x e
      simp [key.vector_loop3.body, e]
  step with l3 as ⟨l, o2, g6, g7, g8⟩
  simp only [wipe_rows, bind_tc_ok, spec_ok, g6]
  refine holdsF_ofFn (by rw [List.length_append]; omega) fun a => ?_
  by_cases c : a.val < 28
  · rw [get_left _ _ (by omega)]; exact g2 a c
  · rw [get_right _ _ (by omega), g1]
    have := g8 (a - 28) (by omega) (by omega)
    simpa only [show 28 + (a.val - 28) = a by omega] using this

theorem public_part_spec {c} (a) (hp : IsPublic p P) (ha : IsHat a c) :
    p.public_part a ⦃ r => HoldsF r.val (ofFn (Layer.pubPart lock c P.t)) ⦄ := by
  have := usize_big
  let v : (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq := (0, 0, -(16 • scale c P.t))
  have slot (i : Usize) (hi : i.val < 256) : key.Public.public_part_loop0_loop0 ⟨0#usize, 6#usize⟩ p a i (Array.repeat 11#usize 0#u32)
      ⦃ r => r.1 = p ∧ IsF r.2 (pack v ⟨28 + i.val, by omega⟩) ⦄ := by
    unfold key.Public.public_part_loop0_loop0
    refine spec_mono (fill_at _ (fun s => (p, s)) 5 (fun j w => ∀ hj : j < 6, Is w (ntt (elt v.2.2 ⟨j, hj⟩) ⟨i.val, hi⟩)) _ _
      (by simp) ?_ ?_) ?_
    · intro k it it' z hk en _
      have hk : k.val < 6 := hk
      simp only [key.Public.public_part_loop0_loop0.body, en, bind_tc_ok]
      step with read_is i hi ha as ⟨u1, h1⟩
      step with read_row p.t_hat k (by simp) hk hp.tHat.row as ⟨u2, h2⟩
      step with read_is i hi h2 as ⟨u3, h3⟩
      step with mul_is h1 h3 as ⟨u4, h4⟩
      step with mul_is (is_lit 16#u32 16 rfl (by decide)) h4 as ⟨u5, h5⟩
      step with neg_is h5 as ⟨u6, h6⟩
      step as ⟨u7, h7⟩
      step as ⟨u8, h8⟩
      refine ⟨u7, u6, h7, fun _ => ?_, by rw [h8]⟩
      convert h6 using 1
      have := congrFun (ntt_scale c P.t ⟨k.val, hk⟩) ⟨i.val, hi⟩
      rw [Pi.mul_apply] at this
      rw [← this, ← neg_mul, ← Fips204.Ntt.ntt_smul]
      refine congrArg (ntt · _) (funext fun m => ?_)
      simp only [v, elt, Pi.neg_apply, neg_mul]
      rw [Pi.smul_apply, nsmul_eq_mul]
    · intro it it' x e
      simp [key.Public.public_part_loop0_loop0.body, e]
    · rintro _ ⟨s, rfl, h1, h2⟩
      refine ⟨rfl, ?_⟩
      rw [pack_slot _ _ (by simp)]
      refine isF_slot fun b => ?_
      simp only [Nat.add_sub_cancel_left]
      split_ifs with c
      · rw [h2 b (.inl c), Mldsa.repeat_get _ _ _ b.isLt]
        simp [v, Is, ntt, elt]
      · have := h1 (b - 5) (by simp; omega) (by omega)
        rwa [show 5 + (b.val - 5) = b by omega] at this
  unfold key.Public.public_part key.Public.public_part_loop0
  have vl : key.V_LEN.val = 284 := by simp [key.V_LEN]
  have ve : key.V_E.val = 28 := by simp [key.V_E]
  step with alloc.vec.from_elem_spec (extension.Ext.Insts.CoreCloneClone 11#usize) _ key.V_LEN rfl as ⟨o, ho, _⟩
  have init (j) (hj : j < 284) (h : j < 28) : IsF o.val[j]! (pack v ⟨j, hj⟩) := by
    rw [pack_head _ _ h, show o.val[j]! = extension.Ext.ZERO 11#usize by
      rw [ho, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]]
    convert zero_isF
    simp [v, elem]
  have lo : o.val.length = 284 := by rw [ho, List.length_replicate, vl]
  refine index_loop _ (fun n (s : key.Public × alloc.vec.Vec (extension.Ext 11#usize)) => s.1 = p ∧ s.2.val.length = 284 ∧
    ∀ j (hj : j < 284), j < 28 + n → IsF s.2.val[j]! (pack v ⟨j, hj⟩)) _ _ _ _ (by simp) ⟨rfl, lo, init⟩ ?_ ?_
  · rintro i it it' ⟨_, z⟩ hi en ⟨rfl, h1, h2⟩
    have hi : i.val < 256 := hi
    simp only [key.Public.public_part_loop0.body, en, bind_tc_ok]
    step with slot i hi as ⟨p', s, g1, g2⟩
    step as ⟨k, hk⟩
    step as ⟨u, back, g3, g4⟩
    refine ⟨_, rfl, g1, by simpa [g4] using h1, fun j hj h => ?_⟩
    simp only [g4]
    have h1 : z.val.length = 284 := h1
    rw [show (z.set k s).val = z.val.set k.val s by simp, list_set_get _ _ _ (by omega)]
    split_ifs with c
    · convert g2 using 3
      omega
    · exact h2 j hj (by omega)
  · rintro it it' ⟨_, z⟩ en ⟨rfl, h1, h2⟩
    simp only [key.Public.public_part_loop0.body, en, bind_tc_ok, spec_ok]
    exact ⟨z, rfl, holdsF_ofFn h1 fun j => h2 j j.isLt (by simp)⟩
end Refine.GyreHelped
