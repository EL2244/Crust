import Refine.MoulinUnaided.Proof.Sharing
import Refine.MoulinUnaided.Proof.Rho
import Common.Tools.Norm
/-! # src/convert.rs -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Common.Threshold _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

theorem wide_left {R : Type} (x : Wide R) {k : ℕ} (h : k < 1280) (h' : k < 5 * 256 + 21) : wideValues x ⟨k, h'⟩ = x.1 ⟨k, h⟩ :=
  Fin.append_left x.1 x.2 ⟨k, h⟩
theorem wide_right {R : Type} (x : Wide R) {j l : ℕ} (e : j = 1280 + l) (h : l < 21) (h' : j < 5 * 256 + 21) :
    wideValues x ⟨j, h'⟩ = x.2 ⟨l, h⟩ := by
  subst e; exact Fin.append_right x.1 x.2 ⟨l, h⟩
theorem WeightsAre.upto {w g} (h : WeightsAre w g) :
    Upto (fun (r : Array I16 1280#usize) l => IntsAre r.val (cw g l)) 21 w.val id :=
  forall₂_iff.1 (by rw [List.ofFn_id]; exact h)
theorem first_conv (x : KeyingShare) (gen wide held) : x.first gen wide held .conv =
    ((fun k => fst ((x.2.2.1 0).2.1 (.inl k)) - wide.1 k,
      fun l : Fin 21 => fst ((x.2.2.1 ⟨l / 3, by omega⟩).2.1 (.inr ⟨l % 3, by omega⟩)) - wide.2 l) : Wide Fp) := by
  unfold KeyingShare.first Field.of
  rw [Pi.add_apply, Pi.single_eq_same]
  cases gen
  · rw [if_neg (by simp), Pi.single_eq_of_ne (by decide), zero_add]
  · rw [if_pos rfl, Pi.zero_apply, zero_add]
theorem fst_el (x : Fp) : fst (el x) = x := by rw [fst, coords_algebraMap]; rfl
/-- An opening whose factors are those of the claims c opens them on the model's rows. -/
theorem opensAs_of {ι κ : Type} [Fintype κ] {n w o first} {e : ι ≃ Fin n} {m : κ ≃ Fin w} {h : ι → Held κ} {S : RowsOf n w}
    (hS : ∀ i, h i = ((S.held first (e i)).1, (S.held first (e i)).2.1 ∘ m, (S.held first (e i)).2.2 ∘ m))
    {c : ι → Claim κ} {y₀} (ho : Opens o first S (fun r k => (c (e.symm r)).a (m.symm k)) (y₀ ∘ e.symm)) :
    OpensAs o first e h c y₀ := by
  refine ⟨w, S, _, ho, fun i y => ?_⟩
  rw [hS i]
  simp only [Held.opening, Held.check, Claim.check, e.symm_apply_apply, ← m.sum_comp, m.symm_apply_apply, Function.comp]
  exact ⟨trivial, trivial⟩

theorem dq_spec {sums d : Slice U64} {D : Auth} {a db} (hs : Below P sums.val (wideValues (a, db))) (hd : Below P d.val D.1.s1) :
    convert.dq sums d ⦃ r => Below q r.val (modq (dqOf D a)) ⦄ := by
  have := usize_big
  unfold convert.dq convert.dq_loop
  refine spec_bind wide_spec fun i hi => ?_
  have e1 : sums.len = i := UScalar.eq_of_val_eq (by rw [hi]; simpa using hs.length)
  have e2 : d.len = convert.BASE := UScalar.eq_of_val_eq (by rw [base_val]; simpa using hd.length)
  simp only [massert, e1, e2, if_true, bind_tc_ok]
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec _ => p.val) (modq (dqOf D a)) _ base_val rfl
    (fun k it it' s lt e len => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [convert.dq_loop.body, e, bind_tc_ok]
    refine spec_bind (hs.upto.slice_index (i := k) (by omega)) fun f hf => ?_
    rw [wide_left _ lt] at hf
    refine spec_bind (hd.upto.slice_index lt) fun f1 h1 => ?_
    refine spec_bind (fp_add hf h1) fun f2 h2 => ?_
    refine spec_bind (fp_centred h2) fun c hc => ?_
    refine spec_bind (fq_from_i64 c) fun f3 h3 => ?_
    exact spec_bind (alloc.vec.Vec.push_spec s f3 (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', f3, rfl, hs', h3.congr (by rw [hc]; rfl)⟩
  · simp only [convert.dq_loop.body, e, bind_tc_ok]; rfl

theorem listed_spec {w g} (hw : WeightsAre w g) {dealt : Slice U32} {x : Wide Fq} (hx : Below q dealt.val (wideValues x)) :
    convert.listed w dealt ⦃ r => Below q r.val (listing g x) ⦄ := by
  have := usize_big
  have len := hx.length
  unfold convert.listed convert.listed_loop
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec _ => p.val) (listing g x) _ checks_val rfl
    (fun l it it' s lt e hl => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [convert.listed_loop.body, e, bind_tc_ok]
    refine spec_bind (hw.upto.vec_index lt) fun a ha => ?_
    have b := base_val
    step as ⟨t, ht, _⟩
    have ht' : Below q t.val x.1 := Upto.below ⟨by simp [ht, b, List.slice, len], fun j hj => by
      have := hx.upto.at (i := j) (by omega)
      rw [wide_left _ hj] at this
      rwa [getElem!_pos _ _ (by simp [ht, b, List.slice, len]), List.getElem_of_eq ht, show ∀ h, (List.slice 0 convert.BASE.val dealt.val)[j.val]'h =
        dealt.val[j.val]'(by omega) from fun _ => by simp [List.slice]]⟩
    refine spec_bind (dot_spec laws_q ha ht') fun f hf => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i hi => ?_
    refine spec_bind (hx.upto.slice_index (i := i) (by omega)) fun f1 h1 => ?_
    rw [wide_right _ (hi.trans (by rw [b])) lt] at h1
    refine spec_bind (fq_add hf h1) fun f2 h2 => ?_
    exact spec_bind (alloc.vec.Vec.push_spec s f2 (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', f2, rfl, hs', h2⟩
  · simp only [convert.listed_loop.body, e, bind_tc_ok]; rfl

/-! ## The test of the lists -/
theorem rank_nth (ps : Finset ℕ) (i : Fin #ps) : rank ps (ps.orderEmbOfFin rfl i) = i.val + 1 := by
  have : ps.filter (· ≤ ps.orderEmbOfFin rfl i) = (Iic i).map (ps.orderEmbOfFin rfl).toEmbedding := by
    ext a
    simp only [mem_filter, mem_map, mem_Iic, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ : a ∈ Set.range (ps.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
      exact ⟨j, (OrderEmbedding.le_iff_le _).1 h2, rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (OrderEmbedding.le_iff_le _).2 h⟩
  rw [rank, this, card_map, Fin.card_Iic]
theorem ofFn_flat {α : Type} {n w : ℕ} (f : Fin n → Fin w → α) :
    List.ofFn (flat f) = (List.ofFn fun r => List.ofFn (f r)).flatten := by
  rw [List.ofFn_mul]
  congr 2; funext r; congr 1; funext k
  exact flat_at f r.isLt k.isLt _

theorem test_points {w g} (hw : WeightsAre w g) {opened : Slice U64} {Xi : Fin 21 → Fp} (ho : Below P opened.val Xi)
    {d : Slice U32} {dq : Vec 5 ℤ} (hd : Below q d.val (modq dq)) {s : alloc.vec.Vec U32} (hs : s.val = []) :
    convert.test_loop ⟨0#usize, convert.CHECKS⟩ opened w d s ⦃ r =>
      Below q r.val fun l => (((Xi l).valMinAbs - weigh g dq l : ℤ) : Fq) ⦄ := by
  have := usize_big
  unfold convert.test_loop
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec _ => p.val) _ _ checks_val hs
    (fun l it it' s lt e hl => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [convert.test_loop.body, e, bind_tc_ok]
    refine spec_bind (ho.upto.slice_index lt) fun f hf => ?_
    refine spec_bind (fp_centred hf) fun c hc => ?_
    refine spec_bind (fq_from_i64 c) fun f1 h1 => ?_
    refine spec_bind (hw.upto.vec_index lt) fun a ha => ?_
    refine spec_bind (dot_spec laws_q ha hd) fun f2 h2 => ?_
    refine spec_bind (fq_sub h1 h2) fun f3 h3 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec s f3 (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', f3, rfl, hs', h3.congr ?_⟩
    rw [hc, Int.cast_sub, weigh, Int.cast_sum]
    exact congrArg _ (sum_congr rfl fun k _ => (Int.cast_mul _ _).symm)
  · simp only [convert.test_loop.body, e, bind_tc_ok]; rfl

theorem test_spec (c : Committee τ) {w g} (hw : WeightsAre w g) {opened : Slice U64} {Xi} (ho : Below P opened.val Xi)
    {d lists : Slice U32} {dq l} (hd : Below q d.val (modq dq)) (hl : nats lists.val = listedValues c l) {t : Usize}
    (ht : t.val = c.T) (h1 : c.T ≤ #c.parties) (h2 : #c.parties ≤ 128) :
    convert.test opened w d lists t ⦃ r => Tests r .DegreeModQ (Conforms c g Xi dq l) ⦄ := by
  have := usize_big
  let e := c.parties.orderEmbOfFin rfl
  let y : Fin (#c.parties + 1) → Fin 21 → Fq := Fin.cons (fun j => (((Xi j).valMinAbs - weigh g dq j : ℤ) : Fq)) fun i => l (.ofNat _ (rank c.parties (e i) - 1))
  have hl' : nats lists.val = (List.ofFn fun i => List.ofFn fun j => (l (.ofNat _ (rank c.parties (e i) - 1)) j).val).flatten := by
    rw [hl, listedValues, ← listMap_orderEmbOfFin_finRange c.parties rfl, List.flatMap_def, List.map_map, ← List.ofFn_id,
      List.map_ofFn]; rfl
  have len : lists.val.length = #c.parties * 21 := by
    have := congrArg List.length hl'
    simpa [nats, List.length_flatten, Function.comp_def] using this
  unfold convert.test
  refine spec_bind (Usize.add_spec (by rw [checks_val]; simp; omega)) fun i _ => ?_
  refine spec_bind (test_points hw ho hd rfl) fun p hp => ?_
  refine spec_bind (extend_spec' _ (fun _ => rfl) p lists (by rw [hp.length]; omega)) fun p2 hp2 => ?_
  have hy : Below q p2.val (flat y) := by
    show nats _ = List.ofFn (flat fun r k => (y r k).val)
    rw [ofFn_flat, List.ofFn_succ, List.flatten_cons, hp2, nats, List.map_append]
    exact congrArg₂ _ hp hl'
  refine spec_bind (low_degree_spec laws_q hy checks_val (by omega) (by show _ ≤ 8380417; omega)) fun b hb => ?_
  have key : b = true ↔ Conforms c g Xi dq l := by
    rw [hb, ht]
    refine forall_congr' fun j => exists_congr fun f => and_congr_right fun _ => ?_
    rw [Fin.forall_fin_succ]
    refine and_congr (by simp [y]) ⟨fun h i hi => ?_, fun h i => ?_⟩
    · obtain ⟨k, rfl⟩ : i ∈ Set.range e := by rwa [range_orderEmbOfFin]
      rw [show (rank c.parties (e k) : Fq) = (k.val + 1 : ℕ) by rw [rank_nth]]; exact h k
    · have := h (e i) (orderEmbOfFin_mem _ _ _)
      rw [show (rank c.parties (e i) : Fq) = (i.val + 1 : ℕ) by rw [rank_nth]] at this; exact this
  unfold error.check Tests ct.open
  rw [bind_tc_ok]
  cases b
  · exact (spec_ok _).2 (if_neg (by simpa using key)).symm
  · exact (spec_ok _).2 (if_pos (key.1 rfl)).symm

/-! ## The claims on the conversion rows -/
theorem factor_low (g : Weights) (r : Fin 7) {k : ℕ} (low : k < 1280) (h : k < 5 * 256 + 3) {f0 f1 f2 : U64}
    (h0 : Word f0 (cw g ⟨3 * r, by omega⟩ ⟨k, low⟩ : Fp)) (h1 : Word f1 (cw g ⟨3 * r + 1, by omega⟩ ⟨k, low⟩ : Fp))
    (h2 : Word f2 (cw g ⟨3 * r + 2, by omega⟩ ⟨k, low⟩ : Fp)) :
    Elt (Array.make 3#usize [f0, f1, f2]) ((convClaim g 0 r).a (finSumFinEquiv.symm ⟨k, h⟩)) := by
  rw [show finSumFinEquiv.symm (⟨k, h⟩ : Fin (5 * 256 + 3)) = .inl ⟨k, low⟩ from
    finSumFinEquiv_symm_apply_castAdd (m := 5 * 256) (n := 3) ⟨k, low⟩]
  simp only [convClaim, Sum.elim_inl]
  exact Elt.make (by rw [coords_group _ 0 (by simp; omega)]; exact h0) (by rw [coords_group _ 1 (by simp; omega)]; exact h1)
    (by rw [coords_group _ 2 (by simp; omega)]; exact h2)
theorem factor_high (g : Weights) (r : Fin 7) {k c : ℕ} (hc : c < 3) (e : k = 1280 + c) (h : k < 5 * 256 + 3) :
    (convClaim g 0 r).a (finSumFinEquiv.symm ⟨k, h⟩) = basis ⟨c, hc⟩ := by
  subst e
  rw [show finSumFinEquiv.symm (⟨1280 + c, h⟩ : Fin (5 * 256 + 3)) = .inr ⟨c, hc⟩ from
    finSumFinEquiv_symm_apply_natAdd (m := 5 * 256) (n := 3) ⟨c, hc⟩]
  simp only [convClaim, Sum.elim_inr]
theorem factors_loop {w g} (hw : WeightsAre w g) {b masks : Usize} (hb : b.val = 7 * (5 * 256 + 3)) (hm : masks.val = 1283)
    {s : alloc.vec.Vec _} (hs : s.val = []) : convert.claims_loop0 ⟨0#usize, b⟩ w masks s ⦃ r =>
      Elts r.val (flat fun (r : Fin 7) (k : Fin (5 * 256 + 3)) => (convClaim g 0 r).a (finSumFinEquiv.symm k)) ⦄ := by
  have := usize_big
  have three := keys_val
  have base := base_val
  unfold convert.claims_loop0
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) _ _ hb hs
    (fun i it it' s lt e len => ?_) fun it it' s e => ?_) fun _ h => h.elts
  · simp only [convert.claims_loop0.body, e, bind_tc_ok]
    refine spec_bind (Usize.div_spec i (by omega)) fun r hr => ?_
    rw [hm] at hr
    refine spec_bind (Usize.mul_spec (by rw [three]; omega)) fun j hj => ?_
    rw [three] at hj
    refine spec_bind (Usize.rem_spec i (by omega)) fun k hk => ?_
    rw [hm] at hk
    rw [flat_eq _ lt ⟨r, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega)]
    split
    · rename_i low
      replace low : k.val < 1280 := base ▸ low
      have read {j : Usize} (hj : j.val < 21) {β} {f : I64 → Result β} {post}
          (h : ∀ v : I64, v.val = cw g ⟨j, hj⟩ ⟨k, low⟩ → f v ⦃ post ⦄) :
          (do let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array I16 1280#usize)) w j
              let u ← Array.index_usize a k
              let v ← Std.lift (IScalar.cast .I64 u)
              f v) ⦃ post ⦄ := by
        refine spec_bind (hw.upto.vec_index hj) fun a ha => ?_
        refine spec_bind (ha.upto.array_index low) fun u hu => ?_
        exact spec_bind (IScalar.cast_inBounds_spec .I64 u (by scalar_tac)) fun v hv => h v (hv.trans hu)
      refine read (by omega) fun v0 h0 => ?_
      refine spec_bind (Usize.add_spec (by simp; omega)) fun j1 hj1 => ?_
      replace hj1 : j1.val = j.val + 1 := by simpa using hj1
      refine read (by omega) fun v1 h1 => ?_
      refine spec_bind (Usize.add_spec (by simp; omega)) fun j2 hj2 => ?_
      replace hj2 : j2.val = j.val + 2 := by simpa using hj2
      refine read (by omega) fun v2 h2 => ?_
      step as ⟨u0, e0⟩
      refine spec_bind (fp_from_i64 u0) fun f0 g0 => ?_
      step as ⟨u1, e1⟩
      refine spec_bind (fp_from_i64 u1) fun f1 g1 => ?_
      step as ⟨u2, e2⟩
      refine spec_bind (fp_from_i64 u2) fun f2 g2 => ?_
      replace e0 : u0 = v0 := by simpa using e0
      replace e1 : u1 = v1 := by simpa using e1
      replace e2 : u2 = v2 := by simpa using e2
      refine spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', _, rfl, hs', ?_⟩
      refine factor_low g _ low _ (g0.congr ?_) (g1.congr ?_) (g2.congr ?_)
      · rw [e0, h0]; exact congrArg (fun l => ((cw g l ⟨k, low⟩ : ℤ) : Fp)) (Fin.ext hj)
      · rw [e1, h1]; exact congrArg (fun l => ((cw g l ⟨k, low⟩ : ℤ) : Fp)) (Fin.ext (by dsimp only; omega))
      · rw [e2, h2]; exact congrArg (fun l => ((cw g l ⟨k, low⟩ : ℤ) : Fp)) (Fin.ext (by dsimp only; omega))
    · rename_i high
      replace high : ¬ k.val < 1280 := base ▸ high
      refine spec_bind (Usize.sub_spec (by omega)) fun c hc => ?_
      refine spec_bind (power_spec (k := c) (by omega)) fun f hf => ?_
      refine spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', _, rfl, hs', ?_⟩
      exact hf.congr (factor_high g _ _ (by omega) _).symm
  · simp only [convert.claims_loop0.body, e, bind_tc_ok]; rfl

theorem constants_loop {w g} (hw : WeightsAre w g) {sums d : Slice U64} {D : Auth} {a db}
    (hs : Below P sums.val (wideValues (a, db))) (hd : Below P d.val D.1.s1) {s : alloc.vec.Vec moulin_core.field.F3}
    (h0 : s.val = List.replicate 7 moulin_core.field.F3.ZERO) : convert.claims_loop1 ⟨0#usize, convert.CHECKS⟩ w sums d s ⦃ r =>
      Elts r.val fun ι : Fin 7 => group (shift g D db) ι ⦄ := by
  have := usize_big
  have three := keys_val
  have base := base_val
  unfold convert.claims_loop1
  refine index_loop _ (fun j (s : alloc.vec.Vec moulin_core.field.F3) => s.val.length = 7 ∧ ∀ (r : Fin 7) (c : Fin 3),
    3 * r.val + c.val < j → Word (s.val[r.val]!).val[c.val]! (shift g D db ⟨3 * r + c, by omega⟩)) _ _ _ _ (by simp)
    ⟨by simp [h0], fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro j it it' s lt e ⟨len, h⟩
    rw [checks_val] at lt
    simp only [convert.claims_loop1.body, e, bind_tc_ok]
    refine spec_bind (hw.upto.vec_index lt) fun u hu => ?_
    refine spec_bind (dot_spec laws_p hu hd) fun f hf => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun i hi => ?_
    refine spec_bind (hs.upto.slice_index (i := i) (by omega)) fun f1 h1 => ?_
    rw [wide_right _ (hi.trans (by rw [base])) lt] at h1
    refine spec_bind (fp_sub hf h1) fun f2 h2 => ?_
    refine spec_bind (Usize.div_spec j (by omega)) fun r hr => ?_
    rw [three] at hr
    step as ⟨f3, back, h3, hback⟩
    refine spec_bind (Usize.rem_spec j (by omega)) fun c hc => ?_
    rw [three] at hc
    refine spec_bind (Array.update_spec f3 c f2 (by simp; omega)) fun a1 ha1 => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, len], fun r' c' lt' => ?_⟩
    have v : (back a1).val = s.val.set r.val a1 := by simp [hback]
    rw [v, getElem!_pos _ r'.val (by simp [len]), List.getElem_set]
    by_cases er : r.val = r'.val
    · rw [if_pos er, ha1, Array.set_val_eq, getElem!_pos _ c'.val (by simp), List.getElem_set]
      by_cases ec : c.val = c'.val
      · rw [if_pos ec]
        exact h2.congr (congrArg (shift g D db) (Fin.ext (by show j.val = 3 * r'.val + c'.val; omega)))
      · rw [if_neg ec, ← getElem!_pos f3.val c'.val (by simp), h3, ← getElem!_pos s.val r.val (by omega), er]
        exact h r' c' (by omega)
    · rw [if_neg er, ← getElem!_pos s.val r'.val (by omega)]
      exact h r' c' (by omega)
  · rintro it it' s e ⟨len, h⟩
    simp only [convert.claims_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, Upto.elts ⟨len, fun r _ => Upto.below ⟨by simp, fun c _ => ?_⟩⟩⟩
    rw [coords_group _ c (by omega)]
    exact h r c (by rw [checks_val]; omega)

variable [X : Ext]
theorem claims_spec {R first x w g} (hR : ConversionIs R first x) (hw : WeightsAre w g) {sums d : Slice U64} {D : Auth} {a db}
    (hs : Below P sums.val (wideValues (a, db))) (hd : Below P d.val D.1.s1) : convert.claims R w sums d ⦃ o =>
      OpensAs o first (.refl _) x.2.2.1 (convClaim g 0) fun ι => group (shift g D db) ι ⦄ := by
  have := usize_big
  obtain ⟨S, hS, hx⟩ := hR
  unfold convert.claims
  refine spec_bind (rows_rows hS) fun n hn => ?_
  refine spec_bind (Usize.add_spec (by rw [base_val, keys_val]; omega)) fun masks hm => ?_
  rw [base_val, keys_val] at hm
  refine spec_bind (Usize.mul_spec (by rw [hn, hm]; omega)) fun i _ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun c0 h0 => ?_
  refine spec_bind (Usize.mul_spec (by rw [hn, hm]; omega)) fun b hb => ?_
  refine spec_bind (factors_loop hw (by rw [hb, hn, hm]) hm rfl) fun f hf => ?_
  refine spec_bind (constants_loop hw hs hd (hn ▸ h0.1)) fun c hc => ?_
  exact spec_mono (combine_spec hS (c := c.deref) (by simpa using hc) hf) fun o ho => opensAs_of hx ho

theorem masked_spec {R first x} (hR : ConversionIs R first x) (gen held) {w : Slice I128} {wide : Wide ℤ}
    (hw : IntsAre w.val (wideValues wide)) (small : size (wideValues wide) ≤ 2 ^ 61) :
    convert.masked R w ⦃ v => Below P v.val (wideValues (x.first gen wide held .conv)) ⦄ := by
  have := usize_big
  have three := keys_val
  have base := base_val
  obtain ⟨S, hS, hx⟩ := hR
  have of {i : Usize} (hi : i.val < 5 * 256 + 21) {β} {f : U64 → Result β} {post}
      (h : ∀ v, Word v ((wideValues wide ⟨i, hi⟩ : ℤ) : Fp) → f v ⦃ post ⦄) :
      (do let u ← Slice.index_usize w i
          let v ← convert.of_wide moulin_core.field.Fp.Insts.Moulin_coreFieldScalar u
          f v) ⦃ post ⦄ := by
    refine spec_bind (hw.upto.slice_index hi) fun u hu => ?_
    refine spec_bind (of_wide_spec laws_p (by norm_num) (by norm_num) ?_) fun v hv => h v (hu ▸ hv)
    rw [hu]; exact_mod_cast size_le_iff_abs.1 small _
  rw [first_conv]
  unfold convert.masked
  refine spec_bind wide_spec fun i hi => ?_
  have e1 : w.len = i := UScalar.eq_of_val_eq (by rw [hi]; simpa using hw.length)
  simp only [massert, e1, if_true, bind_tc_ok]
  refine spec_bind wide_spec fun _ _ => ?_
  simp only [secret_new, bind_tc_ok]
  generalize hT : wideValues (_, _) = T
  refine spec_bind (Pₘ := fun s => Upto Word 1280 s.val T) ?_ fun s hs => ?_
  · unfold convert.masked_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec U64) => Upto Word k s.val T) _ _ _ _ (by simp) Upto.nil ?_ ?_
    · intro k it it' s lt e hs
      rw [base] at lt
      simp only [convert.masked_loop0.body, e, bind_tc_ok]
      refine spec_bind (rows_value hS (r := 0#usize) (by decide) (by omega : k.val < 5 * 256 + 3)) fun f hf => ?_
      refine of (by omega) fun f1 h1 => ?_
      refine spec_bind (fp_sub hf h1) fun f2 h2 => ?_
      refine spec_bind (secret_push _ s f2 (by rw [hs.1]; omega)) fun s' hs' =>
        (spec_ok _).2 ⟨s', rfl, hs' ▸ hs.push (by omega) (h2.congr ?_)⟩
      rw [← hT, wide_left _ lt, wide_left _ lt, hx 0]
      exact congrArg (· - _) (fst_el _).symm
    · intro it it' s e hs
      simp only [convert.masked_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨s, rfl, base ▸ hs⟩
  · unfold convert.masked_loop1
    refine index_loop _ (fun l (s : alloc.vec.Vec U64) => Upto Word (1280 + l) s.val T) _ _ _ _ (by simp) hs ?_ ?_
    · intro l it it' s lt e hs
      rw [checks_val] at lt
      simp only [convert.masked_loop1.body, e, bind_tc_ok]
      refine spec_bind (Usize.div_spec l (by omega)) fun r hr => ?_
      refine spec_bind (Usize.rem_spec l (by omega)) fun c hc => ?_
      rw [three] at hr hc
      refine spec_bind (Usize.add_spec (by omega)) fun k hk => ?_
      refine spec_bind (rows_value hS (by omega : r.val < 7) (by omega : k.val < 5 * 256 + 3)) fun f hf => ?_
      refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
      refine of (by omega) fun f1 h1 => ?_
      refine spec_bind (fp_sub hf h1) fun f2 h2 => ?_
      refine spec_bind (secret_push _ s f2 (by rw [hs.1]; omega)) fun s' hs' =>
        (spec_ok _).2 ⟨s', rfl, hs' ▸ hs.push (by omega) (h2.congr ?_)⟩
      rw [← hT, wide_right _ rfl lt, wide_right _ (hj.trans (by rw [base])) lt]
      dsimp only
      rw [hx, show (⟨r, _⟩ : Fin 7) = ⟨l / 3, by omega⟩ from Fin.ext hr,
        show (⟨k, _⟩ : Fin (5 * 256 + 3)) = finSumFinEquiv (.inr ⟨l % 3, by omega⟩) from Fin.ext (by show k.val = 5 * 256 + l.val % 3; omega)]
      exact congrArg (· - _) (fst_el _).symm
    · intro it it' s e hs
      simp only [convert.masked_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨s, rfl, Upto.below (by rw [checks_val] at hs; exact hs)⟩

theorem sharings : Sharings := ⟨sharing laws_p (by decide), sharing laws_q (by decide)⟩
theorem converts : Convert :=
  ⟨fun _ _ _ gen held _ _ hR hw h => masked_spec hR gen held hw h, fun _ _ => rho_spec,
    fun _ _ _ _ _ hs hd => ⟨dq_spec hs hd, fun _ _ _ _ _ hR hw => claims_spec hR hw hs hd⟩,
    fun _ _ _ _ hw hx => listed_spec hw hx, fun c _ _ _ _ _ _ _ _ _ hw ho hd hl => test_spec c hw ho hd hl⟩
end Refine.MoulinUnaided
