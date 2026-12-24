import Refine.GraupelKeygen.Proof.RowsPure
import Refine.Graupel.Proof.Fips
import Refine.Graupel.Proof.Weighted
import Refine.Graupel.Proof.Gauss
/-! # src/upload.rs: the rows -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

omit X in theorem zz_mut {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
omit X in theorem zz_get {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
omit X in theorem label_short (k : Kind) : (Wire.ascii (label k)).length ≤ 32 := by cases k <;> decide
theorem half_spec (h : Hashes U) (hf : Forms U) (seed : Slice U8) (row r) (p : U64) (hs : seed.val.length = 32) (hr : r < 72)
    (hrow : RowIs row (shape r)) (hp : p.val ∈ (shape r).primes) :
    upload.half seed row p ⦃ v => nats v.val.val = half U (bytes seed.val) (shape r) p.val ⦄ := by
  obtain ⟨-, -, f3, f4, f5, -⟩ := shape_fine r hr
  obtain ⟨r1, r2, -, r4⟩ := hrow
  unfold upload.half
  refine spec_bind (hf.label row.kind) fun v hv => ?_
  have hl : v.val.length ≤ 32 := by rw [← bytes_length, hv]; exact label_short _
  refine spec_mono (h.half seed _ row.number p row.count hs (by simpa using hl) (by omega) (f4 _ hp) (by rw [r4, f5]; split <;> omega))
    fun y hy => ?_
  rw [hy, half, deref_val, hv, r1, r2, r4]
theorem uniform_half_spec (h : Hashes U) (hf : Forms U) (seed : Slice U8) (row r) (hs : seed.val.length = 32) (hr : r < 72)
    (hrow : RowIs row (shape r)) : upload.uniform_half seed row ⦃ v => nats v.val = uniform U (bytes seed.val) (shape r) ⦄ := by
  obtain ⟨-, f2, -, -, f5, -⟩ := shape_fine r hr
  have hc : row.count.val ≤ 61440 := by rw [hrow.2.2.2, f5]; split <;> omega
  have hl : row.primes.val.length = (shape r).primes.length := by rw [← hrow.2.2.1, nats_length]
  have big := usize_big
  unfold upload.uniform_half upload.uniform_half_loop0
  have fit : row.primes.val.length * row.count.val ≤ 34 * 61440 := Nat.mul_le_mul (by omega) hc
  step as ⟨i1, _⟩
  let g (i : ℕ) := half U (bytes seed.val) (shape r) ((shape r).primes.getD i 0)
  have gl (i : ℕ) : (upTo i g).flatten.length = i * row.count.val := by rw [hrow.2.2.2]; exact grid_length ..
  refine index_loop _ (fun i (v : alloc.vec.Vec U32) => nats v.val = (upTo i g).flatten) _ _ _ _ (by simp) (by simp [upTo, nats]) ?_ ?_
  · intro i it it' v hi en hv
    have hi' : i.val < row.primes.val.length := by simpa using hi
    unfold upload.uniform_half_loop0.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨p, hp⟩
    have ep : p.val = (shape r).primes.getD i 0 := by
      rw [← hrow.2.2.1, List.getD_eq_getElem _ _ (by simpa), hp]; simp [nats]
    refine spec_bind (half_spec h hf seed _ r p hs hr hrow (by rw [ep, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
      fun z hz => ?_
    rw [ep] at hz
    have zl : z.val.val.length = row.count.val := by rw [← nats_length, hz, hrow.2.2.2]; simp [half]
    have zs : ∀ k (hk : k < z.val.val.length), z.val.val[k].val < 2 ^ 30 := fun k hk => by
      have hm : z.val.val[k].val ∈ nats z.val.val := List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩
      rw [hz] at hm
      obtain ⟨j, -, e⟩ := List.mem_map.1 hm
      have := prime_pos hr (hl ▸ hi')
      have : NeZero ((shape r).primes.getD i 0) := ⟨by omega⟩
      rw [← e]; exact (ZMod.val_lt _).trans (by omega)
    have vl : v.val.length = i.val * row.count.val := by rw [← nats_length, hv, gl]
    unfold upload.uniform_half_loop0_loop0
    refine spec_bind (Pₘ := fun w : alloc.vec.Vec U32 => nats w.val = nats v.val ++ (nats z.val.val).take row.count.val)
      (index_loop _ (fun k (w : alloc.vec.Vec U32) => nats w.val = nats v.val ++ (nats z.val.val).take k) _ _ _ _ (by simp) (by simp) ?_ ?_) ?_
    · intro k jt jt' w hk em hw
      unfold upload.uniform_half_loop0_loop0.body
      simp only [em, bind_tc_ok, Std.uncurry_apply_pair, zz_get]
      have wl : w.val.length = i.val * row.count.val + k.val := by
        rw [← nats_length, hw, List.length_append, nats_length, vl, List.length_take, nats_length, zl]; omega
      have : i.val * row.count.val ≤ 34 * 61440 := Nat.mul_le_mul (by omega) hc
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      have := zs k (by omega)
      rw [hw', nats_append, hw, List.take_add_one, List.append_assoc]
      congr 2
      simp only [nats, List.map_cons, List.map_nil, List.getElem?_map, List.getElem?_eq_getElem (show k.val < z.val.val.length by omega),
        Option.map_some, Option.toList_some, List.cons.injEq, and_true]
      rw [hy, hx, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    · intro jt jt' w em hw
      unfold upload.uniform_half_loop0_loop0.body
      simp [em, hw]
    · intro w hw
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hw, hv, upTo_succ, List.flatten_concat, List.take_of_length_le (by simp [zl]), hz]
  · intro it it' v en hv
    unfold upload.uniform_half_loop0.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hv, uniform_eq, vec_len_val, hl]; rfl
omit X in theorem write_row_spec (out : alloc.vec.Vec U8) (row r) (c0 : Slice U32) (limbs : List (List ℕ)) (hr : r < 72) (hrow : RowIs row (shape r))
    (hc : nats c0.val = limbs.flatten) (w : Wide) (ho : out.val.length < 2 ^ 40)
    (hl : List.Forall₂ (fun p (v : List ℕ) => v.length = (shape r).count ∧ ∀ x ∈ v, x < p) (shape r).primes limbs) :
    upload.write_row out row c0 ⦃ y => bytes y.val = bytes out.val ++ write ((shape r).primes.map (.mod · (shape r).count)) limbs ⦄ := by
  obtain ⟨-, f2, -, -, f5, -⟩ := shape_fine r hr
  have hn : row.count.val ≤ 61440 := by rw [hrow.2.2.2, f5]; split <;> omega
  have hp : row.primes.val.length = (shape r).primes.length := by rw [← hrow.2.2.1, nats_length]
  have ll := hl.length_eq
  have each (i : ℕ) (hi : i < limbs.length) : (limbs.getD i []).length = row.count.val ∧ ∀ x ∈ limbs.getD i [], x < (shape r).primes.getD i 0 := by
    have := List.forall₂_iff_get.1 hl |>.2 i (by omega) hi
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega), hrow.2.2.2]; simpa using this
  have e : limbs = upTo limbs.length fun i => upTo row.count.val fun k => (limbs.getD i []).getD k 0 :=
    List.ext_getElem (by simp) fun i h1 h2 => by
      have := (each i h1).1
      rw [List.getD_eq_getElem _ _ h1] at this
      rw [upTo_getElem, List.getD_eq_getElem _ _ h1]
      exact List.ext_getElem (by simp [this]) fun k h3 h4 => by rw [upTo_getElem, List.getD_eq_getElem _ _ h3]
  have cl : c0.val.length = limbs.length * row.count.val := by rw [← nats_length, hc, e, grid_length, upTo_length]
  let g (i : ℕ) := Wire.pack (bitsOf ((shape r).primes.getD i 0)) (limbs.getD i [])
  have W : 2 ^ 64 - 1 ≤ Usize.max := le_of_eq w.symm
  unfold upload.write_row upload.write_row_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => bytes v.val = bytes out.val ++ (upTo i g).flatten ∧
    v.val.length ≤ out.val.length + 8 * 61440 * i) _ _ _ _ (by simp) (by simp [upTo]) ?_ ?_
  · intro i it it' v hi en ⟨hv, vl⟩
    have hi' : i.val < row.primes.val.length := by simpa using hi
    have b1 : (i.val + 1) * row.count.val ≤ limbs.length * row.count.val := Nat.mul_le_mul_right _ (by omega)
    have b2 : limbs.length * row.count.val ≤ 34 * 61440 := Nat.mul_le_mul (by omega) hn
    have b3 : (i.val + 1) * row.count.val = i.val * row.count.val + row.count.val := by ring
    unfold upload.write_row_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    rw [hj] at hb
    step as ⟨s, hs, _⟩
    step as ⟨x, hx⟩
    step as ⟨p, hp'⟩
    have ep : p.val = (shape r).primes.getD i 0 := by
      rw [← hrow.2.2.1, List.getD_eq_getElem _ _ (by simpa), hp']; simp [nats]
    obtain ⟨p1, p2⟩ := prime_pos hr (hp ▸ hi')
    obtain ⟨e1, e2⟩ := each i (by omega)
    have ex : nats x.val = limbs.getD i [] := by
      rw [hx, hs]
      refine List.ext_getElem (by rw [e1]; simp [List.slice]; omega) fun k h1 h2 => ?_
      have hk : k < row.count.val := by omega
      have := grid_get 0 (fun i k => (limbs.getD i []).getD k 0) (show i.val < limbs.length by omega) hk
      rw [← e, ← hc, List.getD_eq_getElem _ _ (by simp; nlinarith), List.getD_eq_getElem _ _ h2] at this
      rw [← this]
      simp only [nats, List.slice, List.getElem_map, List.getElem_take, List.getElem_drop]
      congr 2; rw [ha]; ring
    have xl : x.val.length = row.count.val := by rw [← nats_length, ex, e1]
    refine spec_bind (Refine.Graupel.write_spec v x.deref p (by omega) (fun y hy => ?_) (by simp; omega)) fun v' hv' => ?_
    · rw [ep]; exact e2 _ (ex ▸ List.mem_map.2 ⟨y, by simpa using hy, rfl⟩)
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hv', hv, upTo_succ, List.flatten_concat, deref_val, ex, pack_eq (by omega), ep, List.append_assoc]
    · have := congrArg List.length hv'
      have sz := (Refine.Graupel.size_bound (m := p.val) (by omega)).2
      simp only [bytes_length, List.length_append, Refine.Graupel.pack_length, nats_length, deref_val, xl] at this
      have : row.count.val * (p.val - 1).size ≤ 61440 * 62 := Nat.mul_le_mul hn sz
      omega
  · intro it it' v en ⟨hv, _⟩
    unfold upload.write_row_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hv, vec_len_val, hp, write]
    congr 2
    refine List.ext_getElem (by simp [ll]) fun i h1 h2 => ?_
    have h3 : i < (shape r).primes.length := by simpa using h1
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (ll ▸ h3), Form.mod]
omit X in theorem vec_set_slice {α : Type} (y : alloc.vec.Vec α) (j : ℕ) (l : List α) : (y.setSlice! j l).val = y.val.setSlice! j l := by
  simp only [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!, Slice.from_val]
omit X in theorem splice {α : Type} (d : α) (v y : List α) (a n : ℕ) (hy : y.length = n) (h : a + n ≤ v.length) :
    (v.setSlice! a y).length = v.length ∧ ∀ t, (v.setSlice! a y).getD t d = if a ≤ t ∧ t < a + n then y.getD (t - a) d else v.getD t d := by
  have e : v.setSlice! a y = v.take a ++ y ++ v.drop (a + n) := by
    rw [List.setSlice!, hy, show min n (v.length - a) = n by omega, List.take_of_length_le (l := y) hy.le]
  have la : (v.take a).length = a := by rw [List.length_take]; omega
  rw [e]
  refine ⟨by simp only [List.length_append, la, hy, List.length_drop]; omega, fun t => ?_⟩
  simp only [List.getD_eq_getElem?_getD]
  by_cases c : t < a
  · rw [if_neg (by omega), List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt c]
  · by_cases c' : t < a + n
    · rw [if_pos (by omega), List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_right (by omega), la]
    · rw [if_neg (by omega), List.getElem?_append_right (by rw [List.length_append]; omega), List.getElem?_drop, List.length_append, la, hy,
        show a + n + (t - (a + n)) = t by omega]
omit X in theorem part_slice {xi : Slice I64} {ξ : ℕ → ℤ} (hξ : ints xi.val = upTo At.bits ξ) (sξ : ∀ k, |ξ k| < 2 ^ 52)
    (r : Span) (a n : ℕ) (ha : r.start.val = a) (hn : r.end.val = a + n) (fit : a + n ≤ 222784) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I64) xi r ⦃ s => ints s.val = part ξ a n ∧ Sized n 52 s ⦄ := by
  have hl : xi.val.length = 222784 := by rw [← ints_length, hξ, upTo_length]
  simp only [core.slice.index.Slice.index]
  step as ⟨s, hs, _⟩
  have e : ints s.val = part ξ a n := by
    rw [hs]
    refine List.ext_getElem (by simp [List.slice, part]; omega) fun k h1 h2 => ?_
    have hk : k < n := by simpa [part] using h2
    have := congrArg (·[a + k]?) hξ
    simp only [ints, List.getElem?_map, List.getElem?_eq_getElem (show a + k < xi.val.length by omega), Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp only [upTo_length, At.bits]; omega), upTo_getElem] at this
    simp only [ints, part, List.slice, List.getElem_map, List.getElem_take, List.getElem_drop, upTo_getElem, ha]
    exact Option.some.inj this
  refine ⟨e, by rw [← ints_length, e, part, upTo_length], fun x hx => ?_⟩
  have : x.val ∈ part ξ a n := e ▸ List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨k, -, h⟩ := List.mem_map.1 this
  exact h ▸ sξ _
omit X in theorem ofFirst_congr {n : ℕ} {x y : ℕ → ZQ} (h : ∀ k < n, x k = y k) : GraupelFhe.ofFirst n x = GraupelFhe.ofFirst n y :=
  congrArg Graupel.coefficients.symm (funext fun k => by
    by_cases c : k.val < n
    · rw [if_pos c, if_pos c, h k c]
    · rw [if_neg c, if_neg c])
omit X in theorem integers_spec {ring} (hr : IsRing ring) (v : Slice I64) (n : ℕ) (x : ℕ → ℤ) (hn : n ≤ 15360) (hv : ints v.val = upTo n x)
    (small : ∀ k, |x k| < 2 ^ 62) : graupel_fhe.opening.Ring.from_integers ring v ⦃ out =>
      GraupelFhe.Slots out.val.val (GraupelFhe.ofFirst n fun k => x k) ⦄ := by
  have hl : v.val.length = n := by rw [← ints_length, hv, upTo_length]
  have get : ∀ k (hk : k < v.val.length), v.val[k].val = x k := fun k hk => by
    have := congrArg (·[k]?) hv
    simp only [ints, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp; omega), upTo_getElem] at this
    exact Option.some.inj this
  refine spec_mono (GraupelFhe.Ring.from_integers_spec' hr v (by omega) fun a ha => ?_) fun out h => ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    rw [get k hk]; exact small k
  · rw [hl] at h
    rw [ofFirst_congr (y := fun k => (v.val[k]!.val : ℤ)) fun k hk => by rw [getElem!_pos v.val k (by omega), get]]
    exact h
omit X in theorem small_payload_spec {ring} (hr : IsRing ring) (kind) (s1 err : Slice I64) (σ e : ℕ → ℤ) (hs : ints s1.val = upTo 1280 σ)
    (he : ints err.val = upTo 15360 e) (sσ : ∀ k, |σ k| < 2 ^ 62) (se : ∀ k, |e k| < 2 ^ 62) :
    upload.small_payload ring kind s1 err ⦃ out => GraupelFhe.Slots out.val.val (GraupelFhe.ofFirst 15360 (fun k => e k) +
      if kind = .SigningKey then (Graupel.roundedQuotient q : ZQ) • GraupelFhe.ofFirst 1280 fun k => σ k else 0) ⦄ := by
  obtain ⟨-, -, -, -, scale, -, scaled⟩ := GraupelFhe.sharing ring hr
  obtain ⟨-, -, -, add, -⟩ := GraupelFhe.arithmetic ring hr
  unfold upload.small_payload
  refine spec_bind (integers_spec hr err 15360 e le_rfl he se) fun c0 h0 => ?_
  cases kind
  case SigningKey =>
    simp only [bind_tc_ok, if_true]
    refine spec_bind (integers_spec hr s1 1280 σ (by omega) hs sσ) fun c1 h1 => ?_
    simp only [bind_tc_ok, zz_mut, zz_get, alloc.vec.Vec.deref_mut, Std.lift, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun i : U64 => i.val = q) (by unfold graupel.fips.Q mldsa.ring.Q; simp only [WP.spec_ok]; rfl) fun i hi => ?_
    refine spec_bind (scaled 1#u64 i (by rw [hi]; decide) (by rw [hi]; decide +kernel)) fun a ha => ?_
    refine spec_bind (scale _ a _ (Graupel.roundedQuotient q : ZQ) h1 fun j hj => ?_) fun s2 h2 => ?_
    · rw [ha j hj, hi, Nat.mod_mod, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Refine.Graupel.six_dvd hj)]
      simp [Graupel.roundedQuotient]
    refine spec_bind (add _ _ _ _ h0 (by simpa using h2)) fun s5 h5 => ?_
    simpa using h5
  all_goals simpa using h0
theorem lock_row_spec (h : Forms U) (xi : Slice I64) (row r) (c1 : Slice U32) (err : Slice I64) (ξ γ e : ℕ → ℤ) (seed : Bytes)
    (hξ : ints xi.val = upTo At.bits ξ) (sξ : ∀ k, |ξ k| < 2 ^ 52) (hr : 4 ≤ r ∧ r < 24) (hrow : RowIs row (shape r))
    (hc : nats c1.val = uniform U seed (shape r)) (he : ints err.val = upTo 15360 e) (se : ∀ k, |e k| < 2 ^ 14) :
    upload.lock_row xi row c1 err ⦃ v => nats v.val = (formRow U seed ξ γ (shape r) e).flatten ⦄ := by
  have hr' : r < 72 := by omega
  obtain ⟨-, -, f3, -, f5, -⟩ := shape_fine r hr'
  obtain ⟨s1, -, s3⟩ := shape_sort r hr'
  rw [if_pos hr.2] at f5
  rw [if_neg (by omega), if_pos hr.2] at s1
  have p8 := s3 hr.1 hr.2
  have hp : row.primes.val.length = 8 := by rw [← p8, ← hrow.2.2.1, nats_length]
  have hn := hrow.2.1
  have kind : (shape r).kind = .Lock := by revert s1; cases (shape r).kind <;> simp [sort]
  have el : err.val.length = 15360 := by rw [← ints_length, he, upTo_length]
  have eget : ∀ k (hk : k < err.val.length), err.val[k].val = e k := fun k hk => by
    have := congrArg (·[k]?) he
    simp only [ints, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp; omega), upTo_getElem] at this
    exact Option.some.inj this
  have big := usize_big
  have c1' : draws.places.LOCK_KEY.val = 960 := by simp [draws.places.LOCK_KEY]
  have c2' : draws.places.OPENING.val = 15360 := by simp [draws.places.OPENING]
  unfold upload.lock_row
  step as ⟨g, g1, g2⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨key, hkey⟩
  step as ⟨g', g3, g4⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨pr, hpr⟩
  step as ⟨o, o1, o2⟩
  refine spec_bind (part_slice hξ sξ o At.ok 15360 o1 o2 (by decide)) fun a ⟨a1, a2⟩ => ?_
  step as ⟨i4, hi4⟩
  refine spec_bind (part_slice hξ sξ _ (At.g + 960 * ((shape r).number / 4)) 960 (by simp only [At.g]; scalar_tac)
    (by simp only [At.g]; scalar_tac) (by simp only [At.g]; omega)) fun b ⟨b1, b2⟩ => ?_
  step as ⟨i5, hi5⟩
  refine spec_bind (part_slice hξ sξ _ (At.gok + 15360 * ((shape r).number / 4)) 15360 (by simp only [At.gok]; scalar_tac)
    (by simp only [At.gok]; scalar_tac) (by simp only [At.gok]; omega)) fun c ⟨d1, d2⟩ => ?_
  refine spec_bind (h.lock row _ a b c c1 hrow (shape_mem hr').1 kind a2 b2 d2 (hc ▸ uniform_formed seed hr')) fun c0 ⟨h0, form⟩ => ?_
  rw [a1, b1, d1, hc] at h0
  rw [formRow_lock _ _ _ _ s1, ← h0, cutRow, p8, f5]
  obtain ⟨l0, small⟩ := form
  rw [p8, f5] at l0 small
  rw [nats_length] at l0
  let new (i k : ℕ) : ℕ := (((nats c0.val).getD (15360 * i + k) 0 + e k : ℤ) : ZMod ((shape r).primes.getD i 0)).val
  unfold upload.lock_row_loop0
  refine index_loop _ (fun i (v : alloc.vec.Vec U32) => v.val.length = 8 * 15360 ∧ ∀ j < 8, ∀ k < 15360,
    (nats v.val).getD (15360 * j + k) 0 = if j < i then new j k else (nats c0.val).getD (15360 * j + k) 0) _ _ _ _ (by simp)
    ⟨l0, by simp⟩ ?_ ?_
  · intro i it it' v hi en ⟨vl, hv⟩
    have hi' : i.val < 8 := by simpa [hp] using hi
    obtain ⟨p1, p2⟩ := prime_pos hr' (p8 ▸ hi')
    let sum (k : ℕ) : ℤ := e k + (nats c0.val).getD (15360 * i.val + k) 0
    unfold upload.lock_row_loop0.body upload.lock_row_loop0_loop0
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨z, hz⟩
    refine spec_bind (Pₘ := fun w : zeroize.Zeroizing (alloc.vec.Vec I64) => ints w.val.val = upTo 15360 sum)
      (index_loop _ (fun k (w : zeroize.Zeroizing (alloc.vec.Vec I64)) => ints w.val.val = upTo k sum) _ _ _ _ (by simp)
        (by simp [hz, upTo, ints]) ?_ ?_) fun w hw => ?_
    · intro k jt jt' w hk em hw
      have wl : w.val.val.length = k.val := by rw [← ints_length, hw, upTo_length]
      unfold upload.lock_row_loop0_loop0.body
      simp only [em, bind_tc_ok, Std.uncurry_apply_pair, zz_mut]
      step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨y, hy⟩
      step as ⟨y', hy'⟩
      step as ⟨s, hs⟩
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      have hb' : b.val = 15360 * i.val + k.val := by scalar_tac
      have ey : y.val = (nats c0.val).getD (15360 * i.val + k.val) 0 := by
        have := hv i hi' k (by omega)
        rw [if_neg (by omega), List.getD_eq_getElem _ _ (by simp; omega)] at this
        rw [← this, hy]; simp [nats, hb']
      have ly := small i hi' k (by omega)
      have ex := eget k (by omega)
      have sx := abs_lt.1 (se k)
      have e1 : y'.val = y.val := by rw [hy']; exact Refine.Graupel.Sampler.hcast_small y (by omega)
      simp only [hw', ints, List.map_append, List.map_cons, List.map_nil, upTo_succ]
      rw [show List.map (·.val) w.val.val = _ from hw]
      congr 2
      rw [hs, core.num.I64.wrapping_add_val_eq, e1, hx, ex, ey]
      simp only [sum]
      generalize (nats c0.val).getD (15360 * i.val + k.val) 0 = u at ly
      exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    · intro jt jt' w em hw
      unfold upload.lock_row_loop0_loop0.body
      simp [em, ← c2', hw]
    · step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      step as ⟨b, hb⟩
      have ha' : a.val = 15360 * i.val := by scalar_tac
      have hb' : b.val = 15360 * i.val + 15360 := by scalar_tac
      step as ⟨s, back, hs, sl, hback⟩
      simp only [zz_get, bind_tc_ok]
      step as ⟨p, hp'⟩
      have ep : p.val = (shape r).primes.getD i 0 := by
        rw [← hrow.2.2.1, List.getD_eq_getElem _ _ (by simp; omega), hp']; simp [nats]
      refine spec_bind (residues_spec w.val.deref p (by omega) fun x hx => ?_) fun y hy => ?_
      · have : x.val ∈ upTo 15360 sum := hw ▸ List.mem_map.2 ⟨x, by simpa using hx, rfl⟩
        obtain ⟨k, hk, ek⟩ := List.mem_map.1 this
        have ly := small i hi' k (List.mem_range.1 hk)
        have sx := abs_lt.1 (se k)
        rw [← ek, abs_lt]; simp only [sum]; omega
      rw [deref_val, hw] at hy
      have yl : y.val.val.length = 15360 := by rw [← nats_length, hy, List.length_map, upTo_length]
      have sl' : s.val.length = y.val.deref.val.length := by rw [deref_val, yl]; simp only [Slice.length] at sl; omega
      step as ⟨s3, hs3⟩
      have e3 : nats (back s3).val = (nats v.val).setSlice! a.val (nats y.val.val) := by
        rw [hback, hs3, vec_set_slice, deref_val]; simp only [List.setSlice!, nats, List.map_append, List.map_take, List.map_drop, List.length_map]
      obtain ⟨l3, g3⟩ := splice 0 (nats v.val) (nats y.val.val) a.val 15360 (by rw [nats_length, yl]) (by rw [nats_length, vl]; omega)
      refine ⟨_, rfl, by rw [← nats_length, e3, l3, nats_length, vl], fun j hj k hk => ?_⟩
      rw [e3, g3]
      by_cases c : j = i.val
      · subst c
        rw [if_pos (by omega), if_pos (by omega), show 15360 * i.val + k - a.val = k by omega, hy,
          List.getD_eq_getElem _ _ (by rw [List.length_map, upTo_length]; exact hk), List.getElem_map, upTo_getElem, ep]
        simp only [new, sum, add_comm]
      · rw [if_neg (by omega), hv j hj k hk]
        exact if_congr (by omega) rfl rfl
  · intro it it' v en ⟨vl, hv⟩
    unfold upload.lock_row_loop0.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, grid_ext 0 _ (by simpa using vl) fun j hj k hk => ?_⟩
    rw [hv j hj k hk, if_pos (by simpa [hp] using hj)]
omit X in theorem uniform_limbs {v : List U32} {seed : Bytes} {r : ℕ} (hr : r < 4) (h : nats v = uniform U seed (shape r)) :
    Limbs 15360 v fun k => ofLimbs fun l => (uniform U seed (shape r)).getD (15360 * l + k) 0 := by
  obtain ⟨l0, small⟩ := uniform_formed (U := U) seed (show r < 72 by omega)
  have f5 := (shape_fine r (by omega)).2.2.2.2.1
  rw [if_pos (by omega)] at f5
  rw [(shape_sort r (by omega)).2.1 hr, f5, List.length_ofFn] at l0 small
  have lv : v.length = 6 * 15360 := by rw [← nats_length, h, l0]
  refine ⟨lv, fun i hi k hk => ?_⟩
  have := ofLimbs_val (r := fun l => (uniform U seed (shape r)).getD (15360 * l + k) 0) (fun l => by
    have := small l l.2 k hk
    rwa [List.getD_eq_getElem (List.ofFn primeQ) _ (by rw [List.length_ofFn]; exact l.2), List.getElem_ofFn] at this) ⟨i, hi⟩
  rw [primeQ_eq] at this
  rw [this, ← h, List.getD_eq_getElem _ _ (by rw [nats_length]; omega), getElem!_pos v _ (by omega)]
  simp [nats]
omit X in theorem small_tail {ring} (hr : IsRing ring) (key : Slice U32) (c1 : alloc.vec.Vec U32) (c0 : zeroize.Zeroizing (alloc.vec.Vec U32))
    (κ y : RQ) (x : ℕ → ZQ) (hk : GraupelFhe.Slots key.val κ) (h1 : Limbs 15360 c1.val x) (h0 : GraupelFhe.Slots c0.val.val y) :
    (do let z ← graupel_fhe.opening.Ring.from_residues ring c1.deref
        let z1 ← graupel_fhe.opening.Ring.mul ring z.val.deref key
        let s5 ← graupel_fhe.opening.Ring.subtract ring c0.val.slice z1.val.deref
        let i2 ← graupel_fhe.opening.DEGREE
        let z2 ← graupel_fhe.opening.Ring.residues ring (alloc.vec.Vec.deref ⟨s5⟩) i2
        alloc.slice.Slice.to_vec core.clone.CloneU32 z2.val.deref) ⦃ v =>
      nats v.val = (limbsQ 15360 (GraupelFhe.coefficient (y - GraupelFhe.ofFirst 15360 x * κ))).flatten ⦄ := by
  obtain ⟨-, sub, -⟩ := GraupelFhe.sharing ring hr
  obtain ⟨fr, res, mul, -⟩ := GraupelFhe.arithmetic ring hr
  refine spec_bind (fr _ 15360 x le_rfl (by rwa [deref_val])) fun z hz => ?_
  refine spec_bind (mul _ key _ κ (by rwa [deref_val]) hk) fun z1 hz1 => ?_
  refine spec_bind (sub _ _ y _ h0 (by rwa [deref_val])) fun s5 h5 => ?_
  refine spec_bind Refine.Graupel.Residues.opening_degree_spec fun i2 hi2 => ?_
  refine spec_bind (res _ i2 _ (by omega) (by rwa [deref_val])) fun z2 h2 => ?_
  rw [hi2] at h2
  refine spec_mono (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 _ fun _ _ => rfl) fun v hv => ?_
  rw [← limbs_flat h2, ← deref_val z2.val, hv]; rfl
theorem one_row_spec (h : Lawful U) {ring} (hr : IsRing ring) (key : Slice U32) (D) (xi : Slice I64) (seed : Slice U8) (row r) (err : Slice I64)
    (ξ γ e : ℕ → ℤ) (hk : GraupelFhe.Slots key.val (GraupelFhe.ofFirst 15360 fun k => ξ (At.ok + k)))
    (hD : ∀ row r (c₁ : Slice U32) e, RowIs row r → r ∈ shapes.drop 24 → Formed r (nats c₁.val) → Sized 61440 14 e →
      ext.main_row D row c₁ e ⦃ v => nats v.val = U.mainRow (part ξ 0 61440) (part ξ At.sk2 61440) (part ξ At.ok 15360)
        (part ξ At.s 2816) (upTo 128 γ) r (nats c₁.val) (ints e.val) ∧ Formed r (nats v.val) ⦄)
    (hξ : ints xi.val = upTo At.bits ξ) (sξ : ∀ k, |ξ k| < 2 ^ 52) (hs : seed.val.length = 32) (hr' : r < 72) (hrow : RowIs row (shape r))
    (he : ints err.val = upTo (shape r).count e) (se : ∀ k, |e k| < 2 ^ 14) :
    upload.one_row ring key D xi seed row err ⦃ v => nats v.val = (formRow U (bytes seed.val) ξ γ (shape r) e).flatten ⦄ := by
  obtain ⟨-, -, hh, -, hf⟩ := h
  obtain ⟨s1, -⟩ := shape_sort r hr'
  have f5 := (shape_fine r hr').2.2.2.2.1
  have big := usize_big
  unfold upload.one_row
  refine spec_bind (uniform_half_spec hh hf seed row r hs hr' hrow) fun c1 h1 => ?_
  have small (c : r < 4) (kind) (hkind : (shape r).kind = kind) : (do
      let r ← draws.places.S
      let r1 ← draws.places.S
      let i ← graupel.fips.LEN_L
      let i1 ← r1.start + i
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I64) xi { r with «end» := i1 }
      let c0 ← upload.small_payload ring kind s err
      let z ← graupel_fhe.opening.Ring.from_residues ring c1.deref
      let z1 ← graupel_fhe.opening.Ring.mul ring z.val.deref key
      let s5 ← graupel_fhe.opening.Ring.subtract ring c0.val.slice z1.val.deref
      let i2 ← graupel_fhe.opening.DEGREE
      let z2 ← graupel_fhe.opening.Ring.residues ring (alloc.vec.Vec.deref ⟨s5⟩) i2
      alloc.slice.Slice.to_vec core.clone.CloneU32 z2.val.deref) ⦃ v =>
        nats v.val = (formRow U (bytes seed.val) ξ γ (shape r) e).flatten ⦄ := by
    step as ⟨a, a1, a2⟩
    step as ⟨b, b1, b2⟩
    refine spec_bind Refine.Graupel.LEN_L_spec fun i hi => ?_
    step as ⟨j, hj⟩
    refine spec_bind (part_slice hξ sξ _ At.s 1280 a1 (by simp only [At.s]; scalar_tac) (by decide)) fun s ⟨hs, _⟩ => ?_
    rw [if_pos (by omega)] at f5
    refine spec_bind (small_payload_spec hr kind s err (fun k => ξ (At.s + k)) e hs (f5 ▸ he) (fun k => (sξ _).trans (by norm_num))
      fun k => (se _).trans (by norm_num)) fun c0 h0 => ?_
    refine spec_mono (small_tail hr key c1 c0 _ _ _ hk (uniform_limbs c h1) h0) fun v hv => ?_
    rw [hv, formRow_small _ _ _ _ (by simpa [c] using s1), smallRow, hkind]
    by_cases c' : kind = .SigningKey
    · rw [if_pos c', if_pos c']
    · rw [if_neg c', if_neg c']
  have main (c : 24 ≤ r) : ext.main_row D row c1.deref err ⦃ v => nats v.val = (formRow U (bytes seed.val) ξ γ (shape r) e).flatten ⦄ := by
    rw [if_neg (by omega)] at f5
    refine spec_mono (hD row _ c1.deref err hrow ((shape_mem hr').2 c) (by rw [deref_val, h1]; exact uniform_formed _ hr')
      ⟨by rw [← ints_length, he, upTo_length, f5], fun x hx => ?_⟩) fun v ⟨hv, form⟩ => ?_
    · have : x.val ∈ upTo (shape r).count e := he ▸ List.mem_map.2 ⟨x, hx, rfl⟩
      obtain ⟨k, -, ek⟩ := List.mem_map.1 this
      exact ek ▸ se k
    · rw [deref_val, h1, he] at hv
      rw [formRow_main _ _ _ _ (by rw [s1, if_neg (by omega), if_neg (by omega)]), ← hv, cutRow_formed form]
  have ek := hrow.1
  cases hkind : row.kind
  all_goals rw [← ek, hkind] at s1
  case SigningKey =>
    simp only [bind_tc_ok, zz_mut, zz_get, alloc.vec.Vec.deref_mut, Std.lift, Std.uncurry_apply_pair]
    exact small (by simp only [sort] at s1; split_ifs at s1; omega) _ (ek ▸ hkind)
  case Zero =>
    simp only [bind_tc_ok, zz_mut, zz_get, alloc.vec.Vec.deref_mut, Std.lift, Std.uncurry_apply_pair]
    exact small (by simp only [sort] at s1; split_ifs at s1; omega) _ (ek ▸ hkind)
  case Lock =>
    have c : 4 ≤ r ∧ r < 24 := by simp only [sort] at s1; split_ifs at s1 <;> omega
    rw [if_pos c.2] at f5
    exact lock_row_spec hf xi row r _ err ξ γ e _ hξ sξ c hrow (by rwa [deref_val]) (f5 ▸ he) se
  all_goals exact main (by simp only [sort] at s1; split_ifs at s1 <;> omega)
theorem rows_spec (h : Lawful U) (xi gamma : Slice I64) (seed) (errors : Slice (zeroize.Zeroizing (alloc.vec.Vec I64))) (ξ γ : ℕ → ℤ)
    (e : ℕ → ℕ → ℤ) (hξ : ints xi.val = upTo At.bits ξ) (hγ : ints gamma.val = upTo 128 γ) (sξ : ∀ k, |ξ k| < 2 ^ 52)
    (sγ : ∀ k, |γ k| < 2 ^ 52) (se : ∀ r k, |e r k| < 2 ^ 14)
    (he : errors.val = [] ∧ e = 0 ∨ errors.val.map (ints ·.val.val) = upTo 72 fun r => upTo (shape r).count (e r)) :
    upload.rows xi gamma seed errors ⦃ v => v.val.map (nats ·.val) =
      upTo 72 fun r => (formRow U (bytes seed.val) ξ γ (shape r) (e r)).flatten ⦄ := by
  have hf := h.2.2.2.2
  have lx : xi.val.length = 222784 := by rw [← ints_length, hξ, upTo_length]
  have lg : gamma.val.length = 128 := by rw [← ints_length, hγ, upTo_length]
  have c1 : draws.places.GAMMA.val = 128 := by simp [draws.places.GAMMA]
  have c2 : draws.places.SK.start.val = 0 ∧ draws.places.SK.end.val = 61440 := by simp [draws.places.SK, draws.places.MAIN]
  unfold upload.rows
  step as ⟨n, hn⟩
  step
  step
  refine spec_bind GraupelFhe.Ring.new_spec fun ring hr => ?_
  step as ⟨o, o1, o2⟩
  refine spec_bind (part_slice hξ sξ o At.ok 15360 o1 o2 (by decide)) fun s ⟨hs, _⟩ => ?_
  refine spec_bind (integers_spec hr s 15360 (fun k => ξ (At.ok + k)) le_rfl hs fun k => (sξ _).trans (by norm_num)) fun key hk => ?_
  refine spec_bind hf.rows fun all ha => ?_
  refine spec_bind (part_slice hξ sξ _ 0 61440 c2.1 c2.2 (by decide)) fun s1 ⟨a1, b1⟩ => ?_
  step as ⟨o', o3, o4⟩
  refine spec_bind (part_slice hξ sξ o' At.sk2 61440 o3 o4 (by decide)) fun s2 ⟨a2, b2⟩ => ?_
  step as ⟨o'', o5, o6⟩
  refine spec_bind (part_slice hξ sξ o'' At.ok 15360 o5 o6 (by decide)) fun s3 ⟨a3, b3⟩ => ?_
  step as ⟨o''', o7, o8⟩
  refine spec_bind (part_slice hξ sξ o''' At.s 2816 o7 o8 (by decide)) fun s4 ⟨a4, b4⟩ => ?_
  refine spec_bind (hf.main s1 s2 s3 s4 gamma b1 b2 b3 b4 ⟨lg, fun x hx => ?_⟩) fun D hD => ?_
  · have : x.val ∈ upTo 128 γ := hγ ▸ List.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨k, -, ek⟩ := List.mem_map.1 this
    exact ek ▸ sγ k
  rw [a1, a2, a3, a4, hγ] at hD
  have la : all.val.length = 72 := by rw [ha.length_eq, shapes_length]
  unfold upload.rows_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec (alloc.vec.Vec U32)) => v.val.map (nats ·.val) =
    upTo i fun r => (formRow U (bytes seed.val) ξ γ (shape r) (e r)).flatten) _ _ _ _ (by simp) (by simp [upTo]) ?_ ?_
  · intro i it it' v hi en hv
    have hi' : i.val < 72 := by simpa [la] using hi
    have vl : v.val.length = i.val := by simpa using congrArg List.length hv
    have big := usize_big
    unfold upload.rows_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, zz_get, Std.lift]
    step as ⟨row, hrow⟩
    have hrow' : RowIs row (shape i) := by
      have := List.forall₂_iff_get.1 ha |>.2 i (by omega) (by rw [shapes_length]; exact hi')
      rw [hrow, shape, List.getD_eq_getElem _ _ (by rw [shapes_length]; exact hi')]
      exact this
    refine spec_bind (Pₘ := fun y : alloc.vec.Vec U32 => nats y.val = (formRow U (bytes seed.val) ξ γ (shape i) (e i)).flatten) ?_ fun y hy => ?_
    · have go (err : Slice I64) (h' : ints err.val = upTo (shape i).count (e i)) := one_row_spec h hr key.val.deref D xi seed.to_slice row i err
        ξ γ (e i) (by rwa [deref_val]) hD hξ sξ (by simp) hi' hrow' h' (se i)
      rw [to_slice_val] at go
      unfold upload.row_at
      rcases he with ⟨he, rfl⟩ | he
      · step as ⟨b, hb⟩
        rw [if_pos (by simp [hb, he])]
        step as ⟨z, hz⟩
        refine go _ ?_
        rw [deref_val, hz, ← hrow'.2.2.2]
        exact List.ext_getElem (by simp) fun k h1 h2 => by simp [ints]
      · have le : errors.val.length = 72 := by simpa using congrArg List.length he
        step as ⟨b, hb⟩
        rw [if_neg (by simp [hb, le])]
        step as ⟨z, hz⟩
        simp only [zz_get, bind_tc_ok]
        refine go _ ?_
        have := congrArg (·[i.val]?) he
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < errors.val.length by omega), Option.map_some] at this
        rw [List.getElem?_eq_getElem (by rw [upTo_length]; exact hi'), upTo_getElem] at this
        rw [deref_val, hz]; exact Option.some.inj this
    · step as ⟨v', hv'⟩
      exact ⟨_, rfl, by rw [hv', List.map_append, hv, upTo_succ, List.map_singleton, hy]⟩
  · intro it it' v en hv
    unfold upload.rows_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hv, vec_len_val, la]⟩
omit X in theorem formRow_fine (seed ξ γ e) {r} (hr : r < 72) : List.Forall₂ (fun p (v : List ℕ) => v.length = (shape r).count ∧ ∀ x ∈ v, x < p)
    (shape r).primes (formRow U seed ξ γ (shape r) e) := formRow_fine' seed ξ γ e hr
omit X in theorem formAll_fine (seed ξ γ ρ e) : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < f.modulus)
    (ofUploaders 24) (formAll U seed ξ γ ρ e) := formAll_fine' seed ξ γ ρ e
end Refine.GraupelKeygen
