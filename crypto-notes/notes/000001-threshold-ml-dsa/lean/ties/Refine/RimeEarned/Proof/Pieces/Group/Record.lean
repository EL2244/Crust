import Refine.RimeEarned.Proof.Pieces.Describe
import Refine.RimeEarned.Proof.Group
import Refine.RimeEarned.Proof.Pack
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.EncodeBase
/-! # Records and the group of a record -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Rec
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {dx : describe.Description} {d : Description}

omit [rime_earned.Ext] in
theorem pk_size (h : ρ.Sizes) : ρ.P.pkLen = 32 + 320 * ρ.k := by
  rcases h.format with e | e <;> simp only [Row.k, e] <;> decide +kernel
theorem low_at_spec (h : IsRow x d.ρ) : pieces.record.low_at x ⦃ n => n.val = d.lowAt ⦄ := by
  have := usize_big; have := pk_size h.sizes; have := h.sizes.k
  unfold pieces.record.low_at Description.lowAt
  step as ⟨a, ha⟩
  rw [h.set] at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  omega
omit [rime_earned.Ext] in
theorem places (h : d.ρ ∈ rows) : d.lowAt = 100 + 320 * d.ρ.k ∧ d.saltAt = 100 + 736 * d.ρ.k ∧ d.recordLen = 228 + 736 * d.ρ.k + 64 * d.ρ.N ∧
    6 ≤ d.ρ.k ∧ d.ρ.k ≤ 8 ∧ d.ρ.N ≤ 19 := by
  have := pk_size (rows_sized h); have := (rows_sized h).k; have := (rows_counted _ h).N
  unfold Description.recordLen Description.saltAt Description.lowAt; omega
theorem salt_at_spec (h : IsRow x d.ρ) : pieces.record.salt_at x ⦃ n => n.val = d.saltAt ⦄ := by
  have := usize_big; have := places h.1
  unfold pieces.record.salt_at
  refine spec_bind (low_at_spec h) fun a ha => spec_bind (k2_spec h.first) fun b hb => ?_
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  omega
theorem origin_at_spec (h : IsRow x d.ρ) : pieces.record.origin_at x ⦃ n => n.val = d.saltAt + 64 ⦄ := by
  have := usize_big; have := places h.1
  unfold pieces.record.origin_at
  refine spec_bind (salt_at_spec h) fun a ha => ?_
  step as ⟨c, hc⟩
  omega
theorem record_len_spec (h : IsRow x d.ρ) : pieces.record.record_len x ⦃ n => n.val = d.recordLen ⦄ := by
  have := usize_big; have := h.n; have := places h.1
  unfold pieces.record.record_len
  refine spec_bind (origin_at_spec h) fun a ha => ?_
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  omega
/-- The packing of the low part of one polynomial. -/
def lowBytes (w : Rq) : Bytes := simpleBitPack (w.map fun r => 4096 - (power2Round r).2) (2 ^ 13 - 1)
omit [rime_earned.Ext] in
theorem low_length (w : Rq) : (lowBytes w).length = 416 := by rw [lowBytes, simpleBitPack_length]; rfl
omit [rime_earned.Ext] in
theorem low_eq {k : ℕ} (t : Vector Rq k) : packed 13 k (fun p => 4096 - (power2Round (t[p / 256]!)[p % 256]!).2) = t.toList.flatMap lowBytes := by
  have : polys k (fun p => 4096 - (power2Round (t[p / 256]!)[p % 256]!).2) = t.map (·.map fun r => 4096 - (power2Round r).2) :=
    Vector.ext fun l hl => Vector.ext fun i hi => by
      simp only [polys, Vector.getElem_ofFn, Vector.getElem_map, show (256 * l + i) / 256 = l by omega,
        show (256 * l + i) % 256 = i by omega, getElem!_pos t l hl, getElem!_pos t[l] i hi]
  rw [packed, this, Vector.toList_map, List.flatMap_map]; rfl
theorem record_loop_spec (k : Usize) {n : ℕ} (hk : k.val = n) (t0 : Slice Poly) (t : Vector Rq n) (h : AllRed t0.val n) (low : Usize)
    (e : vq t0.val n = modq (t.map (·.map fun r => (power2Round r).2))) (out : alloc.vec.Vec U8)
    (lo : out.val.length = low.val + 416 * n) (hb : out.val.length ≤ 2 ^ 20) :
    pieces.record.record_loop ⟨0#usize, k⟩ t0 low out ⦃ r => Mldsa.Written r.val out.val low.val (t.toList.flatMap lowBytes) ⦄ := by
  subst hk
  have := usize_big
  unfold pieces.record.record_loop
  refine index_loop _ (fun n (z : alloc.vec.Vec U8) => Mldsa.Written z.val out.val low.val ((t.toList.take n).flatMap lowBytes)) _ _ _ _
    (by simp) (Mldsa.Written.nil _ (by omega)) ?_ ?_
  · intro l it it' z hl en a3
    have lz : z.val.length = low.val + 416 * k.val := a3.length.trans lo
    have := h.1
    simp only [pieces.record.record_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index t0 l (by omega)) fun a ha => ?_
    step as ⟨i, hi⟩
    step as ⟨i3, h3⟩
    have c : Mldsa.centre1 (rq a) = t[l.val].map fun r => (power2Round r).2 := by
      rw [ha, ← Mldsa.vq_getElem _ k.val _ hl, e]
      refine Vector.ext fun j hj => ?_
      simp only [Mldsa.centre1, modq, toRq, Vector.getElem_map]
      have := power2Round_spec t[l.val][j]
      exact modpm_cast _ (by omega)
    refine spec_bind (Mldsa.pack_centred_spec a 4096#u32 13#u32 z.slice i3 (by simp) (by simp) (by simp) (ha ▸ h.2 _ hl) (fun j => ?_)
      (by show _ + 32 * 13 ≤ z.val.length; omega)) fun s1 w1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := power2Round_spec t[l.val][j.val]
      simp only [c, Fin.getElem_fin, Vector.getElem_map]
      show (4096 : ℤ) - 2 ^ 13 < _ ∧ _ ≤ (4096 : ℤ)
      omega
    · rw [Mldsa.take_succ_flatMap _ _ _ hl]
      have w2 : Mldsa.Written s1.val z.val i3.val (lowBytes t[l.val]) := by
        rw [c] at w1
        simp only [lowBytes, bitPack, simpleBitPack, Vector.toList_map, List.flatMap_map] at w1 ⊢
        exact w1
      exact a3.append w2 (by rw [Mldsa.length_take_flatMap _ _ low_length _ hl.le]; omega)
  · intro it it' z en a3
    simp only [pieces.record.record_loop.body, en, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a3
    exact (spec_ok _).2 ⟨_, rfl, a3⟩
theorem record_spec (h : IsDescription φ dx d) (rho) (t : Slice Poly) (salt) (digests : Slice U8) (ht : AllRed t.val d.ρ.k)
    (hd : digests.length ≤ 2 ^ 20) : pieces.record.record dx rho t salt digests ⦃ r _ => let sum := vq t.val d.ρ.k
      r.length = d.saltAt + 128 + digests.length ∧
      Same r (d.bytes.take 68 ++ pkEncode d.ρ.P (bytes rho.val) (sum.map (·.map fun r => (power2Round r).1)) ++
        packed 13 d.ρ.k (fun p => 4096 - (power2Round (sum[p / 256]!)[p % 256]!).2) ++ bytes salt.val ++ d.did φ ++ bytes digests.val) ⦄ := by
  have := usize_big
  have hd : digests.val.length ≤ 2 ^ 20 := hd
  have lb : 68 ≤ dx.bytes.val.length := by have := h.laid.len; omega
  have pl := places h.row.1
  have pk := pk_size h.row.sizes
  have hx := h.row
  have hb := h.bytes
  have hdid := h.did
  unfold pieces.record.record
  refine spec_bind (low_at_spec hx) fun low hlow => spec_bind (salt_at_spec hx) fun i hi => ?_
  have k2 := k2_spec hx.first
  generalize d.did φ = did at *
  generalize d.lowAt = lowAt at *
  generalize d.saltAt = saltAt at *
  generalize d.recordLen = len at *
  obtain ⟨db, ρ, en⟩ := d
  dsimp only at *
  have es := hx.set
  clear hx h
  unfold Row.k at *
  generalize ρ.P = P at *
  subst es
  step as ⟨out, ho, lo⟩
  step as ⟨i1, h1⟩
  step as ⟨s, back, hs, ls, hback⟩
  step as ⟨i2, h2⟩
  step as ⟨s1, e1, l1⟩
  step as ⟨s2, e2⟩
  step as ⟨i5, h5⟩
  have l1 : s2.val.length = 68 := by rw [e2]; exact l1.trans h2
  have lo : out.val.length = saltAt := lo.trans hi
  have o1 : (back s2).val = s2.val ++ out.val.drop 68 := by rw [hback, setSlice_fit _ _ _ (by omega), l1]; simp
  have l2 : (back s2).val.length = saltAt := by rw [o1]; simp; omega
  step as ⟨s3, back1, hs3, ls3, hback1⟩
  have ls3 : s3.val.length = (Mldsa.par dx.row.set).pkLen := by have : s3.val.length = low.val - i5.val := ls3; omega
  refine spec_bind (Mldsa.split_public_spec dx.row.set rho t s3 ht ls3.ge) fun ⟨t1, s4⟩ ⟨r1, _, r3, r4⟩ => ?_
  have lp := Mldsa.Keys.pkOf_length dx.row.set (bytes rho.val) (by simp) (vq t.val _)
  have e4 := r4.whole (lp.trans ls3.symm)
  have l4 : s4.val.length = (Mldsa.par dx.row.set).pkLen := r4.length.trans ls3
  have o2 : (back1 s4).val = s2.val ++ s4.val ++ (back s2).val.drop lowAt := by
    rw [hback1, vec_setSlice_val, setSlice_fit _ _ _ (by omega), h5, l4, o1, List.take_left' l1, show 68 + (Mldsa.par dx.row.set).pkLen = lowAt by omega]
  have l5 : (back1 s4).val.length = saltAt := by rw [o2]; simp; omega
  refine spec_bind k2 fun k hk => ?_
  refine spec_bind (record_loop_spec k hk t1 _ r1 low r3 _ (by omega) (by omega)) fun out3 w3 => ?_
  have ll : ((vq t.val (Mldsa.par dx.row.set).k).toList.flatMap lowBytes).length = 416 * (Mldsa.par dx.row.set).k := by
    have := Mldsa.length_take_flatMap (vq t.val (Mldsa.par dx.row.set).k) _ low_length _ le_rfl
    rw [List.take_of_length_le (by simp)] at this; omega
  have l6 : out3.val.length = saltAt := w3.length.trans l5
  have e3 : bytes out3.val = bytes s2.val ++ bytes s4.val ++ (vq t.val (Mldsa.par dx.row.set).k).toList.flatMap lowBytes := by
    rw [w3.1, ll, List.drop_of_length_le (by rw [bytes_length]; omega), List.append_nil, o2, ← bytes_take,
      List.take_left' (by simp; omega), bytes_append]
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun out4 g4 => ?_
  refine spec_bind (extend_spec _ _ (by simp [g4]; omega)) fun out5 g5 => ?_
  refine spec_bind (extend_spec _ _ (by simp [g5, g4]; omega)) fun out6 g6 => (spec_ok _).2 ?_
  refine ⟨by show out6.val.length = saltAt + 128 + digests.val.length; simp [g6, g5, g4]; omega, ?_⟩
  rw [Same, g6, g5, g4, bytes_append, bytes_append, bytes_append, e3, e4, low_eq, to_slice_val, to_slice_val, hdid, e2, e1, h2,
    List.slice_zero_j, bytes_take, hb]
theorem identifier_spec (C : Computes φ) (h : IsDescription φ dx d) (view₁) (record : Slice U8) (hr : 100 ≤ record.length) :
    pieces.record.identifier dx view₁ record ⦃ a => bytes a.val = d.kid φ (bytes view₁.val) (bytes record.val) ⦄ := by
  have hr : 100 ≤ record.val.length := hr
  unfold pieces.record.identifier
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨s, hs, _⟩
  refine spec_bind (C.group record) fun a ha => spec_mono (C.kid _ _ _ _) fun k hk => ?_
  rw [hk, ha, h.did, hs, slice_eq_part _ _ _ 32 (by omega), h2, bytes_part]; rfl
/-- The low part of t that a record holds. -/
def lowOf (d : Description) (record : Bytes) (p : ℕ) : ℤ := 4096 - unpacked 13 (part record d.lowAt (416 * d.ρ.k)) p
omit [rime_earned.Ext] in
theorem lowOf_range (record : Bytes) (p : ℕ) : -4096 < lowOf d record p ∧ lowOf d record p ≤ 4096 := by
  have := bitsToInteger_lt (part (bytesToBits (part record d.lowAt (416 * d.ρ.k))) (13 * p) 13)
  have l : 2 ^ (part (bytesToBits (part record d.lowAt (416 * d.ρ.k))) (13 * p) 13).length ≤ 2 ^ 13 :=
    Nat.pow_le_pow_right (by norm_num) (by simp [part])
  unfold lowOf unpacked; omega
theorem low_part_spec (h : IsRow x d.ρ) (record : Slice U8) (hr : d.saltAt ≤ record.val.length) :
    pieces.record.low_part x record ⦃ r => Holds d.ρ.k r.val (lowOf d (bytes record.val)) ⦄ := by
  have big := usize_big; have := places h.1
  unfold pieces.record.low_part pieces.record.low_part_loop
  refine spec_bind (k2_spec h.first) fun k0 _ => spec_bind (k2_spec h.first) fun k hk => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec SignedPoly) => r.val.length = k ∧
    ∀ l < k, ∀ i < 256, ((r.val[l]!).val[i]!).val = lowOf d (bytes record.val) (256 * l + i)) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro l it it' r hl en ⟨lr, a2⟩
    simp only [pieces.record.low_part_loop.body, en, bind_tc_ok]
    refine spec_bind (low_at_spec h) fun i hi => ?_
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    refine spec_bind (Mldsa.unpack_centred_spec record i3 4096#u32 13#u32 (by decide) (by decide) (by decide)
      (by show _ + 32 * 13 ≤ _; omega)) fun w ⟨rw', hw⟩ => spec_bind (Mldsa.centred_spec w rw') fun u hu => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', lr], fun m hm j hj => ?_⟩
    by_cases c : m = l.val
    · have e := unpack_entry (part (bytes record.val) d.lowAt (416 * d.ρ.k)) 13 l.val j (by decide) hj
      have p : part (part (bytes record.val) d.lowAt (416 * d.ρ.k)) (32 * 13 * l.val) (32 * 13) = part (bytes record.val) i3.val (32 * 13) := by
        simp only [part, List.drop_take, List.take_take, List.drop_drop]
        rw [Nat.min_eq_left (by omega), show i3.val = d.lowAt + 32 * 13 * l.val by omega]
      have b := lowOf_range (d := d) (bytes record.val) (256 * l.val + j)
      have v : (bitUnpack (part (bytes record.val) i3.val (32 * 13)) 4095 4096)[j] = lowOf d (bytes record.val) (256 * l.val + j) := by
        rw [lowOf, ← e, p, co, getElem!_pos _ j hj]
        simp only [bitUnpack, simpleBitUnpack, Vector.getElem_ofFn]; rfl
      rw [c, hr', getElem!_pos (r.val ++ [u]) _ (by simp [lr]), List.getElem_append_right (by omega), ← Mldsa.si_getElem _ _ hj]
      simp only [lr, Nat.sub_self, List.getElem_cons_zero, hu, hw, Mldsa.centre1, toRq, Vector.getElem_map]
      exact (congrArg (fun y : ℤ => modpm ((y : Fq).val : ℤ) q) v).trans (modpm_cast _ (by omega))
    · rw [← a2 m (by omega) j hj, hr', getElem!_pos (r.val ++ [u]) _ (by simp; omega), List.getElem_append_left (by omega),
        getElem!_pos r.val m (by omega)]
  · rintro it it' r en ⟨a1, a2⟩
    simp only [pieces.record.low_part_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a1.trans hk, fun p hp => ?_⟩
    rw [a2 (p / 256) (by omega) (p % 256) (by omega), Nat.div_add_mod]
theorem read_spec (C : Computes φ) (h : IsDescription φ dx d) (record : Slice U8) (hr : record.length = d.recordLen) :
    pieces.record.read dx record ⦃ (Gives IsGroup · (d.group φ (bytes record.val))) ⦄ := by
  have hr : record.val.length = d.recordLen := hr
  have := places h.row.1; have := pk_size h.row.sizes
  unfold pieces.record.read Description.group
  refine spec_bind (C.group record) fun gid hg => spec_bind (low_at_spec h.row) fun i hi => ?_
  step as ⟨i1, h1⟩
  step as ⟨s, hs, ls⟩
  have ep : bytes s.val = part (bytes record.val) 68 d.ρ.P.pkLen := by
    rw [hs, slice_eq_part _ _ _ d.ρ.P.pkLen (by omega), h1, bytes_part]
  refine spec_bind (low_part_spec h.row record (by omega)) fun lo hlo => ?_
  refine spec_mono (group_new_spec h.row.first dx.did gid s (by omega) lo
    ⟨hlo, fun p _ => abs_le.2 ⟨(lowOf_range _ p).1.le, (lowOf_range _ p).2⟩⟩ _ (T := []) (by simp [h.row.kind]) .nil) fun r e => ?_
  rw [ep, hg, h.did] at e
  exact e
omit [rime_earned.Ext] in
theorem group_row {record g} (h : d.group φ record = .ok g) : g.ρ = d.ρ := by
  obtain ⟨_, -, h⟩ := of_bind h
  cases h; rfl
end Refine.RimeEarned.Pieces.Rec
