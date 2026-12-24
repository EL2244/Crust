import Refine.AllLive.Statement.Bodies
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Exact
import Rust.Std.Spec
/-! # The bodies of hash.rs compute the functions of the standards -/
noncomputable section
namespace AllLive.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust
open Common hiding fixed
open Refine.Mldsa
open Fips204.Keccak (cshake256)

namespace Body
/-- x has taken the label p and then M. -/
def Fed (x : mldsa.keccak.Xof) (p : String) (M : Bytes) : Prop :=
  Took x 136 24 0x04 (cshakeHead [] (ascii ("all-live/" ++ p)) ++ M) ∧ ascii ("all-live/" ++ p) ≠ []
theorem start (p : String) (S : Slice U8) (h : bytes S.val = ascii ("all-live/" ++ p)) (h0 : S.val ≠ [])
    (h1 : S.val.length < 2 ^ 61) : mldsa.keccak.Xof.labelled S ⦃ x => Fed x p [] ⦄ :=
  spec_mono (labelled_spec S h0 h1) fun x hx => ⟨by rwa [List.append_nil, ← h], by
    rw [← h]; intro e; exact h0 (List.map_eq_nil_iff.1 e)⟩
theorem feed {x p M} (h : Fed x p M) (s : Slice U8) : mldsa.keccak.Xof.with x s ⦃ y => Fed y p (M ++ bytes s.val) ⦄ :=
  spec_mono (with_spec x s h.1) fun y hy => ⟨by rwa [← List.append_assoc], h.2⟩
theorem finish {x p M} (h : Fed x p M) : mldsa.keccak.Xof.finish x ⦃ s => Gives s (standard.h p M) 0 ⦄ :=
  spec_mono (finish_spec x h.1) fun s hs => by rwa [labelled_eq _ _ h.2] at hs
theorem out32 {x p M} (h : Fed x p M) : mldsa.keccak.Xof.digest32 x ⦃ y => bytes y.val = first (standard.h p M) 32 ⦄ :=
  spec_mono (digest32_spec x h.1) fun y hy => by rwa [labelled_eq _ _ h.2] at hy
theorem out64 {x p M} (h : Fed x p M) : mldsa.keccak.Xof.digest64 x ⦃ y => bytes y.val = first (standard.h p M) 64 ⦄ :=
  spec_mono (digest64_spec x h.1) fun y hy => by rwa [labelled_eq _ _ h.2] at hy
/-- A whole array is filled from the start of a stream. -/
theorem fill {f} {N : Usize} (s : mldsa.keccak.Stream) (hs : Gives s f 0) (a : Array U8 N) :
    (do let (_, y) ← mldsa.keccak.Stream.squeeze s a.to_slice
        ok (a.from_slice y) : Result (Array U8 N)) ⦃ r => bytes r.val = first f N.val ⦄ := by
  refine spec_bind (squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨y1, y2, -⟩
  have hl : y.val.length = N.val := by rw [y1]; simp
  refine (spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ hl, y2]; simp [first]; rfl

variable [all_live_hash.Ext]
theorem read_spec' {x p M} (h : Fed x p M) (len : Usize) :
    all_live_hash.hash.read x len ⦃ v => bytes v.val = first (standard.h p M) len.val ⦄ := by
  unfold all_live_hash.hash.read all_live_hash.wipe.Wiped.new
  step as ⟨v, hv, hv'⟩
  refine spec_bind (finish h) fun s hs => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨-, y2, -⟩
  have ho : v.slice.val.length = len.val := by rw [← hv']; rfl
  refine (spec_ok _).2 ?_
  show bytes y.val = _
  rw [y2, ho]; rfl
theorem blocks_spec' {x p M} (h : Fed x p M) (count : Usize) :
    all_live_hash.hash.read_blocks x count ⦃ v => v.val.map (fun b => bytes b.val) = blocks (standard.h p M) count.val ⦄ := by
  unfold all_live_hash.hash.read_blocks all_live_hash.wipe.Wiped.new
  refine spec_bind (alloc.vec.from_elem_spec _ _ count (array_clone _)) fun v ⟨hv, hv'⟩ => ?_
  simp only [bind_tc_ok]
  refine spec_bind (finish h) fun s hs => ?_
  unfold all_live_hash.hash.read_blocks_loop
  generalize standard.h p M = f at hs ⊢
  refine range_loop _ count.val (fun n (z : alloc.vec.Vec (Array U8 136#usize) × mldsa.keccak.Stream) =>
    z.1.val.length = count.val ∧ Gives z.2 f (136 * n) ∧ ∀ m < n, bytes (z.1.val[m]!).val = List.ofFn (Stream.cut f (136 * m) 136))
    _ _ _ rfl (Nat.zero_le _) ⟨by simpa using hv', hs, fun m hm => by simp at hm⟩ ?_ ?_
  · rintro i it it' ⟨out, t⟩ hi e ⟨h1, h2, h3⟩
    unfold all_live_hash.hash.read_blocks_loop.body
    dsimp only at h1 h2 h3 ⊢; rw [e]; simp only [bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    simp only [Array.to_slice_mut, lift, bind_tc_ok]
    refine spec_bind (squeeze_spec t _ h2) ?_
    rintro ⟨t', y⟩ ⟨y1, y2, y3⟩
    have hl : y.val.length = (136#usize).val := by rw [y1]; simp
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, h1], by simpa [mul_add] using y3, fun m hm => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
    · rw [← h3 m c]; congr 2; simp [getElem!_def, List.getElem?_set_ne (show i.val ≠ m by omega)]
    · rw [getElem!_pos _ _ (by simpa [h1] using hi), List.getElem_set_self, Array.from_slice_val _ _ hl, y2]
      simp only [Array.val_to_slice, a.property]; rfl
  · rintro it ⟨out, t⟩ e ⟨h1, -, h3⟩
    unfold all_live_hash.hash.read_blocks_loop.body
    dsimp only at h1 h3 ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by rw [List.length_map, h1, blocks, List.length_map, List.length_range]) fun m m1 m2 => ?_⟩
    have hm : m < count.val := by rwa [List.length_map, h1] at m1
    simp only [blocks, List.getElem_map, List.getElem_range]
    rw [← h3 m hm, getElem!_pos out.val m (by omega)]

theorem h_body (a b : Slice U8) :
    all_live_hash.hash.h a b ⦃ v => fixed 256 v.val = standard.fips (bytes a.val ++ bytes b.val) ⦄ := by
  unfold all_live_hash.hash.h
  refine spec_bind shake256_spec fun x0 h0 => spec_bind (with_spec _ a h0) fun x1 h1 =>
    spec_bind (with_spec _ b h1) fun x2 h2 => spec_bind (finish_spec _ h2) fun s hs => ?_
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  refine spec_mono (fill s hs _) fun r hr => ?_
  rw [fixed, hr, shake256_eq, List.nil_append]
  exact (fix_ofFn _).trans (funext fun i => by simp [Stream.cut, standard, Fips204.real])
theorem matrix_body (rho : Array U8 32#usize) : all_live_hash.hash.matrix rho ⦃ m => IsMat m (standard.mat (key rho)) ⦄ := by
  unfold all_live_hash.hash.matrix
  refine spec_mono (expand_a_exact _ rho) fun m hm => ⟨_, hm.1, ?_⟩
  simp only [standard, key]; rw [ofFn_fixed 32 _ (by simp)]; rfl
theorem half_le (x : ℕ) : |(Fips204.coeffFromHalfByte Fips204.ml65 x).getD 0| ≤ 4 := by
  (rewrite [Fips204.coeffFromHalfByte_fun]; beta_reduce)
  split_ifs with c c'
  · exact absurd c.1 (by decide)
  · simp only [Option.getD_some]; rw [abs_le]; omega
  · simp
theorem centred_of {n : ℕ} {v : List Poly} {x : Vector Fips204.R n} (hl : v.length = n) (hr : AllRed v n)
    (e : vq v n = Fips204.modq x) (hx : ∀ i, |Fips204.toVec x i| ≤ 4) : Centred n v (Fips204.toVec x) := by
  refine ⟨hl, hr, fun i => ?_⟩
  have w : ((word v i.val : ℕ) : Fq) = ((Fips204.toVec x i : ℤ) : Fq) := by
    have := congrArg (fun y => Fips204.toVec y i) e
    simp only [Fips204.toVec, vq, rq, Fips204.modq, Fips204.toRq, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map] at this ⊢
    exact this
  have lt : word v i.val < q := hr.2 _ i.divNat.isLt _ i.modNat.isLt
  have m := (ZMod.intCast_eq_intCast_iff' (word v i.val) (Fips204.toVec x i) q).1 (by simpa using w)
  have b := abs_le.1 (hx i)
  have hq : (q : ℤ) = 8380417 := rfl
  have hq' : q = 8380417 := rfl
  unfold modpm
  rw [hq] at m ⊢
  split_ifs <;> omega
theorem nine {x : ℤ} (h : |x| ≤ 4) : ((Fin.ofNat 9 (x + 4).toNat : Fin 9) : ℤ) - 4 = x := by
  have := abs_le.1 h
  show (((x + 4).toNat % 9 : ℕ) : ℤ) - 4 = x
  omega
theorem secret_body (s : Array U8 64#usize) (one two : Slice Poly) (h1 : one.length = 5) (h2 : two.length = 6) :
    all_live_hash.hash.secret s one two ⦃ one' two' => Centred 5 one'.val (AllLive.keyOf (standard.key (dig s))).1 ∧
      Centred 6 two'.val (AllLive.keyOf (standard.key (dig s))).2 ⦄ := by
  unfold all_live_hash.hash.secret
  refine spec_bind (expand_s_exact .MlDsa65 s one two h1.ge h2.ge) ?_
  rintro ⟨b, t1, t2⟩ ⟨r1, r2, s1, s2, e1, e2, -⟩
  refine (spec_ok _).2 ?_
  simp only [standard, dig, AllLive.keyOf]; rw [ofFn_fixed 64 _ (by simp)]
  have b1 (i) : |Fips204.toVec (vectorsOf Fips204.ml65 Fips204.real used (bytes s.val)).1 i| ≤ 4 := by
    simp only [Fips204.toVec, vectorsOf, boundedPoly, Fin.getElem_fin, Vector.getElem_ofFn]; exact half_le _
  have b2 (i) : |Fips204.toVec (vectorsOf Fips204.ml65 Fips204.real used (bytes s.val)).2 i| ≤ 4 := by
    simp only [Fips204.toVec, vectorsOf, boundedPoly, Fin.getElem_fin, Vector.getElem_ofFn]; exact half_le _
  exact ⟨(funext fun i => nine (b1 i)).symm ▸ centred_of (s1.1.trans h1) r1 e1 b1,
    (funext fun i => nine (b2 i)).symm ▸ centred_of (s2.1.trans h2) r2 e2 b2⟩
theorem deal_body (s : Array U8 64#usize) (purpose : U8) (party draw : U16) (len : Usize) : all_live_hash.hash.deal s purpose party draw len ⦃ v =>
    bytes v.val = first (standard.h "deal" (bytes s.val ++ [byte purpose] ++ le16 party.val ++ le16 draw.val)) len.val ⦄ := by
  unfold all_live_hash.hash.deal
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "deal" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  refine spec_bind (feed h3 _) fun x4 h4 => ?_
  exact spec_mono (read_spec' h4 len) fun y hy => by simpa [le16, u16_to_le] using hy
theorem parcel_pad_body (ss : Array U8 32#usize) (len : Usize) : all_live_hash.hash.parcel_pad ss len ⦃ v =>
    bytes v.val = first (standard.h "parcel-pad" (bytes ss.val)) len.val ⦄ := by
  unfold all_live_hash.hash.parcel_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "parcel-pad" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  exact spec_mono (read_spec' h1 len) fun y hy => by simpa [le16, u16_to_le] using hy
theorem parcel_tag_body (ss : Array U8 32#usize) (party : U16) (head hidden : Slice U8) : all_live_hash.hash.parcel_tag ss party head hidden ⦃ v =>
    bytes v.val = first (standard.h "parcel-tag" (bytes ss.val ++ le16 party.val ++ bytes head.val ++ bytes hidden.val)) 32 ⦄ := by
  unfold all_live_hash.hash.parcel_tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "parcel-tag" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  refine spec_bind (feed h3 _) fun x4 h4 => ?_
  exact spec_mono (out32 h4) fun y hy => by simpa [le16, u16_to_le] using hy
theorem parcel_digest_body (p : Slice U8) : all_live_hash.hash.parcel_digest p ⦃ v =>
    bytes v.val = first (standard.h "parcel" (bytes p.val)) 32 ⦄ := by
  unfold all_live_hash.hash.parcel_digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "parcel" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  exact spec_mono (out32 h1) fun y hy => by simpa [le16, u16_to_le] using hy
theorem group_body (b : Slice U8) : all_live_hash.hash.group b ⦃ v =>
    bytes v.val = first (standard.h "group" (bytes b.val)) 64 ⦄ := by
  unfold all_live_hash.hash.group
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "group" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  exact spec_mono (out64 h1) fun y hy => by simpa [le16, u16_to_le] using hy
theorem nonce_body (tk : Array U8 64#usize) (k : U16) (count : Usize) : all_live_hash.hash.nonce tk k count ⦃ v =>
    v.val.map (fun b => bytes b.val) = blocks (standard.h "nonce" (bytes tk.val ++ le16 k.val)) count.val ⦄ := by
  unfold all_live_hash.hash.nonce
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "nonce" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  exact spec_mono (blocks_spec' h2 count) fun y hy => by simpa [le16, u16_to_le] using hy
theorem commit_body (gid : Array U8 64#usize) (party : U16) (sd : Slice U8) : all_live_hash.hash.commit gid party sd ⦃ v =>
    bytes v.val = first (standard.h "commit" (bytes gid.val ++ le16 party.val ++ bytes sd.val)) 64 ⦄ := by
  unfold all_live_hash.hash.commit
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "commit" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  exact spec_mono (out64 h3) fun y hy => by simpa [le16, u16_to_le] using hy
theorem commit_pad_body (gid : Array U8 64#usize) (party : U16) (sd : Slice U8) (k : U16) (len : Usize) :
    all_live_hash.hash.commit_pad gid party sd k len ⦃ v =>
    bytes v.val = first (standard.h "commit-pad" (bytes gid.val ++ le16 party.val ++ bytes sd.val ++ le16 k.val)) len.val ⦄ := by
  unfold all_live_hash.hash.commit_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "commit-pad" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  refine spec_bind (feed h3 _) fun x4 h4 => ?_
  exact spec_mono (read_spec' h4 len) fun y hy => by simpa [le16, u16_to_le] using hy
theorem session_body (gid mu : Array U8 64#usize) (digests sum : Slice U8) : all_live_hash.hash.session gid mu digests sum ⦃ v =>
    bytes v.val = first (standard.h "session" (bytes gid.val ++ bytes mu.val ++ bytes digests.val ++ bytes sum.val)) 64 ⦄ := by
  unfold all_live_hash.hash.session
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "session" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  refine spec_bind (feed h3 _) fun x4 h4 => ?_
  exact spec_mono (out64 h4) fun y hy => by simpa [le16, u16_to_le] using hy
theorem label_body (ssid : Array U8 64#usize) (hashes : Slice U8) : all_live_hash.hash.label ssid hashes ⦃ v =>
    bytes v.val = first (standard.h "label" (bytes ssid.val ++ bytes hashes.val)) 64 ⦄ := by
  unfold all_live_hash.hash.label
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "label" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  exact spec_mono (out64 h2) fun y hy => by simpa [le16, u16_to_le] using hy
theorem pad_body (tk lb : Array U8 64#usize) (draw : U16) (count : Usize) : all_live_hash.hash.pad tk lb draw count ⦃ v =>
    v.val.map (fun b => bytes b.val) = blocks (standard.h "score-pad" (bytes tk.val ++ bytes lb.val ++ le16 draw.val)) count.val ⦄ := by
  unfold all_live_hash.hash.pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "score-pad" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  exact spec_mono (blocks_spec' h3 count) fun y hy => by simpa [le16, u16_to_le] using hy
theorem coins_body (tk lb : Array U8 64#usize) (len : Usize) : all_live_hash.hash.coins tk lb len ⦃ v =>
    bytes v.val = first (standard.h "coin" (bytes tk.val ++ bytes lb.val)) len.val ⦄ := by
  unfold all_live_hash.hash.coins
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "coin" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  exact spec_mono (read_spec' h2 len) fun y hy => by simpa [le16, u16_to_le] using hy
theorem mask_body (pair : Slice U8) (lb : Array U8 64#usize) (k : U16) (len : Usize) : all_live_hash.hash.mask pair lb k len ⦃ v =>
    bytes v.val = first (standard.h "mask" (bytes pair.val ++ bytes lb.val ++ le16 k.val)) len.val ⦄ := by
  unfold all_live_hash.hash.mask
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "mask" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  exact spec_mono (read_spec' h3 len) fun y hy => by simpa [le16, u16_to_le] using hy
theorem token_body (gid : Array U8 64#usize) (party : U16) (k : Array U8 32#usize) (fresh : Array U8 48#usize) :
    all_live_hash.hash.token gid party k fresh ⦃ v =>
    bytes v.val = first (standard.h "token" (bytes gid.val ++ le16 party.val ++ bytes k.val ++ bytes fresh.val)) 64 ⦄ := by
  unfold all_live_hash.hash.token all_live_hash.wipe.Wiped.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "token" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (feed h2 _) fun x3 h3 => ?_
  refine spec_bind (feed h3 _) fun x4 h4 => ?_
  refine spec_bind (finish h4) fun s hs => ?_
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  exact spec_mono (fill s hs _) fun y hy => by simpa [le16, u16_to_le] using hy
theorem seed_body (tk : Array U8 64#usize) : all_live_hash.hash.seed tk ⦃ v =>
    bytes v.val = first (standard.h "seed" (bytes tk.val)) 48 ⦄ := by
  unfold all_live_hash.hash.seed all_live_hash.wipe.Wiped.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "seed" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => ?_
  refine spec_bind (finish h1) fun s hs => ?_
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  exact spec_mono (fill s hs _) fun y hy => by simpa [le16, u16_to_le] using hy
theorem dealing_body (sd : Array U8 64#usize) (row : Array U8 3#usize) (keys : Slice (alloc.vec.Vec U8)) :
    all_live_hash.hash.dealing sd row keys ⦃ v =>
    bytes v.val = first (standard.h "dealing" (bytes sd.val ++ bytes row.val ++ (owned keys.val).flatten)) 64 ⦄ := by
  unfold all_live_hash.hash.dealing all_live_hash.wipe.Wiped.new all_live_hash.hash.dealing_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (start "dealing" _ (by simp; decide) (by simp) (by simp)) fun x0 h0 => ?_
  refine spec_bind (feed h0 _) fun x1 h1 => spec_bind (feed h1 _) fun x2 h2 => ?_
  refine spec_bind (index_loop _ (fun k x => Fed x "dealing" (bytes sd.val ++ bytes row.val ++ (owned (keys.val.take k)).flatten))
    (fun x => Fed x "dealing" (bytes sd.val ++ bytes row.val ++ (owned keys.val).flatten)) _ _ _ (by simp)
    (by simpa [owned] using h2) ?_ ?_) fun x3 h3 => ?_
  · intro j it it' x hj e h
    have hj : j.val < keys.val.length := by simpa using hj
    simp only [all_live_hash.hash.dealing_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    refine spec_bind (absorb_spec x _ h.1) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_, h.2⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hj, owned, List.map_append, List.flatten_append, ← List.append_assoc, ← List.append_assoc]
    simpa only [owned, hv, Option.toList_some, List.map_singleton, List.flatten_singleton, List.append_assoc, deref_val] using hy
  · intro it it' x e h
    simp only [all_live_hash.hash.dealing_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  refine spec_bind (finish h3) fun s hs => ?_
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  exact fill s hs _
end Body

open Body in
theorem bodies_compute : Bodies := fun X φ _ hX =>
  have : all_live_hash.Ext := { X.toExt with }
  @Computes.mk (bodies X) φ standard h_body matrix_body secret_body (fun s p i d n _ => deal_body s p i d n)
    (fun s n _ => parcel_pad_body s n) (fun s i h e _ _ => parcel_tag_body s i h e) (fun p _ => parcel_digest_body p)
    (fun b _ => group_body b) token_body (fun t k n _ => nonce_body t k n) seed_body (fun g i s _ => commit_body g i s)
    (fun g i s k n _ _ => commit_pad_body g i s k n) (fun g m d s _ _ => session_body g m d s) (fun s h _ => label_body s h)
    (fun t l d n _ => pad_body t l d n) (fun t l n _ => coins_body t l n) (fun p l k n _ _ => mask_body p l k n)
    hX.kem_len hX.ek hX.valid hX.enc hX.dec dealing_body
end AllLive.Tie
