import Refine.AllLive.Proof.Party.Load
import Refine.Mldsa.Proof.Keys
import Fips204.Proof.Model
/-! # dealer.rs -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open AllLive (drawPiece firstPiece wrap Head)
open Refine.Gauss (flat)
open Refine.Mldsa (Written Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
/-! ## The encoded public key -/
/-- SimpleBitPack of six polynomials with values below 1,024 is the flat packing at ten bits. -/
theorem pack_ten (w : Vector Fips204.R 6) (h : ∀ (i : Fin 6) (j : Fin 256), 0 ≤ w[i][j] ∧ w[i][j] < 1024) :
    (w.toList.flatMap fun x => Fips204.simpleBitPack x (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1)) =
      bitPack 10 fun i => (Fips204.toVec w i).toNat := by
  have ten : Fips204.bitlen (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1) = 10 := Fips204.bitlens.2.1
  let v : Vec 6 ℕ := fun i => (Fips204.toVec w i).toNat
  have hv : ∀ i, v i < 2 ^ 10 := fun i => by
    have := h i.divNat i.modNat
    simp only [v, Fips204.toVec]; omega
  have row : ∀ x ∈ w.toList, Fips204.simpleBitPack x (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1) =
      bitPack 10 fun j : Fin 256 => x[j].toNat := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < 6 := by simpa using hi
    rw [Fips204.simpleBitPack_eq _ _ fun j => ?_, ten]
    have := h ⟨i, hi'⟩ j
    rw [ten]; simp only [Vector.getElem_toList, Fin.getElem_fin] at this ⊢; omega
  rw [List.flatMap_congr row]
  refine Eq.trans ?_ (Fips204.flatMap_bitPack 10 v hv)
  have : w.toList = List.ofFn fun i : Fin 6 => w[i] :=
    List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_ofFn, Vector.getElem_toList, Fin.getElem_fin]
  rw [this, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => congrArg _ (funext fun j => ?_)
  simp only [Fips204.Ntt.elt, v, Fips204.toVec]
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [h.1, h.2]

/-- pkEncode of the high parts of a vector is the games' encoding of its key. -/
theorem pkEncode_high (rho : Rho) (A : Mat) (T : Vector Fips204.Rq 6) :
    Fips204.pkEncode Fips204.ml65 (List.ofFn rho) (T.map (·.map fun x => (Fips204.power2Round x).1)) =
      (PK.of (rho, A) (Fips204.toVec T)).encode := by
  have at' (i : Fin 6) (j : Fin 256) :
      (T.map (·.map fun x => (Fips204.power2Round x).1))[i][j] = (Fips204.power2Round T[i][j]).1 := by simp
  (rewrite [Fips204.pkEncode_fun, PK.encode_fun]; beta_reduce; unfold PK.of)
  refine congrArg (List.ofFn rho ++ ·) ((pack_ten _ fun i j => ?_).trans (congrArg _ (funext fun i => ?_)))
  · rw [at']; have := Fips204.power2Round_spec T[i][j]; exact ⟨this.2.1, this.2.2.1⟩
  · have := Fips204.power2Round_spec T[i.divNat][i.modNat]
    have e : (Fips204.power2Round T[i.divNat][i.modNat]).1 =
        ((Fips204.toVec T i).val - modpm (Fips204.toVec T i).val 8192) / 8192 := by rewrite [Fips204.power2Round_fun]; rfl
    have h1 := this.2.1
    have h2 := this.2.2.1
    simp only [Fips204.toVec] at e ⊢
    rw [at', high_form, Fin.val_ofNat]
    simp only [Fips204.toVec]
    rw [← e]; omega

variable {φ : Fns} {O : Oracles} {r : Row}

/-! ## Deal in the model -/
/-- The piece of party i, if one of its draws passes. -/
def pieceOf (φ : Fns) (O : Oracles) (r : Row) (s : Dig) (i : r.Party) : Option Pair :=
  run (κ := φ) O (firstPiece (dealt φ r s) i (List.finRange 32))
def dealtKey (O : Oracles) (s : Dig) (u : Use r) : Key := (O.h "deal" (bs s ++ useInput u)).cut 0 32
def piecesSum (φ : Fns) (O : Oracles) (r : Row) (s : Dig) : Pair := ∑ i, (pieceOf φ O r s i).getD 0
def headAt (O : Oracles) (rho : Rho) (p : Pair) : Head := ⟨rho, high (image (O.mat rho) p), low (image (O.mat rho) p)⟩
def headOf (φ : Fns) (O : Oracles) (r : Row) (s : Dig) : Head := headAt O (dealtKey (r := r) O s .rho) (piecesSum φ O r s)
def shareOf (O : Oracles) (s : Dig) (i : r.Party) (p : Pair) : Share r :=
  (AllLive.pack p, fun j => dealtKey O s (.key (min i j) (max i j)))
def wrapOf (φ : Fns) (O : Oracles) (s : Dig) (h : Head) (i : r.Party) (ek : B 1568) (e : Share r) : Parcel r φ.kem :=
  run (κ := φ) O (wrap h i e (φ.enc ek (dealtKey O s (.coins i))))
def parcelsOf (φ : Fns) (O : Oracles) (s : Dig) (ek : r.Party → B 1568) (i : r.Party) : Parcel r φ.kem :=
  wrapOf φ O s (headOf φ O r s) i (ek i) (shareOf O s i ((pieceOf φ O r s i).getD 0))
def digestOf (O : Oracles) (b : Bytes) : Key := (O.h "parcel" b).cut 0 32
theorem run_deal (s : Dig) (ek : r.Party → B 1568) :
    run (κ := φ) O (deal (dealt φ r s) (encapsulate (dealt φ r s) ek) ek) =
      if φ.kem.Fit ek then if ∀ i, (pieceOf φ O r s i).isSome then
        some ⟨⟨headOf φ O r s, fun i => digestOf O (parcelBytes (parcelsOf φ O s ek i))⟩, parcelsOf φ O s ek,
          fun i => (pieceOf φ O r s i).getD 0, fun i j => dealtKey O s (.key (min i j) (max i j))⟩ else none else none := by
  have e1 (i) : value (oracle O) (firstPiece (dealt φ r s) i (List.finRange 32)) = pieceOf φ O r s i := rfl
  have e2 : value (oracle O) (dealt φ r s .rho) = dealtKey (r := r) O s .rho := rfl
  have e3 (i j) : value (oracle O) (dealt φ r s (.key i j)) = dealtKey (r := r) O s (.key i j) := rfl
  have e4 (i) : value (oracle O) (dealt φ r s (.coins i)) = dealtKey (r := r) O s (.coins i) := rfl
  have e5 (rho) : value (oracle O) (H (r := r) (κ := φ.kem) (.expandA rho)) = O.mat rho := rfl
  have e6 (p) : value (oracle O) (H (r := r) (κ := φ.kem) (.parcel p)) = digestOf O (parcelBytes p) := rfl
  simp only [deal, encapsulate, value_bind, value_ite, value_pure, value_map, value_each, e1, e2, e3, e4, e5, e6, headOf, headAt,
    piecesSum, parcelsOf, wrapOf, shareOf]
  unfold parcelsOf wrapOf headOf headAt piecesSum shareOf
  rfl
theorem fits_headAt (rho : Rho) (p : Pair) : Fits (headAt O rho p) := fun i => by
  simp only [headAt, low_form, modpm]; split_ifs <;> omega
/-- The head of each record that Deal gives fits its bytes. -/
theorem dealt_fits {s : Dig} {ek : r.Party → B 1568} {d}
    (h : run (κ := φ) O (deal (dealt φ r s) (encapsulate (dealt φ r s) ek) ek) = some d) : Fits d.record.toHead := by
  rw [run_deal] at h
  split_ifs at h
  cases h
  exact fits_headAt _ _
theorem run_firstPiece (s : Dig) (i : r.Party) (n : Fin 32) (l : List (Fin 32)) :
    run (κ := φ) O (firstPiece (dealt φ r s) i (n :: l)) =
      if r.Passes (run (κ := φ) O (drawPiece (dealt φ r s) i n)) then some (run (κ := φ) O (drawPiece (dealt φ r s) i n))
      else run (κ := φ) O (firstPiece (dealt φ r s) i l) := by
  simp only [firstPiece, value_bind, value_ite, value_pure]
theorem parcelBytes_wrapOf (s : Dig) (h : Head) (i : r.Party) (ek : B 1568) (e : Share r) :
    parcelBytes (wrapOf φ O s h i ek e) = bs (φ.enc ek (dealtKey O s (.coins i))).1 ++
      shareBytes (shareIn O (φ.enc ek (dealtKey O s (.coins i))).2 e) ++
      bs ((O.h "parcel-tag" (bs (φ.enc ek (dealtKey O s (.coins i))).2 ++ num i ++ headBytes r h ++
        shareBytes (shareIn O (φ.enc ek (dealtKey O s (.coins i))).2 e))).cut 0 32) := rfl
theorem shareBytes_length (e : Share r) : (shareBytes e).length = 1408 + 32 * r.N := by
  rw [shareBytes, List.length_append, List.length_ofFn, each_length]
theorem parcelBytes_length (p : Parcel r φ.kem) : (parcelBytes p).length = 3008 + 32 * r.N := by
  simp only [parcelBytes, List.length_append, List.length_ofFn, shareBytes_length]; omega
theorem part_share (e : Share r) : part (shareBytes e) 0 1408 = e.1 ∧ ∀ j : r.Party, part (shareBytes e) (1408 + 32 * j.val) 32 = e.2 j :=
  ⟨part_each (n := 1) (fun _ => e.1) (each e.2) 0 ▸ by rw [each, List.finRange_succ, List.finRange_zero]; simp only [List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl, fun j => by
    rw [← part_drop, shareBytes, List.drop_left' (List.length_ofFn ..), ← List.append_nil (each _), part_each]⟩
/-- Bytes of the length of a share, by their parts. -/
theorem eq_shareBytes {b : Bytes} {e : Share r} (hl : b.length = 1408 + 32 * r.N) (h1 : part b 0 1408 = e.1)
    (h2 : ∀ j : r.Party, part b (1408 + 32 * j.val) 32 = e.2 j) : b = shareBytes e := by
  rw [shareBytes, ← h1, ← funext h2, bs_part b 0 _ (by omega), each_part b 1408 hl.ge, List.drop_zero,
    List.take_of_length_le (l := b.drop _) (by rw [List.length_drop]; omega), List.take_append_drop]
/-- Keys in which no place is bad pass the model's test. -/
theorem fit_of_firstBad {keys : List Bytes} (hl : keys.length = r.N) (h : firstBad φ keys = none) :
    (∀ i : r.Party, (keys.getD i.val []).length = 1568) ∧ φ.kem.Fit fun i : r.Party => fix 1568 (keys.getD i.val []) := by
  have k (j : r.Party) := List.find?_eq_none.1 h j.val (List.mem_range.2 (by rw [hl]; exact j.isLt))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false, Bool.and_eq_true, not_exists, not_and] at k
  refine ⟨fun i => (k i).1.1, fun i => (k i).1.2, fun i j e => ?_⟩
  have e' : keys.getD i.val [] = keys.getD j.val [] := by
    rw [← ofFn_fix 1568 _ (k i).1.1, ← ofFn_fix 1568 _ (k j).1.1]; exact congrArg List.ofFn e
  rcases lt_trichotomy i.val j.val with c | c | c
  exacts [((k j).2 _ c e').elim, Fin.ext c, ((k i).2 _ c e'.symm).elim]
theorem part_bs {n : ℕ} (f : B n) (rest : Bytes) : part (bs f ++ rest) 0 n = f := by
  have := part_each (n := 1) (fun _ => f) rest 0
  rwa [each, List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_singleton] at this

/-! ## The parts that call no hash -/
theorem part_left (x y : Bytes) {c n : ℕ} (h : c + n ≤ x.length) : part (x ++ y) c n = part x c n := by
  rw [← part_take (x ++ y) h, List.take_left]
theorem dealer_add_spec (x sum : Slice SignedPoly) (hl : x.val.length = sum.val.length) (h6 : sum.val.length ≤ 6)
    (hx : ∀ p < 256 * sum.val.length, |int x.val p| ≤ 7) (hs : ∀ p < 256 * sum.val.length, |int sum.val p| ≤ 2 ^ 20) :
    dealer.add x sum ⦃ y => y.val.length = sum.val.length ∧ ∀ p < 256 * sum.val.length, int y.val p = int sum.val p + int x.val p ⦄ := by
  unfold dealer.add dealer.add_loop
  step as ⟨n, hn⟩
  have hn : n.val = 256 * sum.val.length := by rw [hn, ← hl]; simp
  refine index_loop _ (fun k (y : Slice SignedPoly) => y.val.length = sum.val.length ∧
    ∀ p, int y.val p = if p < k then int sum.val p + int x.val p else int sum.val p) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro p it it' y hp e ⟨ly, hy⟩
    unfold dealer.add_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (slice_index y i (by omega)) fun a ha => ?_
    step with Refine.Mldsa.read_spec as ⟨u, hu⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    refine spec_bind (slice_index x i3 (by omega)) fun b hb => ?_
    step with Refine.Mldsa.read_spec as ⟨v, hv⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨c, back, hc, hback⟩
    step as ⟨d, hd⟩
    have eu : u.val = int sum.val p.val := by have := hy p.val; rw [if_neg (lt_irrefl _), int, ← hi, ← hi1, ← ha, ← hu] at this; exact this
    have ev : v.val = int x.val p.val := by rw [int, ← hi3, ← hi4, ← hb, ← hv]
    have b1 := abs_le.1 (hx p.val (by omega))
    have b2 := abs_le.1 (hs p.val (by omega))
    have ew : (core.num.I32.wrapping_add u v).val = u.val + v.val := by
      rw [core.num.I32.wrapping_add, IScalar.wrapping_add_val_eq]
      exact Int.bmod_eq_of_le (by simp [I32.size, I32.numBits]; omega) (by simp [I32.size, I32.numBits]; omega)
    have hc' : c = y.val[i7.val]! := by rw [hc, getElem!_pos y.val i7.val (by omega)]
    refine ⟨_, rfl, by rw [hback]; simp [ly], fun k => ?_⟩
    rw [hback, Slice.set_val_eq, hd, hc', int_set _ _ _ _ (by omega) (by omega), ew, eu, ev, hy k]
    split_ifs <;> first | rfl | omega | (congr <;> omega)
  · rintro it it' y e ⟨ly, hy⟩
    simp only [dealer.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, fun p hp => by rw [hy, if_pos (by omega)]⟩
theorem owned_getD (l : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < l.length) : (owned l).getD j [] = bytes (l[j]!).val := by
  simp [owned, List.getD_eq_getElem?_getD, h]
theorem repeated_spec (keys : Slice (alloc.vec.Vec U8)) (j : Usize) (hj : j.val < keys.val.length) :
    dealer.repeated keys j ⦃ b => b = decide (∃ m < j.val, (owned keys.val).getD m [] = (owned keys.val).getD j.val []) ⦄ := by
  unfold dealer.repeated dealer.repeated_loop
  refine index_loop _ (fun k (b : Bool) => b = decide (∃ m < k, (owned keys.val).getD m [] = (owned keys.val).getD j.val []))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' b hm e rfl
    unfold dealer.repeated_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index keys m (by omega)) fun v hv => ?_
    rw [vec_full, bind_tc_ok]
    refine spec_bind (slice_index keys j hj) fun v1 hv1 => ?_
    rw [vec_full, bind_tc_ok, slice_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← Bool.decide_or, decide_eq_decide, Nat.exists_lt_succ_right, owned_getD _ (show m.val < _ by omega), owned_getD _ hj, ← hv, ← hv1,
      bytes_inj]
    rfl
  · rintro it it' b e rfl
    simp only [dealer.repeated_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem head_loop_spec (v : alloc.vec.Vec Poly) (t : Vec 6 Fq) (hl : v.val.length = 6) (hv : AllRed v.val 6)
    (ht : fqs 6 v.val = modq (low t)) (out : alloc.vec.Vec U8) (ho : out.val.length = 4451) :
    dealer.head_loop ⟨0#usize, 6#usize⟩ v out ⦃ y => Written y.val out.val 1955 (bitPack 13 fun i => (4096 - low t i).toNat) ⦄ := by
  let f : ℕ → ℕ := fun i => if h : i < 6 * 256 then (4096 - low t ⟨i, h⟩).toNat else 0
  have range (i) : -4096 < low t i ∧ low t i ≤ 4096 := by simp only [low_form, modpm]; split_ifs <;> omega
  have hf (i) : f i < 2 ^ 13 := by
    simp only [f]; split_ifs with h
    · have := range ⟨i, h⟩; omega
    · norm_num
  unfold dealer.head_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => Written y.val out.val 1955 (packed 13 k f)) _ _ _ _ (by simp)
    (Refine.Mldsa.Written.nil _ (by omega)) ?_ ?_
  · intro l it it' y hl' e hy
    have hl' : l.val < 6 := by simpa using hl'
    have ly : y.slice.val.length = 4451 := hy.length.trans ho
    unfold dealer.head_loop.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, key_val]
    refine spec_bind (vec_index v l (by omega)) fun a ha => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have red : Red a := ha ▸ hv.2 _ hl'
    have val (j : Fin 256) : (Refine.Mldsa.centre1 (Refine.Mldsa.rq a))[j] = low t ⟨256 * l.val + j.val, by omega⟩ := by
      have k := congrFun ht ⟨256 * l.val + j.val, by omega⟩
      simp only [fqs, word_at _ _ _ j.isLt, ← ha, modq] at k
      have := range ⟨256 * l.val + j.val, by omega⟩
      rw [Fin.getElem_fin, Refine.Mldsa.centre1, Vector.getElem_map, Refine.Mldsa.rq, Vector.getElem_ofFn, k]
      exact Fips204.modpm_cast _ (by omega)
    refine spec_bind (Refine.Mldsa.pack_centred_spec a _ _ _ i2 (by simp) (by simp) (by simp) red (fun j => ?_) (by simp; omega))
      fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := range ⟨256 * l.val + j.val, by omega⟩
      rw [val]; simp; omega
    · rw [packed_add 13 l.val 1 f fun i _ => hf i]
      refine hy.append (j := i2.val) ?_ (by rw [packed_length]; omega)
      have b13 : Fips204.bitlen (4095 + 4096) = 13 := Refine.Mldsa.bitlen_mask 13
      have e : Fips204.bitPack (Refine.Mldsa.centre1 (Refine.Mldsa.rq a)) 4095 4096 = packed 13 1 fun i => f (256 * l.val + i) := by
        rw [Fips204.bitPack_eq _ _ _ fun j => by have := range ⟨256 * l.val + j.val, by omega⟩; rw [val, b13]; omega, b13]
        exact congrArg (bitPack 13) (funext fun j : Fin 256 => by
          rw [val]; simp only [f]; rw [dif_pos (by have := j.isLt; omega)]; rfl)
      exact e ▸ hs
  · intro it it' y e hy
    simp only [dealer.head_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e : packed 13 6 f = bitPack 13 fun i => (4096 - low t i).toNat := congrArg (bitPack 13) (funext fun i => dif_pos i.isLt)
    exact e ▸ hy
theorem map_range {α : Type} {n : ℕ} (F : Fin n → α) (d : α) :
    (List.range n).map (fun m => if h : m < n then F ⟨m, h⟩ else d) = (List.finRange n).map F :=
  List.ext_getElem (by simp) fun i h _ => by simp [show i < n by simpa using h]

/-! ## The calls -/
variable [X : all_live.Ext] (hX : Computes φ O)
include hX
theorem enrol_claim : ∀ s, dealer.enrol s ⦃ v => bytes v.val = bs (φ.ek (dig s)) ⦄ := hX.ek
theorem deal_key (s : Array U8 64#usize) (u : Use r) (purpose : U8) (a b : U16) (h : [byte purpose] ++ le16 a.val ++ le16 b.val = useInput u) :
    hash.deal s purpose a b 32#usize ⦃ v => bytes v.val = bs (dealtKey O (dig s) u) ⦄ := by
  refine spec_mono (hX.deal s purpose a b _ (by simp)) fun v hv => ?_
  rw [hv, dealtKey, ← h, show bs (dig s) = bytes s.val from ofFn_fixed _ _ (by simp), List.append_assoc, List.append_assoc,
    List.append_assoc]
  rfl
theorem invalid_spec (keys : Slice (alloc.vec.Vec U8)) (hl : keys.val.length ≤ 25) :
    dealer.invalid keys ⦃ j => j.val = (firstBad φ (owned keys.val)).elim 0 (· + 1) ⦄ := by
  unfold dealer.invalid dealer.invalid_loop firstBad
  generalize hp : (fun j => !(decide (((owned keys.val).getD j []).length = 1568) && φ.valid (fix 1568 ((owned keys.val).getD j []))) ||
    decide (∃ m < j, (owned keys.val).getD m [] = (owned keys.val).getD j [])) = bad
  refine index_loop _ (fun k (j : U16) => j.val = ((List.range k).find? bad).elim 0 (· + 1)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' first hj e h
    have hj' : j.val < keys.val.length := by simpa using hj
    unfold dealer.invalid_loop.body
    simp only [e, bind_tc_ok, lift, List.range_succ, List.find?_append]
    have cast : (UScalar.cast .U16 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    cases hf : (List.range j.val).find? bad with
    | some m =>
      rw [hf] at h
      have c0 : ¬ first = 0#u16 := fun k => by rw [k] at h; cases h
      simp only [if_neg c0]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    | none =>
      rw [hf] at h
      have c0 : first = 0#u16 := UScalar.eq_of_val_eq h
      simp only [if_pos c0]
      refine spec_bind (slice_index keys j hj') fun v hv => spec_bind (hX.valid _) fun b hb => ?_
      have eb : b = (decide (((owned keys.val).getD j.val []).length = 1568) && φ.valid (fix 1568 ((owned keys.val).getD j.val []))) := by
        rw [hb, owned_getD _ hj', ← hv, bytes_length, Slice.length, deref_val]; rfl
      have up (k : bad j.val = true) : (do let first1 ← UScalar.cast .U16 j + 1#u16; ok (cont (it', first1)) :
          Result (ControlFlow (core.ops.range.Range Usize × U16) U16)) ⦃ y => ∃ s', y = cont (it', s') ∧
            s'.val = ((none : Option ℕ).or ([j.val].find? bad)).elim 0 (· + 1) ⦄ := by
        step as ⟨f, hf⟩
        exact ⟨_, rfl, by rw [hf, cast]; simp [k]⟩
      split_ifs with c
      · refine spec_bind (repeated_spec keys j hj') fun b1 hb1 => ?_
        split_ifs with c1
        · exact up (by rw [← hp]; dsimp only; rw [← hb1, c1, Bool.or_true])
        · have k : bad j.val = false := by rw [← hp]; dsimp only; rw [← hb1, ← eb, c]; simpa using c1
          exact (spec_ok _).2 ⟨_, rfl, by rw [h]; simp [k]⟩
      · exact up (by rw [← hp]; dsimp only; rw [← eb]; simp [c])
  · intro it it' first e h
    simp only [dealer.invalid_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [owned] using h⟩
theorem parcel_spec (s : Array U8 64#usize) (i : U16) (j : r.Party) (hi : i.val = j.val + 1) (hN : r.N ≤ 25) (ek head share : Slice U8)
    (h : Head) (e : Share r) (hl : ek.length = 1568) (hv : φ.valid (fixed 1568 ek.val)) (hh : bytes head.val = headBytes r h)
    (hs : bytes share.val = shareBytes e) :
    dealer.parcel s i ek head share ⦃ v => bytes v.val = parcelBytes (wrapOf φ O (dig s) h j (fixed 1568 ek.val) e) ⦄ := by
  have big := usize_big
  have ls : share.val.length = 1408 + 32 * r.N := by rw [← bytes_length, hs, shareBytes_length]
  have lh : head.val.length = 4451 := by rw [← bytes_length, hh, headBytes_length]
  unfold dealer.parcel
  refine spec_bind (deal_key hX s (.coins j) _ _ _ (by rw [num_eq hi]; rfl)) fun w hw => ?_
  have lw : w.val.length = 32 := by rw [← bytes_length, hw, List.length_ofFn]
  refine spec_bind (cut_spec _ _ _ (by simp [lw])) fun c ⟨_, hc⟩ => ?_
  have ec : key c = dealtKey O (dig s) (.coins j) := hc.trans (by rw [deref_val, hw]; exact fix_ofFn _)
  refine spec_bind (hX.enc ek c hl hv) ?_
  rintro ⟨ct, ss⟩ ⟨hct, hss⟩
  rw [ec] at hct hss
  dsimp only at hct hss ⊢
  rw [parcelBytes_wrapOf, ← hss, ← hct]
  refine spec_bind (hX.parcel_pad ss _ (by simp; omega)) fun pad hpad => ?_
  have hpad' : bytes pad.slice.val = first (O.h "parcel-pad" (bytes ss.val)) (1408 + 32 * r.N) := by rw [← ls]; exact hpad
  have lpad : pad.slice.val.length = 1408 + 32 * r.N := by rw [← bytes_length, hpad', first, List.length_ofFn]
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (xor_spec _ share (by omega)) fun hid ⟨lh', hx⟩ => ?_
  have lhid : hid.val.length = 1408 + 32 * r.N := lh'.trans lpad
  have eh : bytes hid.val = shareBytes (shareIn O (key ss) e) := by
    refine eq_shareBytes (by rw [bytes_length, lhid]) ?_ fun m => ?_
    · rw [hx _ _ (by omega), hs, (part_share e).1, hpad', part_first _ (by omega), xor_comm', ← bs_key]; rfl
    · have := m.isLt
      rw [hx _ _ (by omega), hs, (part_share e).2, hpad', part_first _ (by omega), xor_comm', ← bs_key]; rfl
  have lct : ct.val.length = 1568 := by rw [← bytes_length, hct, List.length_ofFn]
  simp only [_root_.ct.open_slice, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 ho1 => ?_
  refine spec_bind (hX.parcel_tag ss i head _ (by simp [Slice.length]; omega) (by simp [Slice.length]; omega)) fun tag htag => ?_
  simp only [_root_.ct.open, bind_tc_ok]
  refine spec_mono (extend_spec _ _ (by simp [ho1]; omega)) fun o ho => ?_
  simp only [deref_val, vec_mk_val, Array.val_to_slice] at ho ho1 htag
  rw [ho, ho1, bytes_append, bytes_append, htag, eh, hh, num_eq hi, ← bs_key]
  rfl
variable {x : params.Row} (hx : IsRow x r) (hr : r ∈ rows)
include hx hr
theorem passing_spec (s : Array U8 64#usize) (i : U16) (j : r.Party) (hi : i.val = j.val + 1) :
    dealer.passing x s i ⦃ res => match pieceOf φ O r (dig s) j with
      | none => ∃ e, res = .Err e
      | some p => r.Passes p ∧ ∃ y, res = .Ok y ∧ IsPair y p ⦄ := by
  unfold dealer.passing dealer.passing_loop
  step as ⟨z, _⟩
  refine spec_bind (loop.spec_decr_nat (fun t => 33 - t.2.2.val) (fun t => t.2.2.val ≤ 32 ∧
      (t.2.1 = true → ∃ p, pieceOf φ O r (dig s) j = some p ∧ r.Passes p ∧ IsPair t.1 p) ∧
      (t.2.1 = false → pieceOf φ O r (dig s) j = run (κ := φ) O (firstPiece (dealt φ r (dig s)) j ((List.finRange 32).drop t.2.2.val))))
    (fun t => (t.2 = true → ∃ p, pieceOf φ O r (dig s) j = some p ∧ r.Passes p ∧ IsPair t.1 p) ∧
      (t.2 = false → pieceOf φ O r (dig s) j = none)) _ _ ?_ ⟨by simp, by simp, fun _ => rfl⟩) ?_
  · rintro ⟨y, found, n⟩ ⟨hn, h1, h2⟩
    dsimp only at hn h1 h2 ⊢
    unfold dealer.passing_loop.body
    have draws : dealer.DRAWS = 32#u16 := by unfold dealer.DRAWS; rfl
    rw [draws]
    split_ifs with c c'
    · exact (spec_ok _).2 ⟨fun _ => h1 c, fun k => by cases k⟩
    · have hn' : n.val < 32 := by scalar_tac
      refine spec_bind (draw_spec hX hx hr s i j hi n ⟨n.val, hn'⟩ rfl) fun next hnext => ?_
      have sz := size_drawPiece hX hr (dig s) j ⟨n.val, hn'⟩
      refine spec_bind (passes_spec hx hr next _ hnext (sz.1.trans (by decide)) (sz.2.trans (by decide))) fun b hb => ?_
      have k := h2 (by simpa using c)
      rw [List.drop_eq_getElem_cons (by simpa using hn'), List.getElem_finRange, run_firstPiece] at k
      step as ⟨m, hm⟩
      refine ⟨by omega, fun t => ⟨_, k.trans (if_pos (hb.1 t)), hb.1 t, hnext⟩, fun t => ?_, by omega⟩
      rw [hm]; exact k.trans (if_neg fun u => by rw [hb.2 u] at t; cases t)
    · refine (spec_ok _).2 ⟨fun k => (by cases k), fun _ => ?_⟩
      rw [h2 (by simpa using c), List.drop_of_length_le (by simp; scalar_tac)]; rfl
  · rintro ⟨y, found⟩ ⟨h1, h2⟩
    cases found
    · rw [h2 rfl]; exact (spec_ok _).2 ⟨_, rfl⟩
    · obtain ⟨p, e, k1, k2⟩ := h1 rfl
      rw [e]; exact (spec_ok _).2 ⟨k1, _, rfl, k2⟩
theorem share_spec (s : Array U8 64#usize) (i : U16) (j : r.Party) (hi : i.val = j.val + 1) (y : piece.Pair) (p : Pair)
    (hy : IsPair y p) (hp : r.Passes p) : dealer.share x s i y ⦃ v => bytes v.val = shareBytes (shareOf O (dig s) j p) ⦄ := by
  have := (tame hr).sizes
  have hN := hx.n
  have big := usize_big
  unfold dealer.share dealer.share_loop
  refine spec_bind (share_len_spec hx hr) fun n hn => ?_
  step as ⟨v, hv⟩
  step as ⟨out, ho⟩
  have lo : out.slice.val.length = 1408 + 32 * r.N := by rw [ho, ← hn]; show v.val.length = _; rw [hv]; simp
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (piece_put_spec y p hy (size_of_passes hr hp).1 (size_of_passes hr hp).2 _ (by omega)) fun w hw => ?_
  step as ⟨e, he⟩
  have l1 : w.val.length = 1408 + 32 * r.N := hw.length.trans lo
  have p1 : part (bytes w.val) 0 1408 = AllLive.pack p := by
    rw [hw.1, List.take_zero, List.nil_append, part_bs]
  refine spec_bind (span_loop steps16 _ (fun k (v : alloc.vec.Vec U8) => v.val.length = 1408 + 32 * r.N ∧
      part (bytes v.val) 0 1408 = AllLive.pack p ∧ ∀ m : r.Party, m.val + 1 < k →
        part (bytes v.val) (1408 + 32 * m.val) 32 = dealtKey O (dig s) (.key (min j m) (max j m)))
    (fun v => bytes v.val = shareBytes (shareOf O (dig s) j p)) _ _ _ ⟨l1, p1, fun m k => by simp at k⟩ ?_ ?_) fun v hv => (spec_ok _).2 hv
  · rintro k it it' v k1 k2 e ⟨lv, h1, h2⟩
    have k1 : 1 ≤ k.val := k1
    let m : r.Party := ⟨k.val - 1, by omega⟩
    have hm : k.val = m.val + 1 := by simp only [m]; omega
    unfold dealer.share_loop.body
    simp only [e, bind_tc_ok, lift]
    have pair : (if i < k then ok (i, k) else ok (k, i) : Result (U16 × U16)) ⦃ a b =>
        le16 a.val = num (min j m) ∧ le16 b.val = num (max j m) ⦄ := by
      split_ifs with c
      · have : j ≤ m := by rw [Fin.le_def]; scalar_tac
        exact (spec_ok _).2 ⟨by rw [min_eq_left this]; exact num_eq hi, by rw [max_eq_right this]; exact num_eq hm⟩
      · have : m ≤ j := by rw [Fin.le_def]; scalar_tac
        exact (spec_ok _).2 ⟨by rw [min_eq_right this]; exact num_eq hm, by rw [max_eq_left this]; exact num_eq hi⟩
    refine spec_bind pair ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    have hi3 : i3.val = 32 * m.val := by rw [hi3]; simp; omega
    step as ⟨i4, hi4⟩
    step as ⟨a0, ha0⟩
    step as ⟨a1, ha1⟩
    refine spec_bind (vec_range_mut v a0 a1 (by omega) (by omega)) ?_
    rintro ⟨sl, back⟩ ⟨hsl, hback⟩
    refine spec_bind (deal_key hX s (.key (min j m) (max j m)) _ a b (by rw [ha, hb]; rfl)) fun d hd => ?_
    have ld : d.val.length = 32 := by rw [← bytes_length, hd, List.length_ofFn]
    step as ⟨s2, hs2⟩
    · simp [Slice.length, hsl, ld]; omega
    have eb := hback s2 (by rw [hs2, deref_val, ld]; omega)
    rw [hs2, deref_val] at eb
    have lt : (bytes (v.val.take a0.val)).length = 1408 + 32 * m.val := by simp; omega
    refine .inl ⟨_, rfl, by rw [hs2, eb]; simp [ld]; omega, ?_, fun m' hm' => ?_⟩
    · rw [hs2, eb, bytes_append, bytes_append, List.append_assoc, part_left _ _ (by omega), bytes_take, part_take _ (by omega), h1]
    · rw [hs2, eb, bytes_append, bytes_append, List.append_assoc]
      rcases Nat.lt_or_ge m'.val m.val with c | c
      · rw [part_left _ _ (by omega), bytes_take, part_take _ (by omega), h2 m' (by omega)]
      · obtain rfl : m = m' := Fin.ext (by omega)
        rw [← add_zero (1408 + _), ← part_drop, List.drop_left' lt, hd, part_bs]
  · rintro it it' v e ⟨lv, h1, h2⟩
    simp only [dealer.share_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eq_shareBytes (by rw [bytes_length, lv]) h1 fun m => h2 m (by have := m.isLt; simp; omega)⟩
theorem head_spec (rho : Array U8 32#usize) (y : piece.Pair) (p : Pair) (hy : IsPair y p) (h1 : size p.1 < q) (h2 : size p.2 < q) :
    dealer.head x rho y ⦃ v => bytes v.val = headBytes r (headAt O (key rho) p) ⦄ := by
  unfold dealer.head
  refine spec_bind (hX.matrix rho) fun m hm => spec_bind (image_mat_spec m _ hm y p hy h1 h2) fun t ⟨lt, rt, et⟩ => ?_
  simp only [_root_.ct.open_slice, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, key_val, K_val]
  step as ⟨n, hn⟩
  step as ⟨out, ho⟩
  have lo : out.val.length = 4451 := by rw [ho, ← hn]; simp
  step as ⟨s1, back, hs1, _, hback⟩
  refine spec_bind (name_spec hx) fun a ha => ?_
  step as ⟨s3, hs3⟩
  have e1 : (back s3).val = a.val ++ out.val.drop 3 := by
    rw [hback, hs3]; simp [List.setSlice!, lo]
  step as ⟨i1, hi1⟩
  have l1 : (back s3).val.length = 4451 := by rw [e1]; simp [lo]
  refine spec_bind (vec_range_mut _ _ i1 (by simp; omega) (by omega)) ?_
  rintro ⟨s5, back1⟩ ⟨hs5, hback1⟩
  have l5 : s5.val.length = 1952 := by rw [hs5]; simp [l1]; omega
  refine spec_bind (Refine.Mldsa.split_public_spec .MlDsa65 rho t.slice s5 rt l5.ge) ?_
  rintro ⟨t0, pk⟩ ⟨r0, same, e0, hpk⟩
  have epk : bytes pk.val = bs (key rho) ++ bitPack 10 fun i => (high (image (O.mat (key rho)) p) i).val := by
    have k := pkEncode_high (key rho) 0 (Refine.Mldsa.vq t.val 6)
    rw [toVec_vq, et, show List.ofFn (key rho) = bytes rho.val from bs_key rho] at k
    exact (hpk.whole (by rw [l5]; exact (congrArg List.length k).trans (pkBytes_len (r := r) ⟨headAt O (key rho) p, 0⟩))).trans
      (k.trans (PK.encode_form _))
  have lpk : pk.val.length = 1952 := hpk.length.trans l5
  have e2 := hback1 pk (by rw [lpk]; simp; omega)
  have l2 : (back1 pk).val.length = 4451 := by rw [e2]; simp [l1, lpk]; omega
  have et0 : fqs 6 t0.val = modq (low (image (O.mat (key rho)) p)) := by
    rw [← et, ← toVec_vq, ← toVec_vq]
    refine (congrArg Fips204.toVec e0).trans (funext fun i => ?_)
    simp only [Fips204.toVec, Fips204.modq, Fips204.toRq, Fin.getElem_fin, Vector.getElem_map, modq]
    rewrite [Fips204.power2Round_fun, low_fun]
    rfl
  refine spec_mono (head_loop_spec ⟨t0⟩ _ (same.1.trans lt) r0 et0 _ l2) fun v hv => ?_
  have la : a.val.length = 3 := by simp
  rw [hv.1, bitPack_length, List.drop_of_length_le (by rw [bytes_length, l2]), List.append_nil, e2, e1, ← bytes_take,
    List.take_left' (by simp [lpk]), show (3#usize).val = 3 from rfl, List.take_left' la, bytes_append, ha, epk, ← List.append_assoc]
  simp only [headBytes_form, headAt]
theorem deal_claim' (keys : Slice (alloc.vec.Vec U8)) (s : Array U8 64#usize) : dealer.deal_body x keys s ⦃ res =>
    if keys.length ≠ r.N then Refuses res .refused else
    match firstBad φ (owned keys.val) with
    | some j => Refuses res (keyWhy φ (owned keys.val) j)
    | none =>
      let ek : r.Party → B 1568 := fun i => fix 1568 ((owned keys.val).getD i.val [])
      match run (κ := φ) O (deal (dealt φ r (dig s)) (encapsulate (dealt φ r (dig s)) ek) ek) with
      | none => Refuses res .nobody
      | some d => Gives res fun out => bytes out.1.val = recordBytes r d.record ∧
          owned out.2.val = (List.finRange r.N).map fun i => parcelBytes (d.parcels i) ⦄ := by
  have := (tame hr).sizes
  have hN := hx.n
  have big := usize_big
  unfold dealer.deal_body
  refine spec_bind (parties_row hx) fun n hn => ?_
  by_cases c : keys.val.length = r.N
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro k; exact c (by rw [← hn, ← k]; simp))]
    exact (spec_ok _).2 (by rw [if_pos c]; exact ⟨_, rfl, rfl⟩)
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [hn, ← c]; simp))]
  simp only [if_neg (not_not.2 c : ¬ keys.length ≠ r.N)]
  refine spec_bind (invalid_spec hX keys (by omega)) fun bad hbad => ?_
  cases hb : firstBad φ (owned keys.val) with
  | some j =>
    rw [hb] at hbad
    rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro k; rw [k] at hbad; cases hbad)]
    have hbad : bad.val = j + 1 := hbad
    have hj : j < keys.val.length := by simpa [owned] using List.mem_range.1 (List.mem_of_find?_eq_some hb)
    simp only [lift, bind_tc_ok]
    step as ⟨k, ek⟩
    have ek : k.val = j := by simpa [hbad] using ek
    refine spec_bind (slice_index keys k (by omega)) fun v hv => spec_bind (hX.valid _) fun b eb => ?_
    have eb : b = true ↔ ((owned keys.val).getD j []).length = 1568 ∧ φ.valid (fix 1568 ((owned keys.val).getD j [])) := by
      rw [eb, owned_getD _ hj, ← ek, ← hv, bytes_length, Slice.length, deref_val, Bool.and_eq_true, decide_eq_true_eq]; rfl
    unfold keyWhy
    split_ifs with c1 c2 c2
    · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    · exact absurd (eb.1 c1) c2
    · exact absurd (eb.2 c2) c1
    · exact (spec_ok _).2 ⟨_, rfl, congrArg Why.party hbad⟩
  | none =>
  rw [hb] at hbad
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq hbad)]
  obtain ⟨len, fit⟩ := fit_of_firstBad (r := r) (by simpa [owned] using c) hb
  simp only [run_deal, if_pos fit]
  generalize hek : (fun i : r.Party => fix 1568 ((owned keys.val).getD i.val [])) = ek at fit
  step as ⟨z, hz⟩
  step as ⟨e, he⟩
  let y (i : r.Party) : Pair := (pieceOf φ O r (dig s) i).getD 0
  let f (m : ℕ) : Bytes := if h : m < r.N then shareBytes (shareOf O (dig s) ⟨m, h⟩ (y ⟨m, h⟩)) else []
  let I (k : ℕ) (t : piece.Pair × alloc.vec.Vec (alloc.vec.Vec U8) × Bool) : Prop :=
    IsPair t.1 (∑ i with i.val + 1 < k, y i) ∧ (∀ p < 256 * 5, |int t.1.one.val p| ≤ 7 * k) ∧ (∀ p < 256 * 6, |int t.1.two.val p| ≤ 7 * k) ∧
      t.2.1.val.length ≤ k ∧ (t.2.2 = true ↔ ∀ i : r.Party, i.val + 1 < k → (pieceOf φ O r (dig s) i).isSome) ∧
      (t.2.2 = true → owned t.2.1.val = (List.range (k - 1)).map f)
  unfold dealer.deal_body_loop0
  refine spec_bind (span_loop steps16 _ I (I (r.N + 1)) _ _ _ ?_ ?_ ?_) ?_
  · refine ⟨by simpa using hz, fun p hp => ?_, fun p hp => ?_, by simp, by simp, fun _ => by simp [owned]⟩
    · exact (int_le hz.fst (B := 0) (by simp [size]) (by omega)).trans (by simp)
    · exact (int_le hz.snd (B := 0) (by simp [size]) (by omega)).trans (by simp)
  · rintro k it it' ⟨sum, shares, drawn⟩ k1 k2 e ⟨a1, a2, a3, a4, a5, a6⟩
    have k1 : 1 ≤ k.val := k1
    let m : r.Party := ⟨k.val - 1, by omega⟩
    have hm : k.val = m.val + 1 := by simp only [m]; omega
    have split : ∑ i with i.val + 1 < k.val + 1, y i = ∑ i with i.val + 1 < k.val, y i + y m := by
      rw [add_comm _ (y m), ← Finset.sum_insert (by simp; omega)]
      refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have all : (∀ i : r.Party, i.val + 1 < k.val + 1 → (pieceOf φ O r (dig s) i).isSome) ↔
        (∀ i : r.Party, i.val + 1 < k.val → (pieceOf φ O r (dig s) i).isSome) ∧ (pieceOf φ O r (dig s) m).isSome :=
      ⟨fun h => ⟨fun i hi => h i (by omega), h m (by omega)⟩, fun h i hi =>
        if c : i.val + 1 < k.val then h.1 i c else (show m = i from Fin.ext (by omega)) ▸ h.2⟩
    dsimp only at a1 a2 a3 a4 a5 a6
    unfold dealer.deal_body_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (passing_spec hX hx hr s k m hm) fun res hres => ?_
    cases hp : pieceOf φ O r (dig s) m with
    | none =>
      rw [hp] at hres
      obtain ⟨_, rfl⟩ := hres
      have y0 : y m = 0 := by simp only [y, hp, Option.getD_none]
      refine (spec_ok _).2 (.inl ⟨_, rfl, by rw [split, y0, add_zero]; exact a1, fun p h => (a2 p h).trans (by omega),
        fun p h => (a3 p h).trans (by omega), by dsimp only; omega, by rw [all, hp]; simp, fun k => by cases k⟩)
    | some p =>
      rw [hp] at hres
      obtain ⟨pass, w, rfl, hw⟩ := hres
      have y0 : y m = p := by simp only [y, hp, Option.getD_some]
      have sz := size_of_passes hr pass
      have b1 (u) (hu : u < 256 * 5) : |int w.one.val u| ≤ 7 := int_le hw.fst sz.1 (by omega)
      have b2 (u) (hu : u < 256 * 6) : |int w.two.val u| ≤ 7 := int_le hw.snd sz.2 (by omega)
      have l1 : sum.one.slice.val.length = 5 := a1.one
      have l2 : sum.two.slice.val.length = 6 := a1.two
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      refine spec_bind (dealer_add_spec _ sum.one.slice (by rw [deref_val, hw.one, l1]) (by omega) (by rw [l1, deref_val]; exact b1)
        (by rw [l1]; exact fun u hu => (a2 u hu).trans (by omega))) fun s2 ⟨c1, c2⟩ => ?_
      refine spec_bind (dealer_add_spec _ sum.two.slice (by rw [deref_val, hw.two, l2]) (by omega) (by rw [l2, deref_val]; exact b2)
        (by rw [l2]; exact fun u hu => (a3 u hu).trans (by omega))) fun s5 ⟨c3, c4⟩ => ?_
      rw [l1, deref_val] at c2; rw [l2, deref_val] at c4
      have c2 (u) (hu : u < 256 * 5) : int s2.val u = int sum.one.val u + int w.one.val u := c2 u hu
      have c4 (u) (hu : u < 256 * 6) : int s5.val u = int sum.two.val u + int w.two.val u := c4 u hu
      refine spec_bind (share_spec hX hx hr s k m hm w p hw pass) fun sh hsh => ?_
      step as ⟨shares', hs'⟩
      refine .inl ⟨_, rfl, ⟨c1.trans l1, c3.trans l2, ?_, ?_⟩, fun u hu => ?_, fun u hu => ?_, by simp [hs']; omega,
        by rw [all, hp, a5]; simp, fun d => ?_⟩
      · rw [split, y0, Prod.fst_add, ← a1.fst, ← hw.fst]; exact funext fun u => c2 u.val (by have := u.isLt; omega)
      · rw [split, y0, Prod.snd_add, ← a1.snd, ← hw.snd]; exact funext fun u => c4 u.val (by have := u.isLt; omega)
      · have := abs_le.1 (a2 u hu); have := abs_le.1 (b1 u hu)
        show |int s2.val u| ≤ _
        rw [c2 u hu, abs_le]; omega
      · have := abs_le.1 (a3 u hu); have := abs_le.1 (b2 u hu)
        show |int s5.val u| ≤ _
        rw [c4 u hu, abs_le]; omega
      · have := a6 d
        simp only [owned] at this ⊢
        rw [hs', List.map_append, this, show k.val + 1 - 1 = (k.val - 1) + 1 by omega, List.range_succ, List.map_append]
        have fm : f (k.val - 1) = bytes sh.val := by rw [hsh, ← y0]; exact dif_pos m.isLt
        rw [List.map_singleton, List.map_singleton, fm]
  · rintro it it' ⟨sum, shares, drawn⟩ e h
    simp only [dealer.deal_body_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show max (1#u16).val _ = r.N + 1 by simp; omega] at h⟩
  rintro ⟨sum, shares, drawn⟩ ⟨a1, a2, a3, -, a5, a6⟩
  dsimp only at a1 a2 a3 a5 a6
  simp only [Nat.add_lt_add_iff_right, Fin.is_lt, Finset.filter_true, forall_const] at a1 a5
  cases drawn
  · rw [if_neg (mt a5.2 (by simp))]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rw [if_pos (a5.1 rfl)]
  have a6 := a6 rfl
  have ls : shares.val.length = r.N := by simpa [owned] using congrArg List.length a6
  show (do let w ← hash.deal s 0#u8 0#u16 0#u16 32#usize; _) ⦃ _ ⦄
  refine spec_bind (deal_key (r := r) hX s .rho _ _ _ rfl) fun w hw => ?_
  have lw : w.val.length = 32 := by rw [← bytes_length, hw, List.length_ofFn]
  refine spec_bind (cut_spec _ _ _ (by simp [lw])) fun rho ⟨_, hrho⟩ => ?_
  have erho : key rho = dealtKey (r := r) O (dig s) .rho := hrho.trans (by rw [deref_val, hw]; exact fix_ofFn _)
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, _root_.ct.open_slice, bind_tc_ok]
  have small {n} {v : List SignedPoly} {u : Vec n ℤ} (e : flat n v = u) (h : ∀ p < 256 * n, |int v p| ≤ 7 * (r.N + 1 : ℕ)) : size u < q := by
    refine Nat.lt_succ_of_le (size_le_iff.2 fun i => ?_)
    have := abs_le.1 (h i.val (by have := i.isLt; omega))
    rw [← e, flat_apply]; omega
  refine spec_bind (head_spec hX hx hr rho sum _ a1 (small a1.fst a2) (small a1.snd a3)) fun head hh => ?_
  rw [erho] at hh
  replace hh : bytes head.val = headBytes r (headOf φ O r (dig s)) := hh
  have lh : head.val.length = 4451 := by rw [← bytes_length, hh, headBytes_length]
  rw [vec_clone, bind_tc_ok]
  let g (m : ℕ) : Bytes := if h : m < r.N then parcelBytes (parcelsOf φ O (dig s) ek ⟨m, h⟩) else []
  unfold dealer.deal_body_loop1
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)) =>
      owned t.2.val = (List.range k).map g ∧ t.1.val.length = 4451 + 32 * k ∧
        bytes t.1.val = bytes head.val ++ ((List.range k).map g).flatMap fun b => bs (digestOf O b))
    (fun t => owned t.2.val = (List.range r.N).map g ∧
        bytes t.1.val = bytes head.val ++ ((List.range r.N).map g).flatMap fun b => bs (digestOf O b)) _ _ _ (by simp)
      ⟨by simp [owned], by simp [lh], by simp⟩ ?_ ?_) ?_
  · rintro j it it' ⟨rec, ps⟩ hj e ⟨b1, b2, b3⟩
    have hj : j.val < r.N := by simpa [ls] using hj
    dsimp only at b1 b2 b3
    have lp : ps.val.length = j.val := by simpa [owned] using congrArg List.length b1
    unfold dealer.deal_body_loop1.body
    simp only [e, bind_tc_ok, lift]
    have cast : (UScalar.cast .U16 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨i, hi⟩
    refine spec_bind (slice_index keys j (by omega)) fun k hk => spec_bind (vec_index shares j (by omega)) fun sh hsh => ?_
    have ek' : fixed 1568 k.deref.val = ek ⟨j.val, hj⟩ := by rw [← hek, deref_val, hk, Rust.fixed, ← owned_getD _ (by omega)]
    have esh : bytes sh.deref.val = shareBytes (shareOf O (dig s) ⟨j.val, hj⟩ (y ⟨j.val, hj⟩)) := by
      rw [deref_val, hsh, ← owned_getD _ (by omega), a6]
      simp [List.getD_eq_getElem?_getD, hj, f]
    refine spec_bind (parcel_spec hX s i ⟨j.val, hj⟩ (by rw [hi, cast]) (by omega) _ _ _ _ _
      (by have := len ⟨j.val, hj⟩; rw [owned_getD _ (by omega), bytes_length, ← hk] at this; simpa [Slice.length] using this)
      (ek' ▸ fit.1 _) (by rw [deref_val]; exact hh) esh) fun pc hpc => ?_
    rw [ek'] at hpc
    have gj : g j.val = bytes pc.val := (dif_pos hj).trans hpc.symm
    have lpc : pc.val.length = 3008 + 32 * r.N := by rw [← bytes_length, hpc, parcelBytes_length]
    step as ⟨ps', hps⟩
    refine spec_bind (vec_index ps' j (by simp [hps, lp])) fun pc' hpc' => ?_
    obtain rfl : pc' = pc := by rw [hpc', hps, ← lp]; simp
    refine spec_bind (hX.parcel_digest _ (by simp [Slice.length]; omega)) fun dg hdg => ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun rec' hrec => (spec_ok _).2 ⟨_, rfl, ?_, by simp [hrec]; omega, ?_⟩
    · simp only [owned] at b1 ⊢
      rw [hps, List.map_append, b1, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, gj]
    · rw [hrec, bytes_append, b3, List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton, gj,
        Array.val_to_slice, hdg, deref_val, List.append_assoc]
      rfl
  · rintro it it' ⟨rec, ps⟩ e ⟨b1, -, b3⟩
    simp only [dealer.deal_body_loop1.body, e, bind_tc_ok]
    rw [vec_len_val, ls] at b1 b3
    exact (spec_ok _).2 ⟨_, rfl, b1, b3⟩
  · rintro ⟨rec, ps⟩ ⟨b1, b3⟩
    have eg := map_range (fun i : r.Party => parcelBytes (parcelsOf φ O (dig s) ek i)) []
    rw [show List.map g _ = _ from eg] at b1 b3
    exact (spec_ok _).2 ⟨_, rfl, by rw [b3, hh, List.flatMap_map]; rfl, b1⟩
omit hx hr
theorem deal_claim : ∀ r ∈ rows, ∀ x, IsRow x r → ∀ (keys : Slice (alloc.vec.Vec U8)) s, dealer.deal x keys s ⦃ res =>
    if keys.length ≠ r.N then Refuses res .refused else
    match firstBad φ (owned keys.val) with
    | some j => Refuses res (keyWhy φ (owned keys.val) j)
    | none =>
      let ek : r.Party → B 1568 := fun i => fix 1568 ((owned keys.val).getD i.val [])
      let c := seedFor O r (dig s) ek
      match run (κ := φ) O (deal (dealt φ r c) (encapsulate (dealt φ r c) ek) ek) with
      | none => Refuses res .nobody
      | some d => Gives res fun out => bytes out.1.val = recordBytes r d.record ∧
          owned out.2.val = (List.finRange r.N).map fun i => parcelBytes (d.parcels i) ⦄ := fun r hr x hx keys s => by
  unfold dealer.deal dealer.deal_named
  refine spec_bind (name_spec hx) fun a ha => spec_bind (hX.dealing s a keys) fun w hw => spec_mono (deal_claim' hX hx hr keys w) fun res k => ?_
  split
  · rwa [if_pos ‹_›] at k
  next c =>
  rw [if_neg c] at k
  cases hb : firstBad φ (owned keys.val) with
  | some j => rwa [hb] at k
  | none =>
    have n : (owned keys.val).length = r.N := by simpa [owned] using c
    obtain ⟨len, -⟩ := fit_of_firstBad (r := r) n hb
    have e : (owned keys.val).flatten = each fun i : r.Party => fix 1568 ((owned keys.val).getD i.val []) := by
      rw [each, List.flatMap_def]
      refine congrArg _ (List.ext_getElem (by rw [List.length_map, List.length_finRange, n]) fun i h1 h2 => ?_)
      rw [List.getElem_map]
      refine Eq.trans ?_ (ofFn_fix _ _ (len _)).symm
      rw [List.getElem_finRange, List.getD_eq_getElem?_getD]
      exact (congrArg (·.getD []) (List.getElem?_eq_getElem h1)).symm
    have : dig w = seedFor O r (dig s) fun i : r.Party => fix 1568 ((owned keys.val).getD i.val []) := by
      rw [seedFor, ← e, show bs (dig s) = bytes s.val from ofFn_fixed _ _ (by simp), ← ha, dig, Rust.fixed, hw, first]; exact fix_ofFn _
    rw [hb] at k
    dsimp only at k ⊢
    rwa [← this]
end AllLive.Tie
