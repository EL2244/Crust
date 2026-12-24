import Refine.Nilas.Statement
import Rust.Std.Spec
import Fips204.Proof.Ntt
import Fips204.Proof.Sample
import Fips204.Witness.Main
/-!
# The premises of the tie can be met

The claims of the tie speak of outside calls that answer as some oracles do, of groups that hold a committee, and of
states that hold a run of the model. This file shows that such calls, groups and states exist.
-/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

/-- The keys and signatures that the oracles give fit a vector of bytes. -/
def Short (O : Oracles) : Prop :=
  (∀ s seed, ∀ k ∈ O.keygen s seed, k.1.length ≤ Usize.max ∧ k.2.length ≤ Usize.max) ∧
  ∀ s sk m rnd, ∀ σ ∈ O.sign s sk m rnd, σ.length ≤ Usize.max

/-- **Outside calls.** Any oracles with short keys and signatures are the answers of some outside calls. -/
def CallsExist : Prop := ∀ O, Short O → ∃ X, Runs X O
/-- **Rows.** Each row of the table meets the bounds, and the row that a threshold up to 128 takes serves it. -/
def RowsFit : Prop :=
  (∀ w ∈ suite.ROWS.val, RowOk w) ∧ ∀ T : Usize, T.val ≤ 128 → params.row T ⦃ w => RowOk w ∧ T.val ≤ w.t_max.val ⦄
/-- **Groups.** For any oracles, some group holds a committee of two parties with threshold two. -/
def GroupExists : Prop := ∀ O, ∃ grp P L, GroupIs O grp P L 65 ∧ L.t = 2 ∧ L.n = 2
/-- **The crate makes such a group**, from the bytes of a list, once its claim on groups holds. -/
def GroupMade : Prop := ∀ O X, Runs X O → Groups O → ∃ (x : Slice U8) (grp : list.Group) (P : Nilas.Params)
  (L : Nilas.Committee Bytes), @list.Group.new X x (arr 32#usize O.domain) = ok (.Ok grp) ∧
    GroupIs O grp P L 65 ∧ L.t = 2 ∧ L.n = 2
/-- **An honest start.** Once the claim on offers holds, each party of a group replies to Offer with 4,480 bytes, on any
seeds, and its offer holds a run of the model. -/
def OfferMade : Prop := ∀ O X grp P L set, Runs X O → GroupIs O grp P L set → Offers O set P L →
  ∀ (i : U8) (seed lasting : Std.Array U8 64#usize), 1 ≤ i.val → i.val ≤ L.n →
    ∃ x reply r, @party.Offer.new X grp i seed lasting = ok (.Ok (x, reply)) ∧ reply.val.length = 4480 ∧
      HoldsOffer O set P L x r
/-- **Real hashes.** The coordinator's premises on H, ExpandA and the challenge hold together, for oracles that outside
calls can answer. -/
def RealExists : Prop :=
  ∃ O, Short O ∧ RealH O ∧ RealA O ∧ ExpandsA O ∧ ∃ ct : Bytes, ct.length = 48 ∧ FullBall ct
def Witnesses : Prop := CallsExist ∧ RowsFit ∧ GroupExists ∧ GroupMade ∧ OfferMade ∧ RealExists

namespace Witness

/-! ## Rust values from model values -/

theorem max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  have := Usize.cMax_bound.1
  simpa [UScalar.cMax, UScalar.rMax, UScalar.rMax, U32.rMax] using this

def word (x : Fq) : U32 := ⟨BitVec.ofNat 32 x.val⟩
theorem word_val (x : Fq) : (word x).val = x.val := by
  have h : x.val < 8380417 := ZMod.val_lt x
  show (BitVec.ofNat 32 x.val).toNat = x.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)
def poly (f : Fin 256 → Fq) : Words := .from (List.ofFn fun k => word (f k)) List.length_ofFn
theorem poly_get (f : Fin 256 → Fq) {j : ℕ} (h : j < 256) : ((poly f).val[j]!).val = (f ⟨j, h⟩).val := by
  have e : (poly f).val = List.ofFn fun k => word (f k) := Array.from_val _ _
  rw [e, getElem!_pos _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn, word_val]
def polys (n : Usize) (f : ℕ → Fin 256 → Fq) : Std.Array Words n := .from (List.ofFn fun i : Fin n.val => poly (f i)) (by simp)
theorem polys_get (n : Usize) (f : ℕ → Fin 256 → Fq) {i : ℕ} (h : i < n.val) : (polys n f).val[i]! = poly (f i) := by
  rw [polys, Array.from_val, getElem!_pos _ _ (by simpa using h), List.getElem_ofFn]

/-- Six polynomials that hold a vector mod q. -/
def vecK (v : Vec 6 Fq) : WordsK := polys 6#usize fun i k => v ⟨(256 * i + k.val) % 1536, Nat.mod_lt _ (by norm_num)⟩
theorem vecK_nat (v : Vec 6 Fq) {i : ℕ} (h : i < 6 * 256) : nat (vecK v).val i = (v ⟨i, h⟩).val := by
  have h1 : i / 256 < (6#usize).val := by show i / 256 < 6; omega
  rw [nat, vecK, polys_get _ _ h1, poly_get _ (Nat.mod_lt _ (by norm_num))]
  congr 2
  apply Fin.ext
  show (256 * (i / 256) + i % 256) % 1536 = i
  omega
theorem vecK_within (v : Vec 6 Fq) : Within q 6 (vecK v).val := fun i h => by
  rw [vecK_nat v (by omega)]; exact ZMod.val_lt _
theorem vecK_modQ (v : Vec 6 Fq) : modQ 6 (vecK v).val = v := funext fun i => by
  rw [modQ, vecK_nat v i.isLt, ZMod.natCast_zmod_val]

/-- The transform of an entry of the matrix. -/
def entry (A : Mat) (r : Fin 6) (c : Fin 5) : Fips204.Rq := Fips204.ntt (Vector.ofFn (A r c))
/-- A matrix of the crate mldsa that holds A. -/
def matrix (A : Mat) : mldsa.ring.Matrix :=
  ⟨6#usize, 5#usize, .from (List.ofFn fun r : Fin 8 => polys 7#usize fun c k => (entry A (.ofNat 6 r) (.ofNat 5 c))[k]) (by simp)⟩
theorem matrix_row (A : Mat) (r : Fin 6) :
    (matrix A).rows.val[r.val]! = polys 7#usize fun c k => (entry A r (.ofNat 5 c))[k] := by
  have h := r.isLt
  rw [matrix, Array.from_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]
  simp only [Fin.ofNat_val_eq_self]
theorem matrix_isMat (A : Mat) : IsMat (matrix A) A := by
  refine ⟨Vector.ofFn fun r => Vector.ofFn fun c => entry A r c, ⟨rfl, rfl, by norm_num, by norm_num, fun r => ?_⟩, ?_⟩
  · rw [matrix_row]
    refine ⟨⟨by simp, fun c hc j hj => ?_⟩, ?_⟩
    · rw [polys_get _ _ (show c < (7#usize).val by show c < 7; omega), poly_get _ hj]
      exact ZMod.val_lt _
    · ext c hc k hk
      simp only [Refine.Mldsa.vq, Refine.Mldsa.rq, Vector.getElem_ofFn, Fin.getElem_fin]
      rw [polys_get _ _ (show c < (7#usize).val by show c < 7; omega), poly_get _ hk, ZMod.natCast_zmod_val]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hc)
  · intro r c k
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, entry, Fips204.intt_ntt]

/-- A vector of bytes, empty if the bytes do not fit. -/
def vecOf (x : Bytes) : alloc.vec.Vec U8 :=
  if h : x.length ≤ Usize.max then .from (unbytes x) (by simpa using h) else .from [] (by simp)
theorem vecOf_bytes {x : Bytes} (h : x.length ≤ Usize.max) : bytes (vecOf x).val = x := by
  rw [vecOf, dif_pos h, alloc.vec.Vec.from_val, bytes_unbytes]

/-! ## Outside calls from oracles -/

/-- The outside calls that answer as O does. -/
@[reducible] def calls (O : Oracles) : nilas.Ext where
  ext_keygen set seed := ok ((O.keygen (setNo set) (Rust.fixed 32 seed.val)).map fun k => (vecOf k.1, vecOf k.2))
  ext_sign set sk ctx m rnd := ok ((if ctx.val.length ≤ 255 then O.sign (setNo set) (bytes sk.val)
    (Nilas.formatted (bytes ctx.val) (bytes m.val)) (Rust.fixed 32 rnd.val) else none).map vecOf)
  ext_verify set pk ctx m σ := ok (decide (ctx.val.length ≤ 255) &&
    O.verify (setNo set) (bytes pk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (bytes σ.val))
  ext_verify_stock pk ctx m σ := ok (decide (ctx.val.length ≤ 255) &&
    O.verify 0 (bytes pk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (bytes σ.val))
  hash_h x := ok (arr 256#usize (O.h (bytes x.val)))
  hash_g_mod_q l x := ok (arr 64#usize (O.gq (bytes l.val) (bytes x.val)).1, vecK (O.gq (bytes l.val) (bytes x.val)).2)
  hash_g l x n := ok (vecOf (first (O.g (bytes l.val) (bytes x.val)) n.val))
  hash_matrix ρ := ok (matrix (O.mat (Rust.fixed 32 ρ.val)))

theorem calls_run (O : Oracles) (h : Short O) : Runs (calls O) O := by
  refine ⟨fun l x n _ => ⟨_, rfl, vecOf_bytes ?_⟩, fun l x _ => ⟨_, _, rfl, fixed_arr 64#usize _, vecK_within _, vecK_modQ _⟩,
    fun x => ⟨_, rfl, fixed_arr 256#usize _⟩, fun ρ => ⟨_, rfl, matrix_isMat _⟩, fun set seed => ⟨_, rfl, ?_⟩,
    fun set sk ctx m rnd => ⟨_, rfl, ?_⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · rw [first, List.length_ofFn]; scalar_tac
  · cases e : O.keygen (setNo set) (Rust.fixed 32 seed.val) with
    | none => rfl
    | some k =>
      have := h.1 _ _ k e
      simp only [Option.map_some, vecOf_bytes this.1, vecOf_bytes this.2]
  · split
    · cases e : O.sign (setNo set) (bytes sk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (Rust.fixed 32 rnd.val) with
      | none => rfl
      | some σ => simp only [Option.map_some, vecOf_bytes (h.2 _ _ _ _ σ e)]
    · rfl
theorem callsExist : CallsExist := fun O h => ⟨calls O, calls_run O h⟩

/-! ## Rows -/

theorem rows_ok : ∀ w ∈ suite.ROWS.val, RowOk w := by
  unfold suite.ROWS Array.make
  simp only [Array.from_val, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun m => ?_⟩ <;>
    simp only [weights, Array.from_val] <;> fin_cases m <;> decide
theorem last_row : ∀ w ∈ suite.ROWS.val[6]?, w.t_max.val = 128 := by
  unfold suite.ROWS Array.make
  rw [Array.from_val]
  rintro w ⟨⟩
  rfl
theorem row_loop_spec (T : Usize) (hT : T.val ≤ 128) :
    params.row_loop T 0#usize ⦃ i => i.val < 7 ∧ ∀ w ∈ suite.ROWS.val[i.val]?, T.val ≤ w.t_max.val ⦄ := by
  unfold params.row_loop
  refine loop.spec_decr_nat (fun i => 7 - i.val) (fun i => i.val < 7) _ _ _ ?_ (by decide)
  intro i hi
  have hl : suite.ROWS.val.length = 7 := suite.ROWS.property
  unfold params.row_loop.body
  step*
  · refine ⟨hi, fun w hw => ?_⟩
    rw [List.getElem?_eq_getElem (by omega)] at hw
    obtain rfl : r = w := r_post.trans (Option.some.inj hw)
    scalar_tac
  · refine ⟨hi, fun w hw => ?_⟩
    have e : i.val = 6 := by subst s_post; scalar_tac
    rw [last_row w (e ▸ hw)]
    exact hT
theorem row_fits (T : Usize) (hT : T.val ≤ 128) : params.row T ⦃ w => RowOk w ∧ T.val ≤ w.t_max.val ⦄ := by
  have hl : suite.ROWS.val.length = 7 := suite.ROWS.property
  unfold params.row
  step with row_loop_spec T hT as ⟨i, h1, h2⟩
  step as ⟨w, hw⟩
  exact ⟨hw ▸ rows_ok _ (List.getElem_mem _), h2 w (hw ▸ List.getElem?_eq_getElem _)⟩
theorem rowsFit : RowsFit := ⟨rows_ok, row_fits⟩

/-! ## Groups and offers -/

/-- Two parties with two keys of the right length. -/
def pair : Nilas.Committee Bytes := ⟨2, 2, 0, [.replicate 1952 0, .replicate 1952 1]⟩
def firstRow : params.Row := suite.ROWS.val[0]'(by rw [suite.ROWS.property]; decide)
/-- The group of the pair under the oracles O. -/
def group (O : Oracles) : list.Group where
  list := { set := .MlDsa65, t := 2#usize, n := 2#usize, not_after := 0#u64,
            hash := arr 64#usize (ans O 65 firstRow.w_bits.val (.list pair)), bytes := vecOf (encodeList 65 pair) }
  row := firstRow
  basis := { rho := arr 32#usize (aOf O).1, a := matrix (aOf O).2, column := vecK (ShortLived.column (aOf O).2) }
theorem groupExists : GroupExists := fun O => by
  have hl : (encodeList 65 pair).length ≤ Usize.max := by
    have := max_ge
    simp only [encodeList, pair, Nilas.le, List.length_append, List.length_ofFn, List.flatten_cons, List.flatten_nil,
      List.length_replicate, List.length_nil]
    omega
  refine ⟨group O, paramsOf firstRow 2 (pure 0) (pure 0), pair, ⟨⟨le_rfl, le_rfl, by decide, by decide, rfl⟩, .inl rfl, rfl,
    by simp only [group]; exact vecOf_bytes hl, fun k hk => ?_, rfl, rfl, rfl, fixed_arr 64#usize _, rfl, rfl, rfl, rfl, rfl,
    rows_ok _ (List.getElem_mem _), fixed_arr 32#usize _, matrix_isMat _, vecK_within _, vecK_modQ _⟩, rfl, rfl⟩
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> rw [List.length_replicate] <;> rfl

theorem piece_at {n : ℕ} : ∀ (l : List Bytes), (∀ k ∈ l, k.length = n) → ∀ j (h : j < l.length),
    (l.flatten.drop (n * j)).take n = l[j]
  | k :: l, hl, 0, _ => by rw [List.flatten_cons, Nat.mul_zero, List.drop_zero, List.take_left' (hl k (by simp))]; rfl
  | k :: l, hl, j + 1, h => by
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hl k (by simp)),
      piece_at l (fun x hx => hl x (by simp [hx])) j (by simpa using h)]
    rfl
/-- The bytes of a list give the list back. -/
theorem listOf_encode {set : ℕ} {L : Nilas.Committee Bytes} (hs : set = 65 ∨ set = 87) (ok : L.Ok)
    (hk : ∀ k ∈ L.keys, k.length = if set = 65 then 1952 else 2592) :
    (encodeList set L).length = 11 + L.n * (if set = 65 then 1952 else 2592) ∧ ListWf (encodeList set L) ∧
      listOf (encodeList set L) = (L, set) := by
  obtain ⟨t, n, last, keys⟩ := L
  obtain ⟨h1, h2, h3, h4, h5⟩ := ok
  dsimp only at h1 h2 h3 h4 h5 hk ⊢
  obtain ⟨len, hl⟩ : ∃ len, len = if set = 65 then 1952 else 2592 := ⟨_, rfl⟩
  rw [← hl] at hk
  have g0 : ∀ x, x < 256 → (Fin.ofNat 256 x).val = x := fun x h => Nat.mod_eq_of_lt h
  have one : ∀ x, Nilas.le 1 x = [Fin.ofNat 256 x] := fun x => by simp [Nilas.le]
  have eight : Nilas.le 8 last = Rust.le 8 last :=
    List.ext_getElem (by simp [Nilas.le]) fun i _ _ => by
      simp only [Nilas.le, Rust.le, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have fl : keys.flatten.length = n * len := by
    rw [List.length_flatten, List.map_congr_left hk, List.map_const', List.sum_replicate, h5, smul_eq_mul]
  simp only [ListWf, listOf, encodeList, eight, one, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
    List.drop_succ_cons, List.drop_zero, g0 set (by omega), g0 n (by omega), g0 t (by omega), List.take_left' (le_length 8 _),
    number_le, Nat.mod_eq_of_lt (show last < 256 ^ 8 from h4), List.length_cons, List.length_append, le_length, fl, ← hl]
  refine ⟨by omega, ⟨by omega, hs, h1, h2, h3, by omega⟩, Prod.ext ?_ rfl⟩
  simp only [Nilas.Committee.mk.injEq, true_and]
  refine List.ext_getElem (by simp [h5]) fun j _ hj => ?_
  rw [List.getElem_map, List.getElem_range, show 11 + len * j = 8 + len * j + 1 + 1 + 1 by omega]
  simp only [List.drop_succ_cons]
  rw [← List.drop_drop, List.drop_left' (le_length 8 _)]
  exact piece_at _ hk j hj
theorem two_keys (n : ℕ) : ([.replicate (n + 1) 0, .replicate (n + 1) 1] : List Bytes).Nodup := by simp [List.replicate_succ]
/-- The bytes of a list of two parties. -/
def pairBytes : Bytes := encodeList 65 pair
theorem pair_facts : pairBytes.length = 3915 ∧ ListGood pairBytes ∧ listOf pairBytes = (pair, 65) := by
  obtain ⟨l, wf, e⟩ := listOf_encode (L := pair) (.inl rfl) ⟨le_rfl, le_rfl, by decide, by decide, rfl⟩ fun k hk => by
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rw [List.length_replicate] <;> rfl
  exact ⟨l, ⟨wf, by rw [pairBytes, e]; exact two_keys 1951⟩, e⟩
theorem pairBytes_length : pairBytes.length = 3915 := pair_facts.1
theorem groupMade : GroupMade := fun O X hX hG => by
  have hl : (unbytes pairBytes).length ≤ Usize.max := by
    have := max_ge
    rw [unbytes_length, pairBytes_length]
    omega
  obtain ⟨r, e, h⟩ := spec_imp_exists (hG.2.2 X (.from _ hl) _ hX (fixed_arr 32#usize _))
  rw [Slice.from_val, bytes_unbytes] at h
  cases r with
  | Err k => exact absurd pair_facts.2.1 h.2
  | Ok grp =>
    have hg := h.2.2 (pure 0) (pure 0)
    rw [pair_facts.2.2] at hg
    exact ⟨_, grp, _, _, e, hg, rfl, rfl⟩

theorem offerMade : OfferMade := fun O X grp P L set hX hG hO i seed lasting h1 h2 => by
  obtain ⟨res, e, h⟩ := spec_imp_exists (hO X grp i seed lasting 0 hX hG)
  cases res with
  | Err k => exact absurd ⟨h1, h2⟩ h.2
  | Ok v =>
    obtain ⟨x, reply⟩ := v
    obtain ⟨-, h⟩ := h
    split at h
    · refine ⟨x, reply, _, e, ?_, h.1⟩
      have := congrArg List.length h.2
      simpa only [bytes_length, List.length_append, List.length_ofFn, bodyBytes, bitPack] using this
    · exact h.elim

/-! ## Real hashes -/

open Fips204 in
/-- A signature that Verify accepts shows a seed that ExpandA expands and a hash that fills a challenge. -/
theorem of_accepted {b pk mu sig} (h : verifyMu ml65 real b pk mu sig = some true) :
    (part pk 0 32).length = 32 ∧ (part sig 0 48).length = 48 ∧ (expandA ml65 real b (part pk 0 32)).isSome ∧
      (Fips204.sampleInBall ml65 real b (part sig 0 48)).isSome := by
  unfold verifyMu at h
  split at h
  · cases h
  rename_i hl
  have h1 : pk.length = 1952 := by by_contra e; exact hl (.inl e)
  have h2 : sig.length = 3309 := by by_contra e; exact hl (.inr e)
  refine ⟨by simp [part, h1], by simp [part, h2], ?_⟩
  simp only [pkDecode, sigDecode] at h
  split at h
  · obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨Option.isSome_iff_exists.2 ⟨A, hA⟩, Option.isSome_iff_exists.2 ⟨c, hc⟩⟩
  · cases h
open Fips204 Classical in
/-- ExpandA out of the transform, under any bound that lets it end. -/
def realMat (ρ : Rho) : Mat :=
  if h : ∃ x : Bound × Vector (Vector Rq 5) 6, expandA ml65 real x.1 (List.ofFn ρ) = some x.2 then
    fun r c k => (intt h.choose.2[r][c])[k] else 0
/-- Oracles with the real H and ExpandA, whose matrix has the seed ρ. -/
def realOracles (ρ : Bytes) : Oracles where
  g _ _ i := ρ.getD i 0
  gq _ _ := (0, 0)
  h x i := Fips204.real.H x i.val
  mat := realMat
  keygen _ _ := none
  sign _ _ _ _ := none
  verify _ _ _ _ := false
  domain := 0
open Fips204 in
theorem realA (ρ : Bytes) : RealA (realOracles ρ) := fun s Â e r c k => by
  let bd := Refine.Mldsa.used
  have h : ∃ x : Bound × Vector (Vector Rq 5) 6, expandA ml65 real x.1 (List.ofFn s) = some x.2 := ⟨(bd, Â), e⟩
  let u := h.choose.1
  let m : Bound := ⟨max bd.ball u.ball, max bd.bounded u.bounded, max bd.ntt u.ntt, max bd.tries u.tries⟩
  have e1 := expandA_keeps (p := ml65) (X := real) (List.ofFn s) bd m ⟨le_max_left .., le_max_left .., le_max_left .., le_max_left ..⟩ _ e
  have e2 := expandA_keeps (p := ml65) (X := real) (List.ofFn s) u m ⟨le_max_right .., le_max_right .., le_max_right .., le_max_right ..⟩ _ h.choose_spec
  show realMat s r c k = _
  rw [realMat, dif_pos h, Option.some.inj (e1.symm.trans e2)]
theorem seed_eq {ρ : Bytes} (h : ρ.length = 32) : List.ofFn (aOf (realOracles ρ)).1 = ρ := by
  have e : (aOf (realOracles ρ)).1 = fix 32 ρ := fix_ofFn (n := 32) _
  rw [e, ofFn_fix 32 ρ h]
open Fips204 in
theorem realExists : RealExists := by
  have a := Witness.accepts_published.2.1
  unfold Witness.VerifyCase.Gives Fips204.verify at a
  split at a
  · cases a
  obtain ⟨v, a, e⟩ := Option.map_eq_some_iff.1 a
  obtain rfl : v = true := Option.some.inj e
  obtain ⟨l1, l2, hA, hc⟩ := of_accepted a
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  refine ⟨realOracles (part Witness.verify65.pk 0 32), ⟨nofun, nofun⟩, fun _ _ => rfl, realA _, ?_, _, l2, ?_⟩
  · rw [ExpandsA, seed_eq l1]
    exact Option.isSome_iff_exists.2 ⟨A, expandA_keeps _ .least Refine.Mldsa.used (by unfold Bound.Le; decide) _ hA⟩
  · exact Option.isSome_iff_exists.2 ⟨c, sampleInBall_keeps _ ⟨221, 0, 0, 0⟩ ⟨256, 0, 0, 0⟩ (by unfold Bound.Le; decide) _ hc⟩

end Witness

/-- The premises of the tie can be met. -/
theorem witnesses : Witnesses :=
  ⟨Witness.callsExist, Witness.rowsFit, Witness.groupExists, Witness.groupMade, Witness.offerMade, Witness.realExists⟩

end Refine.Nilas
end
