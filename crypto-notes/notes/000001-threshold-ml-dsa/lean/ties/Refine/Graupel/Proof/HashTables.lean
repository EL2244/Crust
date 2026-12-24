import Refine.Graupel.Proof.HashSeparates
import Fips204.Proof.Ntt
/-! # Any table can stand for the oracles -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State

variable (σ : Reading) (O : (z : Oracle) → z.Ans)

/-- The party that a byte names, and the attempt that a word names. -/
def partyOf (i : U8) : Party := .ofNat 128 (i.val - 1)
theorem partyOf_eq {i : U8} {j : Party} (h : Names i j) : partyOf i = j := Fin.ext (by
  have : i.val = j.val + 1 := h
  simp only [partyOf, Fin.ofNat, this]; omega)
theorem ofNat_eq {n : ℕ} [NeZero n] {k : Usize} {a : Fin n} (h : k.val = a.val) : Fin.ofNat n k.val = a :=
  Fin.ext (by simp only [Fin.ofNat, h]; exact Nat.mod_eq_of_lt a.2)
theorem fixed_eq {n : ℕ} {l : List U8} {x : Fin n → Fin 256} (h : Are l x) : fixed n l = x := by
  rw [Rust.fixed, show bytes l = _ from h, fix_ofFn]
/-- Words that hold numbers. -/
def wide (l : List ℕ) : Result (zeroize.Zeroizing (alloc.vec.Vec U64)) := do let v ← words .U64 l; .ok ⟨v⟩
theorem wide_spec (l : List ℕ) (h : l.length ≤ 2 ^ 24) (hx : ∀ x ∈ l, x < 2 ^ 64) : wide l ⦃ v => nats v.val.val = l ⦄ := by
  have := usize_big
  unfold wide
  step with words_spec .U64 l (by omega) hx as ⟨v, hv⟩
  exact hv
theorem vals_lt' {n m : ℕ} [NeZero m] (v : Fin n → ZMod m) {b : ℕ} (h : m ≤ b) : ∀ x ∈ vals v, x < b := by
  intro y hy; simp only [vals, List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy; exact (ZMod.val_lt _).trans_le h

/-- A matrix in evaluation form. -/
def word (x : Fq) : U32 := ⟨BitVec.ofNat _ x.val⟩
theorem word_val (x : Fq) : (word x).val = x.val := u32_mk_val _ ((ZMod.val_lt x).trans (by decide))
def poly (w : Fips204.Rq) : Refine.Mldsa.Poly := .from (List.ofFn fun j : Fin 256 => word w[j]) (by rw [List.length_ofFn]; rfl)
theorem poly_get (w : Fips204.Rq) (j : Fin 256) : ((poly w).val[j.val]!).val = w[j].val := by
  rw [getElem!_pos _ _ (by simp)]; simp only [poly, Array.from_val, List.getElem_ofFn, word_val, Fin.eta]
def transform (A : Mat) : Vector (Vector Fips204.Rq 5) 6 :=
  Vector.ofFn fun r => Vector.ofFn fun s => Fips204.ntt (Vector.ofFn (A r s))
def matrixOf (B : Vector (Vector Fips204.Rq 5) 6) : mldsa.ring.Matrix :=
  ⟨6#usize, 5#usize, .from (List.ofFn fun r : Fin 8 => .from (List.ofFn fun s : Fin 7 =>
    if h : r.val < 6 ∧ s.val < 5 then poly B[r.val][s.val] else poly 0) (by simp)) (by simp)⟩
theorem matrixOf_get (B : Vector (Vector Fips204.Rq 5) 6) (r : Fin 6) (s : ℕ) (hs : s < 5) :
    ((matrixOf B).rows.val[r.val]!).val[s]! = poly B[r][s] := by
  have hr := r.2
  have e : (matrixOf B).rows.val[r.val]! = .from (List.ofFn fun s : Fin 7 =>
      if h : r.val < 6 ∧ s.val < 5 then poly B[r.val][s.val] else poly 0) (by simp) := by
    rw [getElem!_pos _ _ (by simp; omega)]; simp only [matrixOf, Array.from_val, List.getElem_ofFn]
  rw [e, getElem!_pos _ _ (by simp; omega)]
  simp only [Array.from_val, List.getElem_ofFn, hr, hs, and_self, dif_pos, Fin.getElem_fin]
theorem isMat (A : Mat) : IsMat (matrixOf (transform A)) A := by
  refine ⟨transform A, ⟨rfl, rfl, by omega, by omega, fun r => ⟨⟨by simp, fun s hs j hj => ?_⟩, ?_⟩⟩, ?_⟩
  · rw [matrixOf_get _ _ _ hs, poly_get _ ⟨j, hj⟩]; exact ZMod.val_lt _
  · ext s hs j hj
    simp only [Refine.Mldsa.vq, Refine.Mldsa.rq, Vector.getElem_ofFn, matrixOf_get _ _ _ hs, poly_get _ ⟨j, hj⟩]
    simp
  · funext r s k
    simp [Fips204.toMat, transform, Fips204.intt_ntt]

/-- The input of the oracle coin that the bytes encode. -/
def coinOf (s c y : Bytes) : ByParty Digest × List Digest :=
  if h : ∃ x : ByParty Digest × List Digest, s = numbers (support x.1) ∧ c = row (entries x.1) ∧ y = row x.2 then h.choose
  else (fun _ => none, [])
theorem coinOf_eq (L : ByParty Digest) (pieces : List Digest) :
    coinOf (numbers (support L)) (row (entries L)) (row pieces) = (L, pieces) := by
  have h : ∃ x : ByParty Digest × List Digest, numbers (support L) = numbers (support x.1) ∧
    row (entries L) = row (entries x.1) ∧ row pieces = row x.2 := ⟨(L, pieces), rfl, rfl, rfl⟩
  obtain ⟨a, b, c⟩ := h.choose_spec
  rw [coinOf, dif_pos h]
  exact Prod.ext (listed_inj (by omega) (numbers_inj a) b).symm (row_inj (by omega) c).symm
def tagOf (k : Usize) (digit : Option Usize) : LockTag := digit.map fun d => (.ofNat 4 k.val, (d.val : ZP))
theorem tagOf_eq {k : Usize} {digit : Option Usize} {tag : LockTag} (h : k.val = tag.elim 4 (·.1.val))
    (h' : digit.map (·.val) = tag.map (·.2.val)) : tagOf k digit = tag := by
  cases digit <;> cases tag <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h'
  · rfl
  · simp only [tagOf, Option.map, h', ZMod.natCast_val, ZMod.cast_id', id, ofNat_eq h]
theorem matrixValues_mem (B : LockMatrix) : ∀ x ∈ matrixValues B, -384 ≤ x ∧ x ≤ 384 := by
  intro x hx
  simp only [matrixValues, List.mem_flatMap, List.mem_ofFn] at hx
  obtain ⟨r, -, c, -, i, rfl⟩ := hx
  have := (c i).valMinAbs_mem_Ioc
  simp only [Set.mem_Ioc, show ((P : ℕ) : ℤ) = 769 from rfl] at this
  omega

/-- The crate's functions, with the oracles read from the table. -/
@[reducible] def onTable : graupel.Ext :=
  { own with
    hash_h x := .ok (arr 256#usize (O (.H (bytes x.val))))
    hash_matrix ρ := .ok (matrixOf (transform (O (.expandA (fixed 32 ρ.val)))))
    hash_commit_coin tid i r := .ok (arr 64#usize (O (.coinCommit (dig tid) (partyOf i) (fixed 48 r.val))).1)
    hash_coin_piece tid i r := .ok (arr 64#usize (O (.coinCommit (dig tid) (partyOf i) (fixed 48 r.val))).2)
    hash_coin tid s c y := let x := coinOf (bytes s.val) (bytes c.val) (bytes y.val)
      .ok (arr 64#usize (O (.coin (dig tid) x.1 x.2)))
    hash_block_id c j := .ok (arr 48#usize (O (.blockId (dig c) (.ofNat 8 j.val))))
    hash_streams id _ _ _ := words .U16 (vals (σ.symm (O (.streams (fixed 48 id.val)))))
    hash_commit_w rid n i r := do
      let y := O (.wCommit (dig rid) (.ofNat 56 n.val) (partyOf i) (fixed 48 r.val))
      let v ← wide (vals y.2); .ok (arr 64#usize y.1, v)
    hash_view_mask view i k n := .ok (arr 48#usize (O (.gate (dig view) (partyOf i) (fixed 32 k.val) (.ofNat 56 n.val))))
    hash_lock_matrix rid n c k digit count := wide (((matrixValues (O (.lockMatrix (dig rid) (.ofNat 56 n.val)
      (fixed 48 c.val) (tagOf k digit)))).take count.val).map fun x => (x + 384).toNat)
    hash_mask_z rid n i k _ := wide (vals (O (.zMask (dig rid) (.ofNat 56 n.val) (partyOf i) (fixed 32 k.val)))) }

theorem oracles_onTable : Oracles (onTable σ O) σ O where
  h x := (spec_ok _).2 (bytes_arr 256#usize _)
  matrix ρ := (spec_ok _).2 (isMat _)
  commit_coin tid i r j o hi hr := by
    obtain rfl := partyOf_eq hi; obtain rfl := fixed_eq hr; exact (spec_ok _).2 (fixed_arr 64#usize _)
  coin_piece tid i r j o hi hr := by
    obtain rfl := partyOf_eq hi; obtain rfl := fixed_eq hr; exact (spec_ok _).2 (fixed_arr 64#usize _)
  coin tid s c y L pieces h1 h2 h3 _ := by
    have e : coinOf (bytes s.val) (bytes c.val) (bytes y.val) = (L, pieces) := by rw [h1, h2, h3, coinOf_eq]
    obtain ⟨rfl, rfl⟩ : (coinOf (bytes s.val) (bytes c.val) (bytes y.val)).1 = L ∧
      (coinOf (bytes s.val) (bytes c.val) (bytes y.val)).2 = pieces := by rw [e]; exact ⟨rfl, rfl⟩
    exact (spec_ok _).2 (fixed_arr 64#usize _)
  block_id c j b h := by obtain rfl := ofNat_eq h; exact (spec_ok _).2 (bytes_arr 48#usize _)
  streams id := words_spec _ _ (by have := usize_big; rw [vals_len]; omega) (vals_lt' _ (by decide))
  commit_w rid n i r a j o hn hi hr := by
    obtain rfl := partyOf_eq hi; obtain rfl := fixed_eq hr; obtain rfl := ofNat_eq hn
    exact spec_bind (wide_spec _ (by rw [vals_len]; omega) (vals_lt' _ (by decide))) fun v hv =>
      (spec_ok _).2 ⟨fixed_arr 64#usize _, hv⟩
  view_mask view i k n j κ a hi hk hn := by
    obtain rfl := partyOf_eq hi; obtain rfl := fixed_eq hk; obtain rfl := ofNat_eq hn
    exact (spec_ok _).2 (bytes_arr 48#usize _)
  lock_matrix rid n c k digit count a ct tag hn hc hk hd hcount := by
    obtain rfl := tagOf_eq hk hd; obtain rfl := fixed_eq hc; obtain rfl := ofNat_eq hn
    refine spec_mono (wide_spec _ (by rw [List.length_map, List.length_take]; omega) ?_) fun v hv => ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := matrixValues_mem _ y (List.mem_of_mem_take hy); omega
    · rw [hv, List.map_map]
      conv_rhs => rw [← List.map_id (List.take _ _)]
      exact List.map_congr_left fun y hy => by
        have := matrixValues_mem _ y (List.mem_of_mem_take hy); simp only [Function.comp, id]; omega
  mask_z rid n i k m a j uk hn hi hk _ := by
    obtain rfl := partyOf_eq hi; obtain rfl := fixed_eq hk; obtain rfl := ofNat_eq hn
    exact wide_spec _ (by rw [vals_len]; omega) (vals_lt' _ (by decide))

theorem tables : Tables := fun σ O => ⟨onTable σ O, oracles_onTable σ O,
  fun _ _ h => ⟨h.task, h.session, h.batch, h.view_bodies, h.opening_view, h.view_openers, h.view_values, h.ciphertext, h.half,
    h.lock⟩,
  fun _ h => ⟨h.draw, h.pad, h.view_key⟩, rfl, rfl, rfl⟩
end Refine.Graupel.Hash
