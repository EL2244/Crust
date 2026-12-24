import Refine.AllLive.Statement
import Refine.AllLive.Proof.Pack
import Fips204.Proof.Ntt
/-! # Outside calls that meet the laws exist, for all functions and for all tables of the game -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed
open Refine.Mldsa (Poly AllRed)

/-! ## Words that hold given values -/
def wordOf (x : Fq) : U32 := ⟨BitVec.ofNat _ x.val⟩
theorem wordOf_val (x : Fq) : (wordOf x).val = x.val := by
  have : x.val < 2 ^ 32 := (ZMod.val_lt x).trans (by decide)
  show (BitVec.ofNat 32 x.val).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
def poly (w : Fin 256 → Fq) : Poly := .from (List.ofFn fun j : Fin 256 => wordOf (w j)) (by rw [List.length_ofFn]; rfl)
theorem poly_get (w : Fin 256 → Fq) {j : ℕ} (h : j < 256) : ((poly w).val[j]!).val = (w ⟨j, h⟩).val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp only [poly, Array.from_val, List.getElem_ofFn, wordOf_val]
def matrixOf (B : Vector (Vector Fips204.Rq 5) 6) : mldsa.ring.Matrix :=
  ⟨6#usize, 5#usize, .from (List.ofFn fun r : Fin 8 => .from (List.ofFn fun s : Fin 7 =>
    if h : r.val < 6 ∧ s.val < 5 then poly B[r.val][s.val].get else poly 0) (by simp)) (by simp)⟩
theorem matrixOf_get (B : Vector (Vector Fips204.Rq 5) 6) (r : Fin 6) (s : ℕ) (hs : s < 5) :
    ((matrixOf B).rows.val[r.val]!).val[s]! = poly B[r][s].get := by
  have hr := r.2
  have e : (matrixOf B).rows.val[r.val]! = .from (List.ofFn fun s : Fin 7 =>
      if h : r.val < 6 ∧ s.val < 5 then poly B[r.val][s.val].get else poly 0) (by simp) := by
    rw [getElem!_pos _ _ (by simp; omega)]; simp only [matrixOf, Array.from_val, List.getElem_ofFn]
  rw [e, getElem!_pos _ _ (by simp; omega)]
  simp only [Array.from_val, List.getElem_ofFn, hr, hs, and_self, dif_pos, Fin.getElem_fin]
theorem isMat (A : Mat) : IsMat (matrixOf (hat A)) A := by
  refine ⟨hat A, ⟨rfl, rfl, by omega, by omega, fun r => ⟨⟨by simp, fun s hs j hj => ?_⟩, ?_⟩⟩, ?_⟩
  · rw [matrixOf_get _ _ _ hs, poly_get _ hj]; exact ZMod.val_lt _
  · ext s hs j hj
    simp only [Refine.Mldsa.vq, Refine.Mldsa.rq, Vector.getElem_ofFn, matrixOf_get _ _ _ hs, poly_get _ hj]
    simp only [ZMod.natCast_zmod_val, Fin.getElem_fin]; rfl
  · funext r s k
    simp [Fips204.toMat, hat, Fips204.intt_ntt]
/-- n polynomials that hold x mod q. -/
def polysOf (n : ℕ) (h : n ≤ 6) (x : Vec n ℤ) : Slice Poly :=
  .from (List.ofFn fun l : Fin n => poly fun k => (x (finProdFinEquiv (l, k)) : Fq)) (by rw [List.length_ofFn]; scalar_tac)
theorem polysOf_centred (n : ℕ) (h : n ≤ 6) (x : Vec n ℤ) (hx : size x ≤ 4) : Centred n (polysOf n h x).val x := by
  have e (l : ℕ) (hl : l < n) : (polysOf n h x).val[l]! = poly fun k => (x (finProdFinEquiv (⟨l, hl⟩, k)) : Fq) := by
    rw [getElem!_pos _ _ (by simpa [polysOf] using hl)]; simp only [polysOf, Slice.from_val, List.getElem_ofFn]
  refine ⟨by simp [polysOf], ⟨by simp [polysOf], fun l hl j hj => by rw [e l hl, poly_get _ hj]; exact ZMod.val_lt _⟩, fun i => ?_⟩
  have b : (x i).natAbs ≤ 4 := (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans hx
  have i1 : finProdFinEquiv (i.divNat, i.modNat) = i := finProdFinEquiv.apply_symm_apply i
  have w : word (polysOf n h x).val i.val = ((x i : ℤ) : Fq).val := by
    refine (congrArg (fun p : Poly => (p.val[i.val % 256]!).val) (e _ i.divNat.isLt)).trans ?_
    exact (poly_get _ i.modNat.isLt).trans (congrArg (fun j => ((x j : ℤ) : Fq).val) i1)
  have hq : (q : ℤ) = 8380417 := rfl
  rw [w, ZMod.val_intCast, modpm, hq]
  split_ifs <;> omega
def vecOf (o : Stream) (n : Usize) : alloc.vec.Vec U8 := .from (unbytes (first o n.val)) (by simp [first]; scalar_tac)
theorem vecOf_bytes (o : Stream) (n : Usize) : bytes (vecOf o n).val = first o n.val := by simp [vecOf]
def blocksOf (o : Stream) (n : Usize) : alloc.vec.Vec (Array U8 136#usize) :=
  .from ((List.range n.val).map fun m => arr 136#usize (o.cut (136 * m) 136)) (by simp; scalar_tac)
theorem blocksOf_bytes (o : Stream) (n : Usize) : (blocksOf o n).val.map (fun b => bytes b.val) = blocks o n.val := by
  simp only [blocksOf, alloc.vec.Vec.from_val, List.map_map, blocks]
  exact List.map_congr_left fun m _ => bytes_arr 136#usize _
def arrOf (N : Usize) (o : Stream) : Array U8 N := arr N (o.cut 0 N.val)
theorem arrOf_bytes (N : Usize) (o : Stream) : bytes (arrOf N o).val = first o N.val := bytes_arr N _
def keyVec (x : Rime.B 1568) : alloc.vec.Vec U8 :=
  .from (unbytes (bs x)) (by rw [unbytes_length, List.length_ofFn]; scalar_tac)
theorem keyVec_bytes (x : Rime.B 1568) : bytes (keyVec x).val = bs x := by rw [keyVec, alloc.vec.Vec.from_val, bytes_unbytes]

/-- Outside calls that answer as φ and O do. -/
@[reducible] def calls (φ : Fns) (O : Oracles) : all_live.Ext where
  hash_h a b := ok (arr 256#usize (O.fips (bytes a.val ++ bytes b.val)))
  hash_matrix rho := ok (matrixOf (hat (O.mat (key rho))))
  hash_secret s _ _ := ok (polysOf 5 (by omega) (AllLive.keyOf (O.key (dig s))).1,
    polysOf 6 le_rfl (AllLive.keyOf (O.key (dig s))).2)
  hash_dealing s row keys := ok (arrOf _ (O.h "dealing" (bytes s.val ++ bytes row.val ++ (owned keys.val).flatten)))
  hash_deal s p i d n := ok (vecOf (O.h "deal" (bytes s.val ++ [byte p] ++ le16 i.val ++ le16 d.val)) n)
  hash_parcel_pad s n := ok (vecOf (O.h "parcel-pad" (bytes s.val)) n)
  hash_parcel_tag s i h e := ok (arrOf _ (O.h "parcel-tag" (bytes s.val ++ le16 i.val ++ bytes h.val ++ bytes e.val)))
  hash_parcel_digest p := ok (arrOf _ (O.h "parcel" (bytes p.val)))
  hash_group b := ok (arrOf _ (O.h "group" (bytes b.val)))
  hash_token g i k f := ok (arrOf _ (O.h "token" (bytes g.val ++ le16 i.val ++ bytes k.val ++ bytes f.val)))
  hash_nonce t k n := ok (blocksOf (O.h "nonce" (bytes t.val ++ le16 k.val)) n)
  hash_seed t := ok (arrOf _ (O.h "seed" (bytes t.val)))
  hash_commit g i s := ok (arrOf _ (O.h "commit" (bytes g.val ++ le16 i.val ++ bytes s.val)))
  hash_commit_pad g i s k n := ok (vecOf (O.h "commit-pad" (bytes g.val ++ le16 i.val ++ bytes s.val ++ le16 k.val)) n)
  hash_session g m d s := ok (arrOf _ (O.h "session" (bytes g.val ++ bytes m.val ++ bytes d.val ++ bytes s.val)))
  hash_label s h := ok (arrOf _ (O.h "label" (bytes s.val ++ bytes h.val)))
  hash_pad t l d n := ok (blocksOf (O.h "score-pad" (bytes t.val ++ bytes l.val ++ le16 d.val)) n)
  hash_coins t l n := ok (vecOf (O.h "coin" (bytes t.val ++ bytes l.val)) n)
  hash_mask p l k n := ok (vecOf (O.h "mask" (bytes p.val ++ bytes l.val ++ le16 k.val)) n)
  ext_KEM := ok 1568#usize
  ext_kem_public d := ok (keyVec (φ.ek (dig d)))
  ext_kem_valid ek := ok (decide (ek.length = 1568) && φ.valid (fixed 1568 ek.val))
  ext_encaps ek m := ok (keyVec (φ.enc (fixed 1568 ek.val) (key m)).1, arr 32#usize (φ.enc (fixed 1568 ek.val) (key m)).2)
  ext_decaps d ct := ok (arr 32#usize (φ.dec (dig d) (fixed 1568 ct.val)))
theorem size_nine {n : ℕ} (b : Vec n (Fin 9)) : size (fun j => (b j : ℤ) - 4) ≤ 4 :=
  Finset.sup_le fun j _ => by have := (b j).isLt; dsimp only; omega
theorem calls_compute (φ : Fns) (O : Oracles) :
    Computes (X := calls φ O) φ O :=
  @Computes.mk (calls φ O) φ O (fun _ _ => (spec_ok _).2 (fixed_arr 256#usize _)) (fun _ => (spec_ok _).2 (isMat _))
    (fun _ _ _ _ _ => (spec_ok _).2 ⟨polysOf_centred _ _ _ (size_nine _), polysOf_centred _ _ _ (size_nine _)⟩)
    (fun _ _ _ _ _ _ => (spec_ok _).2 (vecOf_bytes ..)) (fun _ _ _ => (spec_ok _).2 (vecOf_bytes ..))
    (fun _ _ _ _ _ _ => (spec_ok _).2 (arrOf_bytes ..)) (fun _ _ => (spec_ok _).2 (arrOf_bytes ..))
    (fun _ _ => (spec_ok _).2 (arrOf_bytes ..)) (fun _ _ _ _ => (spec_ok _).2 (arrOf_bytes ..))
    (fun _ _ _ _ => (spec_ok _).2 (blocksOf_bytes ..)) (fun _ => (spec_ok _).2 (arrOf_bytes ..))
    (fun _ _ _ _ => (spec_ok _).2 (arrOf_bytes ..)) (fun _ _ _ _ _ _ _ => (spec_ok _).2 (vecOf_bytes ..))
    (fun _ _ _ _ _ _ => (spec_ok _).2 (arrOf_bytes ..)) (fun _ _ _ => (spec_ok _).2 (arrOf_bytes ..))
    (fun _ _ _ _ _ => (spec_ok _).2 (blocksOf_bytes ..)) (fun _ _ _ _ => (spec_ok _).2 (vecOf_bytes ..))
    (fun _ _ _ _ _ _ => (spec_ok _).2 (vecOf_bytes ..)) ((spec_ok _).2 rfl)
    (fun _ => (spec_ok _).2 (keyVec_bytes _)) (fun _ => (spec_ok _).2 rfl)
    (fun _ _ _ _ => (spec_ok _).2 ⟨keyVec_bytes _, fixed_arr 32#usize _⟩) (fun _ _ _ => (spec_ok _).2 (fixed_arr 32#usize _))
    fun _ _ _ => (spec_ok _).2 (arrOf_bytes ..)
theorem computable : Computable := fun φ O => ⟨calls φ O, calls_compute φ O⟩

/-! ## The byte forms of the points that Encodable admits are one to one -/
open AllLive (Row Point Use Head Record Share Parcel Ora rows)
variable {r : Row} {φ : Fns}
theorem peel {n : ℕ} {f f' : Rime.B n} {y y' : Bytes} (e : bs f ++ y = bs f' ++ y') : f = f' ∧ y = y' :=
  have := List.append_inj e (List.length_ofFn.trans List.length_ofFn.symm)
  ⟨List.ofFn_injective this.1, this.2⟩
theorem le16_inj {x y : ℕ} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (e : le16 x = le16 y) : x = y := by
  have := congrArg number e
  rwa [le16, le16, number_le, number_le, Nat.mod_eq_of_lt (b := 256 ^ 2) hx, Nat.mod_eq_of_lt (b := 256 ^ 2) hy] at this
theorem fin_inj {n : ℕ} (h : n ≤ 2 ^ 16) {x y : Fin n} (e : le16 x.val = le16 y.val) : x = y :=
  Fin.ext (le16_inj (x.isLt.trans_le h) (y.isLt.trans_le h) e)
theorem num_inj (hr : r ∈ rows) {i j : r.Party} (e : num i = num j) : i = j := by
  have := (tame hr).sizes
  have := le16_inj (by have := i.isLt; omega) (by have := j.isLt; omega) e
  exact Fin.ext (by omega)
theorem peel_num (hr : r ∈ rows) {i j : r.Party} {y y' : Bytes} (e : num i ++ y = num j ++ y') : i = j ∧ y = y' :=
  have := List.append_inj e ((le_length ..).trans (le_length ..).symm)
  ⟨num_inj hr this.1, this.2⟩
theorem peel_each {n m : ℕ} {f f' : Fin n → Rime.B m} {y y' : Bytes} (e : each f ++ y = each f' ++ y') : f = f' ∧ y = y' :=
  ⟨funext fun j => by rw [← part_each f y j, e, part_each],
    (List.append_inj e ((each_length f).trans (each_length f').symm)).2⟩
theorem each_inj {n m : ℕ} {f f' : Fin n → Rime.B m} (e : each f = each f') : f = f' :=
  (peel_each (y := []) (y' := []) (by rw [e])).1
/-- A vector as a function on all numbers. -/
def total {n : ℕ} (f : Fin n → ℕ) (p : ℕ) : ℕ := if h : p < n then f ⟨p, h⟩ else 0
theorem packed_total (w n : ℕ) (f : Fin (n * 256) → ℕ) : packed w n (total f) = bitPack w f :=
  congrArg (bitPack w) (funext fun i => dif_pos i.isLt)
theorem unpack_bitPack {w n : ℕ} {f : Fin (n * 256) → ℕ} (h : ∀ i, f i < 2 ^ w) (y : Bytes) (i : Fin (n * 256)) :
    unpackAt (bitPack w f ++ y) 0 w i.val = f i := by
  rw [← packed_total, unpackAt_packed w n _ (fun j hj => by rw [total, dif_pos hj]; exact h _) y _ i.isLt, total, dif_pos i.isLt]
theorem peel_pack {w n : ℕ} {f f' : Fin (n * 256) → ℕ} (h : ∀ i, f i < 2 ^ w) (h' : ∀ i, f' i < 2 ^ w) {y y' : Bytes}
    (e : bitPack w f ++ y = bitPack w f' ++ y') : f = f' ∧ y = y' :=
  ⟨funext fun i => by rw [← unpack_bitPack h y i, e, unpack_bitPack h'],
    (List.append_inj e (by rw [← packed_total, ← packed_total, packed_length, packed_length])).2⟩
theorem peel_head {h h' : Head} (a : Fits h) (a' : Fits h') {y y' : Bytes} (e : headBytes r h ++ y = headBytes r h' ++ y') :
    h = h' ∧ y = y' := by
  obtain ⟨rho, t1, t0⟩ := h
  obtain ⟨rho', t1', t0'⟩ := h'
  simp only [headBytes_form, List.append_assoc] at e
  obtain ⟨rfl, e1⟩ := peel (List.append_cancel_left e)
  obtain ⟨e2, e3⟩ := peel_pack (n := 6) (fun i => (t1 i).isLt) (fun i => (t1' i).isLt) e1
  obtain ⟨e4, e5⟩ := peel_pack (n := 6) (fun i => by have := (a i).1; dsimp only at this ⊢; omega)
    (fun i => by have := (a' i).1; dsimp only at this ⊢; omega) e3
  obtain rfl : t1 = t1' := funext fun i => Fin.ext (congrFun e2 i)
  obtain rfl : t0 = t0' := funext fun i => by
    have := congrFun e4 i; have := (a i).2; have := (a' i).2; dsimp only at *; omega
  exact ⟨rfl, e5⟩
theorem peel_share {s s' : Share r} {y y' : Bytes} (e : shareBytes s ++ y = shareBytes s' ++ y') : s = s' ∧ y = y' := by
  simp only [shareBytes, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := peel e
  obtain ⟨e3, e4⟩ := peel_each e2
  exact ⟨Prod.ext e1 e3, e4⟩
theorem wraps_inj {w w' : r.Wraps} (e : wrapsBytes r w = wrapsBytes r w') : w = w' := by
  rw [← wrapsAt_wrapsBytes r w [] [], e, wrapsAt_wrapsBytes]
theorem flatMap_inj {α : Type} {k : ℕ} {f f' : α → Bytes} : ∀ {l : List α}, (∀ x, (f x).length = k) → (∀ x, (f' x).length = k) →
    l.flatMap f = l.flatMap f' → ∀ x ∈ l, f x = f' x
  | [], _, _, _ => fun _ h => nomatch h
  | a :: l, h, h', e => by
    obtain ⟨e1, e2⟩ := List.append_inj e ((h a).trans (h' a).symm)
    exact List.forall_mem_cons.2 ⟨e1, flatMap_inj h h' e2⟩
theorem hashes_inj {K : ℕ} {c c' : Fin K → Option Bytes} (h : ∀ k, ∀ x ∈ c k, x.length = 48) (h' : ∀ k, ∀ x ∈ c' k, x.length = 48)
    (e : hashesBytes c = hashesBytes c') : c = c' := by
  have len {c : Fin K → Option Bytes} (h : ∀ k, ∀ x ∈ c k, x.length = 48) (k : Fin K) :
      ((c k).elim (List.replicate 49 0) fun x => 1 :: x).length = 49 := by
    cases e : c k with
    | none => exact List.length_replicate
    | some x => exact congrArg (· + 1) (h k x e)
  funext k
  have := flatMap_inj (len h) (len h') e k (List.mem_finRange k)
  generalize c k = a, c' k = b at this
  cases a <;> cases b
  · rfl
  · exact absurd (List.cons.inj this).1 (by decide)
  · exact absurd (List.cons.inj this).1 (by decide)
  · exact congrArg some (List.cons.inj this).2
theorem use_inj (hr : r ∈ rows) {s : Dig} {u u' : Use r} (h : Encodable (φ := φ) (.inr (.deal s u)))
    (h' : Encodable (φ := φ) (.inr (.deal s u'))) (e : useInput u = useInput u') : u = u' := by
  cases u <;> cases u' <;> obtain ⟨e0, e⟩ := List.cons.inj e <;> try exact absurd e0 (by decide)
  · rfl
  · obtain ⟨rfl, e1⟩ := peel_num hr e; rw [fin_inj (by omega) e1]
  · exact absurd (Eq.trans (Eq.symm h) h') (by decide)
  · exact absurd (Eq.trans (Eq.symm h) h') (by decide)
  · obtain ⟨rfl, e1⟩ := peel_num hr e; rw [fin_inj (by omega) e1]
  · obtain ⟨rfl, e1⟩ := peel_num hr e; rw [num_inj hr e1]
  · obtain ⟨rfl, -⟩ := peel_num hr e; rfl
theorem forms_apart (hr : r ∈ rows) {x x' : Point r φ.kem} (h : Encodable (.inr x)) (h' : Encodable (.inr x')) (hl : label x ≠ "")
    (e1 : label x = label x') (e2 : input x = input x') : x = x' := by
  have hK : r.K ≤ 2 ^ 16 := by have := (tame hr).K; omega
  have hD : r.padDraws ≤ 2 ^ 16 := by have := (tame hr).K; unfold Row.padDraws; omega
  cases x <;> cases x' <;> simp only [label] at e1 hl <;> try first | exact absurd rfl hl | exact absurd e1 (by decide)
  all_goals simp only [input, List.append_assoc] at e2
  · obtain ⟨rfl, e3⟩ := peel e2; rw [use_inj hr h h' e3]
  · rw [List.ofFn_injective e2]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_num hr e3
    obtain ⟨rfl, e5⟩ := peel_head h h' e4
    obtain ⟨rfl, -⟩ := peel_share (congrArg (· ++ []) e5)
    rfl
  · next p p' =>
    simp only [parcelBytes, List.append_assoc] at e2
    obtain ⟨e3, e4⟩ := peel e2
    obtain ⟨e5, e6⟩ := peel_share e4
    rw [show p = p' from Prod.ext e3 (Prod.ext e5 (List.ofFn_injective e6))]
  · next c c' =>
    obtain ⟨d, f⟩ := c
    obtain ⟨d', f'⟩ := c'
    obtain ⟨rfl, e3⟩ : d = d' ∧ each f = each f' := peel_head h h' e2
    rw [each_inj e3]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_num hr e3
    obtain ⟨rfl, e5⟩ := peel e4
    rw [List.ofFn_injective e5]
  · rw [List.ofFn_injective e2]
  · obtain ⟨rfl, e3⟩ := peel e2; rw [fin_inj hK e3]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_num hr e3
    rw [List.ofFn_injective e4]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel_num hr e3
    obtain ⟨rfl, e5⟩ := peel e4
    rw [fin_inj hK e5]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := List.append_inj e3 (h.trans (Eq.symm h'))
    obtain ⟨rfl, e5⟩ := peel_each e4
    rw [wraps_inj e5]
  · obtain ⟨rfl, e3⟩ := peel e2; rw [hashes_inj h h' e3]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel e3
    rw [fin_inj hD e4]
  · obtain ⟨rfl, e3⟩ := peel e2; rw [List.ofFn_injective e3]
  · obtain ⟨rfl, e3⟩ := peel e2
    obtain ⟨rfl, e4⟩ := peel e3
    rw [fin_inj hK e4]

/-! ## Each answer is read from some stream -/
/-- The bytes y, and then zeros. -/
def flow (y : Bytes) : Stream := fun p => y.getD p 0
theorem cut_flow (y : Bytes) (a n : ℕ) : (flow y).cut a n = part y a n :=
  funext fun i => by simp only [Stream.cut, flow, part, fix, List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem cut_bs {n : ℕ} (a : Rime.B n) (y : Bytes) : (flow (bs a ++ y)).cut 0 n = a := funext fun i => by
  simp only [Stream.cut, flow, Nat.zero_add]
  rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt)]
  exact congrFun (fix_ofFn a) i
theorem cut_one {n : ℕ} (a : Rime.B n) : ∃ o : Stream, o.cut 0 n = a := ⟨_, cut_bs a []⟩
theorem cut_each {n m : ℕ} (f : Fin n → Rime.B m) : ∃ o : Stream, (fun j : Fin n => o.cut (m * j.val) m) = f :=
  ⟨flow (each f ++ []), funext fun j => by rw [cut_flow, part_each]⟩
theorem cut_both {k n m : ℕ} (a : Rime.B k) (f : Fin n → Rime.B m) :
    ∃ o : Stream, (o.cut 0 k, fun j : Fin n => o.cut (k + m * j.val) m) = (a, f) :=
  ⟨flow (bs a ++ (each f ++ [])), Prod.ext (cut_bs a _) (funext fun j => by
    dsimp only
    rw [cut_flow, part, ← List.drop_drop, List.drop_left' List.length_ofFn]; exact part_each f [] j)⟩
theorem readable (x : Point r φ.kem) (a : x.Ans) (hl : label x ≠ "") : ∃ o, ∀ O, read O x o = a := by
  have lift {α : Type} {f : Stream → α} {a : α} (h : ∃ o, f o = a) : ∃ o, ∀ _ : Oracles, f o = a := h.imp fun _ e _ => e
  cases x with
  | expandA | expandS => exact absurd rfl hl
  | deal s u =>
    cases u with
    | bytes i n =>
      refine ⟨fun p => if h : p < 5 * 256 then a.1 ⟨p, h⟩ else if h : p - 1280 < 6 * 256 then a.2 ⟨p - 1280, h⟩ else 0,
        fun _ => Prod.ext (funext fun j => dif_pos j.isLt) (funext fun j => ?_)⟩
      have := j.isLt
      exact (dif_neg (by omega)).trans ((dif_pos (by omega)).trans (congrArg a.2 (Fin.ext (Nat.add_sub_cancel_left ..))))
    | _ => exact lift (cut_one a)
  | parcelPad => exact lift (cut_both a.1 a.2)
  | nonce | scorePad | coin | mask => exact lift (cut_each a)
  | commitPad =>
    refine ⟨flow (bitPack r.bits (fun i => (a i).val) ++ []), fun _ => funext fun i => ?_⟩
    have e := unpack_bitPack (n := 6) (f := fun i => (a i).val) (fun i => ZMod.val_lt _) [] i
    simp only [unpackAt, Nat.zero_add] at e
    exact (congrArg Nat.cast e).trans (ZMod.natCast_zmod_val _)
  | _ => exact lift (cut_one a)

variable (Y : Setup) (g : Y.Tables) (d : Y.Dealings)
/-- The functions that answer as the tables g and d do. -/
def oracles : Oracles where
  h l y := if l = "dealing" then flow (bs (d (part y 0 64) fun j => part y (67 + 1568 * j.val) 1568) ++ []) else if h : ∃ x : Point Y.r Y.φ.kem, Encodable (.inr x) ∧ label x ≠ "" ∧ label x = l ∧ input x = y then
    (readable h.choose (g (.inr h.choose)) h.choose_spec.2.1).choose else 0
  fips y := g (.inl y)
  mat rho := g (.inr (.expandA rho))
  key s := g (.inr (.expandS s))
theorem oracles_tables (hr : Y.r ∈ rows) (z : Ora Y.r Y.φ.kem) (h : Encodable z) : oracle (oracles Y g d) z = g z := by
  rcases z with y | x
  · rfl
  by_cases hl : label x = ""
  · cases x <;> first | rfl | exact absurd hl (by simp only [label]; decide)
  have e : ∃ x' : Point Y.r Y.φ.kem, Encodable (.inr x') ∧ label x' ≠ "" ∧ label x' = label x ∧ input x' = input x :=
    ⟨x, h, hl, rfl, rfl⟩
  have same (x' : Point Y.r Y.φ.kem) (l) (k : x' = x) : read (oracles Y g d) x (readable x' (g (.inr x')) l).choose = g (.inr x) := by
    subst k; exact (readable x' _ l).choose_spec _
  have other : label x ≠ "dealing" := by cases x <;> simp only [label] <;> decide
  exact (congrArg (read (oracles Y g d) x) ((if_neg other).trans (dif_pos e))).trans (same _ e.choose_spec.2.1
    (forms_apart hr e.choose_spec.1 h e.choose_spec.2.1 e.choose_spec.2.2.1 e.choose_spec.2.2.2))
theorem oracles_dealings : seedFor (oracles Y g d) Y.r = d := funext fun s => funext fun ek => by
  have l : (bs s ++ rowName Y.r).length = 67 := by rw [List.length_append, List.length_ofFn]; rfl
  rw [seedFor, oracles]
  dsimp only
  rw [if_pos rfl, cut_bs]
  refine congr (congrArg d ?_) (funext fun j => ?_)
  · rw [← cut_flow, List.append_assoc, cut_bs]
  · rw [part, ← List.drop_drop, List.drop_left' l, ← List.append_nil (each ek)]; exact part_each ek [] j
theorem playable : Playable := fun Y hr => ⟨⟨oracles Y, fun g d => calls Y.φ (oracles Y g d), fun _ _ => calls_compute Y.φ _,
  fun g d => oracles_tables Y g d hr, oracles_dealings Y⟩⟩
end AllLive.Tie.Witness
