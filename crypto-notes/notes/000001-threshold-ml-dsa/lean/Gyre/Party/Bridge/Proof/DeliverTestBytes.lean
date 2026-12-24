import Gyre.Party.Bridge.Proof.DeliverLaws
import Gyre.Party.Proof.AlgebraTyped
/-! # The test on bytes: headers, parcels, keys and points as typed values -/
noncomputable section
namespace Gyre.Party.Bridge.Test
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Head Parcel Hellos)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}

/-! ## Keys, digests and cuts -/
theorem ofFn_getD {n : ℕ} {b : Bytes} (h : b.length = n) : (List.ofFn fun i : Fin n => b.getD i.val 0) = b :=
  List.ext_getElem (by simp [h]) fun i _ h' => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h']
theorem bytes_key {b : Bytes} (h : b.length = 32) : bytesOf (keyOf b) = b := (bytesOf_bitsOf _).trans (ofFn_getD h)
theorem bytes_digest {b : Bytes} (h : b.length = 64) : digestBytes (digestOf b) = b := ofFn_getD h
theorem digest_bytes (d : Digest) : digestOf (digestBytes d) = d := digestBytes_inj.1 (bytes_digest (length_digestBytes d))
theorem xor_bytes (a b : Key) : xor (bytesOf a) (bytesOf b) = bytesOf (a - b) := by
  have len : (xor (bytesOf a) (bytesOf b)).length = 32 := by simp [xor]
  rw [← bytes_key len]
  conv_rhs => rw [← keyOf_bytesOf a, ← keyOf_bytesOf b]
  refine congrArg _ (funext fun j => ?_)
  have lt : j.val / 8 < 32 := by omega
  simp only [keyOf, bitsOf, Pi.sub_apply]
  rw [List.getD_eq_getElem _ _ (len ▸ lt), List.getD_eq_getElem _ _ (by simpa using lt), List.getD_eq_getElem _ _ (by simpa using lt)]
  simp only [xor, List.getElem_zipWith]
  generalize (bytesOf a)[j.val / 8] = u, (bytesOf b)[j.val / 8] = v
  rw [show (u ^^^ v).val = u.val ^^^ v.val from Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) u.isLt v.isLt), Nat.xor_div_two_pow,
    CharTwo.sub_eq_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.xor_mod_two_eq]
theorem length_cut {b : Bytes} {i n : ℕ} (h : i + n ≤ b.length) : (cut b i n).length = n := by simp [cut]; omega
theorem cut_add (b : Bytes) (i m n : ℕ) : cut b i (m + n) = cut b i m ++ cut b (i + m) n := by
  simp only [cut, List.take_add, List.drop_drop]
theorem cut_all (b : Bytes) : cut b 0 b.length = b := by simp [cut]
theorem cut_zero (b : Bytes) (n : ℕ) : cut b 0 n = b.take n := rfl
theorem cut_take {b : Bytes} {i n m : ℕ} (h : i + n ≤ m) : cut (b.take m) i n = cut b i n := by
  simp only [cut, List.drop_take, List.take_take]; congr 1; omega
theorem chunks {γ : Type} (b : List γ) (size n : ℕ) : ((List.range n).map fun k => (b.drop (size * k)).take size).flatten = b.take (size * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.mul_succ, List.take_add]; simp
theorem party_num (j : Party p) : Drawn.party p (num j) = some j := by
  have := j.isLt
  rw [Drawn.party, dif_pos ⟨Nat.succ_pos _, this⟩]; rfl
theorem getD_idxOf {D : List ℕ} {i : ℕ} (h : i ∈ D) : D.getD (D.idxOf i) 0 = i := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-! ## Headers and parcels -/
variable {B : Batch}
theorem ofFn_sums (v : List Fq) (h : v.length = 16 * (p.f + 1)) :
    (List.ofFn fun k : Fin (p.f + 1) => List.ofFn fun e : Fin 16 => v.getD (16 * k.val + e.val) 0) =
      (List.range (p.f + 1)).map fun j => (v.drop (16 * j)).take 16 := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk : k < p.f + 1 := by simpa using hk
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp [h]; omega) fun e he _ => ?_
  have he : e < 16 := by simpa using he
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by dsimp only; omega)]
/-- A header that parses is the bytes of its typed form. -/
theorem bytes_head (hf : B.f = p.f) {h : Bytes} (len : h.length = B.headerLen) (ok : (unpack h (64 * B.listed.length) (16 * (B.f + 1))).isSome) :
    ((headOf (p := p) B h).digests.map digestBytes).flatten = h.take (64 * B.listed.length) ∧ Head.bytes (headOf (p := p) B h) = h := by
  rw [hf] at ok
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ok
  obtain ⟨l, e, -⟩ := unpack_some hv
  have d : ((headOf (p := p) B h).digests.map digestBytes).flatten = h.take (64 * B.listed.length) := by
    rw [← chunks, headOf, List.map_map]
    refine congrArg _ (List.map_congr_left fun k hk => bytes_digest (length_cut ?_))
    have := List.mem_range.1 hk
    rw [len, Batch.headerLen]; omega
  refine ⟨d, ?_⟩
  rw [Head.bytes, d]
  simp only [headOf, hv, Option.getD_some]
  rw [ofFn_sums v l, chunks, ← l, List.take_length, e, ← cut_zero, ← hf]
  exact (congrArg _ (congrArg (cut h · _) (Nat.zero_add _).symm)).trans ((cut_add ..).symm.trans ((congrArg _ len.symm).trans (cut_all h)))
theorem head_parses (hf : B.f = p.f) {h : Head p} (len : h.digests.length = B.listed.length) :
    (Head.bytes h).length = B.headerLen ∧ (unpack (Head.bytes h) (64 * B.listed.length) (16 * (B.f + 1))).isSome := by
  refine ⟨by rw [length_head, len, Batch.headerLen, hf, mul_comm, mul_comm (p.f + 1)], ?_⟩
  have := unpack_pack (h.digests.map digestBytes).flatten [] (List.ofFn fun k => List.ofFn (h.sums k)).flatten
  rw [List.append_nil, length_sums, length_rows (n := 64) (by simp), List.length_map, len, mul_comm, mul_comm (p.f + 1)] at this
  rw [Head.bytes, hf, this]; rfl
theorem bytes_parcel {i l : ℕ} (ne : i ≠ l) {b : Bytes} (len : b.length = B.parcelLen i l) (ok : l ∉ B.seeded i → (unpack b parcelHead B.len).isSome) :
    parcelBytes κ (parcelIn κ B i l b) = b ∧ parcelHead ≤ b.length ∧
      (parcelIn κ B i l b).item.length = if l ∈ B.seeded i then 0 else B.len := by
  rw [Batch.parcelLen, if_neg ne] at len
  have big : parcelHead ≤ b.length := by split_ifs at len <;> omega
  have head : b.take kemBytes ++ bytesOf (keyOf (cut b kemBytes 32)) ++ digestBytes (digestOf (cut b sealBytes 64)) = cut b 0 parcelHead := by
    rw [bytes_key (length_cut (by simp only [parcelHead, kemBytes] at *; omega)),
      bytes_digest (length_cut (by simp only [parcelHead, sealBytes] at *; omega)), ← cut_zero]
    exact (congrArg (· ++ _) (cut_add b 0 kemBytes 32).symm).trans (cut_add b 0 sealBytes 64).symm
  refine ⟨?_, big, ?_⟩
  · refine (congrArg (· ++ _) head).trans ?_
    simp only [parcelIn]
    split_ifs at len ⊢ with hs
    · rw [← len, cut_all]; exact List.append_nil _
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (ok hs)
      rw [hv, Option.getD_some, (unpack_some hv).2.1]
      exact (cut_add b 0 _ _).symm.trans ((congrArg _ len.symm).trans (cut_all b))
  · simp only [parcelIn]
    split_ifs with hs
    · rfl
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (ok hs)
      rw [hv]; exact (unpack_some hv).1

/-! ## Values of the oracles -/
section Values
variable (hN : p.N < 256) {O : Oracles} (hO : O.digest = (seen κ gt gp).digest ∧ O.challenge = (seen κ gt gp).challenge ∧
  O.keyName = (seen κ gt gp).keyName ∧ O.keyMask = (seen κ gt gp).keyMask ∧ O.points = (seen κ gt gp).points ∧ O.decapsulate = κ.decapsulate)
  {sid : Digest} (hs : B.sid = digestBytes sid)
include hN hO hs
theorem named_head (i : Party p) (h : Head p) (len : (Head.bytes h).length < 2 ^ 62) :
    B.named O 14 (num i) (Head.bytes h) = digestBytes (gt (.hash (.head sid i h))) := by
  rw [Batch.named, hO.1, hs]
  exact seen_digest hN rfl trivial (by simp only [List.length_append, List.length_cons, length_digestBytes]; omega)
theorem gamma_head (i : Party p) {h : Bytes} {d : List Digest} (e : (d.map digestBytes).flatten = h.take (64 * B.listed.length))
    (len : d.length < 256) : B.gamma O (num i) h = gt (.coin (gt (.hash (.gamma sid i d)))) := by
  rw [Batch.gamma, Batch.named, hO.1, hO.2.1, hs, ← e, seen_digest (x := .gamma sid i d) (b := digestBytes sid ++ byte (num i) :: _) hN rfl len (by
    rw [List.length_append, List.length_cons, length_digestBytes, length_rows (n := 64) (by simp), List.length_map]; omega), seen_challenge hN]
/-- The key in a seal, as the typed process reads it. -/
def keyIn (gt : (x : In p (prims κ)) → x.Out) (spare : Bool) (seed : Bytes) (sid : Digest) (i l : Party p) (ct : Bytes) (c : Key) (name : Digest) :
    Option Key :=
  let k : Key := c - gt (.mask spare ((prims κ).opens seed ct) ct sid i l name)
  if gt (.kappa k sid i l) = name then some k else none
theorem unseal_eq (hκ : Sizes κ) (spare : Bool) (i l : Party p) (seed : Bytes) {sealed name : Bytes} (h₀ : seed.length = 64)
    (h₁ : sealed.length = sealBytes) (h₂ : name.length = 64) : B.unseal O spare (num i) (num l) seed sealed name =
      (keyIn gt spare seed sid i l (sealed.take kemBytes) (keyOf (cut sealed kemBytes 32)) (digestOf name)).map bytesOf := by
  have ct : (sealed.take kemBytes).length = kemBytes := by rw [List.length_take, h₁]; rfl
  obtain ⟨k, hk, lk⟩ := hκ.decap seed _ h₀ ct
  have opens : (prims κ).opens seed (sealed.take kemBytes) = keyOf k := by simp only [prims, Option.mem_def.1 hk, Option.getD_some]
  unfold Batch.unseal keyIn
  rw [hO.2.2.2.2.2, Option.mem_def.1 hk, opens]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hO.2.2.1, hO.2.2.2.1, hs]
  conv_lhs => rw [← bytes_key lk, ← bytes_digest h₂, ← bytes_key (length_cut (b := sealed) (i := kemBytes) (n := 32) h₁.ge)]
  rw [seen_mask hN _ _ _ _ _ _ ct, xor_bytes, seen_kappa hN]
  simp only [digestBytes_inj]
  split_ifs <;> rfl
theorem stream_eq {r : ℕ} (len : B.len = r + 16) (k : Key) (i l : Party p) :
    (B.stream O (bytesOf k) (num i) (num l)).length = r + 16 ∧
      embed (p := p) r (B.stream O (bytesOf k) (num i) (num l)) = Gyre.Keyed.spread r (gt (.stream k sid i l)) := by
  rw [Batch.stream, hO.2.2.2.2.1, hs, seen_points hN, len]
  refine ⟨by simp, funext fun t => ?_⟩
  have := t.isLt
  simp only [embed, Gyre.Keyed.spread]
  split_ifs <;> first | rfl | omega | (rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp)
/-- Under a key with the right name, the member receives the points that the typed process computes, if they give the sum. -/
theorem receive_eq (ok : p.Ok) {M : Members p} (hB : B.listed = Party.rising (Party.listed M)) (hf : B.f = p.f) (many : p.f + 2 ≤ #(Party.listed M))
    {r : ℕ} (len : B.len = r + 16) (hr : r ≤ p.rows) {i l : Party p} (hi : (M i).isSome) (ne : i ≠ l) {h b : Bytes} (fits : B.Fits O (num i) (num l) h b)
    {k : Key} (hk : gt (.kappa k sid i l) = digestOf (cut b sealBytes 64)) :
    let P : Rows p Fq := Gyre.Keyed.spread r (gt (.stream k sid i l)) + Gyre.Keyed.Typed.embed r (parcelIn κ B (num i) (num l) b).item
    ∃ v : List Fq, v.length = r + 16 ∧ embed r v = P ∧ B.receive O (num i) (num l) h b (bytesOf k) =
      if ∑ e, point l ^ e.val • Gyre.Keyed.Typed.coefficients M i (headOf (p := p) B h).sums e =
        Engine.total (gt (.coin (gt (.hash (.gamma sid i (headOf (p := p) B h).digests))))) P then some v else none := by
  intro P
  obtain ⟨f₁, f₂, f₃, -, f₅⟩ := fits
  obtain ⟨-, big, item⟩ := bytes_parcel (κ := κ) (i := num i) (l := num l) (fun e => ne (num_injective e)) f₃ f₅
  obtain ⟨s₁, s₂⟩ := stream_eq hN hO hs len k i l
  have card : B.listed.length < 256 := by rw [hB, length_rising]; exact (card_le_univ _).trans_lt (by simpa using hN)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 f₂
  have lu := (unpack_some hu).1
  rw [hf] at lu
  obtain ⟨v, hv, v₁, v₂⟩ : ∃ v, (if num l ∈ B.seeded (num i) then B.stream O (bytesOf k) (num i) (num l) else
      List.zipWith (· + ·) (B.stream O (bytesOf k) (num i) (num l)) ((unpack b parcelHead B.len).getD [])) = v ∧ v.length = r + 16 ∧
      embed r v = P := by
    refine ⟨_, rfl, ?_⟩
    simp only [P, parcelIn, typed_embed] at item ⊢
    split_ifs at item ⊢
    · exact ⟨s₁, by rw [s₂]; funext t; simp [embed]⟩
    · exact ⟨by rw [List.length_zipWith, s₁, item, len, min_self], by rw [embed_add r (by rw [s₁, item, len]), s₂]⟩
  refine ⟨v, v₁, v₂, ?_⟩
  unfold Batch.receive
  dsimp only
  rw [hv, gamma_head hN hO hs i (bytes_head hf f₁ f₂).1 (by simpa [headOf] using card), total_eq hr _ v₁, v₂, hu, Option.getD_some, hf,
    ← ofFn_sums u lu, show B.seeded (num i) = _ from seeded_readers hB hf hi many, show through _ _ (num l) 16 = _ from
      through_coefs (points_rising ok.1 _) (by rw [length_readers (by omega)]; simp) (length_readers (by omega)).le l, (values_coefficients ok.1 (by omega) _).2, hO.2.2.1, hs, seen_kappa hN, hk,
    bytes_digest (length_cut (by simp only [parcelHead, sealBytes] at *; omega))]
  simp only [true_and, List.ofFn_inj, headOf, ← hf, hu, Option.getD_some]
  exact if_congr eq_comm rfl rfl
end Values
end Gyre.Party.Bridge.Test
