import Refine.AllLive.Statement.Honest
import Refine.AllLive.Proof.All
import Refine.AllLive.Proof.Game.Deal
import AllLive.Proof.Facts.Pack
import Rime.Proof.Functions
/-! # The model's steps in an honest run, and the bytes that pass between them -/
noncomputable section
namespace AllLive.Tie
open Classical Finset Rust
open Common hiding fixed
open AllLive (Row Record Parcel Share Dealt Signer Committed Session Flagged rows H deal encapsulate firstPiece load
  commit reveal flag shift)
open Rime (B Key)
variable {φ : Fns} {O : Oracles} {r : Row}

/-! ## Bytes -/
theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → List α) (j : Fin n) : (List.ofFn f).getD j.val [] = f j := by
  simp [List.getD_eq_getElem?_getD]
theorem part_right (x y : Bytes) (a n : ℕ) : part (x ++ y) (x.length + a) n = part y a n := by rw [← part_drop, List.drop_left]
theorem parcelOf_parcelBytes (p : Parcel r φ.kem) : (parcelBytes p).length = parcelLen r ∧ parcelOf r (parcelBytes p) = p := by
  obtain ⟨ct, ⟨s, k⟩, tag⟩ := p
  have l1 : (bs ct).length = 1568 := List.length_ofFn
  have l2 : (bs s).length = 1408 := List.length_ofFn
  have l3 := each_length k
  have l4 : (bs tag).length = 32 := List.length_ofFn
  have e : parcelBytes (κ := φ) (ct, (s, k), tag) = bs ct ++ (bs s ++ (each k ++ bs tag)) := by
    simp only [parcelBytes, shareBytes, List.append_assoc]
  rw [e]
  generalize hb : bs ct ++ (bs s ++ (each k ++ bs tag)) = b
  have h1 : part b 0 1568 = ct := hb ▸ part_bs ct _
  have h2 : part b 1568 1408 = s := by
    have := part_right (bs ct) (bs s ++ (each k ++ bs tag)) 0 1408
    rwa [l1, part_bs, hb] at this
  have h3 (j : r.Party) : part b (2976 + 32 * j.val) 32 = k j := by
    rw [← hb, show 2976 + 32 * j.val = (bs ct).length + ((bs s).length + 32 * j.val) by omega, part_right, part_right, part_each]
  have h4 : part b (2976 + 32 * r.N) 32 = tag := by
    rw [← hb, show 2976 + 32 * r.N = (bs ct).length + ((bs s).length + ((each k).length + 0)) by omega, part_right, part_right,
      part_right, ← List.append_nil (bs tag), part_bs]
  refine ⟨by rw [← hb, List.length_append, List.length_append, List.length_append, l1, l2, l3, l4, parcelLen]; omega, ?_⟩
  rw [parcelOf, h1, h2, funext h3, h4]
theorem firstOff_none {n m : ℕ} {f : Fin n → Bytes} (h : ∀ j, (f j).length = m) : firstOff (List.ofFn f) m = none :=
  List.find?_eq_none.2 fun j hj k => of_decide_eq_true k (by
    rw [List.length_ofFn, List.mem_range] at hj
    exact (congrArg _ (getD_ofFn f ⟨j, hj⟩)).trans (h _))
theorem firstBad_none {ek : r.Party → B 1568} (h : φ.kem.Fit ek) : firstBad φ (List.ofFn fun i => bs (ek i)) = none := by
  refine List.find?_eq_none.2 fun j hj => ?_
  rw [List.length_ofFn, List.mem_range] at hj
  have e (m : ℕ) (hm : m < r.N) : (List.ofFn fun i => bs (ek i)).getD m [] = bs (ek ⟨m, hm⟩) := getD_ofFn _ ⟨m, hm⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_exists, not_and, Bool.not_eq_false, Bool.and_eq_true]
  refine ⟨⟨by rw [e j hj, List.length_ofFn], by rw [e j hj, fix_ofFn]; exact h.1 _⟩, fun m hm k => ?_⟩
  rw [e j hj, e m (hm.trans hj), bs_inj] at k
  exact absurd (congrArg Fin.val (h.2 k)) hm.ne
theorem committedDesk_eq (rec : Record r) (cms : r.Party → Dig) (w : r.Party → r.Wraps) :
    committedDesk φ O rec (List.ofFn fun i => commitBytes (cms i, w i)) =
      ⟨gidOf φ O rec, 1, cms, ∑ i, w i, List.replicate 64 0, 0, [], 0⟩ := by
  have e (i) : wrapsAt r (commitBytes (cms i, w i)) 64 = w i := by
    have := wrapsAt_wrapsBytes r (w i) (bs (cms i)) []
    rwa [List.append_nil, List.length_ofFn] at this
  simp only [committedDesk, getD_ofFn, e]
  simp only [commitBytes, part_bs]
theorem revealOf_revealBytes (cms : r.Party → Dig) (sum : r.Wraps) :
    (revealBytes cms sum).length = revealLen r ∧ revealOf r (revealBytes cms sum) = (cms, sum) := by
  have := wrapsAt_wrapsBytes r sum (each cms) []
  rw [List.append_nil, each_length] at this
  exact ⟨by rw [revealBytes, List.length_append, each_length, wrapsBytes_length, revealLen],
    Prod.ext (funext fun j => part_each cms _ j) this⟩
theorem seedsOf_seedsBytes (sds : r.Party → Seed) : seedsOf r (seedsBytes sds) = sds :=
  funext fun j => by rw [seedsOf, seedsBytes, ← List.append_nil (each sds), part_each]
theorem unpackAt_bitPack {w n : ℕ} (v : Vec n ℕ) (h : ∀ i, v i < 2 ^ w) (rest : Bytes) (i : Fin (n * 256)) :
    unpackAt (bitPack w v ++ rest) 0 w i.val = v i := by
  let f (p : ℕ) : ℕ := if h : p < n * 256 then v ⟨p, h⟩ else 0
  rw [show bitPack w v = packed w n f from congrArg _ (funext fun i => by simp only [f, dif_pos i.isLt]),
    unpackAt_packed w n f (fun p hp => by simp only [f, dif_pos hp]; exact h _) _ _ i.isLt]
  simp only [f, dif_pos i.isLt]
theorem responseOf_flatMap {α : Type} (z : α → Vec 5 Fq) : ∀ (l : List α) (m : ℕ) (hm : m < l.length) (i),
    responseOf (l.flatMap fun k => bitPack 23 fun i => (z k i).val) m i = (z l[m] i).val
  | a :: l, 0, _, i => unpackAt_bitPack (n := 5) _ (fun i => (ZMod.val_lt _).trans (by decide)) _ i
  | a :: l, m + 1, hm, i => by
    have := responseOf_flatMap z l m (by simpa using hm) i
    rw [responseOf] at this ⊢
    rw [show 3680 * (m + 1) = 3680 + 3680 * m by ring, ← unpackAt_drop, List.flatMap_cons, List.drop_left' (by rw [bitPack_length]), this]
    rfl
theorem findSome_range {α β : Type} (F : α → Option β) : ∀ (l : List α) (G : ℕ → α → Option β),
    (∀ m (hm : m < l.length), G m l[m] = F l[m]) → (List.range l.length).findSome? (fun m => l[m]?.bind (G m)) = l.findSome? F
  | [], _, _ => rfl
  | a :: l, G, h => by
    have := findSome_range F l (fun m => G (m + 1)) fun m hm => h (m + 1) (by simpa using hm)
    have h0 : G 0 a = F a := h 0 (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons, List.findSome?_cons, List.findSome?_map, ← this]
    simp only [List.getElem?_cons_zero, Option.bind_some, h0]
    rfl

/-! ## Steps -/
theorem firstPiece_passes {s : Dig} {i : r.Party} {x} : ∀ {l}, run (κ := φ) O (firstPiece (dealt φ r s) i l) = some x → r.Passes x
  | [], h => nomatch h
  | n :: l, h => by
    rw [run_firstPiece] at h
    split at h
    · next c => cases h; exact c
    · exact firstPiece_passes h
section Dealt
variable {s : Dig} {ek : r.Party → B 1568} {d : Dealt r φ.kem}
  (hd : run (κ := φ) O (deal (dealt φ r s) (encapsulate (dealt φ r s) ek) ek) = some d)
include hd
theorem dealt_keyed : tOf d.record = image (O.mat d.record.rho) (∑ i, d.x i) ∧ ∀ i j, d.keys i j = d.keys j i := by
  rw [run_deal] at hd
  split_ifs at hd
  cases hd
  refine ⟨?_, fun i j => by simp only [min_comm i j, max_comm i j]⟩
  simp only [tOf, headOf, headAt, piecesSum, scaleUp_high_add_low]
theorem load_dealt (hr : r ∈ rows) (i : r.Party) (dk : Dig)
    (kem : let c := run (κ := φ) O (encapsulate (dealt φ r s) ek i); φ.dec dk c.1 = c.2) :
    run (κ := φ) O (load d.record i dk (d.parcels i)) =
      some ⟨⟨gidOf φ O d.record, pkOf O d.record, tOf d.record⟩, i, d.x i, d.keys i⟩ := by
  rw [run_deal] at hd
  split_ifs at hd with c1 c2
  cases hd
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c2 i)
  have pass : r.Passes ((pieceOf φ O r s i).getD 0) := by rw [hx]; exact firstPiece_passes hx
  have kem : φ.dec dk (parcelsOf φ O s ek i).1 = (φ.enc (ek i) (dealtKey O s (.coins i))).2 := kem
  have back : shareIn O (φ.enc (ek i) (dealtKey O s (.coins i))).2 (parcelsOf φ O s ek i).2.1 =
      shareOf O s i ((pieceOf φ O r s i).getD 0) := Prod.ext (Rime.xor_xor ..) (funext fun _ => Rime.xor_xor ..)
  have u := AllLive.Proof.packs r _ (row_ok hr) pass
  rw [run_load]
  dsimp only
  rw [if_pos (by rfl), kem, if_pos (by rfl), back]
  simp only [shareOf, u, if_pos pass]
end Dealt
theorem commit_some {a : Signer r} {f : Seed} {c} (h : run (κ := φ) O (commit a f) = some c) :
    run (κ := φ) O (H (.commit a.g.gid a.i c.1.sd) : AllLive.Code r φ.kem Dig) = c.1.cm ∧ ∀ k,
      c.2 k = r.cell (image a.g.pk.A (c.1.y k)) + run (κ := φ) O (H (.commitPad a.g.gid a.i c.1.sd k) : AllLive.Code r φ.kem _) := by
  simp only [commit, run, value_bind, value_each, value_map, value_pure] at h
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, fun _ => rfl⟩
theorem masks_cancel (a : r.Party → Signer r) (hi : ∀ i, (a i).i = i) (hk : ∀ i j, (a i).keys j = (a j).keys i) (lb : Dig) (k : ℕ) :
    ∑ i, ∑ j, signedMask O (a i) lb k j = 0 := by
  rw [← Fintype.sum_prod_type']
  refine sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x _ h e => h ?_) (fun _ _ => mem_univ _) fun _ _ => rfl
  · obtain ⟨i, j⟩ := x
    simp only [signedMask, Prod.swap, hi, hk i j]
    rcases lt_trichotomy i j with c | c | c
    · rw [if_neg c.ne', if_pos c, if_neg c.ne, if_neg c.not_gt, add_neg_cancel]
    · rw [if_pos c.symm, if_pos c, add_zero]
    · rw [if_neg c.ne, if_neg c.not_gt, if_neg c.ne', if_pos c, neg_add_cancel]
  · rw [signedMask, if_pos (show x.2 = _ from (congrArg Prod.fst e).trans (hi _).symm)]
theorem sum_responses (y x : r.Party → Pair) (c : Fin 256 → ℤ) :
    ∑ i, modq ((y i).1 + scale c (x i).1) = modq (∑ i, y i + shift c (∑ i, x i)).1 := by
  rw [← modq_sum, sum_add_distrib, Prod.fst_add, Prod.fst_sum, shift, Prod.fst_sum, scale_sum]
end AllLive.Tie
