import Refine.Rime.Proof.Wire
import Refine.Rime.Statement.Coordinator
/-! # Entries, replies and messages of key generation, read from bytes

A string has the lengths of a reply exactly if it encodes one, and then its parts are the entries and private messages. -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Finset Common Rime.Encoding Rust
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
attribute [-simp] above_length

/-! ## Parts of given lengths -/
def cuts : List ℕ → Bytes → List Bytes
  | [], _ => []
  | n :: l, b => b.take n :: cuts l (b.drop n)
theorem cuts_flatten : ∀ L : List Bytes, cuts (L.map List.length) L.flatten = L
  | [] => rfl
  | x :: L => by simp [cuts, cuts_flatten L]
theorem cuts_lengths : ∀ (l : List ℕ) (b : Bytes), l.sum ≤ b.length → (cuts l b).map List.length = l
  | [], _, _ => rfl
  | n :: l, b, h => by
    rw [List.sum_cons] at h
    simp only [cuts, List.map_cons, List.length_take]
    rw [cuts_lengths l _ (by simp; omega), min_eq_left (by omega)]
theorem flatten_cuts : ∀ (l : List ℕ) (b : Bytes), l.sum = b.length → (cuts l b).flatten = b
  | [], b, h => (List.eq_nil_of_length_eq_zero h.symm).symm
  | n :: l, b, h => by
    rw [List.sum_cons] at h
    rw [cuts, List.flatten_cons, flatten_cuts l _ (by simp; omega), List.take_append_drop]
theorem cuts_concat : ∀ (l : List ℕ) (n : ℕ) (b : Bytes), cuts (l ++ [n]) b = cuts l b ++ [(b.drop l.sum).take n]
  | [], _, _ => by simp [cuts]
  | m :: l, n, b => by simp [cuts, cuts_concat l n, List.drop_drop]
/-- Bytes of these lengths are the parts of some values, if each length belongs to a value. -/
theorem exists_parts {ι α : Type} (P : ι → α → Prop) (len : ι → ℕ) (f : ι → α → Bytes) [Inhabited α] [DecidableEq ι]
    (h : ∀ j b, b.length = len j → ∃ x, P j x ∧ f j x = b) : ∀ (l : List ι) (_ : l.Nodup) (b : Bytes), (l.map len).sum ≤ b.length →
    ∃ x : ι → α, (∀ j ∈ l, P j (x j)) ∧ l.flatMap (fun j => f j (x j)) = b.take (l.map len).sum
  | [], _, b, _ => ⟨default, by simp, by simp⟩
  | j :: l, hn, b, hb => by
    rw [List.map_cons, List.sum_cons] at hb
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨x, h1, h2⟩ := exists_parts P len f h l hn (b.drop (len j)) (by simp; omega)
    obtain ⟨y, h3, h4⟩ := h j (b.take (len j)) (by simp; omega)
    have e : ∀ k ∈ l, Function.update x j y k = x k := fun k hk => Function.update_of_ne (by rintro rfl; exact hj hk) ..
    refine ⟨Function.update x j y, fun k hk => ?_, ?_⟩
    · rcases List.mem_cons.1 hk with rfl | hk
      · simpa using h3
      · rw [e k hk]; exact h1 k hk
    · rw [List.flatMap_cons, Function.update_self, h4, List.flatMap_congr fun k hk => by rw [e k hk], h2, List.map_cons,
        List.sum_cons, List.take_add]

/-! ## Lengths -/
def idsLen (j : Party (G φ κ)) : ℕ := 64 * ((above j).length + 1)
def entryLen (k : ℕ) (j : Party (G φ κ)) : ℕ :=
  if k = 1 then 96 + 64 * (above j).length else if k = 2 then 1600
  else if k = 3 then 64 * (above j).length + idsLen j + 64 * min (dealtBy j).length 1 + 4416 * (dealtBy j).length
  else 48 * min (dealtBy j).length 1
def sigLen (k : ℕ) : ℕ := if k = 2 then 4627 else 0
def listedLen (k : ℕ) (j : Party (G φ κ)) : ℕ := entryLen k j + sigLen k
/-- The entries of round k hold no locks. -/
def Bare (k : ℕ) : Prop := k = 1 ∨ k = 2 ∨ k = 3 ∨ Form.bound = false
def gateLen (k : ℕ) (j : Party (G φ κ)) : ℕ := if Bare k then 0 else 48 * min j.val ρ.t
/-- The length of an entry with its signature and its locks. -/
def wireLen (k : ℕ) (j : Party (G φ κ)) : ℕ := listedLen k j + gateLen k j
theorem wireLen_eq {k : ℕ} (h : Bare k) : wireLen (φ := φ) (κ := κ) k = listedLen k := funext fun _ => by simp [wireLen, gateLen, h]
def parcelLen (i j : Party (G φ κ)) : ℕ := 1568 + 32 * (sent i j).length
def roundNo : Entry (G φ κ) → ℕ | .one _ => 1 | .two _ => 2 | .three _ => 3 | .four _ => 4
abbrev eb (e : Entry (G φ κ)) : Bytes := entryBytes (wire φ κ) e

theorem listed_iff {j : Party (G φ κ)} {ids : List Dig} {vs : Option (B 2592)} :
    Listed j ids vs ↔ ids.length = (above j).length ∧ vs = none := by
  cases vs <;> simp [Listed]
theorem min_one {α : Type} (l : List α) : min l.length 1 = if l = [] then 0 else 1 := by cases l <;> simp
theorem entry_length {j : Party (G φ κ)} : ∀ {e : Entry (G φ κ)}, Shaped j e → (eb e).length = entryLen (roundNo e) j
  | .one e, h => by
    simp only [Shaped] at h
    simp only [entryBytes, List.length_append, length_B, digs_length, h, entryLen, roundNo, if_true]
  | .two e, _ => by simp [entryBytes, entryLen, roundNo]
  | .three e, ⟨h1, h2, h3⟩ => by
    obtain ⟨h2, h4⟩ := listed_iff.1 h2
    simp only [entryBytes, idsBytes, List.length_append, length_B, digs_length, h1, h2, h4, entryLen, roundNo, idsLen, min_one]
    rcases hi : e.images with _ | x <;> rw [hi] at h3 <;> split_ifs at h3 with hl <;>
      simp_all [flatMap_wide_length, -List.length_flatMap] <;> omega
  | .four op, h => by
    simp only [Shaped] at h
    cases op <;> simp_all [entryBytes, entryLen, roundNo, min_one]
theorem parcel_length {x : Parcel (G φ κ)} {i j : Party (G φ κ)} (h : x.2.length = (sent i j).length) :
    (parcelBytes x).length = parcelLen i j := by simp only [parcelBytes, List.length_append, length_B, flat_length, h, parcelLen]

/-! ## Readers -/
def readOne (b : Bytes) : FirstEntry := ⟨fix 32 b, fix 64 (b.drop 32), chunks 64 (b.drop 96)⟩
def readTwo (b : Bytes) : SecondEntry (G φ κ) := ⟨fix 1568 b, fix 32 (b.drop 1568)⟩
def readThree (j : Party (G φ κ)) (b : Bytes) : ThirdEntry (G φ κ) :=
  let a := (above j).length; let z := b.drop (64 * a + idsLen j)
  ⟨chunks 64 (b.take (64 * a)), fix 64 (b.drop (64 * a)), chunks 64 ((b.drop (64 * a + 64)).take (64 * a)), none,
    if dealtBy j = [] then none else some (fix 64 z, (List.range (dealtBy j).length).map fun k => (streamOf z).wide (64 + 4416 * k))⟩
def readFour (j : Party (G φ κ)) (b : Bytes) : Option Seed := if dealtBy j = [] then none else some (fix 48 b)
def readParcel (b : Bytes) : Parcel (G φ κ) := (fix 1568 b, chunks 32 (b.drop 1568))

theorem wides_write (y : Bytes) (l : List Wide) :
    ((List.range l.length).map fun k => (streamOf (y ++ l.flatMap wide)).wide (y.length + 4416 * k)) = l := by
  induction l generalizing y with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons, ← List.append_assoc]
    congr 1
    · exact wide_streamOf x y _
    · refine Eq.trans (List.map_congr_left fun k _ => ?_) (ih (y ++ wide x))
      simp only [Function.comp, List.length_append, wide_length]; congr 1; omega
theorem write_wides (z : Bytes) (a m : ℕ) (h : a + 4416 * m ≤ z.length) :
    ((List.range m).map fun k => (streamOf z).wide (a + 4416 * k)).flatMap wide = (z.drop a).take (4416 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih (by omega), mul_add, mul_one, List.take_add]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [wide_read z (a + 4416 * m) (by rw [add_assoc, ← mul_add_one]; exact h), List.drop_drop]

theorem readOne_eb (e : FirstEntry) : readOne (eb (φ := φ) (κ := κ) (.one e)) = e := by
  have h1 : (e.nonce.bytes ++ e.coin.bytes ++ digs e.deals).drop 32 = e.coin.bytes ++ digs e.deals := by
    rw [List.append_assoc, List.drop_left' (by simp)]
  have h2 : (e.nonce.bytes ++ e.coin.bytes ++ digs e.deals).drop 96 = digs e.deals := List.drop_left' (by simp)
  simp only [readOne, entryBytes, h1, h2]
  rw [List.append_assoc, fix_append, fix_append, digs, chunks_flatMap (by norm_num)]
theorem readTwo_eb (e : SecondEntry (G φ κ)) : readTwo (eb (.two e)) = e := by
  have h : (B.bytes (n := 1568) e.ek ++ e.coin.bytes).drop 1568 = e.coin.bytes := List.drop_left' (by simp)
  simp only [readTwo, entryBytes, h, fix_append, fix_B]
theorem readThree_eb {j : Party (G φ κ)} {e : ThirdEntry (G φ κ)} (h : Shaped j (.three e)) : readThree j (eb (.three e)) = e := by
  obtain ⟨h1, h0, h3⟩ := h
  obtain ⟨h2, h4⟩ := listed_iff.1 h0
  clear h0
  obtain ⟨tags, kid, ids, vs, img⟩ := e
  dsimp only at h1 h2 h3 h4
  subst h4
  have ht : (digs tags).length = 64 * (above j).length := by rw [digs_length, h1]
  have hi : (digs ids).length = 64 * (above j).length := by rw [digs_length, h2]
  simp only [readThree, entryBytes, idsBytes, Option.elim, List.append_nil, List.append_assoc]
  rw [List.take_left' ht, List.drop_left' ht, fix_append, ← List.drop_drop, List.drop_left' ht, List.drop_left' (by simp),
    List.take_left' hi, show 64 * (above j).length + idsLen j = 64 * (above j).length + (64 + 64 * (above j).length) by
      unfold idsLen; ring, ← List.drop_drop, List.drop_left' ht, ← List.drop_drop, List.drop_left' (by simp), List.drop_left' hi,
    digs, digs, chunks_flatMap (by norm_num), chunks_flatMap (by norm_num)]
  simp only [ThirdEntry.mk.injEq, true_and]
  rcases img with _ | ⟨di, l⟩ <;> split_ifs at h3 ⊢ with hl <;> simp at h3 ⊢
  have := wides_write di.bytes l
  rw [length_B] at this
  rw [← h3, this]
theorem readFour_eb {j : Party (G φ κ)} {op : Option Seed} (h : Shaped j (.four op)) : readFour j (eb (φ := φ) (κ := κ) (.four op)) = op := by
  simp only [Shaped] at h
  cases op <;> simp_all [readFour, entryBytes]
section
variable {j : Party (G φ κ)} {b : Bytes}
theorem eb_readOne (h : b.length = entryLen 1 j) : Shaped j (.one (readOne b)) ∧ eb (φ := φ) (κ := κ) (.one (readOne b)) = b := by
  have hb : b.length = 96 + 64 * (above j).length := by simpa [entryLen] using h
  have hl : (b.drop 96).length = 64 * (above j).length := by simp; omega
  refine ⟨by simp only [Shaped, readOne, chunks_length, hl]; simp, ?_⟩
  simp only [entryBytes, readOne, digs]
  rw [bytes_fix b (by omega), bytes_fix _ (by simp; omega), flatMap_chunks _ hl, ← List.take_add, List.take_append_drop]
theorem eb_readTwo (h : b.length = 1600) : eb (φ := φ) (κ := κ) (.two (readTwo b)) = b := by
  simp only [entryBytes, readTwo]
  rw [bytes_fix b (by omega), bytes_fix_self _ (by simp; omega), List.take_append_drop]
theorem eb_readThree (h : b.length = entryLen 3 j) : Shaped j (.three (readThree j b)) ∧ eb (.three (readThree j b)) = b := by
  simp only [entryLen, idsLen, min_one] at h
  norm_num at h
  have h1 : (b.take (64 * (above j).length)).length = 64 * (above j).length := by simp; omega
  have h2 : ((b.drop (64 * (above j).length + 64)).take (64 * (above j).length)).length = 64 * (above j).length := by simp; omega
  refine ⟨⟨?_, listed_iff.2 ⟨?_, rfl⟩, ?_⟩, ?_⟩
  · simp only [readThree, chunks_length, h1]; simp
  · simp only [readThree, chunks_length, h2]; simp
  · simp only [readThree]; split_ifs <;> simp
  simp only [entryBytes, readThree, idsBytes, digs, Option.elim, List.append_nil]
  rw [flatMap_chunks _ h1, flatMap_chunks _ h2, bytes_fix _ (by simp; omega), ← List.drop_drop, ← List.take_add, ← List.take_add,
    show 64 * (above j).length + idsLen j = 64 * (above j).length + (64 + 64 * (above j).length) by unfold idsLen; ring]
  split_ifs with hl
  · simp only [hl, if_true, List.length_nil] at h; simp only [List.append_nil]; exact List.take_of_length_le (by omega)
  · simp only [hl, if_false] at h; dsimp only
    rw [bytes_fix _ (by simp; omega), write_wides _ _ _ (by simp; omega), ← List.take_add,
      List.take_of_length_le (l := b.drop _) (by simp; omega), List.take_append_drop]
theorem eb_readFour (h : b.length = entryLen 4 j) : Shaped j (.four (readFour j b)) ∧ eb (φ := φ) (κ := κ) (.four (readFour j b)) = b := by
  by_cases hl : dealtBy j = [] <;> simp [entryLen, min_one, hl] at h <;> simp [Shaped, entryBytes, readFour, hl, h, bytes_fix_self]
theorem parcel_read {i : Party (G φ κ)} (h : b.length = parcelLen i j) :
    (readParcel (φ := φ) (κ := κ) b).2.length = (sent i j).length ∧ parcelBytes (readParcel (φ := φ) (κ := κ) b) = b := by
  have hl : (b.drop 1568).length = 32 * (sent i j).length := by simp [parcelLen] at h ⊢; omega
  refine ⟨by simp only [readParcel, chunks_length, hl]; simp, ?_⟩
  simp only [parcelBytes, readParcel, flat]
  rw [bytes_fix b (by unfold parcelLen at h; omega), flatMap_chunks _ hl, List.take_append_drop]
theorem signed_read (h : b.length = 6227) : signedBytes (φ := φ) (κ := κ) (readTwo (b.take 1600), fix 4627 (b.drop 1600)) = b := by
  show eb _ ++ B.bytes _ = b
  rw [eb_readTwo (by simp; omega), bytes_fix_self _ (by simp; omega), List.take_append_drop]
end
theorem one_inj {e e' : FirstEntry} (h : eb (φ := φ) (κ := κ) (.one e) = eb (φ := φ) (κ := κ) (.one e')) : e = e' := by
  rw [← readOne_eb (φ := φ) (κ := κ) e, h, readOne_eb]
theorem signed_inj {e e' : SecondEntry (G φ κ) × B 4627} (h : signedBytes e = signedBytes e') : e = e' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  exact Prod.ext (by rw [← readTwo_eb e.1]; exact (congrArg readTwo h1).trans (readTwo_eb _)) (inj_B.1 h2)
theorem three_inj {j : Party (G φ κ)} {e e' : ThirdEntry (G φ κ)} (s : Shaped j (.three e)) (s' : Shaped j (.three e'))
    (h : eb (.three e) = eb (.three e')) : e = e' := by rw [← readThree_eb s, h, readThree_eb s']
theorem four_inj {j : Party (G φ κ)} {e e' : Option Seed} (s : Shaped j (.four e)) (s' : Shaped j (.four e'))
    (h : eb (φ := φ) (κ := κ) (.four e) = eb (φ := φ) (κ := κ) (.four e')) : e = e' := by rw [← readFour_eb s, h, readFour_eb s']

/-! ## Replies -/
/-- The entry of party j in a reply, with its signature. -/
def Reply.listed : Reply (G φ κ) → Party (G φ κ) → Bytes
  | .one e, j => eb (φ := φ) (κ := κ) (.one (e j)) | .two e, j => signedBytes (e j) | .three e _, j => eb (.three (e j))
  | .four e, j => eb (φ := φ) (κ := κ) (.four (e j))
def Reply.parcels (i : Party (G φ κ)) : Reply (G φ κ) → List Bytes
  | .three _ x => (below i).map fun j => parcelBytes (x j) | _ => []
def replyLens (i : Party (G φ κ)) (k : ℕ) : List ℕ :=
  (parties _).map (listedLen (φ := φ) (κ := κ) k) ++ (if k = 3 then below i else []).map (parcelLen · i)
def replyWire (i : Party (G φ κ)) (k : ℕ) : List ℕ :=
  (parties _).map (wireLen (φ := φ) (κ := κ) k) ++ (if k = 3 then below i else []).map (parcelLen · i)
theorem replyWire_eq (i : Party (G φ κ)) {k : ℕ} (h : Bare k) : replyWire i k = replyLens i k := by rw [replyWire, wireLen_eq h]; rfl
theorem parties_nodup {G : Setting} : (parties G).Nodup := List.nodup_finRange _
theorem below_nodup {G : Setting} (i : Party G) : (below i).Nodup := (List.nodup_finRange _).filter _
theorem above_nodup {G : Setting} (i : Party G) : (above i).Nodup := (List.nodup_finRange _).filter _
theorem reply_flatten (i : Party (G φ κ)) (y : Reply (G φ κ)) :
    replyBytes i y = ((parties _).map (Reply.listed y) ++ Reply.parcels i y).flatten := by
  cases y <;> simp only [replyBytes, Reply.parcels, List.flatten_append, List.flatten_nil, List.append_nil, List.flatMap_def] <;> rfl
theorem signed_length (e : SecondEntry (G φ κ) × B 4627) : (signedBytes e).length = 6227 := by
  simp [signedBytes, entryBytes]
theorem listed_length {i : Party (G φ κ)} {k : ℕ} {y : Reply (G φ κ)} (h : Fits i k y) (j : Party (G φ κ)) :
    (Reply.listed y j).length = listedLen k j := by
  cases y with
  | one e => obtain ⟨rfl, h⟩ := h; exact entry_length (h j)
  | two e => obtain rfl : k = 2 := h; exact (signed_length (e j)).trans (by simp [listedLen, sigLen, entryLen])
  | three e x => obtain ⟨rfl, h, -⟩ := h; exact entry_length (h j)
  | four e => obtain ⟨rfl, h⟩ := h; exact entry_length (h j)
theorem reply_lengths {i : Party (G φ κ)} {k : ℕ} {y : Reply (G φ κ)} (h : Fits i k y) :
    ((parties _).map (Reply.listed y) ++ Reply.parcels i y).map List.length = replyLens i k := by
  rw [replyLens, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun j _ => listed_length h j) ?_
  cases y with
  | one e => obtain ⟨rfl, -⟩ := h; rfl
  | two e => obtain rfl : k = 2 := h; rfl
  | three e x =>
    obtain ⟨rfl, -, h⟩ := h
    rw [Reply.parcels, List.map_map, if_pos rfl]
    refine List.map_congr_left fun j hj => ?_
    rw [Function.comp, parcel_length (h j hj)]
  | four e => obtain ⟨rfl, -⟩ := h; rfl
/-- The parts of a reply. -/
theorem IsReply.cuts {i : Party (G φ κ)} {a b y} (h : IsReply i a b y) : (replyLens i (roundOf a)).sum = b.length ∧
    cuts (replyLens i (roundOf a)) b = (parties _).map (Reply.listed y) ++ Reply.parcels i y := by
  rw [← h.2, reply_flatten, ← reply_lengths h.1, cuts_flatten, List.length_flatten]; exact ⟨rfl, rfl⟩
instance : Inhabited FirstEntry := ⟨⟨0, 0, []⟩⟩
instance : Inhabited (SecondEntry (G φ κ)) := ⟨⟨(0 : B 1568), 0⟩⟩
instance : Inhabited (ThirdEntry (G φ κ)) := ⟨⟨[], 0, [], none, none⟩⟩
instance : Inhabited (Parcel (G φ κ)) := ⟨((0 : B 1568), [])⟩
/-- Bytes with the lengths of a reply encode one. -/
theorem exists_reply (i : Party (G φ κ)) (a : Run (G φ κ)) (b : Bytes) (h : (replyLens i (roundOf a)).sum = b.length) :
    ∃ y, IsReply i a b y := by
  cases a <;> simp only [roundOf, replyLens] at h
  · norm_num at h
    obtain ⟨e, h1, h2⟩ := exists_parts (fun (j : Party (G φ κ)) e => Shaped j (.one e)) (listedLen 1)
      (fun _ e => eb (φ := φ) (κ := κ) (.one e)) (fun j b hb => ⟨_, eb_readOne hb⟩) _ parties_nodup b h.le
    exact ⟨.one e, ⟨rfl, fun j => h1 j (mem_parties j)⟩, by rw [replyBytes, h2, h, List.take_length]⟩
  · norm_num at h
    obtain ⟨e, -, h2⟩ := exists_parts (fun (_ : Party (G φ κ)) (_ : SecondEntry (G φ κ) × B 4627) => True) (listedLen 2)
      (fun _ e => signedBytes e) (fun j b hb => ⟨_, trivial, signed_read hb⟩) _ parties_nodup b h.le
    exact ⟨.two e, rfl, by rw [replyBytes, h2, h, List.take_length]⟩
  · rw [if_pos trivial, List.sum_append] at h
    obtain ⟨e, h1, h2⟩ := exists_parts (fun (j : Party (G φ κ)) e => Shaped j (.three e)) (listedLen 3)
      (fun _ e => eb (.three e)) (fun j b hb => ⟨_, eb_readThree hb⟩) _ parties_nodup b (by omega)
    obtain ⟨x, h3, h4⟩ := exists_parts (fun (j : Party (G φ κ)) (x : Parcel (G φ κ)) => x.2.length = (sent j i).length)
      (parcelLen · i) (fun _ x => parcelBytes x) (fun j b hb => ⟨_, parcel_read hb⟩) _ (below_nodup i)
      (b.drop ((parties _).map (listedLen (φ := φ) (κ := κ) 3)).sum) (by simp; omega)
    exact ⟨.three e x, ⟨rfl, fun j => h1 j (mem_parties j), h3⟩, by
      rw [replyBytes, h2, h4, ← List.take_add, h, List.take_length]⟩
  · norm_num at h
    obtain ⟨e, h1, h2⟩ := exists_parts (fun (j : Party (G φ κ)) e => Shaped j (.four e)) (listedLen 4)
      (fun _ e => eb (φ := φ) (κ := κ) (.four e)) (fun j b hb => ⟨_, eb_readFour hb⟩) _ parties_nodup b h.le
    exact ⟨.four e, ⟨rfl, fun j => h1 j (mem_parties j)⟩, by rw [replyBytes, h2, h, List.take_length]⟩

/-! ## Messages to the coordinator -/
def Board.round : Board φ κ → ℕ | .one => 1 | .two .. => 2 | .three .. => 3 | .four .. => 4 | .five .. => 5
def messageLens (k : ℕ) (j : Party (G φ κ)) : List ℕ := listedLen k j :: (if k = 3 then above j else []).map (parcelLen j)
def messageWire (k : ℕ) (j : Party (G φ κ)) : List ℕ := wireLen k j :: (if k = 3 then above j else []).map (parcelLen j)
theorem messageWire_eq {k : ℕ} (h : Bare k) : messageWire (φ := φ) (κ := κ) k = messageLens k := funext fun _ => by
  rw [messageWire, wireLen_eq h]; rfl
def Heard.listed (y : Heard φ κ) (j : Party (G φ κ)) : Bytes := Reply.listed (y.reply j) j
def Heard.parcels (j : Party (G φ κ)) : Heard φ κ → List Bytes
  | .three _ x => (above j).map fun l => parcelBytes (x j l) | _ => []
theorem Board.Takes.cuts {t : Board φ κ} {j y b} (h : t.Takes j y b) : (messageLens t.round j).sum = b.length ∧
    cuts (messageLens t.round j) b = y.listed j :: y.parcels j := by
  have key : (y.listed j :: y.parcels j).map List.length = messageLens t.round j ∧ (y.listed j :: y.parcels j).flatten = b := by
    cases t <;> cases y <;> simp only [Board.Takes] at h
    · exact ⟨congrArg (· :: []) (entry_length h.1), by rw [← h.2]; exact List.append_nil _⟩
    · refine ⟨congrArg (· :: []) ((signed_length _).trans ?_), by rw [← h]; exact List.append_nil _⟩
      simp [listedLen, sigLen, entryLen, Board.round]
    · rename_i e x
      refine ⟨congrArg₂ (· :: ·) (entry_length h.1) ?_, ?_⟩
      · rw [Heard.parcels, List.map_map, if_pos (show Board.round _ = 3 from rfl)]
        refine List.map_congr_left fun l hl => ?_
        rw [Function.comp, parcel_length (h.2.1 l hl)]
      · rw [← h.2.2, List.flatten_cons, Heard.parcels, Heard.message, messageBytes, List.flatMap_def, List.map_map]; rfl
    · exact ⟨congrArg (· :: []) (entry_length h.1), by rw [← h.2]; exact List.append_nil _⟩
  rw [← key.1, ← key.2, cuts_flatten, List.length_flatten]; exact ⟨rfl, rfl⟩
theorem exists_takes (t : Board φ κ) (ht : t.round ≤ 4) (j : Party (G φ κ)) (b : Bytes) (h : (messageLens t.round j).sum = b.length) :
    ∃ y, t.Takes j y b := by
  cases t <;> simp only [Board.round, messageLens] at h ht
  · norm_num at h
    exact ⟨.one fun _ => readOne b, eb_readOne h.symm⟩
  · norm_num [listedLen, sigLen, entryLen] at h
    exact ⟨.two fun _ => (readTwo (b.take 1600), fix 4627 (b.drop 1600)), signed_read (by omega)⟩
  · rw [if_pos trivial, List.sum_cons] at h
    obtain ⟨x, h3, h4⟩ := exists_parts (fun (l : Party (G φ κ)) (x : Parcel (G φ κ)) => x.2.length = (sent j l).length)
      (parcelLen j) (fun _ x => parcelBytes x) (fun l b hb => ⟨_, parcel_read hb⟩) _ (above_nodup j) (b.drop (listedLen 3 j))
      (by simp; omega)
    obtain ⟨h1, h2⟩ := eb_readThree (j := j) (b := b.take (listedLen 3 j)) (by rw [List.length_take, min_eq_left (by omega)]; rfl)
    refine ⟨.three (fun _ => readThree j (b.take (listedLen 3 j))) fun _ => x, h1, h3, ?_⟩
    rw [Heard.message, messageBytes, List.flatMap_map]
    exact (congrArg₂ (· ++ ·) h2 h4).trans (by rw [← List.take_add, h, List.take_length])
  · norm_num at h
    exact ⟨.four fun _ => readFour j b, eb_readFour h.symm⟩
  · omega
end Rime.Tie
