import Refine.ChainFields.Proof.First
import Refine.Chain.Proof.List
import Refine.Chain.Proof.Encoding
import Refine.Seed.Proof.Tree
/-! # Frames and parts in the specification -/
noncomputable section
namespace Refine.ChainFields
open Spec Classical
open Common (Bytes)

open Refine.Chain (Listed encodeList)
open _root_.Consensus (be)

/-- No encoding of a certificate within the bounds begins another one. -/
theorem first_eq {n : ℕ} {c : Cert} {b : Bytes} (h : c.Fits n) (hb : c.bytes <+: b) : first n b = some c := first_of h hb

theorem be_length : ∀ k n, (be k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [be, be_length k]
@[simp] theorem zeros_length (n : ℕ) : (zeros n).length = n := by simp [zeros]

theorem ones_eq : ∀ b : Bytes,
    ones b = ((List.range (8 * b.length)).filter fun i => (b.getD (i / 8) 0).val.testBit (i % 8)).length
  | [] => rfl
  | x :: b => by
    have ih := ones_eq b
    unfold ones at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, show 8 * (b.length + 1) = 8 + 8 * b.length by omega,
      List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
    refine congrArg₂ (· + ·) (congrArg List.length ?_) (congrArg List.length ?_)
    · refine List.filter_congr fun i hi => ?_
      have : i < 8 := List.mem_range.1 hi
      rw [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; rfl
    · refine List.filter_congr fun i _ => ?_
      simp only [Function.comp, show (8 + i) / 8 = i / 8 + 1 by omega, show (8 + i) % 8 = i % 8 by omega, List.getD_cons_succ]

theorem ones_bitmap {n : ℕ} {who : List ℕ} (h : who.Pairwise (· < ·)) (hn : ∀ i ∈ who, i < n) :
    ones (Refine.Chain.bitmap n who) = who.length := by
  rw [ones_eq, Refine.Chain.Coding.bitmap_length]
  congr 1
  refine Refine.Chain.Coding.ascending_eq (List.pairwise_lt_range.filter _) h fun i => ?_
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Refine.Chain.Coding.bitmap_getD who (by omega), Refine.Chain.Coding.word_testBit] at h2
    simpa [Nat.div_add_mod] using h2.2
  · intro hi
    have := hn i hi
    refine ⟨by omega, ?_⟩
    rw [Refine.Chain.Coding.bitmap_getD who (by omega), Refine.Chain.Coding.word_testBit]
    exact ⟨by omega, by simpa [Nat.div_add_mod] using hi⟩

theorem parties_append {k : Bytes} (h : 16 ≤ k.length) (r : Bytes) : parties (k ++ r) = parties k := by
  unfold parties Refine.Seed.setOf
  refine List.filterMap_congr fun i hi => ?_
  have : i < 128 := List.mem_range.1 hi
  have e : Rust.unbytes (k ++ r) = Rust.unbytes k ++ Rust.unbytes r := by simp [Rust.unbytes]
  rw [e, List.getD_append _ _ _ _ (by simp; omega)]

/-- The part of keys and a signature, with w bytes for the keys. -/
def partOf (w : ℕ) (x : Bytes × ℕ × Bytes) : Bytes := x.1 ++ zeros (w - x.1.length) ++ x.2.2
/-- Each of the keys is found where it begins, and fits. -/
def Cuts (n w : ℕ) : List Bytes → Prop
  | [] => True
  | k :: l => next n (k ++ l.flatten) = k.length ∧ k.length ≤ w ∧ Cuts n w l

theorem spread_eq {n w : ℕ} : ∀ (keys : List Bytes) (list : _root_.Consensus.Cert), keys.length = list.length →
    (∀ x ∈ list, x.2.length = 3309) → Cuts n w keys →
    spread (w + 3309) n list.length keys.flatten (list.flatMap (·.2)) = some ((keys.zip list).flatMap (partOf w))
  | [], [], _, _, _ => rfl
  | k :: keys, x :: list, hl, hs, ⟨h1, h2, h3⟩ => by
    have sx := hs x (by simp)
    rw [List.length_cons, spread, List.flatten_cons, h1, if_neg (by omega), List.drop_left, List.take_left, List.flatMap_cons,
      List.drop_left' sx, List.take_left' sx,
      spread_eq keys list (by simpa using hl) (fun y hy => hs y (by simp [hy])) h3]
    simp [partOf, show w + 3309 - k.length - 3309 = w - k.length by omega]

theorem partOf_length {w : ℕ} {k : Bytes} {x : ℕ × Bytes} (kw : k.length ≤ w) (sx : x.2.length = 3309) :
    (partOf w (k, x)).length = w + 3309 := by simp [partOf, sx]; omega

theorem parts_length {w : ℕ} : ∀ (keys : List Bytes) (list : _root_.Consensus.Cert), keys.length = list.length →
    (∀ x ∈ list, x.2.length = 3309) → (∀ k ∈ keys, k.length ≤ w) →
    ((keys.zip list).flatMap (partOf w)).length = list.length * (w + 3309)
  | [], [], _, _, _ => by simp
  | k :: keys, x :: list, hl, hs, hw => by
    rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, partOf_length (hw k (by simp)) (hs x (by simp)),
      parts_length keys list (by simpa using hl) (fun y hy => hs y (by simp [hy])) (fun y hy => hw y (by simp [hy])),
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem gather_eq {n w : ℕ} (seeded : Bool) : ∀ (keys : List Bytes) (list : _root_.Consensus.Cert), keys.length = list.length →
    (∀ x ∈ list, x.2.length = 3309) → (∀ k ∈ keys, k.length ≤ w) →
    (∀ k ∈ keys, (if seeded then kept n (k ++ zeros (w - k.length)) else []) = k) →
    gather (w + 3309) n seeded list.length ((keys.zip list).flatMap (partOf w)) = (keys.flatten, list.flatMap (·.2))
  | [], [], _, _, _, _ => rfl
  | k :: keys, x :: list, hl, hs, hw, hk => by
    have kw := hw k (by simp)
    have l1 : (k ++ zeros (w - k.length)).length = w := by simp; omega
    have l2 : (partOf w (k, x)).length = w + 3309 := partOf_length kw (hs x (by simp))
    rw [List.zip_cons_cons, List.flatMap_cons, List.length_cons, gather, List.drop_left' l2, List.take_left' l2,
      gather_eq seeded keys list (by simpa using hl) (fun y hy => hs y (by simp [hy])) (fun y hy => hw y (by simp [hy]))
        (fun y hy => hk y (by simp [hy])), Nat.add_sub_cancel, partOf, List.append_assoc (k ++ _), List.take_left' l1,
      List.drop_left' l1, hk k (by simp)]
    simp

theorem starts_step {n m : ℕ} {k : Bytes} (r : Bytes) (h : k.length = 16 * (m + 1)) :
    starts n (k ++ r) = (if Helped n (k ++ r) then 1 else 0) + starts n (k.drop 16 ++ r) := by
  have ne : k ++ r ≠ [] := fun e => by have := congrArg List.length e; rw [List.length_append, h] at this; simp at this
  rw [starts, if_neg ne, List.drop_append_of_le_length (by omega)]
theorem starts_le {n : ℕ} (r : Bytes) : ∀ (m : ℕ) (k : Bytes), k.length = 16 * m → starts n r ≤ starts n (k ++ r)
  | 0, k, h => by rw [List.length_eq_zero_iff.1 h]; rfl
  | m + 1, k, h => by
    have := starts_le (n := n) r m (k.drop 16) (by simp; omega)
    rw [starts_step r h]; omega
theorem starts_append {n m : ℕ} {k : Bytes} (r : Bytes) (h : k.length = 16 * (m + 1)) :
    (if Helped n (k ++ r) then 1 else 0) + starts n r ≤ starts n (k ++ r) := by
  have := starts_le (n := n) r m (k.drop 16) (by simp; omega)
  rw [starts_step r h]; omega

/-- Each long key is a start, so with no more starts than long keys no short key is one. -/
theorem shaped_cuts {n w : ℕ} (hw : long (faults n) ≤ w) : ∀ keys : List Bytes, (∀ k ∈ keys, Shaped n k) →
    keys.flatten.length = 32 * keys.length + keys.countP (32 < ·.length) * (long (faults n) - 32) ∧
    keys.countP (32 < ·.length) ≤ starts n keys.flatten ∧ (starts n keys.flatten ≤ keys.countP (32 < ·.length) → Cuts n w keys)
  | [], _ => ⟨by simp, by simp, fun _ => trivial⟩
  | k :: keys, h => by
    obtain ⟨i1, i2, i3⟩ := shaped_cuts hw keys fun y hy => h y (by simp [hy])
    have big : 48 ≤ long (faults n) := by unfold long; omega
    rw [List.flatten_cons, List.length_append, List.length_cons, i1]
    rcases h k (by simp) with h1 | ⟨h1, h2⟩
    · have := starts_append (n := n) (m := 1) keys.flatten h1
      rw [List.countP_cons_of_neg (by simp [h1])]
      refine ⟨by omega, by omega, fun z => ⟨?_, by omega, i3 (by omega)⟩⟩
      rw [next, if_neg fun q => by rw [if_pos q] at this; omega, List.length_append]; omega
    · have hh : Helped n (k ++ keys.flatten) := by
        unfold Helped at h2 ⊢
        rw [parties_append (by omega), List.length_append]
        exact ⟨by omega, h2.2⟩
      have := starts_append (n := n) (m := 2 * (faults n + 1)) keys.flatten (by rw [h1, long]; omega)
      rw [if_pos hh] at this
      rw [List.countP_cons_of_pos (by simp; omega), Nat.add_mul]
      exact ⟨by omega, by omega, fun z => ⟨by rw [next, if_pos hh, h1], by omega, i3 (by omega)⟩⟩

theorem plain_cuts {n w : ℕ} (hw : long (faults n) ≤ w) {keys : List Bytes} (h : ∀ k ∈ keys, Shaped n k)
    (hp : Plain n keys.length keys.flatten) : Cuts n w keys := by
  obtain ⟨h1, -, h3⟩ := shaped_cuts hw keys h
  have big : 48 ≤ long (faults n) := by unfold long; omega
  exact h3 (Nat.eq_of_mul_eq_mul_right (by omega : 0 < long (faults n) - 32) (by unfold Plain at hp; omega)).le

theorem kept_eq {n w : ℕ} {k : Bytes} (h : Shaped n k) (hz : 32 < k.length → ∃ x ∈ k.drop 32, x ≠ 0) :
    kept n (k ++ zeros (w - k.length)) = k := by
  have big : 48 ≤ long (faults n) := by unfold long; omega
  rcases h with h1 | ⟨h1, -⟩
  · have z : ¬∃ x ∈ (k ++ zeros (w - k.length)).drop 32, x ≠ 0 := by
      rw [List.drop_left' h1]; simp [zeros]
    simp only [kept, if_neg z]
    rw [if_pos (by simp; omega), List.take_left' h1]
  · obtain ⟨x, hx, h3⟩ := hz (by omega)
    have z : ∃ x ∈ (k ++ zeros (w - k.length)).drop 32, x ≠ 0 :=
      ⟨x, by rw [List.drop_append_of_le_length (by omega)]; exact List.mem_append_left _ hx, h3⟩
    simp only [kept, if_pos z]
    rw [if_pos (by simp; omega), List.take_left' h1]

theorem empty_cuts {n w : ℕ} : ∀ keys : List Bytes, (∀ k ∈ keys, k = []) → Cuts n w keys
  | [], _ => trivial
  | k :: keys, h => by
    obtain rfl := h k (by simp)
    have e : keys.flatten = [] := List.flatten_eq_nil_iff.2 fun y hy => h y (by simp [hy])
    have big : 48 ≤ long (faults n) := by unfold long; omega
    refine ⟨?_, by simp, empty_cuts keys fun y hy => h y (by simp [hy])⟩
    rw [e, next, if_neg (fun z => by have := z.1; simp at this; omega)]; rfl

theorem Cuts.le {n w : ℕ} : ∀ {keys : List Bytes}, Cuts n w keys → ∀ k ∈ keys, k.length ≤ w
  | [], _ => by simp
  | _ :: _, ⟨_, h2, h3⟩ => by simpa using ⟨h2, h3.le⟩

theorem cut_eq {n : ℕ} {c : Cert} (h : c.Fits n) {hd : Bytes} (hl : hd.length = head n) (rest : Bytes) :
    cut n (c.bytes ++ hd ++ rest) = some (c, hd, rest) := by
  rw [cut, first_eq h (by rw [List.append_assoc]; exact List.prefix_append _ _), Option.bind_some]
  simp only [List.append_assoc, List.drop_left]
  rw [if_pos (by simp [hl]), List.take_left' hl, List.drop_left' hl]

theorem undone : Undone := by
  intro size n view c l list keys hsize hc hl hk hf hv hs
  obtain ⟨hn, -, hp, hx, rfl⟩ := id hl
  generalize hw : size - 8 = w
  have sig : ∀ x ∈ list, x.2.length = 3309 := fun x h => (hx x h).2
  have cuts : (c.seed.isSome → Plain n keys.length c.fields) → Cuts n w keys := fun pl => by
    split at hs
    · rename_i z
      exact plain_cuts (by have := hs.1; omega) hs.2.2 (hf ▸ pl z)
    · exact empty_cuts keys hs
  have back : (∀ k ∈ keys, 32 < k.length → ∃ x ∈ k.drop 32, x ≠ 0) →
      ∀ k ∈ keys, (if c.seed.isSome then kept n (k ++ zeros (w - k.length)) else []) = k := fun hz k hk => by
    split at hs
    · rename_i z
      rw [if_pos z, kept_eq (hs.2.2 k hk) (hz k hk)]
    · rename_i z
      rw [if_neg z, hs k hk]
  generalize hh : be 2 n ++ Refine.Chain.bitmap n (list.map (·.1)) = hd
  have hdl : hd.length = head n := by rw [← hh, List.length_append, be_length, Refine.Chain.Coding.bitmap_length]; rfl
  have el : encodeList n list = hd ++ list.flatMap (·.2) := by rw [← hh]; rfl
  have bare : ({ c with fields := [] } : Cert).Fits n := ⟨hc.1, hc.2.1, hc.2.2.1, Nat.zero_le _⟩
  have one : ones (hd.drop 2) = list.length := by
    rw [← hh, List.drop_left' (be_length 2 n), ones_bitmap (List.pairwise_map.2 hp) (by simpa using fun a b h => (hx (a, b) h).1),
      List.length_map]
  have ex : ∃ c, Listed n list.length (hd ++ list.flatMap (·.2)) c := ⟨list, el ▸ hl⟩
  have who : signers n list.length (hd ++ list.flatMap (·.2)) = some (list.map (·.1)) := by
    rw [signers, dif_pos ex, Refine.Chain.listed_unique ex.choose_spec (el ▸ hl)]
  intro arranged
  have main : (c.seed.isSome → Plain n keys.length c.fields) →
      arranged = { c with fields := [] }.bytes ++ hd ++ (keys.zip list).flatMap (partOf w) ∧
      arrange (w + 3309) n (c.bytes ++ encodeList n list) = some arranged := fun pl => by
    have parts : ((keys.zip list).flatMap fun x => ((field size view x.1).getD []).drop 8 ++ x.2.2) =
        (keys.zip list).flatMap (partOf w) := by
      refine List.flatMap_congr fun x h => ?_
      have := (cuts pl).le x.1 (List.of_mem_zip h).1
      rw [field, if_pos (by omega), Option.getD_some, List.append_assoc (be 8 view), List.drop_left' (be_length 8 view), hw, partOf]
    have ar : arranged = { c with fields := [] }.bytes ++ hd ++ (keys.zip list).flatMap (partOf w) := by
      simp only [arranged, parts, el, List.take_left' hdl]
    refine ⟨ar, ?_⟩
    rw [ar, el, arrange, ← List.append_assoc, cut_eq hc hdl, Option.bind_some]
    simp only [one, who, Option.bind_some]
    rw [if_pos ⟨hv, fun z => by
        rw [if_pos z] at hs; exact ⟨by simpa [Function.comp_def] using hs.2.1, by rw [List.length_map, ← hk]; exact pl z⟩⟩,
      List.length_map, ← hf, spread_eq keys list hk sig (cuts pl)]
    rfl
  refine ⟨fun a ha => ?_, fun pl => ⟨(main pl).2, ?_, fun hz => ?_⟩⟩
  · refine Option.some.inj ((Option.mem_def.1 ha).symm.trans (main fun z => ?_).2)
    rw [el, arrange, ← List.append_assoc, cut_eq hc hdl, Option.bind_some] at ha
    simp only [one, who, Option.bind_some] at ha
    split at ha
    · rename_i q
      simpa [hk] using (q.2 z).2
    · cases ha
  · rw [(main pl).1, before, cut_eq bare hdl]; rfl
  · rw [(main pl).1, el, restore, cut_eq bare hdl, Option.bind_some]
    simp only [one]
    rw [if_pos (parts_length keys list hk sig (cuts pl).le), gather_eq _ keys list hk sig (cuts pl).le (back hz), hf]
    simp

end Refine.ChainFields
