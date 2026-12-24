import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import Refine.MoulinMajorityFull.Witness.Top.Spec
/-! # The objects of the witness for a packed batch

These are the values that Witness.Top.Packed writes down: a setup of five parties, its kit, host keys, a committee, a
stored share of party 3 and a packed task. The task has four attempts, two slots and three signers, on all five
parties. Parties are numbered from 0 and have the points 1 to 5. The signers are the three least parties, so party 3
is a helper. The key, the share and the pair keys of the stored share are zero: it reads as a stored share, and no key
generation is shown to leave these values. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common

/-- Five parties on one committee with threshold 3, of which party 0 is corrupt, with the caps of big. -/
def five : Setup := ⟨5, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 20, 2 ^ 60, {0}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
/-- The stand-in kem2 on five. Each party is its own host, and ciphertexts to honest hosts are capped at 2^20. -/
def kitP : Kit five := ⟨kem2, id, 2 ^ 20⟩
/-- The source does not fail, the disk tells truly whether a name is free, and a write stores nothing. A start writes
nothing. -/
def calmP : Fault := ⟨false, false, false, false⟩

/-- Party 3, the helper that starts the batch. -/
def jP : Party five := ⟨3, by decide⟩
/-- The seed of party j's host key: the byte j + 2, and then zeros. -/
def seedP (j : Party five) : Dig := fun i => if i.val = 0 then .ofNat _ (j.val + 2) else 0
/-- The public host key of party j. -/
def pkP (j : Party five) : Bytes := (kitP.K.gen (seedP j)).1
/-- A hedge of 64 zero bytes. -/
def hedgeP : Bytes := List.replicate 64 0
/-- The first three bytes of the committee: its threshold, its number of parties, and 65 plus the id of its parameter set. -/
def hdrP : Bytes := [five.threshold 0, (five.members 0).card, Up.most (five.params 0) + 65].map (.ofNat 256)
/-- The committee as bytes: the first three bytes, 1,568 bytes of value 1 as the corrupt party's key, the four honest host
keys, and a label and title of 96 zero bytes. -/
def committeeP : Bytes := hdrP ++ (List.replicate 1568 1 ++ (pkP ⟨1, by decide⟩ ++ (pkP ⟨2, by decide⟩ ++
  (pkP ⟨3, by decide⟩ ++ (pkP ⟨4, by decide⟩ ++ List.replicate 96 0)))))
/-- The name of the stored share, 64 bytes of value 7. -/
def nameP : Bytes := List.replicate 64 7
/-- The stored share of party 3, at the point 4, in the form that a key generation stores. Its ρ, t, share and pair keys
are zero. -/
def shareP : Saved := ⟨nameP, committeeP, 4, 0, 0, [], 0, List.replicate (64 * 5) 0⟩
/-- The task of a packed batch with four attempts, two slots and three signers. It lists all five parties of the committee
with the hash y, the stored share nameP, and the key with the hash key. -/
def askedP (y key : Bytes) : Asked := ⟨4, 4, y, [1, 2, 3, 4, 5], some nameP, none, some key, some (2, 3)⟩
/-- That task as bytes, with the hashes of committeeP and of the zero key at the tables X. -/
def ddP (X : Tables) : Bytes := encode (askedP (X.hashed "cohort" [committeeP]) (X.keyHash 0 0)).parts

theorem five_on (ρ : ℕ) : five.members ρ = if ρ = 0 then univ else ∅ := by
  by_cases h : ρ = 0
  · subst h; ext j; simp [Setup.members, five]
  · rw [if_neg h]; exact eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm

theorem five_ok : five.Ok := by
  refine ⟨fun j => ⟨by simp [five], by simp only [five]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    have : a.val < b.val := hab
    show a.val + 1 < b.val + 1
    omega
  · rw [five_on]
    split_ifs
    · simp [Setup.f, five]; decide
    · simp
  · rw [five_on]
    split_ifs
    · exact .inr ⟨by simp [five], by rw [card_univ, Fintype.card_fin]; show 3 ≤ 5; norm_num, by simp [five]⟩
    · exact .inl rfl

theorem kitP_ok : kitP.Ok := by
  refine ⟨five_ok, fun j => ?_, fun _ => rfl, fun _ m => ?_⟩
  swap
  · show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    rw [List.length_append, List.length_ofFn, List.length_replicate]
  show j.val + 1 ≤ #(five.members 0)
  rw [five_on, if_pos rfl, card_univ, Fintype.card_fin]
  exact j.isLt

theorem block_at (n : ℕ) (tail : Bytes) : ∀ (bs : List Bytes) (p : ℕ), (∀ b ∈ bs, b.length = n) → (hp : p < bs.length) →
    ((bs.flatten ++ tail).drop (n * p)).take n = bs[p]
  | [], p, _, hp => absurd hp (by simp)
  | b :: bs, 0, h, _ => by
    rw [List.flatten_cons, Nat.mul_zero, List.drop_zero, List.append_assoc, List.getElem_cons_zero]
    exact List.take_left' (h b List.mem_cons_self)
  | b :: bs, p + 1, h, hp => by
    rw [List.flatten_cons, List.append_assoc, List.getElem_cons_succ, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
      List.drop_left' (h b List.mem_cons_self)]
    exact block_at n tail bs p (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) (Nat.lt_of_succ_lt_succ hp)

def keysP : List Bytes := [List.replicate 1568 1, pkP ⟨1, by decide⟩, pkP ⟨2, by decide⟩, pkP ⟨3, by decide⟩, pkP ⟨4, by decide⟩]

theorem pkP_eq (j : Party five) : pkP j = List.ofFn (seedP j) ++ List.replicate 1504 0 := rfl
theorem pkP_length (j : Party five) : (pkP j).length = 1568 := by
  rw [pkP_eq, List.length_append, List.length_ofFn, List.length_replicate]
theorem pkP_head (j : Party five) : (pkP j).head? = some (seedP j 0) := by
  rw [pkP_eq, List.head?_append, List.head?_eq_getElem?, List.getElem?_ofFn]; rfl

theorem committeeP_eq : committeeP = hdrP ++ (keysP.flatten ++ List.replicate 96 0) := by
  rw [keysP]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, -List.reduceReplicate]
  rfl

theorem hdrP_length : hdrP.length = 3 := rfl

theorem keysP_length : ∀ b ∈ keysP, b.length = 1568 := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact List.length_replicate
  rcases List.mem_cons.1 hb with rfl | hb
  · exact pkP_length _
  rcases List.mem_cons.1 hb with rfl | hb
  · exact pkP_length _
  rcases List.mem_cons.1 hb with rfl | hb
  · exact pkP_length _
  rcases List.mem_cons.1 hb with rfl | hb
  · exact pkP_length _
  exact absurd hb List.not_mem_nil

theorem hostAt_P (p : ℕ) (hp : p < 5) : hostAt committeeP p = keysP[p]'hp := by
  unfold hostAt
  rw [committeeP_eq, ← List.drop_drop, List.drop_left' hdrP_length]
  exact block_at 1568 _ keysP p keysP_length hp

theorem keysP_nodup : keysP.Nodup := by
  apply List.Nodup.of_map List.head?
  rw [keysP, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.head?_replicate,
    pkP_head, pkP_head, pkP_head, pkP_head]
  decide

theorem range_hostAt : (List.range 5).map (hostAt committeeP) = keysP := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range]; rfl)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range]
  exact hostAt_P i (by rwa [List.length_map, List.length_range] at h1)

theorem five_card : (five.members 0).card = 5 := by rw [five_on, if_pos rfl, card_univ, Fintype.card_fin]; rfl

theorem committeeP_length : committeeP.length = 3 + 1568 * 5 + 96 := by
  rw [committeeP]
  simp only [List.length_append, List.length_replicate, pkP_length, hdrP_length, -List.reduceReplicate]

theorem laid_committeeP : Laid five 0 committeeP := by
  refine ⟨?_, ?_, ?_⟩
  · rw [committeeP_eq]; exact List.take_left' hdrP_length
  · rw [five_card, committeeP_length]
  · rw [five_card]
    show ((List.range 5).map (hostAt committeeP)).Nodup
    rw [range_hostAt]; exact keysP_nodup

theorem committeeP_getD (n : ℕ) (hn : n < 3) : committeeP.getD n 0 = hdrP.getD n 0 := by
  rw [committeeP_eq, List.getD_append _ _ _ _ (by rw [hdrP_length]; exact hn)]

theorem committeeT_P : committeeThreshold committeeP = 3 := by unfold committeeThreshold; rw [committeeP_getD 0 (by decide)]; rfl
theorem committeeN_P : committeeSize committeeP = 5 := by unfold committeeSize; rw [committeeP_getD 1 (by decide)]; rfl
theorem committeeClass_P : committeeClass committeeP = 32 := by unfold committeeClass; rw [committeeP_getD 2 (by decide)]; rfl

theorem committeeFits_P : CommitteeFits committeeP where
  three := by rw [committeeT_P]
  le := by rw [committeeT_P, committeeN_P]; decide
  most := by rw [committeeN_P]; decide
  cls := committeeClass_P
  length := by rw [committeeN_P, committeeP_length]
  apart := by rw [committeeN_P, range_hostAt]; exact keysP_nodup

theorem recP_fits : shareP.Fits where
  called := List.length_replicate
  committee := committeeFits_P
  party := by show 1 ≤ 4 ∧ 4 ≤ committeeSize committeeP; rw [committeeN_P]; decide
  origin := .inl rfl
  keys := by show (List.replicate (64 * 5) (0 : Fin 256)).length = 64 * committeeSize committeeP; rw [List.length_replicate, committeeN_P]

theorem recP_clear : shareP.clear = shareP := by
  have hs : cut (2944, 1280) (0 : Vals) = 0 := by funext i; simp [cut]
  have hk : (List.replicate (64 * 5) (0 : Fin 256)).take (64 * (4 - 1)) ++ List.replicate 64 0 ++
      (List.replicate (64 * 5) (0 : Fin 256)).drop (64 * 4) = List.replicate (64 * 5) 0 := by
    rw [List.take_replicate, List.drop_replicate, List.replicate_append_replicate, List.replicate_append_replicate]
    rfl
  show Saved.mk nameP committeeP 4 0 0 [] (cut (2944, 1280) 0) ((List.replicate (64 * 5) (0 : Fin 256)).take (64 * (4 - 1)) ++
    List.replicate 64 0 ++ (List.replicate (64 * 5) (0 : Fin 256)).drop (64 * 4)) = shareP
  rw [hs, hk]
  rfl

theorem askedP_fits (y key : Bytes) (hy : y.length = 64) (hk : key.length = 64) : (askedP y key).Fits := by
  exact {
    committee := hy
    parties := by show Rising [1, 2, 3, 4, 5]; exact ⟨by decide, by decide, by decide⟩
    long := by
      intro x hx
      simp only [askedP, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [nameP]
      · exact hk
    kind := .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))
    pack := by simp [askedP] }

theorem hashed_length (X : Tables) (s : String) (parts : List Bytes) : (X.hashed s parts).length = 64 := by
  simp [Tables.hashed]

theorem askedP_fits' (X : Tables) : (askedP (X.hashed "cohort" [committeeP]) (X.keyHash 0 0)).Fits :=
  askedP_fits _ _ (hashed_length _ _ _) (hashed_length _ _ _)

theorem taskIn_ddP (X : Tables) : taskIn (ddP X) = some (askedP (X.hashed "cohort" [committeeP]) (X.keyHash 0 0)) :=
  taskIn_eq_some.2 ⟨askedP_fits' X, rfl⟩

theorem decodeParts_ddP (X : Tables) : decodeParts (ddP X) = some (askedP (X.hashed "cohort" [committeeP]) (X.keyHash 0 0)).parts :=
  Asked.decode (askedP_fits' X)
end Refine.MoulinMajorityFull.TopWitness
