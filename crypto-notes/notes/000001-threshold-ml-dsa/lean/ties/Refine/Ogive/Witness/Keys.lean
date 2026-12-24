import Refine.Ogive.Witness.Toy
import Refine.Ogive.Witness.Matrix
import Refine.Ogive.Statement.Keys
import Refine.Ogive.Proof.Sets.Math
import Rime.Witness.Stock.Zero
import Rime.Witness.Live.Check
import Common.Tools.Ring
/-! # A key with zero pieces, from which each party recovers -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (part)
set_option maxRecDepth 100000

theorem need_pos {p : Prop} {w : Why} (h : p) : need p w = .ok () := if_pos h
@[simp] theorem ok_bind {α β : Type} (a : α) (f : α → Step β) : (Except.ok a : Step α) >>= f = f a := rfl
@[simp] theorem pure_ok {α : Type} (a : α) : (pure a : Step α) = .ok a := rfl
@[simp] theorem must_some {α : Type} (w : Why) (a : α) : must w (some a) = .ok a := rfl
theorem field_zeros (n a w : ℕ) : field (zeros n) a w = 0 := Finset.sum_eq_zero fun e _ => by
  have : (zeros n).getD ((a + e) / 8) 0 = 0 := by simp [zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  rw [bitAt, this]; simp
theorem part_skip {α : Type} (a b : List α) (i n : ℕ) : part (a ++ b) (a.length + i) n = part b i n := by
  simp [Fips204.part, List.drop_append]
theorem part_head {α : Type} (a b : List α) {i n : ℕ} (h : i + n ≤ a.length) : part (a ++ b) i n = part a i n := by
  simp only [Fips204.part]; rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem part_all {α : Type} (a : List α) {n : ℕ} (h : n = a.length) : part a 0 n = a := by simp [Fips204.part, h]
theorem before_le {τ : Terms} {j : ℕ} (h : j ∈ τ.parties) (f : ℕ → ℕ) : before j f + f j ≤ (τ.parties.map f).sum := by
  rw [Terms.mem_parties] at h
  have e : τ.parties = List.range' 1 (j - 1) ++ j :: List.range' (j + 1) (τ.N - j) := by
    have := List.range'_append_1 (s := 1) (m := j - 1) (n := τ.N - j + 1)
    rw [show 1 + (j - 1) = j by omega, List.range'_succ, show j - 1 + (τ.N - j + 1) = τ.N by omega] at this
    exact this.symm
  rw [e, before]; simp
theorem party_at {τ : Terms} {j : ℕ} (h : j ∈ τ.parties) (f : ℕ → Bytes) : (τ.parties.map f)[j - 1]! = f j := by
  rw [Terms.mem_parties] at h
  have l : j - 1 < (τ.parties.map f).length := by simp [Terms.parties]; omega
  rw [getElem!_pos (τ.parties.map f) (j - 1) l]; simp only [Terms.parties, List.getElem_map, List.getElem_range']; congr 1; omega

variable (τ : Terms)
def seed (i : ℕ) : Bytes := List.replicate 32 (.ofNat 256 i)
def keys : List Bytes := τ.parties.map fun i => List.replicate 2592 (.ofNat 256 i)
def described : Bytes := [3, τ.form.byte, τ.row.number, τ.T, τ.N, 0].flatMap (le 1) ++ le 2 τ.team ++ (keys τ).flatten
def published : Bytes := ones (96 + (τ.parties.map τ.idsLen).sum) ++ zeros (4416 * τ.blocks.length)
def data : Bytes :=
  (le 4 (described τ).length ++ described τ) ++ (ones 64 ++ (published τ ++ ones (τ.parties.map τ.certLen).sum))
def grp : Group := ⟨τ, ones 64, ones 64, ones 32, ones 64, τ.parties.map fun j => ones (τ.idsLen j),
  List.replicate τ.blocks.length 0, Fips204.toMat ones_expand.choose⟩
/-- The terms fit, pieces are stock, the zero share passes, and the description decodes. -/
structure Tame : Prop where
  (fit : τ.Fit) (stock : τ.row.vp1 = 0) (read : readDescription (described τ) = .ok ⟨described τ, τ, keys τ⟩)
  zero : if τ.form = .three then τ.row.Passes 0 else Rime.keyCheck τ.row.nb τ.row.nom τ.row.tilt τ.row.off 0

variable {τ}
theorem group_toy : Description.group toy ⟨described τ, τ, keys τ⟩ (ones 64) (published τ) = .ok (grp τ) := by
  have z (a : ℕ) (ha : a < τ.blocks.length) (p : ℕ) :
      unpackQ (part (published τ) ((published τ).length - 4416 * τ.blocks.length + 4416 * a) 4416) p = 0 := by
    have : (published τ).length - 4416 * τ.blocks.length = (ones (96 + (τ.parties.map τ.idsLen).sum)).length := by simp [published]
    rw [this, published, part_skip, show part (zeros (4416 * τ.blocks.length)) (4416 * a) 4416 = zeros 4416 by
      have : 4416 * a + 4416 ≤ 4416 * τ.blocks.length := by omega
      simp only [Fips204.part, zeros, List.drop_replicate, List.take_replicate]; congr 1; omega]
    exact field_zeros ..
  have r : (published τ).take 32 = ones 32 := by
    rw [published, List.take_append_of_le_length (by simp; omega)]; simp only [ones, List.take_replicate]; congr 1; omega
  unfold Description.group
  simp only [r]
  rw [need_pos fun a ha p _ => by rw [z a ha]; decide, ok_bind, matrix, show ones 32 = List.replicate 32 255 from rfl,
    ones_expand.choose_spec]
  simp only [Option.map_some, must_some, ok_bind, pure_ok, grp, Description.did, keyName, HK_toy "description", HK_toy "group"]
  congr 2
  · rw [published, part_head _ _ (by simp), part_ones (by omega)]
  · refine List.map_congr_left fun j hj => ?_
    have := before_le hj τ.idsLen
    rw [published, part_head _ _ (by simp; omega), part_ones (by omega)]
  · refine List.eq_replicate_iff.2 ⟨by rw [upTo, List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    funext p; exact (congrArg Nat.cast (z a (List.mem_range.1 ha) p.val)).trans Nat.cast_zero
theorem check_toy (h : Tame τ) : ∃ box, check toy (described τ) (data τ) = .ok (⟨described τ, τ, keys τ⟩, grp τ, box) ∧
    ∀ j ∈ τ.parties, box j = ones (τ.secretLen j + 64) := by
  have lp : (published τ).length = τ.publicLen := by simp [published, Terms.publicLen]; omega
  generalize hh : le 4 (described τ).length ++ described τ = head
  have d : data τ = head ++ (ones 64 ++ (published τ ++ ones (τ.parties.map τ.certLen).sum)) := by rw [← hh]; rfl
  have v : part (data τ) head.length 64 = ones 64 := by
    rw [d, ← Nat.add_zero head.length, part_skip, part_head _ _ (by simp), part_all _ (by simp)]
  have p : part (data τ) (head.length + 64) τ.publicLen = published τ := by
    rw [d, part_skip]
    exact (part_skip (ones 64) _ 0 _).trans (by rw [part_head _ _ (by omega), part_all _ lp.symm])
  have c (a n : ℕ) (hn : a + n ≤ (τ.parties.map τ.certLen).sum) : part (data τ) (head.length + 64 + τ.publicLen + a) n = ones n := by
    rw [d, show head.length + 64 + τ.publicLen + a = head.length + ((ones 64).length + ((published τ).length + a)) by simp [lp]; omega,
      part_skip, part_skip, part_skip, part_ones hn]
  have le (j) (hj : j ∈ τ.parties) : before j τ.certLen + (τ.secretLen j + 64 + 4627) ≤ (τ.parties.map τ.certLen).sum := before_le hj τ.certLen
  refine ⟨fun j => part (data τ) (head.length + 64 + τ.publicLen + before j τ.certLen) (τ.secretLen j + 64), ?_,
    fun j hj => c _ _ (by have := le j hj; omega)⟩
  unfold check
  simp only [h.read, ok_bind, hh]
  rw [need_pos (d ▸ List.prefix_append _ _), ok_bind, need_pos (by rw [d]; simp [lp]; omega), ok_bind, v, p,
    need_pos fun j hj => ⟨by
      have := le j hj
      rw [Nat.add_assoc _ (before j τ.certLen), c _ _ (by omega), ones_length], rfl⟩, ok_bind, group_toy, ok_bind, pure_ok]
theorem piece_toy (h : τ.row.vp1 = 0) (s sid U) : piece toy τ s sid U = some 0 := by
  rw [piece, if_pos h]; exact Rime.Live.bounded_zero
theorem recover_toy [ogive.Ext] (h : Tame τ) {i : ℕ} (hi : i ∈ τ.parties) :
    ∃ s, recover toy (seed i) (described τ) (data τ) = .ok s ∧ s.g = grp τ ∧ s.i = i := by
  obtain ⟨box, e, hb⟩ := check_toy h
  have hN := h.fit.N
  have hi' := Terms.mem_parties.1 hi
  have k : identityKey toy (seed i) = .ok (List.replicate 2592 (.ofNat 256 i)) := by
    unfold identityKey
    rw [need_pos fun z => ?_, ok_bind, need_pos (by rfl), ok_bind, identitySeed, seed, HK_identity]
    · exact congrArg _ (List.ofFn_const ..)
    · have := congrArg (fun b : Bytes => (b.getD 0 0).val) z
      simp [seed, zeros] at this; omega
  have inj (a b : ℕ) (ha : a ∈ τ.parties) (hb : b ∈ τ.parties)
      (z : List.replicate 2592 (Fin.ofNat 256 a) = List.replicate 2592 (Fin.ofNat 256 b)) : a = b := by
    have := congrArg (fun b : Bytes => (b.getD 0 0).val) z
    rw [Terms.mem_parties] at ha hb
    simp at this; omega
  have x : (keys τ).idxOf (List.replicate 2592 (.ofNat 256 i)) + 1 = i := by
    have l : i - 1 < (keys τ).length := by simp [keys, Terms.parties]; omega
    have g := party_at hi fun i => List.replicate 2592 (.ofNat 256 i)
    erw [getElem!_pos (keys τ) (i - 1) l] at g
    have n : (keys τ).Nodup := (List.nodup_map_iff_inj_on (List.nodup_range' 1)).2 fun a ha b hb => inj a b ha hb
    rw [← g]; erw [List.Nodup.idxOf_getElem n]; omega
  have o : openBox toy (seed i) (grp τ).gid i (ones (τ.secretLen i + 64)) = .ok (zeros (τ.secretLen i)) := by
    unfold openBox
    simp only [HK_toy "mac", HK_toy "box", ones_length, Nat.add_sub_cancel]
    rw [need_pos (by simp [ones]), ok_bind, show (ones (τ.secretLen i + 64)).take (τ.secretLen i) = ones (τ.secretLen i) by simp [ones], xor_ones]; rfl
  refine ⟨⟨grp τ, i, (grp τ).keyIn toy i (zeros (τ.secretLen i)), (grp τ).seedIn i (zeros (τ.secretLen i)), fun _ => 0⟩, ?_, rfl, rfl⟩
  · unfold recover Description.partyOf
    simp only [e, ok_bind, k]
    rw [need_pos (show _ ∈ keys τ from List.mem_map_of_mem hi), ok_bind, pure_ok, ok_bind, x, hb i hi, o, ok_bind, load]
    simp only [piece_toy (τ := (grp τ).τ) h.stock]
    rw [need_pos ?_, ok_bind, need_pos ?_, ok_bind, need_pos ?_, ok_bind, pure_ok]
    · rfl
    · have z := h.zero
      unfold Signer.Checked
      simp only [Signer.triple, Signer.scaled, Option.getD_some]
      split <;> rename_i f
      · rw [if_pos (show τ.form = .three from f)] at z; intro S m _ _ _ _; simpa [grp] using z
      · rw [if_neg (show ¬ τ.form = .three from f)] at z; rwa [show Rime.scaled 0 = 0 by ext i <;> simp [Rime.scaled]]
    · refine fun U hU => ⟨0, rfl, ?_⟩
      have : τ.blocks.idxOf U < τ.blocks.length := List.idxOf_lt_length_of_mem (List.mem_of_mem_filter hU)
      rw [Common.image_zero]; simp [grp, this]
    · split <;> rename_i f
      · intro U hU
        have b : U ∈ τ.blocks := List.mem_of_mem_filter hU
        have m : U ∈ τ.dealt (dealer U) := List.mem_filter.2 ⟨b, by simp⟩
        have := List.idxOf_lt_length_of_mem m
        rw [seedId, H_toy _ "piece/key", Group.seedId, show (grp τ).ids = τ.parties.map fun j => ones (τ.idsLen j) from rfl, party_at (h.fit.dealer U b), part_ones]
        · simp [ones]
        · rw [Terms.idsLen, if_pos (show τ.form = .three from f)]; exact (by show 64 * (τ.dealt (dealer U)).idxOf U + 64 ≤ _; omega)
      · intro l hl
        have hl' := Terms.mem_parties.1 hl
        have hn : l ≤ τ.N := hl'.2
        rw [keyId, F_toy _ _ _ (by decide) (by decide), Group.keyId, show (grp τ).ids = τ.parties.map fun j => ones (τ.idsLen j) from rfl,
          party_at (τ := τ) (j := min i l) (Terms.mem_parties.2 (by omega)),
          part_ones]
        rw [Terms.idsLen, if_neg (show ¬ τ.form = .three from f)]; omega

/-! ## Two sets of terms -/
def row₁ : Row := .ofThree 1 3 0 0 1296 20000 0 3 6 2 781 1303
def row₁₃ : Row := .ofPairs 13 0 0 2228 21372 0 6652 18950 32 32711544669 5
def three : Terms := ⟨.three, row₁, 2, 3, 0⟩
def pairs : Terms := ⟨.pairs, row₁₃, 3, 4, 3⟩
theorem members_eq (S : ℕ) : members S = (List.range' 1 16).filter fun i => S.testBit (i - 1) :=
  List.filter_congr fun i hi => by 
    rw [List.mem_range'_1] at hi; simp [has, hi.1, show i ≤ 16 by omega]
theorem three_fit : three.Fit := ⟨by decide, by rw [if_pos (by rfl)]; decide⟩
theorem pairs_fit : pairs.Fit := ⟨by decide, by
  rw [if_neg (by decide)]; simp only [size, members_eq, Within, has]; decide⟩
theorem reads (hf : τ.Fit) (h : num (described τ) 0 1 = 3 ∧ [Form.three, .pairs, .slots][num (described τ) 1 1]? = some τ.form ∧
    Row.find (num (described τ) 2 1) = some τ.row ∧ num (described τ) 3 1 = τ.T ∧ num (described τ) 4 1 = τ.N ∧
    num (described τ) 5 1 = 0 ∧ num (described τ) 6 2 = τ.team ∧ (described τ).length = 8 + 2592 * τ.N ∧ (keys τ).Nodup ∧
    (upTo τ.N fun j => part (described τ) (8 + 2592 * j) 2592) = keys τ) :
    readDescription (described τ) = .ok ⟨described τ, τ, keys τ⟩ := by
  obtain ⟨a, b, c, d, e, f, g, l, n, k⟩ := h
  unfold readDescription
  simp only [a, b, c, d, e, f, g, k, Nat.add_zero, must_some, ok_bind]
  rw [need_pos ⟨by omega, trivial⟩, ok_bind, need_pos ⟨hf, l, n⟩]; rfl
theorem passes_zero : row₁.Passes 0 := by
  have z {n : ℕ} (d) : selfProduct (0 : Vec n ℤ) d = 0 := by simp [selfProduct, Rime.times]
  simp only [Row.Passes, Prod.fst_zero, Prod.snd_zero, z]
  simp [row₁, Row.ofThree]
theorem three_tame : Tame three := ⟨three_fit, rfl, reads three_fit (by decide +kernel), by
  rw [if_pos (by rfl)]; exact passes_zero⟩
theorem pairs_tame : Tame pairs := ⟨pairs_fit, rfl, reads pairs_fit (by decide +kernel), by
  rw [if_neg (by decide)]; exact Rime.Live.check_zero _ _ _ _ (by decide)⟩
end Refine.Ogive.Witness
