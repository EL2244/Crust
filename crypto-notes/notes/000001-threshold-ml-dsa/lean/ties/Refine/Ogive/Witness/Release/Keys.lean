import Refine.Ogive.Witness.Release.Toy
import Refine.Ogive.Witness.Keys
/-! # A key with zero pieces on a given seed of the matrix -/
noncomputable section
namespace Refine.Ogive.Witness.Release
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000

variable (τ : Terms) (rho : Bytes) (B : Vector (Vector Fips204.Rq 5) 6)
def published : Bytes := (rho ++ ones (64 + (τ.parties.map τ.idsLen).sum)) ++ zeros (4416 * τ.blocks.length)
def data : Bytes :=
  (le 4 (described τ).length ++ described τ) ++ (ones 64 ++ (published τ rho ++ ones (τ.parties.map τ.certLen).sum))
def grp : Group := ⟨τ, ones 64, ones 64, rho, ones 64, τ.parties.map fun j => ones (τ.idsLen j), List.replicate τ.blocks.length 0, Fips204.toMat B⟩
structure Keyed : Prop extends Tame τ where
  (len : rho.length = 32) (expand : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used rho = some B)
variable {τ rho B}
theorem published_length (h : Keyed τ rho B) : (published τ rho).length = τ.publicLen := by
  simp [published, Terms.publicLen, h.len]; omega
theorem group_toy (h : Keyed τ rho B) : Description.group toy ⟨described τ, τ, keys τ⟩ (ones 64) (published τ rho) = .ok (grp τ rho B) := by
  have z (a : ℕ) (ha : a < τ.blocks.length) (p : ℕ) :
      unpackQ (part (published τ rho) ((published τ rho).length - 4416 * τ.blocks.length + 4416 * a) 4416) p = 0 := by
    have : (published τ rho).length - 4416 * τ.blocks.length = (rho ++ ones (64 + (τ.parties.map τ.idsLen).sum)).length := by
      simp [published]; omega
    rw [this, published, part_skip, show part (zeros (4416 * τ.blocks.length)) (4416 * a) 4416 = zeros 4416 by
      have : 4416 * a + 4416 ≤ 4416 * τ.blocks.length := by omega
      simp only [Fips204.part, zeros, List.drop_replicate, List.take_replicate]; congr 1; omega]
    exact field_zeros ..
  have r : (published τ rho).take 32 = rho := by rw [published, List.append_assoc, List.take_left' h.len]
  have mid (a n : ℕ) (hn : a + n ≤ 64 + (τ.parties.map τ.idsLen).sum) : part (published τ rho) (32 + a) n = ones n := by
    rw [published, part_head _ _ (by simp [h.len]; omega), ← h.len, part_skip, part_ones hn]
  unfold Description.group
  simp only [r]
  rw [need_pos fun a ha p _ => by rw [z a ha]; decide, ok_bind, matrix, h.expand]
  simp only [Option.map_some, must_some, ok_bind, pure_ok, grp, Description.did, keyName, HK_toy "description", HK_toy "group"]
  congr 2
  · exact mid 0 64 (by omega)
  · refine List.map_congr_left fun j hj => ?_
    have := before_le hj τ.idsLen
    rw [show 96 + before j τ.idsLen = 32 + (64 + before j τ.idsLen) by omega, mid _ _ (by omega)]
  · refine List.eq_replicate_iff.2 ⟨by rw [upTo, List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    funext p; exact (congrArg Nat.cast (z a (List.mem_range.1 ha) p.val)).trans Nat.cast_zero
theorem check_toy (h : Keyed τ rho B) : ∃ box, check toy (described τ) (data τ rho) = .ok (⟨described τ, τ, keys τ⟩, grp τ rho B, box) ∧
    ∀ j ∈ τ.parties, box j = ones (τ.secretLen j + 64) := by
  have lp : (published τ rho).length = τ.publicLen := published_length h
  generalize hh : le 4 (described τ).length ++ described τ = head
  have d : data τ rho = head ++ (ones 64 ++ (published τ rho ++ ones (τ.parties.map τ.certLen).sum)) := by rw [← hh]; rfl
  have v : part (data τ rho) head.length 64 = ones 64 := by
    rw [d, ← Nat.add_zero head.length, part_skip, part_head _ _ (by simp), part_all _ (by simp)]
  have p : part (data τ rho) (head.length + 64) τ.publicLen = published τ rho := by
    rw [d, part_skip]
    exact (part_skip (ones 64) _ 0 _).trans (by rw [part_head _ _ (by omega), part_all _ lp.symm])
  have c (a n : ℕ) (hn : a + n ≤ (τ.parties.map τ.certLen).sum) : part (data τ rho) (head.length + 64 + τ.publicLen + a) n = ones n := by
    rw [d, show head.length + 64 + τ.publicLen + a = head.length + ((ones 64).length + ((published τ rho).length + a)) by simp [lp]; omega,
      part_skip, part_skip, part_skip, part_ones hn]
  have le (j) (hj : j ∈ τ.parties) : before j τ.certLen + (τ.secretLen j + 64 + 4627) ≤ (τ.parties.map τ.certLen).sum := before_le hj τ.certLen
  refine ⟨fun j => part (data τ rho) (head.length + 64 + τ.publicLen + before j τ.certLen) (τ.secretLen j + 64), ?_,
    fun j hj => c _ _ (by have := le j hj; omega)⟩
  unfold check
  simp only [h.read, ok_bind, hh]
  rw [need_pos (d ▸ List.prefix_append _ _), ok_bind, need_pos (by rw [d]; simp [lp]; omega), ok_bind, v, p,
    need_pos fun j hj => ⟨by
      have := le j hj
      rw [Nat.add_assoc _ (before j τ.certLen), c _ _ (by omega), ones_length], rfl⟩, ok_bind, group_toy h, ok_bind, pure_ok]
theorem piece_toy (h : τ.row.vp1 = 0) (s sid U) : piece toy τ s sid U = some 0 := by
  rw [piece, if_pos h]; exact Rime.Live.bounded_zero
theorem recover_toy [ogive.Ext] (h : Keyed τ rho B) {i : ℕ} (hi : i ∈ τ.parties) :
    ∃ s, recover toy (seed i) (described τ) (data τ rho) = .ok s ∧ s.g = grp τ rho B ∧ s.i = i := by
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
  have o : openBox toy (seed i) (grp τ rho B).gid i (ones (τ.secretLen i + 64)) = .ok (zeros (τ.secretLen i)) := by
    unfold openBox
    simp only [HK_toy "mac", HK_toy "box", ones_length, Nat.add_sub_cancel]
    rw [need_pos (by simp [ones]), ok_bind, show (ones (τ.secretLen i + 64)).take (τ.secretLen i) = ones (τ.secretLen i) by simp [ones], xor_ones]; rfl
  refine ⟨⟨grp τ rho B, i, (grp τ rho B).keyIn toy i (zeros (τ.secretLen i)), (grp τ rho B).seedIn i (zeros (τ.secretLen i)), fun _ => 0⟩, ?_, rfl, rfl⟩
  · unfold recover Description.partyOf
    simp only [e, ok_bind, k]
    rw [need_pos (show _ ∈ keys τ from List.mem_map_of_mem hi), ok_bind, pure_ok, ok_bind, x, hb i hi, o, ok_bind, load]
    simp only [piece_toy (τ := (grp τ rho B).τ) h.stock]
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
        rw [seedId, H_toy _ "piece/key", Group.seedId, show (grp τ rho B).ids = τ.parties.map fun j => ones (τ.idsLen j) from rfl, party_at (h.fit.dealer U b), part_ones]
        · simp [ones]
        · rw [Terms.idsLen, if_pos (show τ.form = .three from f)]; exact (by show 64 * (τ.dealt (dealer U)).idxOf U + 64 ≤ _; omega)
      · intro l hl
        have hl' := Terms.mem_parties.1 hl
        have hn : l ≤ τ.N := hl'.2
        rw [keyId, F_toy _ _ _ (by decide) (by decide), Group.keyId, show (grp τ rho B).ids = τ.parties.map fun j => ones (τ.idsLen j) from rfl,
          party_at (τ := τ) (j := min i l) (Terms.mem_parties.2 (by omega)),
          part_ones]
        rw [Terms.idsLen, if_neg (show ¬ τ.form = .three from f)]; omega

end Refine.Ogive.Witness.Release
