import Refine.Ogive.Witness.Call.Toy
import Refine.Ogive.Witness.Keys
import Refine.Ogive.Proof.Circuit.WiresBase
/-! # A key of two pairs whose second block has the piece zero -/
noncomputable section
namespace Refine.Ogive.Witness.Call
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000

theorem field_pack (w : ℕ) (v : List ℕ) {p : ℕ} (hp : p < v.length) (h : v[p] < 2 ^ w) : field (pack w v) (w * p) w = v[p] := by
  refine Nat.eq_of_testBit_eq fun e => ?_
  rw [field_testBit]
  by_cases c : e < w
  · rw [pack, bitAt_bitString]
    simp only [c, decide_true, Bool.true_and]
    exact Wire.flat_get v (fun x => x.testBit) w p e hp c
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [c]
variable (τ : Terms) (rho : Bytes) (B : Vector (Vector Fips204.Rq 5) 6) (t : Vec 6 Fq)
/-- The first block has the image t, and the second the image 0. -/
def published : Bytes := (rho ++ ones (64 + (τ.parties.map τ.idsLen).sum)) ++ (packQ t ++ zeros 4416)
def data : Bytes :=
  (le 4 (described τ).length ++ described τ) ++ (ones 64 ++ (published τ rho t ++ ones (τ.parties.map τ.certLen).sum))
def grp : Group := ⟨τ, ones 64, ones 64, rho, ones 64, τ.parties.map fun j => ones (τ.idsLen j), [t, 0], Fips204.toMat B⟩
structure Keyed : Prop extends Tame τ where
  (pairs : τ.form = .pairs) (len : rho.length = 32) (expand : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used rho = some B)
variable {τ rho B t}
theorem Keyed.blocks (h : Keyed τ rho B) : τ.blocks.length = 2 := by simp [Terms.blocks, h.pairs]
theorem packQ_length (t : Vec 6 Fq) : (packQ t).length = 4416 := by rw [packQ, pack_length, upTo_length]
theorem published_length (h : Keyed τ rho B) : (published τ rho t).length = τ.publicLen := by
  simp [published, Terms.publicLen, h.len, h.blocks, packQ_length]; omega
theorem group_toy (h : Keyed τ rho B) : Description.group toy ⟨described τ, τ, keys τ⟩ (ones 64) (published τ rho t) = .ok (grp τ rho B t) := by
  have lq := packQ_length t
  have l : (published τ rho t).length - 4416 * 2 = (rho ++ ones (64 + (τ.parties.map τ.idsLen).sum)).length := by simp [published, lq]; omega
  have z0 (p : ℕ) (hp : p < 1536) : unpackQ (part (published τ rho t) ((published τ rho t).length - 4416 * 2 + 4416 * 0) 4416) p = entry t p := by
    rw [l, published, part_skip, part_head _ _ (by omega), part_all _ lq.symm, unpackQ, packQ, field_pack 23 _ (by simpa using hp)]
    · simp [upTo]
    · simp only [upTo, List.getElem_map, List.getElem_range, entry]
      rw [dif_pos hp]; exact (ZMod.val_lt _).trans (by decide)
  have z1 (p : ℕ) : unpackQ (part (published τ rho t) ((published τ rho t).length - 4416 * 2 + 4416 * 1) 4416) p = 0 := by
    rw [l, published, part_skip, show 4416 * 1 = (packQ t).length + 0 by omega, part_skip, part_all _ (by simp)]
    exact field_zeros ..
  have r : (published τ rho t).take 32 = rho := by rw [published, List.append_assoc, List.take_left' h.len]
  have mid (a n : ℕ) (hn : a + n ≤ 64 + (τ.parties.map τ.idsLen).sum) : part (published τ rho t) (32 + a) n = ones n := by
    rw [published, part_head _ _ (by simp [h.len]; omega), ← h.len, part_skip, part_ones hn]
  clear l
  generalize published τ rho t = pub at z0 z1 r mid
  unfold Description.group
  simp only [r, h.blocks]
  rw [need_pos fun a ha p hp => ?_, ok_bind, matrix, h.expand]
  · simp only [Option.map_some, must_some, ok_bind, pure_ok, grp, Description.did, keyName, HK_toy "description", HK_toy "group"]
    have e3 {a b c a' b' c'} (h1 : a = a') (h2 : b = b') (h3 : c = c') : (Except.ok ⟨τ, ones 64, ones 64, rho, a, b, c, Fips204.toMat B⟩ : Step Group) =
        .ok ⟨τ, ones 64, ones 64, rho, a', b', c', Fips204.toMat B⟩ := by rw [h1, h2, h3]
    refine e3 (mid 0 64 (by omega)) ?_ ?_
    · refine List.map_congr_left fun j hj => ?_
      have := before_le hj τ.idsLen
      rw [show 96 + before j τ.idsLen = 32 + (64 + before j τ.idsLen) by omega, mid _ _ (by omega)]
    · rw [upTo_succ, upTo_succ]
      refine congrArg₂ (fun a b => [a, b]) (funext fun p => ?_) (funext fun p => ?_)
      · rw [z0 _ p.2, entry, dif_pos p.2, ZMod.natCast_zmod_val]
      · rw [z1, Nat.cast_zero]; rfl
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [z0 p hp, entry, dif_pos hp]; exact ZMod.val_lt _
    · rw [z1]; decide
theorem check_toy (h : Keyed τ rho B) : ∃ box, check toy (described τ) (data τ rho t) = .ok (⟨described τ, τ, keys τ⟩, grp τ rho B t, box) ∧
    ∀ j ∈ τ.parties, box j = ones (τ.secretLen j + 64) := by
  have lp : (published τ rho t).length = τ.publicLen := published_length h
  generalize hh : le 4 (described τ).length ++ described τ = head
  have d : data τ rho t = head ++ (ones 64 ++ (published τ rho t ++ ones (τ.parties.map τ.certLen).sum)) := by rw [← hh]; rfl
  have v : part (data τ rho t) head.length 64 = ones 64 := by
    rw [d, ← Nat.add_zero head.length, part_skip, part_head _ _ (by simp), part_all _ (by simp)]
  have p : part (data τ rho t) (head.length + 64) τ.publicLen = published τ rho t := by
    rw [d, part_skip]
    exact (part_skip (ones 64) _ 0 _).trans (by rw [part_head _ _ (by omega), part_all _ lp.symm])
  have c (a n : ℕ) (hn : a + n ≤ (τ.parties.map τ.certLen).sum) : part (data τ rho t) (head.length + 64 + τ.publicLen + a) n = ones n := by
    rw [d, show head.length + 64 + τ.publicLen + a = head.length + ((ones 64).length + ((published τ rho t).length + a)) by simp [lp]; omega,
      part_skip, part_skip, part_skip, part_ones hn]
  have le (j) (hj : j ∈ τ.parties) : before j τ.certLen + (τ.secretLen j + 64 + 4627) ≤ (τ.parties.map τ.certLen).sum := before_le hj τ.certLen
  refine ⟨fun j => part (data τ rho t) (head.length + 64 + τ.publicLen + before j τ.certLen) (τ.secretLen j + 64), ?_,
    fun j hj => c _ _ (by have := le j hj; omega)⟩
  unfold check
  simp only [h.read, ok_bind, hh]
  rw [need_pos (d ▸ List.prefix_append _ _), ok_bind, need_pos (by rw [d]; simp [lp]; omega), ok_bind, v, p,
    need_pos fun j hj => ⟨by
      have := le j hj
      rw [Nat.add_assoc _ (before j τ.certLen), c _ _ (by omega), ones_length], rfl⟩, ok_bind, group_toy h, ok_bind, pure_ok]
theorem piece_toy (h : τ.row.vp1 = 0) (s sid U) : piece toy τ s sid U = some 0 := by
  rw [piece, if_pos h]; exact Rime.Live.bounded_zero
theorem recover_toy [ogive.Ext] (h : Keyed τ rho B) {i : ℕ} (hi : i ∈ τ.parties)
    (last : ∀ U ∈ τ.held i, τ.blocks.idxOf U = 1) :
    ∃ s, recover toy (seed i) (described τ) (data τ rho t) = .ok s ∧ s.g = grp τ rho B t ∧ s.i = i ∧ s.piece = fun _ => 0 := by
  obtain ⟨box, e, hb⟩ := check_toy (t := t) h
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
  have o : openBox toy (seed i) (grp τ rho B t).gid i (ones (τ.secretLen i + 64)) = .ok (zeros (τ.secretLen i)) := by
    unfold openBox
    simp only [HK_toy "mac", HK_toy "box", ones_length, Nat.add_sub_cancel]
    rw [need_pos (by simp [ones]), ok_bind, show (ones (τ.secretLen i + 64)).take (τ.secretLen i) = ones (τ.secretLen i) by simp [ones], xor_ones]; rfl
  refine ⟨⟨grp τ rho B t, i, (grp τ rho B t).keyIn toy i (zeros (τ.secretLen i)), (grp τ rho B t).seedIn i (zeros (τ.secretLen i)), fun _ => 0⟩, ?_, rfl, rfl, rfl⟩
  · unfold recover Description.partyOf
    simp only [e, ok_bind, k]
    rw [need_pos (show _ ∈ keys τ from List.mem_map_of_mem hi), ok_bind, pure_ok, ok_bind, x, hb i hi, o, ok_bind, load]
    simp only [piece_toy (τ := (grp τ rho B t).τ) h.stock]
    rw [need_pos ?_, ok_bind, need_pos ?_, ok_bind, need_pos ?_, ok_bind, pure_ok]
    · rfl
    · have z := h.zero
      unfold Signer.Checked
      simp only [Signer.triple, Signer.scaled, Option.getD_some]
      split <;> rename_i f
      · rw [if_pos (show τ.form = .three from f)] at z; intro S m _ _ _ _; simpa [grp] using z
      · rw [if_neg (show ¬ τ.form = .three from f)] at z; rwa [show Rime.scaled 0 = 0 by ext i <;> simp [Rime.scaled]]
    · refine fun U hU => ⟨0, rfl, ?_⟩
      rw [Common.image_zero, show (grp τ rho B t).τ.blocks.idxOf U = 1 from last U hU]; rfl
    · split <;> rename_i f
      · exact absurd (h.pairs.symm.trans f) (by decide)
      · intro l hl
        have hl' := Terms.mem_parties.1 hl
        have hn : l ≤ τ.N := hl'.2
        rw [keyId, F_toy _ _ _ (by decide) (by decide), Group.keyId, show (grp τ rho B t).ids = τ.parties.map fun j => ones (τ.idsLen j) from rfl,
          party_at (τ := τ) (j := min i l) (Terms.mem_parties.2 (by omega)),
          part_ones]
        rw [Terms.idsLen, if_neg (show ¬ τ.form = .three from f)]; omega

end Refine.Ogive.Witness.Call
