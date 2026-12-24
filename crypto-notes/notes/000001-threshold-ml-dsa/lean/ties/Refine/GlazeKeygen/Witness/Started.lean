import Refine.GlazeKeygen.Witness.Toy
import Fips204.Witness.Keccak
/-! # Seven parties pass rounds 1 and 2 -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take done need orElse within num run_bind run_need run_take run_pure run_map run_done run_within)
open Refine.Pingo.Witness (Eats)
open List (replicate)
open Fips204 Fips204.Keccak Fips204.Twin
namespace Wit

/-- The first byte of cSHAKE256, in a form that the kernel evaluates. -/
def firstOf (M : Bytes) : ℕ := soak 136 ((pad 136 4 M).length / 136) (pad 136 4 M) 0 % 256
theorem first_eq (M : Bytes) : (sponge 136 4 M 0).val = firstOf M := by
  have := ((rep_zero).soak 136 (by norm_num) ((pad 136 4 M).length / 136) (pad 136 4 M)).read 0 (by norm_num)
  simpa [sponge, Keccak.absorb, firstOf] using this
def input (l : String) (x : Bytes) : Bytes := bytepad (encodeString [] ++ encodeString (label l)) 136 ++ x
theorem input_fun : input = fun l x => bytepad (encodeString [] ++ encodeString (label l)) 136 ++ x := rfl
theorem head_eq (l : String) (hl : label l ≠ []) (x : Bytes) (n : ℕ) : ((hashed l x (n + 1)).headD 0).val = firstOf (input l x) := by
  rw [← first_eq]
  simp [hashed, Refine.Mldsa.read, List.ofFn_succ, cshake, cshake256, cshake256N, hl, input]
def seed (j : ℕ) : Bytes := replicate 64 (Fin.ofNat 256 (j + 1))
theorem apart (l : String) (hl : label l ≠ []) (n : ℕ) (h : ((range 7).map fun j => firstOf (input l (seed j))).Nodup) {i j} (hi : i < 7) (hj : j < i) :
    hashed l (seed i) (n + 1) ≠ hashed l (seed j) (n + 1) := fun e => by
  have := List.inj_on_of_nodup_map h (List.mem_range.2 hi) (List.mem_range.2 (hj.trans hi)) (by rw [← head_eq l hl _ n, ← head_eq l hl _ n, e])
  omega
theorem seeds_fit : ∀ j < 7, seed j ≠ replicate 64 0 ∧ replicate 64 200 ≠ seed j := by decide +kernel
theorem enrolled_eq {j} (h : j < 7) : enrolled toy (seed j) = (hashed "glaze/enrol-identity" (seed j) 32 ++ replicate 2560 0) ++
    (hashed "glaze/enrol-kem" (seed j) 64 ++ replicate 1504 0) := if_neg (seeds_fit j h).1
theorem row_one : ∃ r, IsListed r ∧ r.number.val = 1 ∧ r.t.val = 5 ∧ r.n.val = 7 ∧ r.dev0.val ≠ 0 := by
  obtain ⟨a, e, t⟩ := spec_imp_exists Glaze.Wide.tabled
  have : ∃ x ∈ a.val.map Glaze.Wide.shown, x.2[0]! = 1 ∧ x.2[1]! = 5 ∧ x.2[2]! = 7 ∧ x.2[7]! ≠ 0 := by rw [t]; decide +kernel
  obtain ⟨_, m, h⟩ := this
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 m
  simp only [Glaze.Wide.shown, List.getElem!_cons_zero, List.getElem!_cons_succ] at h
  exact ⟨r, ⟨a, e, hr⟩, by omega, by omega, by omega, h.2.2.2⟩
theorem seven : ∃ c, classOf [1] [] = some c ∧ c.N = 7 := by
  obtain ⟨r, l, e, t, n, z⟩ := row_one
  obtain ⟨c, h⟩ := class_of (c := r) (rows := [1]) (sets := []) ⟨by simp, by simp, fun i hi => ⟨r, l, e.trans (List.mem_singleton.1 hi).symm, rfl, rfl, rfl, rfl⟩,
    ⟨r, l, by simp [e], z⟩, by simp, by simp⟩ (by omega)
  obtain ⟨x, m, ex⟩ := first_mem h
  have : x.1.number.val ∈ c.numbers := List.mem_map_of_mem m
  rw [(classOf_eq h).1, List.mem_singleton] at this
  exact ⟨c, h, by rw [Class.N, ← ex, listed_inj ((facts h).rows x m).1 l (this.trans e.symm), n]⟩
end Wit
open Wit

theorem started : Started := by
  intro hw
  let X := Glaze.Witness.zeros
  obtain ⟨c, hc, n7⟩ := seven
  let keys := (range 7).flatMap fun j => enrolled toy (seed j)
  have len (j) (h : j < 7) : (enrolled toy (seed j)).length = 4160 := by
    simp only [enrolled_eq h, List.length_append, List.length_replicate, Pingo.Rl.hashed_length]
  have lk : keys.length = 4160 * c.N := n7 ▸ Hon.range_length _ _ _ len
  let s : Setup := ⟨c, 192, c.head 192 ++ keys, keys⟩
  have both (j) (h : j < 7) : s.both j = enrolled toy (seed j) := Hon.slice_range _ _ _ _ h len
  have v : Valid toy s := fun j hj => ⟨rfl, fun l hl => by
    have hj : j < 7 := n7 ▸ hj
    have cut (i) : (hashed "glaze/enrol-identity" (seed i) 32 ++ replicate 2560 0).length = 2592 := by
      simp only [List.length_append, List.length_replicate, Pingo.Rl.hashed_length]
    rw [Setup.kem, Setup.kem, Setup.identity, Setup.identity, both j hj, both l (by omega), enrolled_eq hj, enrolled_eq (by omega),
      List.drop_left' (cut _), List.drop_left' (cut _), List.take_left' (cut _), List.take_left' (cut _)]
    exact ⟨fun e => apart _ (by decide +kernel) 63 (by rewrite [input_fun, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel) hj hl
        (List.append_cancel_right e),
      fun e => apart _ (by decide +kernel) 31 (by rewrite [input_fun, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel) hj hl
        (List.append_cancel_right e)⟩⟩
  let h₀ : Honest := ⟨s, seed, fun _ => replicate 64 200, fun _ => 1, fun _ _ => ⟨s, [], [], 0, ⟨c, [], [], 0, fun _ => []⟩, [], [], [], [], []⟩, fun _ _ => [], fun _ => [], fun _ => []⟩
  let h : Honest := { h₀ with
    run := fun n i => if n = 0 then h₀.run0 toy i else h₀.run1 toy i
    sent := fun n i => if n = 0 then h₀.cm i ++ (Hon.others c.N i).flatMap (h₀.parcel toy i)
      else h₀.coin i ++ (Hon.others c.N i).flatMap fun j => (h₀.run1 toy i).same i j j (h₀.link toy j i) }
  have hd : h.Described toy := set_up hc toy keys lk v []
  have hC : Correct toy h := ⟨fun _ _ _ _ _ => ⟨_, rfl, List.length_replicate, List.length_replicate, rfl⟩,
    by rintro _ - _ - _ ⟨⟩; exact ⟨List.length_replicate, rfl⟩⟩
  have admits (i) (hi : i < 7) : Admits toy h.s (h.seed i) i (h.count i) (h.fresh i) :=
    ⟨n7 ▸ hi, both i hi, by show replicate 64 (200 : Fin 256) ≠ _; decide +kernel, (seeds_fit i hi).2, le_rfl, by show 1 ≤ _; norm_num⟩
  have s0 : h.Sent toy 0 := fun i hi => Hon.begin_eq hC hd i (admits i (n7 ▸ hi))
  obtain ⟨d, ed⟩ := slice_of s.desc (by
    have := (facts hc).counts
    show (c.head 192 ++ keys).length < _
    rw [List.length_append, head_length, lk, n7]; omega)
  refine ⟨calls X, toy, h, obeys X, hC, hd, n7, s0, fun i hi => Hon.result0 hC hd s0 hi, d, ed, fun i hi => ?_⟩
  obtain ⟨a, ea⟩ := digest_of (seed i.val) List.length_replicate
  obtain ⟨b, eb⟩ := digest_of (replicate 64 200) List.length_replicate
  let _ := calls X
  obtain ⟨y, e, -⟩ := gives (start_does hw (obeys X) a i d 1#u32 b) (by rw [ea, eb, ed]; exact s0 i (n7 ▸ hi))
  exact ⟨a, 1#u32, b, y, ea, rfl, eb, e⟩

end Refine.GlazeKeygen
