import Refine.RimeEarned.Witness.Keys.Tools
import Refine.RimeEarned.Statement.GroupsRun
import Fips204.Witness.Keccak
/-! # Toy functions, twenty seeds and the descriptions at row 13 -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Small
open Classical Rust Fips204 Finset Groups
open RimeCapped (num first)
open Fips204.Keccak (cshake256 cshake256N bytepad encodeString)
open Rime (ascii)
set_option maxRecDepth 100000

/-- A public key repeats the first byte of its seed. All other values are zero, and all tests pass. -/
def toy : Fns where
  shake _ _ := 0
  labelled _ _ _ := 0
  F _ _ _ _ _ := 0
  identity k := List.replicate 2592 (k.headD 0)
  sign _ _ _ _ := some (Z 4627)
  verify _ _ _ _ := true
  stock _ _ _ _ := true
  ek d := List.replicate 1568 (d.headD 0)
  valid _ := true
  enc _ _ := (Z 1568, Z 32)
  dec _ _ := Z 32
  wide _ _ _ := 0
theorem sized : Sized toy :=
  ⟨fun _ => (List.length_replicate ..).le, fun _ _ _ _ _ h => by cases h; exact Z_length _,
    fun _ => List.length_replicate .., fun _ _ => ⟨Z_length _, Z_length _⟩, fun _ _ => Z_length _⟩

/-! ## Seeds and keys -/
/-- The seeds of the parties 0 to 18 and of the dealer, and the first bytes of the two seeds that each gives. -/
def seed (i : ℕ) : Bytes := List.replicate 64 (.ofNat 256 (if i < 9 then i + 1 else i + 3))
def idByte (i : ℕ) : Fin 256 := [3, 29, 213, 57, 223, 253, 230, 48, 176, 166, 232, 101, 92, 161, 74, 237, 76, 84, 216, 34].getD i 0
def kemByte (i : ℕ) : Fin 256 := [152, 229, 99, 255, 45, 211, 73, 235, 30, 24, 228, 51, 34, 25, 11, 252, 61, 94, 157, 27].getD i 0
def lead (S x : Bytes) : ℕ := Twin.stream 136 4 (bytepad (encodeString [] ++ encodeString S) 136 ++ x) 1 / 256 ^ 0 % 256
theorem leads : ∀ i < 20, lead (ascii "glaze/enrol-identity") (seed i) = (idByte i).val ∧
    lead (ascii "glaze/enrol-kem") (seed i) = (kemByte i).val := by
  rewrite [show lead = fun S x => Twin.stream 136 4 (bytepad (encodeString [] ++ encodeString S) 136 ++ x) 1 / 256 ^ 0 % 256 from rfl,
    Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem head_eq {S : Bytes} (h : S ≠ []) (x : Bytes) (n : ℕ) : ((first (cshake256 S x) (n + 1)).headD 0).val = lead S x := by
  rw [first, List.range_succ_eq_map, List.map_cons, List.headD_cons, cshake256, cshake256N, if_neg fun c => h c.2]
  exact Twin.sponge_eq 136 (by omega) 4 (by decide) _ 1 0 (by omega)
theorem apart : (∀ j < 20, ∀ l < 20, idByte j = idByte l → j = l) ∧ (∀ j < 20, ∀ l < 20, kemByte j = kemByte l → j = l) ∧
    ∀ i < 20, seed i ≠ zeros 64 ∧ seed 20 ≠ seed i ∧ seed 20 ≠ zeros 64 := by decide +kernel
def vk (i : ℕ) : Bytes := List.replicate 2592 (idByte i)
def ek (i : ℕ) : Bytes := List.replicate 1568 (kemByte i)
def key (i : ℕ) : Bytes := vk i ++ ek i
theorem vk_length (i : ℕ) : (vk i).length = 2592 := List.length_replicate ..
theorem key_length (i : ℕ) : (key i).length = 4160 := by rw [key, List.length_append, vk_length, ek, List.length_replicate]
theorem vk_inj {j l : ℕ} (hj : j < 20) (hl : l < 20) (h : vk j = vk l) : j = l :=
  apart.1 j hj l hl ((List.replicate_inj.1 h).2.resolve_left (by decide))
theorem ek_inj {j l : ℕ} (hj : j < 20) (hl : l < 20) (h : ek j = ek l) : j = l :=
  apart.2.1 j hj l hl ((List.replicate_inj.1 h).2.resolve_left (by decide))
theorem dealer_seed {i : ℕ} (h : i < 20) : dealerKey toy (seed i) = .ok (vk i) := by
  have e : toy.identity (identitySeed (seed i)) = vk i :=
    congrArg (List.replicate 2592) (Fin.ext ((head_eq (by decide +kernel) _ 31).trans (leads i h).1))
  rw [dealerKey, need_pos (apart.2.2 i h).1]
  show (need _ _ >>= _) = _
  rw [e, need_pos (vk_length i)]; rfl
theorem enrol_seed {i : ℕ} (h : i < 20) : enrol toy (seed i) = .ok (key i) := by
  have e : toy.ek (kemSeed (seed i)) = ek i :=
    congrArg (List.replicate 1568) (Fin.ext ((head_eq (by decide +kernel) _ 63).trans (leads i h).2))
  rw [enrol, dealer_seed h, e]; rfl

/-! ## Descriptions -/
def small : Row := rows[6]'(by decide)
def keys : List Bytes := (List.range 19).map key
/-- The description for a deal or for runs. -/
def dealerIf (dealt : Bool) : Option Bytes := if dealt then some (vk 19) else none
def D (dealt : Bool) : Description := ⟨written small (dealerIf dealt) 0 keys, small, dealt⟩
variable (c : Bool)
theorem cd_length : (cd small).length = 64 := first_length ..
attribute [local irreducible] cd vk ek key
def top : Bytes := [5, if c then 2 else 1, 13, 13, 19, 0, 0, 0, 0, 0, 0, 0, 0]
theorem bytes_eq : (D c).bytes = top c ++ (cd small ++ ((dealerIf c).getD [] ++ ((List.range 19).flatMap key ++ []))) := by
  show written small _ 0 keys = _
  rw [written, if_pos ⟨rfl, fun e he => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; exact key_length i, fun v hv => by
    cases c <;> cases hv; exact vk_length _⟩, keys, ← List.flatMap_def, List.append_nil, List.append_assoc, List.append_assoc]
  cases c <;> rfl
theorem dealer_length : ((dealerIf c).getD []).length = (D c).keysAt - 77 ∧ 77 ≤ (D c).keysAt := by
  cases c
  exacts [⟨rfl, le_rfl⟩, ⟨vk_length _, by decide⟩]
theorem skip (i k : ℕ) : part (D c).bytes (77 + i) k = part ((dealerIf c).getD [] ++ ((List.range 19).flatMap key ++ [])) i k := by
  rw [bytes_eq, show 77 + i = 13 + (64 + i) by omega, part_right _ _ (show (top c).length = 13 from rfl), part_right _ _ cd_length]
theorem dealer_eq : (D c).dealer = (dealerIf c).getD [] := by
  rw [Description.dealer, ← Nat.add_zero 77, skip, part_left _ _ (dealer_length c).1]
theorem both_eq {j : ℕ} (h : j < 19) : (D c).both j = key j := by
  have := dealer_length c
  rw [Description.both, show (D c).keysAt + 4160 * j = 77 + ((D c).keysAt - 77 + 4160 * j) by omega, skip, part_right _ _ this.1,
    part_flatMap _ _ 4160 key_length [] j (by simpa), List.getElem_range]
theorem identity_eq {j : ℕ} (h : j < 19) : (D c).identity j = vk j := by
  rw [Description.identity, both_eq c h, key, List.take_left' (vk_length j)]
theorem kem_eq {j : ℕ} (h : j < 19) : (D c).kem j = ek j := by rw [Description.kem, both_eq c h, key, List.drop_left' (vk_length j)]
theorem bytes_length : (D c).bytes.length = (D c).keysAt + 4160 * 19 := by
  have := dealer_length c
  simp only [bytes_eq, List.length_append, cd_length, this.1, length_flatMap_const _ _ 4160 key_length, List.length_range,
    show (top c).length = 13 from rfl, List.length_nil]
  omega
theorem described : describe toy (D c).bytes = .ok (D c) := by
  have l := bytes_length c
  have k := dealer_length c
  have n (i : ℕ) (h : i < 13) : num (D c).bytes i 1 = num (top c) i 1 := by
    rw [bytes_eq, num, num, part, part, List.drop_append_of_le_length (show i ≤ 13 by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; show 1 ≤ 13 - i; omega)]
  have e : num (top c) 0 1 = 5 ∧ num (top c) 1 1 = (if c then 2 else 1) ∧ num (top c) 2 1 = 13 ∧ num (top c) 3 1 = 13 ∧
    num (top c) 4 1 = 19 := by cases c <;> decide +kernel
  have d : (⟨(D c).bytes, small, decide (num (D c).bytes 1 1 = 2)⟩ : Description) = D c := by
    rw [n 1 (by omega), e.2.1]; cases c <;> rfl
  rw [describe, need_pos (by omega), n 2 (by omega), e.2.2.1,
    show (Row.find 13).filter (·.kind = .groups) = some small from Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true rfl⟩]
  simp only [must_some, bind, Except.bind, d]
  rw [need_pos ⟨by rw [n 0 (by omega), e.1], by rw [n 1 (by omega), e.2.1]; cases c <;> simp, by rw [n 3 (by omega), e.2.2.2.1]; rfl,
      by rw [n 4 (by omega), e.2.2.2.2]; rfl⟩,
    need_pos (by rw [bytes_eq, ← Nat.add_zero 13, part_right _ _ (show (top c).length = 13 from rfl), part_left _ _ cd_length]),
    need_pos (p := _ = _ + 4160 * small.N) l, List.find?_eq_none.2 fun _ _ => by simp [toy]]
  simp only [pure, Except.pure]
  rw [need_pos]
  refine fun j (hj : j < 19) => ⟨?_, fun l hl => ⟨?_, ?_⟩⟩
  · rw [identity_eq c hj, dealer_eq]
    cases c
    · exact fun h => by have := vk_length j; rw [h] at this; cases this
    · exact fun h => by have := vk_inj (by omega) (by omega) h; omega
  · rw [identity_eq c hj, identity_eq c (by omega)]; exact fun h => by have := vk_inj (by omega) (by omega) h; omega
  · rw [kem_eq c hj, kem_eq c (by omega)]; exact fun h => by have := ek_inj (by omega) (by omega) h; omega
theorem for_deal : forDeal toy (D true).bytes = .ok (D true) := by
  rw [forDeal, described]
  show (need _ _ >>= _) = _
  rw [need_pos (by decide)]; rfl
theorem for_runs : forRuns toy (D false).bytes = .ok (D false) := by
  rw [forRuns, described]
  show (need _ _ >>= _) = _
  rw [need_pos (by decide)]; rfl
theorem party {i : ℕ} (h : i < 19) : (D c).partyOf toy (seed i) = .ok i := by
  rw [Description.partyOf, enrol_seed (by omega)]
  show must _ (List.find? _ (List.range 19)) = _
  rw [(List.find?_range_eq_some (i := i)).2 ⟨decide_eq_true (both_eq c h), List.mem_range.2 h, fun j hj => ?_⟩, must_some]
  have (e : key j = key i) : False := by
    have := congrArg (List.take 2592) e
    rw [key, key, List.take_left' (vk_length _), List.take_left' (vk_length _)] at this
    have := vk_inj (by omega) (by omega) this; omega
  simpa [both_eq c (show j < 19 by omega)] using this
end Refine.RimeEarned.Witness.Keys.Small
