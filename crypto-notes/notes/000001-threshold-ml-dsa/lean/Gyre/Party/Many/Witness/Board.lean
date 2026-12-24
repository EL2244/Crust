import Gyre.Party.Many.Witness.Plot
import Gyre.Party.Many.Witness.World
/-! # A world for identity signatures that are known to verify on a few texts alone: the table and the two records

Five keys are given by their seeds. The first three make a key at 3 of 3. The second record is at 3 of 4, with two of them, the fourth key as a newcomer and
the fifth as a key that is not honest. The table sends each signed text to zero, so that the signatures of the run are those that `Keyring` names. -/
noncomputable section
namespace Gyre.Party.Many.Witness.Board
open Common Classical Polynomial Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (suiteOf Sizes)

/-- The identity signatures of `κ`, with a KEM that has one secret. -/
def flat (κ : Fixed) : Fixed := ⟨fun s => (s ++ zeros 1568).take 1568, fun _ => True, fun _ _ => some (zeros 1568, zeros 32), fun _ _ => some (zeros 32),
  κ.keygen, κ.sign, κ.verify⟩
/-- The texts that key number `i` signs in the run. -/
def texts (i : ℕ) : List String :=
  if i ≤ 3 then ["gyre/link", "gyre/hello", "gyre/header", "gyre/given"] else if i = 4 then ["gyre/link", "gyre/hello", "gyre/header"] else ["gyre/link"]
variable (κ : Fixed) (sd : ℕ → Bytes)
def vk (i : ℕ) : Bytes := (κ.keygen (sd i)).1
/-- The signature of key number `i` for a purpose, on the digest zero and with the coins zero. -/
def mark (i : ℕ) (purpose : String) : Bytes := κ.sign (κ.keygen (sd i)).2 (formatted (text purpose) (zeros 64)) (zeros 32)
/-- The seeds give five distinct keys, whose signatures on the texts of the run verify. -/
structure Keyring : Prop where
  seeds : ∀ i, (sd i).length = 32
  keys : ∀ s, (κ.keygen s).1.length = 2592
  long : ∀ sk m r, (κ.sign sk m r).length = sigBytes
  apart : ∀ i ∈ upTo 5, ∀ j ∈ upTo 5, vk κ sd i = vk κ sd j → i = j
  signs : ∀ i ∈ upTo 5, ∀ p ∈ texts i, κ.verify (vk κ sd i) (formatted (text p) (zeros 64)) (mark κ sd i p)
/-- Four honest parties, records of up to 128 members with 128 places for other keys, and the rows of the code. -/
abbrev setup (wide : Bool) : Setup := ⟨132, 128, 63, 2 ^ 24, 2 ^ 40, {j | 4 ≤ j.val}, (Witness.setup wide).used⟩
/-- Purposes and the names of records, batches and sharings copy the first byte of their input. The name of a task adds one to the first byte of the name of its
sharing, and all other digests are zero. The keys of a dealer copy the first byte of its link seed, by which `pts` gives its points. -/
def table (pts : ℕ → ℕ → Fq) : Table
  | (.digest, b) => fun _ => if b.1.getD 0 0 = 7 then b.1.getD 69 0 + 1 else if (b.1.getD 0 0).val ∈ [1, 2, 5, 13] then b.1.getD 1 0 else 0
  | (.linkKemSeed, b) => fun k => b.1.getD k 0
  | (.batchSeed, b) => fun _ => b.1.getD 0 0
  | (.sessionSeed, b) => fun _ => b.1.getD 0 0
  | (.dealtKey, b) => fun _ => b.1.getD 0 0
  | (.challenge, _) => fun _ => 1
  | (.points, b) => fun r => pts (b.1.getD 0 0).val r
  | _ => default
def ek (n : ℕ) : Bytes := (flat κ).kemKey (List.replicate 64 (byte n))
def first : Committee := ⟨1, 3, List.replicate 32 1, zeros 64, zeros 64, (upTo 3).map (vk κ sd), (upTo 3).map fun i => ek κ i ++ mark κ sd i "gyre/link"⟩
def second (name : Bytes) : Committee := ⟨1, 3, List.replicate 32 2, name, List.replicate 64 1, (upTo 4).map fun j => vk κ sd (j + 1),
  (upTo 4).map fun j => ek κ (j + 3) ++ mark κ sd (j + 1) "gyre/link"⟩
def ids : Fin 132 → Seed := fun j k => (sd (j + 1) ++ zeros 32).getD k 0
abbrev world (pts : ℕ → ℕ → Fq) : Oracles := oracles (flat κ) (table pts)
abbrev cast (dec : Decoder) (pts : ℕ → ℕ → Fq) (w : Bool) : Cast := ⟨setup w, flat κ, 2 ^ 30, table pts, ids sd, fun a _ => byte (a + 1), dec, first κ sd,
  fun s => second κ sd s.name, upTo 3, upTo 3, fun i => Fin.ofNat 132 (i - 1), fun j => Fin.ofNat 132 j, List.replicate 64 1⟩
variable {κ sd} {dec : Decoder} {pts : ℕ → ℕ → Fq} {w : Bool} {name : Bytes} {i j k n : ℕ}

/-! ## The oracles -/
theorem key_length (s : Bytes) : ((flat κ).kemKey s).length = 1568 := by
  simp only [flat, zeros, List.length_take, List.length_append, List.length_replicate]; omega
theorem Keyring.sound (h : Keyring κ sd) : Sound (world κ pts) :=
  Party.Witness.sound_oracles _ (fun s _ => ⟨trivial, key_length s⟩) (fun _ _ _ => (h.long ..).le) _
theorem Keyring.sizes (h : Keyring κ sd) : Sizes (flat κ) := ⟨fun _ => ⟨key_length _, trivial⟩, fun _ _ _ _ => ⟨_, rfl, List.length_replicate, List.length_replicate⟩,
  fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩, fun _ => h.keys _, fun _ _ _ _ => h.long ..⟩
theorem digest_eq {b : Bytes} (h : b.length + 1 < 2 ^ 64) : (world κ pts).digest k b =
    List.replicate 64 (if byte k = 7 then b.getD 68 0 + 1 else if (byte k).val ∈ [1, 2, 5, 13] then b.getD 0 0 else 0) := by
  simp only [oracles, Table.at]
  rw [dif_pos (show (byte k :: b).length < _ from h)]
  simp only [table, List.getD_cons_zero, List.getD_cons_succ, List.ofFn_const]
theorem digest_zero (h : byte k ≠ 7 ∧ (byte k).val ∉ [1, 2, 5, 13]) (b : Bytes) : (world κ pts).digest k b = zeros 64 := by
  by_cases l : b.length + 1 < 2 ^ 64
  · rw [digest_eq l, if_neg h.1, if_neg h.2]; rfl
  · simp only [oracles, Table.at]
    rw [dif_neg (show ¬ (byte k :: b).length < _ from l)]
    exact List.ofFn_const ..
theorem coins_zero (a b c d) : (world κ pts).signCoins a b c d = zeros 32 := by
  have (b : Bytes) : (table pts).at .signCoins b = default := by unfold Table.at; split_ifs <;> rfl
  simp only [oracles, this]; exact congrArg (List.take 32) (List.ofFn_const 64 0)
theorem lucky (V : Bytes) (l : V.length = 64) : (world κ pts).challenge V ≠ 0 := fun e => by
  have := congrFun e 0
  simp [oracles, Table.at, l, table, Circuit.nth] at this
theorem seed_eq (x : Fin 256) : (world κ pts).linkKemSeed (List.replicate 64 x) = List.replicate 64 x := by
  simp only [oracles, Table.at, List.length_replicate, Nat.reducePow, Nat.reduceLT, dif_pos, table]
  exact List.ext_getElem (by simp) fun k h1 h2 => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
theorem link_eq (h : k < 16) : (cast κ sd dec pts w).link k = List.replicate 64 (byte (k + 1)) := by
  rw [Cast.link, Circuit.nth, dif_pos (show k < (cast κ sd dec pts w).K from h.trans (by norm_num))]
  exact List.ofFn_const ..
theorem slot₁ (h : i ∈ upTo 3) : (cast κ sd dec pts w).slot₁ i = i - 1 := by
  have := mem_upTo.1 h
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals rfl
theorem slot₂ (h : j ∈ upTo 3) : (cast κ sd dec pts w).slot₂ j = j + 2 := by
  have := mem_upTo.1 h
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rfl
theorem link₁_eq (h : i ∈ upTo 3) : (cast κ sd dec pts w).link ((cast κ sd dec pts w).slot₁ i) = List.replicate 64 (byte i) := by
  have := mem_upTo.1 h
  rw [slot₁ h, link_eq (by omega), show i - 1 + 1 = i by omega]
theorem link₂_eq (h : j ∈ upTo 3) : (cast κ sd dec pts w).link ((cast κ sd dec pts w).slot₂ j) = List.replicate 64 (byte (j + 3)) := by
  have := mem_upTo.1 h
  rw [slot₂ h, link_eq (by omega)]
theorem ek_length (n : ℕ) : (ek κ n).length = kemBytes := key_length _
theorem ek_inj (hi : i < 256) (hj : j < 256) (e : ek κ i = ek κ j) : i = j := by
  have := congrArg Fin.val (List.cons.inj (show byte i :: _ = byte j :: _ from e)).1
  rwa [val_byte hi, val_byte hj] at this

/-! ## Identities and records -/
theorem Keyring.who (h : Keyring κ sd) (j : Fin 132) (v) : identity (p := setup w) (flat κ) (ids sd) j v =
    ⟨vk κ sd (j + 1), (κ.keygen (sd (j + 1))).2, zeros 32, v⟩ := by
  have l := h.seeds (j + 1)
  have e : List.ofFn (ids sd j) = sd (j + 1) ++ zeros 32 := List.ext_getElem (by simp [l, zeros]) fun k h1 h2 => by
    rw [List.getElem_ofFn, ids, List.getD_eq_getElem _ _ h2]
  simp only [identity, e, List.take_left' l, List.drop_left' l]; rfl
theorem few {p} (h : p ∈ texts i) : (text p).length ≤ 255 := by
  unfold texts at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl | rfl <;> decide
/-- The signatures of the run verify, whatever the fresh bytes. -/
theorem Keyring.works (h : Keyring κ sd) {x : Task} {me link fresh} {a : Fin 132} (hm : me i = identity (p := setup w) (flat κ) (ids sd) a [])
    (hk : x.who.keys.getD (i - 1) [] = vk κ sd (a + 1)) (ha : a.val < 5) {p} (hp : p ∈ texts (a + 1)) (hz : byte k ≠ 7 ∧ (byte k).val ∉ [1, 2, 5, 13]) (b) :
    Works (world κ pts) x me link fresh i p ((world κ pts).digest k b) := fun _ => by
  simp only [digest_zero hz, Committee.signed, hk, hm, h.who, Identity.sign, coins_zero]
  simp only [oracles, if_pos (few hp)]
  exact ⟨⟨few hp, h.signs _ (mem_upTo.2 (by omega)) p hp⟩, h.long ..⟩
theorem key₁ (h : i ∈ upTo 3) : (first κ sd).keys.getD (i - 1) [] = vk κ sd i ∧ (first κ sd).linkKey i = ek κ i ∧
    (first κ sd).links.getD (i - 1) [] = ek κ i ++ mark κ sd i "gyre/link" :=
  have l := Party.Witness.getD_upTo (fun i => ek κ i ++ mark κ sd i "gyre/link") h []
  ⟨Party.Witness.getD_upTo _ h _, by rw [Committee.linkKey, first, l, List.take_left' (ek_length _)], l⟩
theorem key₂ (h : j ∈ upTo 4) : (second κ sd name).keys.getD (j - 1) [] = vk κ sd (j + 1) ∧ (second κ sd name).linkKey j = ek κ (j + 3) ∧
    (second κ sd name).links.getD (j - 1) [] = ek κ (j + 3) ++ mark κ sd (j + 1) "gyre/link" :=
  have l := Party.Witness.getD_upTo (fun j => ek κ (j + 3) ++ mark κ sd (j + 1) "gyre/link") h []
  ⟨Party.Witness.getD_upTo (fun j => vk κ sd (j + 1)) h _, by rw [Committee.linkKey, second, l, List.take_left' (ek_length _)], l⟩
theorem Keyring.works₁ (h : Keyring κ sd) {x : Task} {link fresh} (e : x.who = first κ sd) (hi : i ∈ upTo 3) {p}
    (hp : p ∈ ["gyre/link", "gyre/hello", "gyre/header", "gyre/given"]) (hz : byte k ≠ 7 ∧ (byte k).val ∉ [1, 2, 5, 13]) (b) :
    Works (world κ pts) x (cast κ sd dec pts w).me link fresh i p ((world κ pts).digest k b) := by
  have := mem_upTo.1 hi
  have v : (Fin.ofNat 132 (i - 1)).val = i - 1 := Nat.mod_eq_of_lt (by omega)
  exact h.works (w := w) (a := Fin.ofNat 132 (i - 1)) rfl (by rw [e, (key₁ hi).1, v, show i - 1 + 1 = i by omega]) (by omega)
    (by rwa [texts, if_pos (by omega)]) hz b
theorem Keyring.works₂ (h : Keyring κ sd) {x : Task} {link fresh} (e : x.who = second κ sd name) (hi : i ∈ upTo 3) {p}
    (hp : p ∈ ["gyre/link", "gyre/hello", "gyre/header"]) (hz : byte k ≠ 7 ∧ (byte k).val ∉ [1, 2, 5, 13]) (b) :
    Works (world κ pts) x (cast κ sd dec pts w).you link fresh i p ((world κ pts).digest k b) := by
  have := mem_upTo.1 hi
  have v : (Fin.ofNat 132 i).val = i := Nat.mod_eq_of_lt (by omega)
  refine h.works (w := w) (a := Fin.ofNat 132 i) rfl (by rw [e, (key₂ (mem_upTo.2 (by omega))).1, v]) (by omega) ?_ hz b
  rw [texts, v]
  split_ifs
  exacts [(show ["gyre/link", "gyre/hello", "gyre/header"].Sublist _ by simp).subset hp, hp, by omega]
theorem linked (i : ℕ) : "gyre/link" ∈ texts i := by unfold texts; split_ifs <;> simp
theorem Keyring.valid₁ (h : Keyring κ sd) : (first κ sd).Valid (world κ pts) := by
  refine ⟨le_rfl, le_rfl, le_rfl, (by decide : 3 ≤ 128), rfl, (List.nodup_range' ..).map_on fun i hi j hj => ?_,
    (List.nodup_range' ..).map_on fun i hi j hj e => ?_, fun i hi => ?_⟩
  · have := mem_upTo.1 (show i ∈ upTo 3 from hi); have := mem_upTo.1 (show j ∈ upTo 3 from hj)
    exact h.apart i (mem_upTo.2 (by omega)) j (mem_upTo.2 (by omega))
  · have := mem_upTo.1 (show i ∈ upTo 3 from hi); have := mem_upTo.1 (show j ∈ upTo 3 from hj)
    rw [(key₁ hi).2.1, (key₁ hj).2.1] at e
    exact ek_inj (by omega) (by omega) e
  have := mem_upTo.1 (show i ∈ upTo 3 from hi)
  obtain ⟨k1, k2, k3⟩ := key₁ (κ := κ) (sd := sd) hi
  refine ⟨k1 ▸ h.keys _, by rw [k3, List.length_append, mark, h.long, ek_length], trivial, ?_⟩
  rw [Committee.signed, k1, k3, List.drop_left' (ek_length _), digest_zero (by decide)]
  exact ⟨by decide, h.signs i (mem_upTo.2 (by omega)) _ (linked i)⟩
theorem Keyring.valid₂ (h : Keyring κ sd) (name) : (second κ sd name).Valid (world κ pts) := by
  refine ⟨le_rfl, le_rfl, (by decide : 3 ≤ 4), (by decide : 4 ≤ 128), rfl, (List.nodup_range' ..).map_on fun i hi j hj e => ?_,
    (List.nodup_range' ..).map_on fun i hi j hj e => ?_, fun i hi => ?_⟩
  · have := mem_upTo.1 (show i ∈ upTo 4 from hi); have := mem_upTo.1 (show j ∈ upTo 4 from hj)
    have := h.apart (i + 1) (mem_upTo.2 (by omega)) (j + 1) (mem_upTo.2 (by omega)) e
    omega
  · have := mem_upTo.1 (show i ∈ upTo 4 from hi); have := mem_upTo.1 (show j ∈ upTo 4 from hj)
    rw [(key₂ hi).2.1, (key₂ hj).2.1] at e
    have := ek_inj (by omega) (by omega) e
    omega
  have := mem_upTo.1 (show i ∈ upTo 4 from hi)
  obtain ⟨k1, k2, k3⟩ := key₂ (κ := κ) (sd := sd) (name := name) hi
  refine ⟨k1 ▸ h.keys _, by rw [k3, List.length_append, mark, h.long, ek_length], trivial, ?_⟩
  rw [Committee.signed, k1, k3, List.drop_left' (ek_length _), digest_zero (by decide)]
  exact ⟨by decide, h.signs _ (mem_upTo.2 (by omega)) _ (linked _)⟩
theorem Keyring.formed₁ (h : Keyring κ sd) : Formed (setup w) (first κ sd) := ⟨List.length_replicate, List.length_replicate, List.length_replicate,
  (by decide : 1 < 256), (by decide : 3 < 256), (by decide : 3 ≤ 128), fun k hk => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk; exact h.keys _,
  (by decide : 3 ≤ 128), (by decide : 1 ≤ 63)⟩
theorem Keyring.formed₂ (h : Keyring κ sd) (l : name.length = 64) : Formed (setup w) (second κ sd name) := ⟨List.length_replicate, l, List.length_replicate,
  (by decide : 1 < 256), (by decide : 3 < 256), (by decide : 4 ≤ 128), fun k hk => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk; exact h.keys _,
  (by decide : 4 ≤ 128), (by decide : 1 ≤ 63)⟩
theorem honest (h : k < 4) : Fin.ofNat 132 k ∉ (setup w).C := by simp; omega
theorem Keyring.vk_eq (h : Keyring κ sd) (hk : k < 132) (v) : (identity (p := setup w) (flat κ) (ids sd) (Fin.ofNat 132 k) v).vk = vk κ sd (k + 1) := by
  rw [h.who]; exact congrArg (fun n => vk κ sd (n + 1)) (Nat.mod_eq_of_lt hk)
/-- All keys of the first record are honest, and one key of the second is not. -/
theorem Keyring.foreign₁ (h : Keyring κ sd) : foreign (p := setup w) (flat κ) (ids sd) (first κ sd) = 0 := List.countP_eq_zero.2 fun k hk e => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
  have := mem_upTo.1 hi
  exact of_decide_eq_true e _ (honest (k := i - 1) (by omega)) (by rw [h.vk_eq (by omega), show i - 1 + 1 = i by omega])
theorem Keyring.foreign₂ (h : Keyring κ sd) (name) : foreign (p := setup w) (flat κ) (ids sd) (second κ sd name) = 1 := by
  rw [foreign, second, List.countP_map, List.countP_congr (q := (· = 4)) fun j hj => ?_]; · rfl
  have := mem_upTo.1 hj
  simp only [Function.comp, decide_eq_true_eq]
  refine ⟨fun e => by_contra fun ne => e _ (honest (k := j) (by omega)) (h.vk_eq (by omega) _), fun e l hl x => ?_⟩
  have lt : l.val < 4 := by simpa using hl
  rw [h.who] at x
  have := h.apart _ (mem_upTo.2 (by omega)) _ (mem_upTo.2 (by omega)) x
  omega
theorem Keyring.seated₁ (h : Keyring κ sd) : (cast κ sd dec pts w).Seated (first κ sd) (upTo 3) fun i => Fin.ofNat 132 (i - 1) :=
  ⟨h.formed₁, h.valid₁, h.foreign₁.trans_le (Nat.zero_le _), List.nodup_range' .., nofun, fun i hi =>
    have := mem_upTo.1 hi
    ⟨honest (by omega), seated (h.valid₁ (pts := pts)).2.2.2.2.2.1 hi
      ((key₁ hi).1.trans (by rw [h.vk_eq (by omega), show i - 1 + 1 = i by omega]))⟩, fun l hl m => by
      obtain ⟨i, hi, e⟩ := List.mem_map.1 m
      have := mem_upTo.1 hi; have lt : l.val < 4 := by simpa using hl
      erw [h.who] at e
      have := h.apart _ (mem_upTo.2 (by omega)) _ (mem_upTo.2 (by omega)) e
      exact ⟨i, hi, Fin.ext (show (i - 1) % 132 = _ by omega)⟩⟩
theorem Keyring.seated₂ (h : Keyring κ sd) (l : name.length = 64) : (cast κ sd dec pts w).Seated (second κ sd name) (upTo 3) fun j => Fin.ofNat 132 j :=
  ⟨h.formed₂ l, h.valid₂ _, (h.foreign₂ _).le, List.nodup_range' .., nofun, fun j hj =>
    have := mem_upTo.1 hj
    have four : j ∈ upTo 4 := mem_upTo.2 (by omega)
    ⟨honest (by omega), seated (h.valid₂ (pts := pts) _).2.2.2.2.2.1 four ((key₂ four).1.trans (h.vk_eq (by omega) _).symm)⟩, fun l hl m => by
      obtain ⟨j, hj, e⟩ := List.mem_map.1 m
      have := mem_upTo.1 hj; have lt : l.val < 4 := by simpa using hl
      erw [h.who] at e
      have := h.apart _ (mem_upTo.2 (by omega)) _ (mem_upTo.2 (by omega)) e
      exact ⟨j, mem_upTo.2 (by omega), Fin.ext (show j % 132 = _ by omega)⟩⟩
theorem purpose_eq {p} {c : Committee} (h : Formed p c) : c.purpose (world κ pts) = List.replicate 64 (c.label.getD 0 0) := by
  obtain ⟨h1, h2, h3, -, -, h4, h5, -⟩ := h
  have len : c.keys.flatten.length = 2592 * c.keys.length := by simpa using length_flatMap_const id _ c.keys h5
  rw [Committee.purpose, digest_eq (by simp only [List.length_append, h1, h2, h3, len, List.length_cons, List.length_nil]; omega), if_neg (by decide),
    if_pos (by decide)]
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by omega)]
theorem name_eq {p} {c : Committee} (h : Formed p c) : c.name (world κ pts) = List.replicate 64 (c.label.getD 0 0) := by
  have len : (c.all.flatMap c.linkKey).length ≤ 128 * 1568 := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 1568 fun x hx => ?_).trans ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact List.length_take_le ..
    · have := h.2.2.2.2.2.1
      simp only [Committee.all, upTo, List.length_map, List.length_range', smul_eq_mul]; omega
  rw [Committee.name, purpose_eq h, digest_eq (by simp only [List.length_append, List.length_replicate]; omega), if_neg (by decide), if_pos (by decide)]
  rfl
end Gyre.Party.Many.Witness.Board
