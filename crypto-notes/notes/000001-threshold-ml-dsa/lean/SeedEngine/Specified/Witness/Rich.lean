import SeedEngine.Specified.Witness.RichRules
import SeedEngine.Specified.Witness.RichForms
import SeedEngine.Specified.Witness.RichTerms

/-! # A second instance at the sizes of the specification: all premises hold together

The set-up is that of the designs among 31 parties, with any hashes. The keyed functions and the cipher are any, so the terms of solvers may be large.

**What the instance holds.** Fields, holders, keys, digests, pages, blocks and spare strings have the sizes of the specification. The program has inputs of bits and residues, an own
claim, kept and open products of residues, a private reply that reads a lasting wire, outputs with addresses, entries formed from known values, and a link with ties under both
moduli. On one slot the check folds in two rings. On two or more slots it does not fold, and the products travel in bundles under keys for covers, as sections 9 and 10 of
`specs/seed-engine.md` say for a program that has made the call *follow*.

**What it lacks.** It has no carried wire, note, cut or covered place, no kept or open place over bits, no values modulo 16, no dots, and one program only. It has at most 59 places, so the
batch is far smaller than those of the designs. Its open place is bare, so the program is not sealed and a spoil shows all inputs. The input bits reach no result. Results tie the private reply to the lasting
value through its key and mask, but no claim says that this key is the drawn one or differs from zero. The KEM is a toy whose public key is its secret key. With AES the price of counter mode is that of the first instance, and it
passes 1 within the caps.

**Beside the specification.** Entries stand in streams in a fixed order that is not that of the specification (`Witness.SizeOrder` has this order for the first instance). Points, slots,
nodes and bases of fields are any, and bits have points in the field of 256 elements for each number of holders. Trees have eleven layers with leaves at any distinct positions, and a check
by folds has six levels of eight blocks. The side of the tie modulo `q` is the public reply of a sum place. Replies are numbers that stand for messages. Anchors are any that meet the rule, and `nine` takes those of section 9. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common SeedEngine.Witness
open SeedEngine.Setting (Counts)
open Size (Met caps Block blockCount)

variable (Z : Terms)

/-- **The program meets all rules.** -/
theorem profile_ok : (profile Z).Ok (matching Z) := rules_ok Z _ _ (read_well Z).1 (spare Z _ rfl)

/-- What the one program holds. In each slot holders 0 and 1 have an input, and a kept and an open place have a product. Holder 0 has a claim on two input bits.
The reply toward holder 1 is private, follows the round of the weights and reads a lasting wire. There are outputs. A sum adds entries, and early reads give
bits. All holders deal modulo `q`, and holder 0 also modulo 1021. With folds two rings fold and no place is packed. With no folds the products lie in two bundles. Coins are read by
courses, pages have 1,088 bytes, and the first coin has two keys. -/
def Holds : Prop := let P := program Z
  (∀ x, ∃ y, (profile Z).parse x = some y ∧ y.prog = P) ∧
  (∀ s, (∀ b, P.role (.input b s) = .input (owner Z b) fun o _ => o.priv.1 s) ∧ (∃ φ, P.role (.kept s) = .kept univ φ ∧ φ.prods ≠ []) ∧
    (∃ φ, P.role (.opened s) = .opened univ φ .bare ∧ φ.prods ≠ []) ∧ P.maskSlot (.kept s) = s ∧ P.maskSlot (.opened s) = s ∧ (P.out .res (.inl s)).isSome) ∧
  (P.claim () = some (owner Z false, ⟨[(flag Z false, flag Z true)], []⟩) ∧ ∀ b, P.role (.flag b) = .input (owner Z false) fun o _ => o.priv.2 b) ∧
  (P.target .tag = some (owner Z true) ∧ P.round .tag = P.depth + 1 ∧ P.role .tag = .loose univ ⟨[(key Z, tagged Z)], []⟩ (some (owner Z true)) ∧
    (∀ e, ((tagged Z).lasting .res () e).isSome) ∧ ∀ b, (P.out .whole (.inr b)).isSome) ∧
  (P.role .entered = .sum univ (fun _ _ _ y => y) [] id true ∧ P.early = bitsOf Z) ∧
  (P.dealing true = univ ∧ P.dealing false = {owner Z false} ∧ (G Z).modulus true = .large 9 ∧ (G Z).modulus false = .short 20) ∧
  (if Z.fold = true then P.Folds .two ∧ P.Folds (.odd true) ∧ (∀ p, P.bundle p = none) ∧ (G Z).family = ∅
    else (∀ c, ¬ P.Folds c) ∧ ∀ s, P.bundle (.kept s) = some false ∧ P.bundle (.opened s) = some true) ∧
  Follows (courses Z) P ∧ (hashing Z).Page = (Fin 1088 → Fin 256) ∧ (hashing Z).first.keys = 2

theorem holds : Holds Z := by
  refine ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ => ⟨fun _ => rfl, ⟨_, rfl, nofun⟩, ⟨_, rfl, nofun⟩, rfl, rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun e => by simp [tagged, product, Setting.Wire.held, Setting.Wire.map, Setting.Wire.add, Setting.Wire.last, Setting.Wire.single,
      Setting.Wire.mask, Setting.Wire.family, Setting.Wire.seeds, Setting.Wire.public'], by rintro (_ | _) <;> rfl⟩,
    ⟨rfl, rfl⟩, ⟨filter_true_of_mem fun _ _ => .inl rfl, Finset.ext fun j => Setting.Program.mem_dealing.trans
      ⟨fun h => mem_singleton.2 (h.2.resolve_left nofun), fun h => ⟨mem_univ _, .inr (mem_singleton.1 h)⟩⟩, rfl, rfl⟩, ?_, follows Z, rfl, rfl⟩
  split_ifs with k
  · have folds {c} (e : c ≠ .odd false) : (program Z).Folds c := fun h => List.cons_ne_nil _ _ ((if_pos ⟨k, e⟩).symm.trans h)
    exact ⟨folds nofun, folds fun h => Bool.noConfusion (Ring3.odd.inj h), fun _ => if_pos k, eq_empty_of_forall_notMem fun B h =>
      let ⟨_, x, _⟩ := (mem_family Z).1 h; notMem_empty _ ((Z.folded k).2 ▸ x)⟩
  · exact ⟨fun c h => h (if_neg fun a => k a.1), fun _ => ⟨if_neg k, if_neg k⟩⟩

/-- The numbers in the bound. -/
def sizes : Specified.Sizes := ⟨q ^ 11, 1, 1, 3, 1 / 2 ^ 262, 1 / 2 ^ 260⟩

set_option exponentiation.threshold 600 in
theorem met (L : Long Z) (r : L.streaming.long.Reads (profile Z) (1 / 2 ^ 262) 1) (t : L.streaming.Timed (profile Z) (1 / 2 ^ 262) 1)
    (k : ∀ n, (L.reach n).keys ≤ n) {P : Setup.Setting} (h : P.Ok) : Met L.streaming P (profile Z) (matching Z) sizes caps (2 ^ 126) (2 ^ 112) := by
  have := Z.few
  refine ⟨h, ⟨ok Z, profile_ok Z, by norm_num [sizes, q], SeedEngine.Proof.least_paired (paired Z) ⟨.inl rfl, fun r => r.elim⟩, .inl rfl, r, t,
      (read_well Z).2, L.most k, mem_singleton_self _⟩, fun U hU => mem_singleton.1 hU ▸ Z.within, ⟨paired Z, .inl rfl, fun r => r.elim⟩,
    ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_, ⟨⟨?_, le_rfl, le_rfl, le_rfl, this.trans (by norm_num)⟩, by norm_num⟩, ?_, le_rfl, ?_⟩
  · have x : ((G Z).perStep : ℝ) ≤ 2 ^ 21 := by exact_mod_cast perStep_le Z
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x (Nat.cast_nonneg _)) (by norm_num [sizes])).trans (by norm_num [sizes])
  · change 2 ^ 126 + 2 ^ 126 + 2 ^ 114 + (2 + (Fintype.card (Fin Z.N) + 1) * parts 11) * 2 ^ 114 ≤ 2 ^ 128
    rw [Fintype.card_fin, show parts 11 = 66 from rfl]
    calc _ ≤ 2 ^ 126 + 2 ^ 126 + 2 ^ 114 + (2 + (31 + 1) * 66) * 2 ^ 114 := by gcongr
      _ ≤ _ := by norm_num
  · exact (Fintype.card_fun (α := Fin 64) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos ((Fintype.card_fin _).trans_le this)))

/-- **In the form with Keccak all premises hold together,** among up to 31 holders and for `2¹¹²` calls that read. A seed has three keys of pages under
a name, each from a part of its own, and no part is long. Time shows the refused strings, also those of covers. -/
theorem keccak_met (n h₁ h₂ h₃ F₀) :
    let S := keccak Z
    let L := keccakForm Z (setUp S n h₁ h₂ h₃) F₀
    Met S (setUp S n h₁ h₂ h₃) (profile Z) (matching Z) sizes caps (2 ^ 126) (2 ^ 112) ∧ Ready S n h₁ h₂ h₃ ∧ Holds Z ∧
      (∀ x r U, (S.reach (.inl (.seed r U))).keys = 3 ∧ L.π.count (x, .inl (.seed r U)) = 3) ∧ L.parts = 3 ∧ L.blocks = 0 ∧ (paged Z).Shows :=
  let ⟨a, b⟩ := ready (keccak Z) n h₁ h₂ h₃ (.refl _)
  ⟨met Z _ (keccak_reads Z _) (keccak_timed Z _) (fun _ => le_rfl) a, b, holds Z, fun _ _ _ => ⟨rfl, rfl⟩, rfl, rfl, paged_shows Z⟩

/-- **In the form with AES all premises hold together too.** No label has pages. A seed has three long parts under a name, each in counter mode
with under `2²³` blocks of 128 bits and a key of 256 bits. -/
theorem aes_met (n h₁ h₂ h₃ enc F₀) :
    let S := aes Z
    let L := aesForm Z (setUp S n h₁ h₂ h₃) enc F₀
    Met S (setUp S n h₁ h₂ h₃) (profile Z) (matching Z) sizes caps (2 ^ 126) (2 ^ 112) ∧ Ready S n h₁ h₂ h₃ ∧ Holds Z ∧
      (∀ l, (S.reach l).keys = 0) ∧ (∀ x r U, L.π.count (x, .inl (.seed r U)) = 3 ∧ ∀ i, L.long (L.π.part (x, .inl (.seed r U)) i)) ∧
      L.parts = 3 ∧ L.blocks = blockCount ∧ L.blocks < 2 ^ 23 ∧ Fintype.card L.Blk = 2 ^ 128 ∧ Fintype.card L.κ = 2 ^ 256 ∧ (blocked Z).Shows := by
  obtain ⟨a, b⟩ := ready (aes Z) n h₁ h₂ h₃ (.refl _)
  refine ⟨met Z _ (aes_reads Z _) (aes_timed Z _) (fun _ => Nat.zero_le _) a, b, holds Z, fun l => ?_,
    fun _ _ _ => ⟨rfl, fun _ => trivial⟩, rfl, rfl, (by decide : blockCount < 2 ^ 23), ?_, b.2.1, blocked_shows Z⟩
  · rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> rfl
  · exact (Fintype.card_fun (α := Fin 16) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)

/-- **What the instance lacks.** It has no carried wire, note or covered place and no kept or open place over bits, and it has at most 59 places. -/
theorem lacks : (∀ s, IsEmpty ((G Z).Car s)) ∧ (∀ p j a, (program Z).role p ≠ .note j a) ∧ (∀ p, ¬ (program Z).Opens p .covered) ∧
    (∀ p, (program Z).Checked p → (G Z).sort p = .res) ∧ Fintype.card (G Z).Place ≤ 59 :=
  ⟨fun _ => inferInstanceAs (IsEmpty Empty), fun (p : Place Z.κ) _ _ h => (by cases p <;> cases h), (plain Z (coins Z) (expand Z)).2,
    fun (p : Place Z.κ) h => (by cases p <;> first | rfl | (rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h)),
    (card_place Z).trans_le (show 15 + 4 * Z.κ ≤ 59 by have := Z.slots_le; omega)⟩

end SeedEngine.Specified.Witness.Rich
