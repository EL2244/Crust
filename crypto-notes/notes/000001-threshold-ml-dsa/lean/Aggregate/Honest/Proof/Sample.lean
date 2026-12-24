import Aggregate.Honest.Proof.Complete
import Aggregate.Honest.Proof.Test
import Aggregate.Honest.Statement.Sample
open Aggregate.Honest.Permutation Aggregate.Honest.Value Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Indices Aggregate.Iop.Mod.Scheme Aggregate.Reader.Mod

/-! # The test on the sample gives the relation -/

noncomputable section
namespace Aggregate.Honest.Sample
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Outer Aggregate.Iop.Mod.Scheme Aggregate.Iop.Fidelity
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Fidelity.End (fixed)

theorem listSize_claim : listSize claim.com = 3 := by decide +kernel
theorem opens : Mod.Opens claim.com := by
  have hu : unitOf claim.com := by unfold unitOf; decide +kernel
  unfold Mod.Opens totalOf weightOf
  simp only [listSize_claim, hu, if_true]
  exact ⟨by decide +kernel, by decide +kernel, by omega, by omega, rfl, by simp, by simp, by simp⟩
theorem entry : claim.entries 0 = ⟨0, 0, {0, 2}⟩ := by
  have : claim.entries 0 = entryOf [0, 5] := by
    rw [Claim.entries, show claim.shown = claim.com from rfl, listSize_claim]
    rfl
  rw [this, entryOf]
  congr 1
theorem roll : (names (shape 18) claim.call claim.entries 0).2 = [message, message] := by
  simp only [names, entry, Class.msgList]
  rw [show ({0, 2} : Finset ℕ).sort (· ≤ ·) = [0, 2] by
    rw [show ({0, 2} : Finset ℕ) = [0, 2].toFinset from rfl]
    exact (List.toFinset_sort _ (by decide)).2 (by decide)]
  rfl

/-- The one call that hashes the messages: its input, and its columns. -/
def input : List UInt64 := [3, 0xd0002, 0x6c626f6d65640400, 0x37206b636f] ++ List.replicate 12 0 ++ (words.drop 16).take 6 ++
  [0x290001, words.getD 22 0]
@[inherit_doc input]
def unit (v : ℕ) : UInt64 :=
  let c := v - unitCol 0 0
  if c < 49 then input.getD c 0 else ⟨(run 1 (run 0 (keep (Permutation.input (fun v => input.getD (v - unitCol 0 0) 0) 0)) 6)
    6).getD (if c < 56 then c - 49 else c - 39) 0⟩
theorem unit_ok : Permutation.unit unit 0 = true ∧ ∀ i < 7, unit (unitCol 0 (49 + i)) = words.getD (220 + i) 0 := by decide +kernel

theorem num_wd (x : UInt64) : KeyLists.wd (Ran.num (Fidelity.wd x)) = x.toFin := by
  have h : ∃ w < 2 ^ 64, Fidelity.wd x = Fields.word w := ⟨_, x.toNat_lt, rfl⟩
  rw [Ran.num, dif_pos h, ← word_injOn x.toNat_lt h.choose_spec.1 h.choose_spec.2]
  exact Fin.ext (Nat.mod_eq_of_lt x.toNat_lt)

theorem unit_in : ∀ c < 24, unit (unitCol 0 c) = input.getD c 0 := by decide +kernel
theorem hashed_eq (i : Fin 7) : (Built.hashed limbs (fun j : Fin 7 => Fields.word (words.getD (16 + j) 0).toNat) 1 0x29
    (([0xd0002, 0x6c626f6d65640400, 0x37206b636f] : List (BitVec 64)).map fun w => Fields.word w.toNat)).getD i 0 =
    Fidelity.wd (words.getD (220 + i) 0) := by
  rw [← unit_ok.2 i i.2, show Fidelity.wd (unit _) = _ from unit_sound unit_ok.1 (49 + i) (by omega) (by omega),
    Built.hashed, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  generalize hs : (fun j : Fin 7 => Fields.word (words.getD (16 + j) 0).toNat) = s
  have s' : ∀ j (hj : j < 7), Shown.wide s j = Fidelity.wd (words.getD (16 + j) 0) := fun j hj => by
    rw [Shown.wide, dif_pos hj, ← hs]; rfl
  refine congrArg (limbs.U · _) (funext fun c => ?_)
  by_cases h : c < 24
  · have x : Fields.word 1 + Fields.word (41 * 2 ^ 16 + 0 * 2 ^ 40) = Fidelity.wd 0x290001 := (wd_xor 1 0x290000).symm
    simp only [if_pos h, unit_in c h, if_true]
    interval_cases c
    iterate 4 rfl
    iterate 12 exact wd_zero.symm
    exacts [s' 0 (by omega), s' 1 (by omega), s' 2 (by omega), s' 3 (by omega), s' 4 (by omega), s' 5 (by omega), x,
      s' 6 (by omega)]
  · simp only [if_neg h, if_neg (show ¬ c < 16 by omega)]

variable {F₀ : Mod.Scheme.Fixed Nw} {file P sol}
theorem dig_eq (s code i) : (fixed F₀ file P sol).dig s code i = KeyLists.wd (Ran.num ((Built.hashed limbs
    (fun j : Fin 7 => Fields.word (s.getD j 0).val) 1 0x29 (code.map fun w => Fields.word w.toNat)).getD i 0)) := rfl

theorem digest (i : Fin 7) : (fixed F₀ file P sol).dig (saltOf claim.com) (MessageClaim.code [message, message]) i =
    (words.getD (220 + i) 0).toFin := by
  have hc : MessageClaim.code [message, message] = [0xd0002, 0x6c626f6d65640400, 0x37206b636f] := by
    simp only [MessageClaim.code, runs, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← chunks_eq 13 message (by decide)]
    decide +kernel
  have hs : ∀ j < 7, ((saltOf claim.com).getD j 0).val = (words.getD (16 + j) 0).toNat := by decide +kernel
  rw [hc, dig_eq, funext fun j : Fin 7 => congrArg Fields.word (hs j j.2), hashed_eq, num_wd]

theorem statement_eq (hk : ∀ i : Fin 7, F₀.key 18 i = (words.getD (2 + i) 0).toFin) :
    Mod.Scheme.statement (fixed F₀ file P sol) claim.com 18 (names (shape 18) claim.call claim.entries) claim.acc =
      words.map (·.toFin) := by
  have e : claim.acc = pt (((List.range 46).filter (· ∉ [0, 6, 25])).flatMap fun i =>
      ((words.drop (32 + 4 * i)).take 4).map (·.toFin)) := by
    rw [Claim.acc, show claim.shown = claim.com from rfl, listSize_claim, ← Built.Toy.words_enc (List.flatMap _ _), ← bytes_eq]
    rfl
  have k : (fixed F₀ file P sol).key 18 = fun i : Fin 7 => (words.getD (2 + i) 0).toFin := funext hk
  have l : innerCount 18 = 1 := rfl
  simp only [Mod.Scheme.statement, payload, l, List.range_one, List.flatMap_cons, List.flatMap_nil, roll, funext digest, e, k]
  simp only [names, entry]
  decide +kernel

theorem of_witness (hk : ∀ i : Fin 7, F₀.key 18 i = (words.getD (2 + i) 0).toFin) {w}
    (hw : (Mod.Scheme.sysOf (fixed F₀ file P sol) 18 (words.map (·.toFin))).Witness w)
    (hc : let el (i : ℕ) := of4 (words.getD (32 + 4 * i) 0).toNat (words.getD (32 + 4 * i + 1) 0).toNat
            (words.getD (32 + 4 * i + 2) 0).toNat (words.getD (32 + 4 * i + 3) 0).toNat
      (Mod.Scheme.sysOf (fixed F₀ file P sol) 18 (words.map (·.toFin))).tab (fun k => el (45 - 1 - k)) + entrySum 20 19
        (mtEntries 8 1 fun _ j i => if j < 66 then (Value.wordsOf message).getD i 0 else 0) (fun k => el (45 - 1 - k)) =
        el 45) : let F := fixed F₀ file P sol
    Relation F claim w ∧ Hashed.Completes (opened F) claim (2 ^ 34) (1 / 2 ^ 35) := by
  intro F
  have steps : Steps (shape 18) 3 1 claim.call claim.entries := by
    refine ⟨trivial, show message.length ≤ 207 by decide, fun c hc => ?_, fun c hc => ?_⟩ <;> obtain rfl : c = 0 := by omega
    · rw [entry, Class.Step4]; decide
    · rw [entry]
  have rel : Relation F claim w := by
    refine ⟨rfl, listSize_claim ▸ steps, ?_⟩
    show Mod.Scheme.Passes F claim.com ⟨18, names (shape 18) claim.call claim.entries, claim.acc, _⟩
    refine ⟨listSize_claim ▸ ⟨show Mod.Scheme.table.lookup 18 ≠ none by decide, rfl, by omega, by omega⟩, fun c hc => ?_, ?_, ⟨hw.1, hw.2.1.1, hw.2.1.2.1, hw.2.2⟩, ?_⟩
    · obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
      refine ⟨listSize_claim ▸ steps.2.2.1 0 one_pos, ?_, ?_⟩
      · rw [roll]; simp only [names, entry]; rfl
      · rw [roll]; decide
    · rw [statement_eq hk]
      exact fun i hi => (hw.2.1.2.2 i hi).trans (getD_word _ _)
    · rw [statement_eq hk]
      have g : ∀ n, (((words.map (·.toFin)).getD n 0 : Word) : ℕ) = (words.getD n 0).toNat := fun n => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases words[n]? <;> rfl
      simp only [Mod.Scheme.AccTrue, Mod.Scheme.Fixed.low4, g]
      refine Eq.trans ?_ hc
      refine congrArg₂ (· + ·) rfl (congrArg (entrySum _ _ · _) ?_)
      refine List.flatMap_congr fun c hc => ?_
      obtain rfl : c = 0 := Nat.lt_one_iff.1 (List.mem_range.1 hc)
      have t : Mod.Scheme.word [message, message] = fun j i => if j < 66 then (Value.wordsOf message).getD i 0 else 0 := by
        funext j i
        unfold Mod.Scheme.word
        rw [wordsOf_eq]
        split_ifs with a b b
        · rw [show [message, message].getD (j - 64) [] = message by
            obtain h | h : j - 64 = 0 ∨ j - 64 = 1 := by omega
            all_goals rw [h]; rfl]
          rfl
        · exact (b a).elim
        · exact (a b).elim
        · rfl
      simp only [roll, t]
      rfl
  exact ⟨rel, Proof.complete _ sol claim _ ⟨opens, by rw [listSize_claim]; decide +kernel⟩ rel⟩

theorem witnessed : Witnessed := by
  intro F₀ file P sol W hk ht F
  obtain ⟨ly, L, hl, hL, h⟩ : ∃ ly L, Mod.Fidelity.Tie.lays.lookup 18 = some ly ∧ Tie.read (file 18) = some L ∧ _ := by
    unfold test at ht
    split at ht
    · exact ⟨_, _, ‹_›, ‹_›, ht⟩
    · cases ht
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  let st := words.map (·.toFin)
  have e : ly = Tie.layOf (Mod.Scheme.sysOf F 18 st) := Option.some.inj (hl.symm.trans (by rfl))
  subst e
  have hM : (Mod.Scheme.sysOf F 18 st).Ms = Tie.mats L := by
    show (Tie.read (file 18)).elim _ Tie.mats = _
    rw [hL]; rfl
  exact of_witness hk (Run.sound _ _ L W words rfl hM (List.map_map.trans rfl) h1)
    (Run.claim_sound hL hM (by omega) (show 8 + 2 ≤ 20 by decide) (show 11 ≤ 19 by decide) h2)

end Aggregate.Honest.Sample
