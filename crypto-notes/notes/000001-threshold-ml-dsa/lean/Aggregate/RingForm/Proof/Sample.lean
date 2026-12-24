import Aggregate.Honest.Proof.Met
import Aggregate.RingForm.Proof.Complete
import Aggregate.RingForm.Statement.Sample
import Aggregate.Unregistered.Proof.SampleCounted
open Aggregate.Honest.Value Aggregate.Iop.Entries Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim

/-! # The test on the ring form's sample gives the relation -/

noncomputable section
namespace Aggregate.RingForm.Sample
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Reader Aggregate.Iop.KeyLists Aggregate.Iop.Fidelity Aggregate.Honest Aggregate.RingForm.Outer

theorem listSize_claim : listSize claim.com = 4 := by decide +kernel
theorem opens : Opens claim.com := by
  have hu : unitOf claim.com := by unfold unitOf; decide +kernel
  unfold Opens totalOf weightOf
  simp only [listSize_claim, hu, if_true]
  exact ⟨by decide +kernel, by decide +kernel, by omega, by omega, rfl, by simp, by simp, by simp⟩
theorem entry : claim.entries 0 = ⟨0, 0, {0, 2}⟩ := by
  have : claim.entries 0 = entryOf [0, 5] := by
    rw [Claim.entries, show claim.shown = claim.com from rfl, listSize_claim]
    rfl
  rw [this, entryOf]
  congr 1

variable {F₀ : Fixed Nw} {file P sol}
theorem named (F : Fixed Nw) : claim.names F 0 = (⟨0, 0, {0, 2}⟩, [message, message]) := by
  show (claim.entries 0, Call.msgList claim.call (classOf (listSize claim.com)) (claim.entries 0)) = _
  rw [entry, listSize_claim, Call.msgList, show ({0, 2} : Finset ℕ).sort (· ≤ ·) = [0, 2] by
    rw [show ({0, 2} : Finset ℕ) = [0, 2].toFinset from rfl]
    exact (List.toFinset_sort _ (by decide)).2 (by decide)]
  rfl

theorem digest (i : Fin 7) : (fixed F₀ file P sol).dig (saltOf claim.com) (MessageClaim.code [message, message]) i =
    (words.getD (216 + i) 0).toFin := by
  have hc : MessageClaim.code [message, message] = [0xe0002, 0x6273657361630500, 0x37206b636f6c] := by
    simp only [MessageClaim.code, runs, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← chunks_eq 14 message (by decide)]
    decide +kernel
  have hs : ∀ j < 7, ((saltOf claim.com).getD j 0).val = ((words.drop 16).getD j 0).toNat := by decide +kernel
  have hd : ∀ i : Fin 7, (Reg.counted (words.drop 16) 0x29 [0xe0002, 0x6273657361630500, 0x37206b636f6c]).getD i 0 =
    words.getD (216 + i) 0 := by decide +kernel
  have e : ∀ s code, (fixed F₀ file P sol).dig s code i = KeyLists.wd (Ran.num ((Built.hashed limbs
    (fun j : Fin 7 => Fields.word (s.getD j 0).val) 1 0x29 (code.map fun w => Fields.word w.toNat)).getD i 0)) := fun _ _ => rfl
  rw [hc, e, ← hd, ← Reg.toFin_num, Built.hashed, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    ← Reg.counted_eq (s := Shown.wide fun j : Fin 7 => Fields.word ((saltOf claim.com).getD j 0).val)
      (fun j hj => by rw [Shown.wide, dif_pos hj, hs j hj]; rfl) _ _ i.2, Transcript.hashT]
  simp only [if_true, List.length_cons, List.length_map, List.length_nil, zero_mul, add_zero]
  rfl

theorem statement_eq (hk : ∀ i : Fin 7, F₀.key 19 i = (words.getD (2 + i) 0).toFin) : let F := fixed F₀ file P sol
    stmtFor F (X F) claim.com 19 (claim.names F) (claim.acc F) = words.map (·.toFin) := by
  intro F
  have e : claim.acc F = pt (((List.range 45).filter (· ∉ [0, 24])).flatMap fun i =>
      ((words.drop (32 + 4 * i)).take 4).map (·.toFin)) := by
    rw [Claim.acc, show claim.shown = claim.com from rfl, listSize_claim, ← Built.Toy.words_enc (List.flatMap _ _),
      ← Aggregate.Outer.bytes_eq]
    rfl
  have k : F.key 19 = fun i : Fin 7 => (words.getD (2 + i) 0).toFin := funext hk
  have p : (X F).payload ((X F).shape 19) ((X F).k 19) claim.com (claim.names F) = bitWords {0, 2} 4 ++
      List.ofFn fun i : Fin 7 => (words.getD (216 + i) 0).toFin := by
    rw [show (X F).shape 19 = ⟨8, 8⟩ from rfl, show (X F).k 19 = 1 from rfl]
    show (List.range 1).flatMap (fun c => (List.range 0).map (fun l => KeyLists.wd ((claim.names F c).1.t.testBit l).toNat) ++
      bitWords (claim.names F c).1.bm 4 ++ List.ofFn (F.dig (saltOf claim.com) (MessageClaim.code (claim.names F c).2))) = _
    rw [List.range_one, List.flatMap_singleton, named, funext digest]
    rfl
  rw [stmtFor, p, statement, e, k, show (X F).shape 19 = ⟨8, 8⟩ from rfl]
  decide +kernel

theorem rows_of {F : Fixed Nw} {sol b st w} (h : (sysOf (closed F sol) b st).Witness w) : (closed F sol).rows b w :=
  ⟨h.1, h.2.1.1, h.2.1.2.1, h.2.2⟩

theorem of_met (hk : ∀ i : Fin 7, F₀.key 19 i = (words.getD (2 + i) 0).toFin) {ly L w} (hl : Rec.lays.lookup 19 = some ly)
    (hL : Tie.read (file 19) = some L)
    (h : Run.Met ly L words 8 1 (fun _ j i => if j < 18 then (Value.wordsOf message).getD i 0 else 0) w) : let F := fixed F₀ file P sol
    Relation F claim w ∧ Hashed.Completes (opened F) claim (2 ^ 34) (1 / 2 ^ 35) := by
  intro F
  let st := words.map (·.toFin)
  have e : ly = Tie.layOf (sysOf F 19 st) := Option.some.inj (hl.symm.trans (by rfl))
  subst e
  have hM : (sysOf F 19 st).Ms = Tie.mats L := by
    show (Tie.read (file 19)).elim _ Tie.mats = _
    rw [hL]; rfl
  have hw := h.witness _ _ rfl hM (List.map_map.trans rfl) rfl rfl
  have hc := h.claim _ hM rfl
  have step : Entry.Step4 ⟨0, 0, {0, 2}⟩ ⟨8, 8⟩ 4 := by unfold Entry.Step4; decide
  have rel : Relation F claim w := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [listSize_claim]
      refine ⟨by show _ ∧ _; decide, by show ∀ _ ∈ _, _; decide, fun c hc => ?_, fun c hc => ?_, fun r hr => ?_⟩
      · obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
        rw [entry]; exact step
      · obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
        rw [entry]; exact one_pos
      · obtain rfl : r = 0 := Nat.lt_one_iff.1 hr
        show _ = ({c ∈ range 1 | (claim.entries c).r = 0}).biUnion fun c => (claim.entries c).indices ⟨8, 8⟩
        rw [range_one, filter_singleton, entry, if_pos rfl, singleton_biUnion, entry]
        decide
    rw [Claim.bundle, show claim.cls = 19 from rfl]
    have serves : (X F).Serves 19 4 := ⟨show Outer.table.lookup 19 ≠ none by decide, rfl, by omega, by omega⟩
    refine ⟨listSize_claim ▸ serves, fun c hc => ?_, ?_, rows_of hw, trivial, ?_⟩
    · obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
      have := named F
      dsimp only
      rw [this, listSize_claim]
      exact ⟨step, rfl, by decide⟩
    · rw [statement_eq hk]
      exact fun i hi => (hw.2.1.2.2 i hi).trans (getD_word _ _)
    · rw [statement_eq hk]
      have g : ∀ n, (((words.map (·.toFin)).getD n 0 : Word) : ℕ) = (words.getD n 0).toNat := fun n => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases words[n]? <;> rfl
      simp only [AccTrue, Fixed.low4, g]
      refine Eq.trans ?_ hc
      refine congrArg₂ (· + ·) rfl (congrArg (ClaimFold.entrySum _ _ · _) ?_)
      refine List.flatMap_congr fun c hc => ?_
      obtain rfl : c = 0 := Nat.lt_one_iff.1 (List.mem_range.1 hc)
      have t : MessageClaim.word [message, message] = fun j i => if j < 18 then (Value.wordsOf message).getD i 0 else 0 := by
        funext j i
        rw [← rowOf_eq, Value.rowOf]
        split_ifs with a b c c
        · rfl
        · exact (c a).elim
        · obtain h | h : j - 16 = 0 ∨ j - 16 = 1 := by omega
          all_goals rw [h]; rfl
        · exact (c a).elim
        · exact (a ‹_›).elim
        · rfl
      simp only [named, t]
      rfl
  exact ⟨rel, Proof.complete _ sol claim _ opens (by
    rw [listSize_claim]
    show claim.bytes.length = 1 + 1 * entryLen 4 + 32 * (cz ⟨8, 8⟩ + 24)
    decide +kernel) rel⟩

theorem witnessed : Witnessed := by
  intro F₀ file P sol W hk ht
  obtain ⟨ly, L, hl, hL, h⟩ : ∃ ly L, Rec.lays.lookup 19 = some ly ∧ Tie.read (file 19) = some L ∧ _ := by
    unfold test at ht
    split at ht
    · exact ⟨_, _, ‹_›, ‹_›, ht⟩
    · cases ht
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain rfl : _ = ly := Option.some.inj hl
  exact of_met hk hl hL (.of_test hL (by omega) (by decide) (by decide) h1 h2)

theorem shown {list ly w} (hl : Rec.lays.lookup 19 = some ly) (h : ∃ L, Tie.read list = some L ∧
    Run.Met ly L words 8 1 (fun _ j i => if j < 18 then (Value.wordsOf message).getD i 0 else 0) w) : Shown list := by
  rintro F₀ file P sol rfl hk
  obtain ⟨L, hL, h⟩ := h
  exact (of_met (P := P) (sol := sol) hk hl hL h).imp_left fun r => ⟨_, r⟩

end Aggregate.RingForm.Sample
