import Gyre.Async.Quantum.Proof.Hashed.KeepBase
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Gyre.Async.Hashed.Keep
open Gyre.Async Function Gyre.Async.Hashed.Opn
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {O : Opn P A}
variable [Inj O]
variable (x : Proc P A)
theorem findSome_proc {β : Type} (f f' : Fact P A → Option β) (t : β → β)
    (h : ∀ y, f' (O.fact x.party y) = (f y).map t) :
    (O.proc x).mem.findSome? f' = (x.mem.findSome? f).map t := by
  simp only [Opn.proc, List.findSome?_map, List.map_findSome?, comp_def, h]
theorem findSome_same {β : Type} (f : Fact P A → Option β) (h : ∀ y, f (O.fact x.party y) = f y) :
    (O.proc x).mem.findSome? f = x.mem.findSome? f := by
  simp only [Opn.proc, List.findSome?_map, comp_def, h]
theorem any_proc (f f' : Fact P A → Bool) (h : ∀ y, f' (O.fact x.party y) = f y) : (O.proc x).mem.any f' = x.mem.any f := by
  simp only [Opn.proc, List.any_map, comp_def, h]
theorem lg_proc (s : Sid P A) : (O.proc x).lg s = (x.lg s).map (O.entry) := rfl
theorem has_fact (y : Fact P A) : (O.proc x).has (O.fact x.party y) = x.has y := by
  simp only [Proc.has, Opn.proc, List.mem_map_of_injective (fact_inj x.party)]
theorem frames_proc (s : Sid P A) (h : ℕ) :
    (O.proc x).frames s h = (x.frames s h).map (O.pay s h) := by
  simp only [Proc.frames, Opn.proc, List.filterMap_map, List.map_filterMap]
  congr 1
  funext y
  cases y with
  | got s' h' p =>
    simp only [comp_def, Opn.fact]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rfl
    · rfl
  | _ => rfl
theorem frame_proc (s : Sid P A) (h : ℕ) (nm : Name) :
    (O.proc x).frame s h nm = (x.frame s h nm).map (O.pay s h) := by
  simp only [Proc.frame, frames_proc, List.find?_map, comp_def, pay_name]
theorem firstHd_proc (s : Sid P A) (b i : ℕ) : (O.proc x).firstHd s b i = (x.firstHd s b i).map (O.hd) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem goodOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) : (O.proc x).goodOn s i (O.hd H) = x.goodOn s i H := by
  rw [← Option.map_id' (x := x.goodOn s i H)]
  exact findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, hd_inj.eq_iff]
theorem keyedOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) : (O.proc x).keyedOn s i (O.hd H) = x.keyedOn s i H := by
  rw [← Option.map_id' (x := x.keyedOn s i H)]
  exact findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, hd_inj.eq_iff]
theorem ptsOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) : (O.proc x).ptsOn s i (O.hd H) = x.ptsOn s i H := by
  rw [← Option.map_id' (x := x.ptsOn s i H)]
  exact findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, hd_inj.eq_iff]
theorem dealtAt_proc (s : Sid P A) (b : ℕ) : (O.proc x).dealtAt s b = (x.dealtAt s b).map fun z => (z.1, O.hd z.2) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, apply_ite (Option.map _)] <;> rfl
theorem dealtHd_proc (s : Sid P A) (b : ℕ) : (O.proc x).dealtHd s b = (x.dealtHd s b).map (O.hd) := by
  simp only [Proc.dealtHd, dealtAt_proc, Option.map_map]
  rfl
theorem lastSaid_proc (s : Sid P A) (b : ℕ) : (O.proc x).lastSaid s b = (x.lastSaid s b).map (O.stmt) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem heldDec_proc (s : Sid P A) (k : Dec) : (O.proc x).heldDec s k = (x.heldDec s k).map (O.entry) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, apply_ite (Option.map _), entry_dec] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem openedAt_proc (s : Sid P A) (st : Step) : (O.proc x).openedAt s st = x.openedAt s st :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem openedAll_proc (s : Sid P A) (sts : List Step) : (O.proc x).openedAll s sts = x.openedAll s sts := by
  simp only [Proc.openedAll, openedAt_proc]
theorem usedStep_proc (s : Sid P A) (st : Step) (run : ℕ) : (O.proc x).usedStep s st run = x.usedStep s st run :=
  any_proc x _ _ fun y => by cases y <;> rfl
theorem heldDigest_proc (s : Sid P A) (st : Step) :
    (O.proc x).heldDigest s st = (x.heldDigest s st).map (O.dg) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem echoedDigest_proc (s : Sid P A) (st : Step) :
    (O.proc x).echoedDigest s st = (x.echoedDigest s st).map (O.dg) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem heldProof_proc (s : Sid P A) (st : Step) (run j : ℕ) :
    (O.proc x).heldProof s st run j = (x.heldProof s st run j).map (O.pf s st run j) :=
  findSome_proc x _ _ _ fun y => by
    cases y <;> simp only [Opn.fact, Option.map_none]
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rfl
    · rfl
theorem endsAt_proc (s : Sid P A) (st : Step) (run j : ℕ) : (O.proc x).endsAt s st run j = x.endsAt s st run j :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem givenBy_proc (q : P) (s : Sid P A) : (O.proc x).givenBy q s = x.givenBy q s :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem decodedAt_proc (s : Sid P A) : (O.proc x).decodedAt s = x.decodedAt s :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem has_ok (y : Task P A) : (O.proc x).has (.ok y) = x.has (.ok y) := has_fact x (.ok y)
theorem approvesTask_proc (s : Sid P A) : (O.proc x).approvesTask s = x.approvesTask s := by
  simp only [Proc.approvesTask, has_ok]
theorem startedOn_proc (s : Sid P A) (st : Step) (run : ℕ) :
    (O.proc x).startedOn s st run = (x.startedOn s st run).map O.pub :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [Opn.fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem provedIn_proc (s : Sid P A) (st : Step) (run : ℕ) : (O.proc x).provedIn s st run = x.provedIn s st run :=
  any_proc x _ _ fun y => by cases y <;> rfl
theorem vecOf_proc (s : Sid P A) (h : ℕ) (nm : Name) : (O.proc x).vecOf s h nm = x.vecOf s h nm := by
  simp only [Proc.vecOf, frame_proc, Option.bind_map]
  congr 1
  funext y
  cases y <;> rfl
theorem frame_name {s : Sid P A} {h : ℕ} {nm : Name} {p : Pay P A} (e : x.frame s h nm = some p) : p.name = nm := by
  simpa using List.find?_some e
theorem firstProof_proc (s : Sid P A) (st : Step) (run j : ℕ) :
    (O.proc x).firstProof s st run j = (x.firstProof s st run j).map (O.pf s st run j) := by
  simp only [Proc.firstProof, frame_proc]
  cases e : x.frame s j (if run = 1 then 22 else 13, some st, run, 0) with
  | none => rfl
  | some y =>
    have hn := frame_name x e
    cases y <;> first
      | rfl
      | (simp only [Pay.name, Prod.mk.injEq, Option.some.injEq] at hn; obtain ⟨-, rfl, rfl, -⟩ := hn; rfl)
theorem echoesPart_proc (s : Sid P A) (st : Step) (run j h : ℕ) (pf : Proof P A) :
    (O.proc x).echoesPart s st run j h (O.pf s st run j pf) = x.echoesPart s st run j h pf := by
  simp only [Proc.echoesPart, frame_proc, Option.any_map]
  congr 1
  funext y
  cases y <;> rfl
theorem madeTo_proc (s : Sid P A) (j l : ℕ) (nm : Name) : (O.proc x).madeTo s j l nm = x.madeTo s j l nm := by
  simp only [Proc.madeTo, frame_proc, Option.isSome_map]
  congr 1
  exact any_proc x _ _ fun y => by cases y <;> simp [Opn.fact, pay_name]
theorem dropWhile_map_of {α β : Type} (f : α → β) (p : β → Bool) (p' : α → Bool) (h : ∀ a, p (f a) = p' a) (l : List α) :
    (l.map f).dropWhile p = (l.dropWhile p').map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.dropWhile_cons, h]
    split <;> simp_all
theorem bans_map (l : List (Fact P A)) (q : P) (y : Proc P A) :
    ({ y with mem := l.map (O.fact x.party) } : Proc P A).bans q = ({ y with mem := l } : Proc P A).bans q := by
  simp only [Proc.bans, List.any_map]
  congr 1
  funext z
  cases z <;> rfl
theorem saysGood_proc (s : Sid P A) (i : ℕ) (H : Header P A) :
    (O.proc x).saysGood s i (O.hd H) = x.saysGood s i H := by
  simp only [Proc.saysGood, goodOn_proc]
  congr 2
  rw [show (O.proc x).mem = x.mem.map (O.fact x.party) from rfl, dropWhile_map_of (O.fact x.party) _
    (fun y => match y with | .good s' i' H' .. => !decide (s' = s ∧ i' = i ∧ H' = H) | _ => true)
    (fun y => by cases y <;> simp [Opn.fact, hd_inj.eq_iff])]
  congr 1
  funext q
  exact bans_map x _ q _
theorem current_proc (c c' : Ctx K A P) (s : Sid P A) : c'.current (O.proc x) s = c.current x s := by
  simp only [Ctx.current, lg_proc, isOpen_map]
theorem joinedAt_proc (s : Sid P A) : (O.proc x).joinedAt s = x.joinedAt s :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem live_proc (c c' : Ctx K A P) (s : Sid P A) : c'.live (O.proc x) s = c.live x s := by
  simp only [Ctx.live, current_proc x c c', joinedAt_proc]
theorem proc_party : (O.proc x).party = x.party := rfl
theorem mem_proc : (O.proc x).mem = x.mem.map (O.fact x.party) := rfl
variable {x} {au au' : P → Signed P A → Bool}
theorem stmtsOf_proc (ha : ∀ q b, au' q (O.signed b) = au q b) (s : Sid P A) (b l : ℕ) :
    Ctx.stmtsOf .none au' (O.proc x) s b l = (Ctx.stmtsOf .none au x s b l).map (O.stmt) := by
  unfold Ctx.stmtsOf
  rw [mem_proc, List.flatMap_map, List.map_flatMap]
  congr 1; funext y
  cases y with
  | got s' h pay =>
    simp only [Opn.fact]
    cases pay with
    | stmt st =>
      simp only [Opn.pay, stmt_b]
      by_cases hc : s' = s ∧ h = l ∧ st.b = b <;> simp [hc]
    | answer b' D ls =>
      simp only [Opn.pay, Opn.sts, List.filter_map, List.map_map]
      split_ifs
      · simp [Function.comp_def, stmtOk_stmt .none ha]
      · simp
    | _ => simp [Opn.pay]
  | _ => simp [Opn.fact]

section
variable (ha : ∀ q b, au' q (O.signed b) = au q b)
include ha
theorem firstGood_proc (s : Sid P A) (l i : ℕ) (H : Header P A) :
    Ctx.firstGood .none au' (O.proc x) s l i (O.hd H) = (Ctx.firstGood .none au x s l i H).map (O.stmt) := by
  unfold Ctx.firstGood
  rw [hd_b, stmtsOf_proc ha, ← List.map_reverse, List.find?_map]
  simp only [Function.comp_def, goodOn_stmt]
theorem countsGood_proc (s : Sid P A) (j l i : ℕ) (H : Header P A) :
    Ctx.countsGood .none au' (O.proc x) s j l i (O.hd H) = Ctx.countsGood .none au x s j l i H := by
  simp only [Ctx.countsGood, saysGood_proc, firstGood_proc ha, Option.isSome_map]
theorem goodCount_proc (s : Sid P A) (j i : ℕ) (H : Header P A) :
    Ctx.goodCount .none au' (O.proc x) s j i (O.hd H) = Ctx.goodCount .none au x s j i H := by
  simp only [Ctx.goodCount, countsGood_proc ha]
theorem saysDone_proc (s : Sid P A) (j i : ℕ) (H : Header P A) :
    Ctx.saysDone .none au' (O.proc x) s j i (O.hd H) = Ctx.saysDone .none au x s j i H := by
  simp only [Ctx.saysDone, saysGood_proc, countsGood_proc ha, madeTo_proc, hd_b]
theorem aboutNow_proc (s : Sid P A) (b j : ℕ) :
    Ctx.aboutNow .none au' (O.proc x) s b j = (Ctx.aboutNow .none au x s b j).map (·.map (say O)) := by
  simp only [Ctx.aboutNow, List.map_map, firstHd_proc]
  refine List.map_congr_left fun i _ => ?_
  cases h : x.firstHd s b i <;> simp [h, say, saysGood_proc, saysDone_proc ha]
end
theorem lagged_map (left undone : List ℕ) (about : List (Option (Say P A))) :
    lagged left undone (about.map (·.map (say O))) = (lagged left undone about).map (·.map (say O)) := by
  simp only [lagged, List.zipIdx_map, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  rcases y with ⟨_ | z, k⟩
  · simp [Option.filter]
  · by_cases h : k + 1 ∈ left
    · simp [Option.filter, h]
    · simp [Option.filter, h, say]
end Gyre.Async.Hashed.Keep
