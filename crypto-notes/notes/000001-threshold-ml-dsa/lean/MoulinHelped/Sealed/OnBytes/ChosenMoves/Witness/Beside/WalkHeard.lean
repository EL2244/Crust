import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.WalkCut
/-! # The move beside a corrupt member: WalkHeard -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand.Walk
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinHelped.ByteMove.Hand.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_act mem_ps pieceAt private_eq ps_find shape sort0 sort1 spreads st
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open Moulin.Engine (nth)
open MoulinHelped.ByteBlame.Road (isList)
variable {t : Task Tri} {F : List (Field Tri)} {b : Sit → Message Tri} {ν : Sit → Bytes} {ct : Sit → Sit → Bytes}
theorem listed_late (u : Field.nonces ∉ F) (j : Sit) : (F.find? fun f => isList f ∧ j ∈ f.senders t) = listed t F j :=
  List.find?_congr fun f m => by cases f <;> first | exact (u m).elim | simp [isList]
def First (F : List (Field Tri)) : Prop := ∃ R, F = .nonces :: R ∧ ∀ f ∈ R, ¬ isList f
theorem mem_act {j : Sit} : j ∈ t.partyList ++ t.receiverList ↔ j ∈ act t := by simp [Task.partyList, Task.receiverList, act]
theorem listed_first (u : First F) (i j : Sit) :
    (cutOf t F b ν ct i).listed j = (if j ∈ act t then some (.nonces, ν j) else none) ∧ listed t F j = none := by
  obtain ⟨R, rfl, v⟩ := u
  refine ⟨?_, List.find?_eq_none.2 fun f m => ?_⟩
  · rw [listed_eq]
    split_ifs with w
    · rw [List.find?_cons_of_pos (by simpa [isList, Field.senders] using mem_act.2 w)]; rfl
    · rw [List.find?_cons_of_neg (by simpa [isList, Field.senders] using mt mem_act.1 w), List.find?_eq_none.2 fun f m => by simp [v f m]]; rfl
  · rcases List.mem_cons.1 m with rfl | m
    · simp
    · have := v f m; cases f <;> simp_all [isList]
theorem audits_plain (hk : t.slots = 0) : t.audits = t.attempts := by simp [Task.audits, hk]
theorem cands_plain (hk : t.slots = 0) : t.candidates = 2 * t.attempts := by simp only [Task.candidates, audits_plain hk]; omega
theorem heard_eq {l : Link Tri} {w : Wires Tri} {i rid first} (e : l.task = t) (er : l.sid = rid)
    (u : match first with
      | some _ => False
      | none => l.n ≠ 1 ∧ Field.nonces ∉ F) (hk : t.slots = 0) :
    l.common (cutOf t F b ν ct i) w 0 (commonOf t F b ν) = heard t F b ν rid first := by
  have late (v : Field.nonces ∉ F) (j) : (cutOf t F b ν ct i).listed j =
      (listed t F j).map fun f => (f, pack (f.entry t j) ((b j).entry j)) := by
    rw [listed_eq, listed_late v]
    rcases x : listed t F j with _ | f
    · rfl
    have := List.mem_of_find?_eq_some x
    cases f <;> first | exact (v this).elim | rfl
  simp only [Link.common, heard, e, er, audits_plain hk, cands_plain hk, audited_range, nth_zero]
  congr 1
  · rw [find_eq _ _ fun f => by cases f <;> simp [lone], sumOf]
    clear u late
    induction F with
    | nil => rfl
    | cons f F ih => rw [List.findSome?_cons, List.findSome?_cons]; cases f <;> first | exact ih | simp [lone, unpack_pack']
  · rw [find_eq _ _ fun f => by cases f <;> simp [lone]]
    rcases x : List.findSome? _ F with _ | y
    · rfl
    obtain ⟨f, -, x⟩ := List.exists_of_findSome?_eq_some x
    cases f <;> simp [lone] at x
    all_goals (subst x; simp only [Option.elim, unpack_pack']; funext k; simp [MoulinMajority.cut])
  · funext j
    cases first with
    | some f => exact u.elim
    | none => rw [late u.2, listOf]; cases listed t F j <;> simp [unpack_pack']
  · funext j
    cases first with
    | some f => exact u.elim
    | none => simp only [u.1, false_and, if_false, Cut.bytes, late u.2, Option.elim]; cases listed t F j <;> rfl
  · funext g n; simp
end MoulinHelped.Moved.ByteMove.Hand.Walk
