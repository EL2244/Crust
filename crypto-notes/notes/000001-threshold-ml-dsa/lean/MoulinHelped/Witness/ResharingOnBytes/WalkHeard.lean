import MoulinHelped.Proof.ByteAudit
import MoulinHelped.Witness.ResharingOnBytes.WalkCut
noncomputable section
namespace MoulinHelped.ByteMove.Hand.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open Moulin.Engine (nth)
open MoulinHelped.ByteBlame.Road (isList)
variable {t : Task Tri} {F : List (Field Tri)} {b : Sit → Message Tri} {ν : Sit → Bytes} {ct : Sit → Sit → Bytes}

theorem nth_zero (i : ℕ) : nth (0 : Stream) i = 0 := by unfold nth; split <;> rfl
theorem kept_zero {m : ℕ} (u : 0 < m) (start : ℕ) : (Stream.kept 0 m start).headD 0 = (0, 0) := by
  have z (a n : ℕ) : integer (Stream.read 0 a n) = 0 := by
    simp only [Stream.read, nth_zero]
    induction List.range n <;> simp_all [integer]
  unfold Stream.kept
  dsimp only
  rw [show 2 ^ 22 + 1024 = (2 ^ 22 + 1023) + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simp [z, u])]
  simp [z]
theorem audited_zero : ∀ (K : ℕ) (l : List ℕ) (start : ℕ), K ≤ l.length → (audited 0 K l start).1 = (l.take K).toFinset
  | 0, _, _, _ => by simp [audited]
  | K + 1, [], _, u => by simp at u
  | K + 1, a :: l, st, u => by
    rw [audited_succ, kept_zero (by simp)]
    simp [audited_zero K l _ (by simpa using u)]
theorem audited_range (K : ℕ) : (audited 0 K (List.range (2 * K)) 0).1 = range K := by
  rw [audited_zero K _ _ (by simp; omega), List.take_range, min_eq_left (by omega)]; ext; simp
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
      | some f => l.n = 1 ∧ First F ∧ (∀ j ∈ act t, ∃ l' ∈ w.links.find? fun x => x.party = j ∧ ν j = x.nonce, l'.first = f j) ∧
          ∀ x ∈ w.links, x.party ∈ act t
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
    | some f => rw [(listed_first u.2.1 i j).1, listOf, (listed_first (b := b) (ν := ν) (ct := ct) u.2.1 i j).2]; split_ifs <;> rfl
    | none => rw [late u.2, listOf]; cases listed t F j <;> simp [unpack_pack']
  · funext j
    cases first with
    | some f =>
      rw [if_pos ⟨u.1, Finset.notMem_empty j⟩]
      by_cases a : j ∈ act t
      · obtain ⟨l', x, y⟩ := u.2.2.1 j a
        have : (cutOf t F b ν ct i).peerLink w j = some l' := by
          simpa only [Cut.peerLink, Cut.bytes, (listed_first u.2.1 i j).1, if_pos a, Option.elim] using Option.mem_def.1 x
        rw [this, Option.elim, if_pos a]
        exact congrArg Sum.inl y
      · have : (cutOf t F b ν ct i).peerLink w j = none := List.find?_eq_none.2 fun x m c => a ((of_decide_eq_true c).1 ▸ u.2.2.2 x m)
        rw [this, Option.elim, if_neg a, Cut.bytes, (listed_first u.2.1 i j).1, if_neg a]; rfl
    | none => simp only [u.1, false_and, if_false, Cut.bytes, late u.2, Option.elim]; cases listed t F j <;> rfl
  · funext g n; simp
end MoulinHelped.ByteMove.Hand.Walk
