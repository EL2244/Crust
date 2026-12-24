import Coordinator.DAct2
/-! The calls of a wave. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}

theorem Acted.out (q : Quiet D) (e : Acted s D D' late) (i : Place) :
    (D'.partySlot i).out ≠ 1 ∧ ((D'.partySlot i).out = 4 → (D'.partySlot i).ent 2 = none) ∧ (i ∉ s.S → (D'.partySlot i).out = 0) := by
  have z := q i
  by_cases m : i ∈ s.S
  case neg => rw [e.same.2 i m, z]; exact ⟨nofun, nofun, fun _ => rfl⟩
  have t := e.turn i m
  generalize D'.partySlot i = h' at t
  cases t with
  | stay => rw [z]; exact ⟨nofun, nofun, fun _ => rfl⟩
  | ring =>
    refine ⟨?_, fun c => ?_, fun n => absurd m n⟩
    · have := act_two (D.partySlot i); dsimp only; omega
    · dsimp only at c ⊢
      rcases act_stage (D.partySlot i) with a | a | a | a
      case inr.inr.inl => exact a.2.2
      all_goals omega
  | ask => exact ⟨nofun, nofun, fun n => absurd m n⟩
  | give => exact ⟨nofun, nofun, fun n => absurd m n⟩
  | shut => exact ⟨nofun, nofun, fun n => absurd m n⟩
theorem act_dialed (lk : Place → Nat) (i : Place) : ∃ x y, (dialed s D lk).partySlot i = { D.partySlot i with out := x, lk := y } ∧
    ((D.partySlot i).out ≠ 4 → y = (D.partySlot i).lk) ∧ (i ∈ s.S → x = 0 ∧ ((D.partySlot i).out = 4 → y = lk i % 4 ^ s.n)) ∧ (i ∉ s.S → x = (D.partySlot i).out) := by
  by_cases m : i ∈ s.S
  · exact ⟨_, _, if_pos m, fun c => if_neg c, fun _ => ⟨rfl, fun c => if_pos c⟩, fun n => absurd m n⟩
  · exact ⟨_, _, if_neg m, fun _ => rfl, fun n => absurd n m, fun _ => rfl⟩
theorem act_same (c : ∀ i, (D.partySlot i).out = 4 → (D.partySlot i).ent 2 = none) (lk : Place → Nat) (i : Place) :
    ActSame (D.partySlot i) ((dialed s D lk).partySlot i) := by
  obtain ⟨x, y, e, a, -⟩ := act_dialed (s := s) (D := D) lk i
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n => a fun z => n (c i z)⟩
theorem dialed_wf (w : Wf o s D) (c : ∀ i, ((D.partySlot i).out = 4 → (D.partySlot i).ent 2 = none) ∧ (i ∉ s.S → (D.partySlot i).out = 0)) (lk : Place → Nat) :
    Wf o s (dialed s D lk) ∧ Grow D (dialed s D lk) ∧ Quiet (dialed s D lk) := by
  refine and_assoc.1 ⟨act_wf (F := (dialed s D lk).partySlot) (x := D.over) (n := D.lates) w id (fun i m => ?_) fun i => ?_, fun i => ?_⟩ <;>
    obtain ⟨x, y, e, a, b, d⟩ := act_dialed (s := s) (D := D) lk i
  · have v := w.partySlot i m
    rw [e]
    refine ⟨v.chain, v.deep, v.keys, v.z, v.opn, v.last, v.gave, v.marks, v.said, v.shut, v.ended, ?_⟩
    show y < _
    by_cases z : (D.partySlot i).out = 4
    · rw [(b m).2 z]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · rw [a z]; exact v.lk
  · exact act_grow (act_same (fun i => (c i).1) lk i) (by rw [e]; exact id) (by rw [e]; exact fun z => ⟨z, rfl⟩)
  · rw [e]
    by_cases m : i ∈ s.S
    · exact (b m).1
    · exact (d m).trans ((c i).2 m)
theorem dialed_true (t : True' o s hon V D) (c : ∀ i, (D.partySlot i).out = 4 → (D.partySlot i).ent 2 = none) (lk : Place → Nat) :
    True' o s hon V (dialed s D lk) := act_true (F := (dialed s D lk).partySlot) (x := D.over) (n := D.lates) t (act_same c lk)
theorem text_nil : callOf s D i k = [] ↔ k = 0 ∨ 8 < k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  iterate 8 exact ⟨fun c => absurd c (List.cons_ne_nil _ _), fun c => by omega⟩
  exact ⟨fun _ => by omega, fun _ => rfl⟩
theorem at_mem (hs : SOk s) : s.at k ∈ s.S ↔ k < s.S.length := by
  unfold Sheet.at
  rw [List.getD_eq_getElem?_getD]
  by_cases c : k < s.S.length
  · rw [List.getElem?_eq_getElem c]; exact ⟨fun _ => c, fun _ => List.getElem_mem c⟩
  · rw [List.getElem?_eq_none (by omega)]; exact ⟨fun m => absurd (hs.low _ m) (by decide), fun z => absurd z c⟩
/-- The calls read neither out nor the lk of others. -/
theorem act_text {F G : Place → PartySlot} (e : ∀ u, ∃ x y, G u = { F u with out := x, lk := y }) (l : (G i).lk = (F i).lk) :
    callOf s { D with partySlot := G } i k = callOf s { D with partySlot := F } i k := by
  obtain ⟨x, e⟩ := axiomOfChoice e
  obtain ⟨y, e⟩ := axiomOfChoice e
  obtain rfl : G = _ := funext e
  dsimp only at l
  unfold callOf
  dsimp only
  rw [l]
  rfl
theorem act_dial {F G : Place → PartySlot} (lk : Nat) (c : (F i).out ≠ 1) (e : ∀ u, ∃ x y, G u = { F u with out := x, lk := y })
    (l : (G i).lk = if (F i).out = 4 then lk % 4 ^ s.n else (F i).lk) :
    (dial s { D with partySlot := F } i lk).2 = callOf s { D with partySlot := G } i (F i).out := by
  rw [act_text (F := fun u => { F u with lk := if (F i).out = 4 then lk % 4 ^ s.n else (F i).lk }) e l]
  unfold dial callOf
  dsimp only
  generalize (F i).out = n at c ⊢
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  case succ.zero => exact absurd rfl c
  all_goals rfl
theorem act_fold (hs : SOk s) (t : Pit) (x : Bytes) (c : ∀ i, (t.D.partySlot i).out ≠ 1) (m : Nat) (hm : m ≤ s.S.length) :
    let lk := fun i => x.getD (s.S.idxOf i + 1) 0
    (List.range m).foldl (fun (t : Pit) k => let c := dial s t.D (s.at k) (x.getD (k + 1) 0)
      { t with D := c.1, queue := upd t.queue (s.at k) (t.queue (s.at k) ++ [c.2].filter (· ≠ [])) }) t =
    { t with D := { t.D with partySlot := fun i => if i ∈ s.S.take m then (dialed s t.D lk).partySlot i else t.D.partySlot i }
             queue := fun i => if i ∈ s.S.take m then t.queue i ++ [callOf s (dialed s t.D lk) i (t.D.partySlot i).out].filter (· ≠ []) else t.queue i } := by
  intro lk
  induction m with
  | zero => rfl
  | succ m ih =>
    have lt : m < s.S.length := hm
    have ea : s.at m = s.S[m] := by unfold Sheet.at; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl
    have ix : s.S.idxOf (s.at m) = m := by rw [ea]; exact hs.nodup.idxOf_getElem _ lt
    have mem : ∀ i, i ∈ s.S.take (m + 1) ↔ i ∈ s.S.take m ∨ i = s.at m := fun i => by
      rw [ea, List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton]
    have no : s.at m ∉ s.S.take m := fun z => by
      have n := hs.nodup.sublist (List.take_sublist (m + 1) _)
      rw [List.take_succ_eq_append_getElem lt, List.nodup_append] at n
      exact n.2.2 _ z _ (List.mem_singleton.2 rfl) ea
    have ms := (at_mem hs).2 lt
    rw [List.range_succ, List.foldl_append, ih (Nat.le_of_lt lt)]
    show ({ t with D := _, queue := _ } : Pit) = _
    generalize s.at m = a at ix mem no ms ⊢
    have at' : (dialed s t.D lk).partySlot a = { t.D.partySlot a with out := 0, lk := if (t.D.partySlot a).out = 4 then x.getD (m + 1) 0 % 4 ^ s.n else (t.D.partySlot a).lk } := by
      rw [← ix]; exact if_pos ms
    have tx := act_dial (s := s) (D := t.D) (i := a) (F := fun i => if i ∈ s.S.take m then (dialed s t.D lk).partySlot i else t.D.partySlot i)
      (G := (dialed s t.D lk).partySlot) (x.getD (m + 1) 0) (by rw [if_neg no]; exact c a) (fun u => by
        split
        · exact ⟨_, _, rfl⟩
        · obtain ⟨x, y, e, -⟩ := act_dialed (s := s) (D := t.D) lk u
          exact ⟨x, y, e⟩) (by rw [if_neg no, at'])
    dsimp only
    rw [tx]
    congr 1
    · refine congrArg (fun F => ({ t.D with partySlot := F } : PhaseCoord)) (funext fun i => ?_)
      unfold upd
      by_cases z : i = a
      · subst z
        dsimp only
        rw [if_pos rfl, if_pos ((mem i).2 (.inr rfl))]
        refine .trans ?_ at'.symm
        simp only [if_neg no]
      · simp only [mem, z, or_false, if_false]
    · funext i
      unfold upd
      by_cases z : i = a
      · subst z
        rw [if_pos rfl, if_pos ((mem i).2 (.inr rfl)), if_neg no, if_neg no]; rfl
      · simp only [mem, z, or_false, if_false]
/-- A wave of the stage, in closed form. -/
theorem move_next (hs : SOk s) (t : Pit) (x : Octets) : let late := decide (x.nat.headD 0 = 1); let N := next o s t.D late
    let all := ∀ i ∈ X, t.queue i = []; (∀ i, (N.partySlot i).out ≠ 1) → ∃ lk, t.move o U s hon X (.next x) =
      { D := dialed s N lk, P := t.P, told := report s N
        queue := fun i => if i ∈ s.S then t.queue i ++ [callOf s (dialed s N lk) i (N.partySlot i).out].filter (· ≠ []) else t.queue i
        full := t.full + if all then 1 else 0, lates := t.lates + late.toNat, kept := t.kept && decide (all ∨ late = false) } := by
  intro late N all c
  refine ⟨fun i => x.nat.getD (s.S.idxOf i + 1) 0, (act_fold hs _ x.nat c _ (Nat.le_refl _)).trans ?_⟩
  rw [List.take_length]
  refine Pit.mk.injEq .. ▸ ⟨congrArg (fun F => ({ N with partySlot := F } : PhaseCoord)) (funext fun i => ?_), rfl, rfl, rfl, rfl, ?_, ?_⟩
  · split
    · next m => exact if_pos m
    · rfl
  · show _ + ite _ _ _ = _
    unfold late; split <;> simp only [*, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
  · exact congrArg (t.kept && ·) (decide_eq_decide.2 (or_congr_right decide_eq_false_iff_not.symm))
end Threshold.Moulin.Out
