import MoulinHelped.Adaptive.Counted.Proof.HistoryParts
/-! # The history of a party, as the adversary reads it -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped MoulinHelped.Adaptive.Counted
attribute [local irreducible] Counted.tabulated
variable {G : Setup} {α γ : Type}

namespace Fall
theorem lookup_mem [BEq α] [LawfulBEq α] : ∀ {l : List (α × γ)}, (l.map (·.1)).Nodup → ∀ y ∈ l, l.lookup y.1 = some y.2
  | x :: l, h, y, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 e with rfl | e
    · simp [List.lookup]
    · rw [List.lookup_cons, beq_false_of_ne fun o => h.1 (List.mem_map.2 ⟨y, e, o⟩)]; exact lookup_mem h.2 y e
/-- The code of the values of g on the members of l that meet p, where q pays for one member. -/
theorem ev_shown [Data γ] {E : Library} {v : Val} {c c' c'' : Code} {b m m' m'' n q : ℕ} {p : α → Prop} [DecidablePred p] {l : List α} {g : α → γ} {r : Rep α}
    (h : Ev E v (numbers p l) (many cnt n) c m) (h' : ∀ z : Held (cnt (α := ℕ)), Ev E (pair v z.w) l[z.a]? (maybe r) c' m')
    (h'' : ∀ a w, r a w → Ev E w (g a) (sized b) c'' m'') (lt : l.length < 2 ^ 300) (e : m' + m'' + 400 ≤ q) :
    Ev E v ((l.filter p).map g) (sized (l.countP p * (b + 1) + 1)) (walk c (.num 0) (.comp (.ite .fst (.pair (.comp .snd .fst) .snd) .snd)
      (.pair (atCell (onSome c' (.num 0) (.pair (.num 1) (.comp c'' .snd)))) (.comp .snd .fst)))) (m + l.countP p * q + 17) := by
  have := Nat.size_le.2 ((List.countP_le_length (p := p)).trans_lt lt)
  have A := (h.as fun _ u => u.le (numbers_length (i := inferInstance) ..).le).revKeep (f := fun i => l[i]?.map g) fun z =>
    Ev.caseOption (·.map g) (h' z) evNone fun y => ((ev_snd y.ok).comp (h'' _)).some
  rw [← List.map_filterMap, numbers_read, ← List.map_reverse, List.reverse_reverse] at A
  exact (A.coded.paid (q := q) (by omega)).le (by omega)
end Fall
open Fall

theorem history (k : Kit G) : History k :=
  ⟨_, fun E β π L n z j w lt tidy few h => by
    have := L.large
    have hj : Ev E (pair (code j) w) j seat .fst 1 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have W := stand_world (ev_snd (E := E) (v := code j) h); have S := stand_state (ev_snd (E := E) (v := code j) h)
    have e₁ := h.1.1.2.1; have e₂ := h.2.1.1
    have e₃ := (@World.TidyF.count G (Bad.of z.fallen) _ _ tidy.tidy).2.trans List.countP_le_length
    have find := lookup_mem (@World.TidyF.tables G (Bad.of z.fallen) _ _ tidy.tidy)
    have T := W.place (r' := drawnBy) 2 fun _ u => u.2.2.2.1
    have R := W.place (r' := earlies β) 0 fun _ u => u.2.1
    have N := S.place (r' := lates β) 0 fun _ u => u.2.1
    let row (I : SessionId G) := rowOf (I, fun i => ((z.w.tables.lookup I).getD 0 j i, (z.w.tables.lookup I).getD 0 i j))
    have A := ev_map (f := row) ((ev_drawnOf T hj).as fun _ u => many_in (u.le le_rfl)
        (P := fun I => j ∈ seats I.1 ∧ (z.w.tables.lookup I).isSome) fun I e => by
          obtain ⟨y, o, rfl⟩ := List.mem_map.1 e
          exact ⟨by simpa using (List.mem_filter.1 o).2, by rw [find y (List.mem_filter.1 o).1]; rfl⟩) fun I =>
      ((hj.inRound.two ((ev_drawn T.inRound (ev_snd I.ok.1)).comp (c' := .snd) (m' := 1)
        (e' := (z.w.tables.lookup I.a).getD 0) (r' := streams I.a.1) fun _ u => by
          obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 I.ok.2.2
          rw [e] at u ⊢; exact ⟨_, _, rfl, u.2, le_rfl⟩)).two (ev_snd I.ok.1)).comp fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ =>
        e ▸ e' ▸ p.1 ▸ (row_made k).spec E β π j _ _ _ _ p'' p' I.ok.2.1
    have B := ev_shown (q := 21 * 2 ^ 40 + 2 ^ 9 * π) (ev_earliesOf R hj) (fun i => ev_earlyAt R.inRound (ev_snd i.ok))
      ((prep_made k).spec E β π) (by omega) (by omega)
    have C := ev_shown (q := 21 * 2 ^ 40 + 2 ^ 9 * π) (g := fun a => pointsOf a.own) (ev_latesOf N hj)
      (fun i => use2 N.inRound (ev_snd i.ok) ((lateAt_made k).spec E β π _ _ _))
      (fun a u p => ((ev_id p).place 2 fun _ g => g.2.2.2.1).comp (points_made.spec E _)) (by omega) (by omega)
    have D := ev_map (f := fun y => (y.2.1, Counted.vec y.2.2))
      ((ev_storedOf (S.place 2 fun _ u => u.2.2.2.1) hj).as fun _ u => u.le le_rfl) fun y =>
      codePair (h := (⟨_, _, rfl, y.ok.2.1.1, le_rfl⟩ : Ev E (pair _ y.w) y.a.2.1 _ (.comp .fst (.comp .snd .snd)) 5))
        (h' := evVec (h := (⟨_, _, rfl, y.ok.2.2, le_rfl⟩ : Ev E (pair _ y.w) y.a.2.2 _ (.comp .snd (.comp .snd .snd)) 5)))
    have K := stand_links (ev_snd (E := E) (v := code j) h)
    have near := lookup_mem few.2.2.2.2
    let pad (d : Transcript G) := padOf (d, fun i => ((z.links.lookup d).getD 0 j i, (z.links.lookup d).getD 0 i j))
    have F := Ev.revMap (f := pad) (((table.get (f := fun j => (Stored.linked z.links j).reverse)
        (K.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩) hj).fewer List.length_reverse.le).as fun _ u => many_in u
        (P := fun d => j ∈ d.task.signers ∧ (z.links.lookup d).isSome) fun d e => by
          obtain ⟨y, o, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 e)
          exact ⟨by simpa using (List.mem_filter.1 o).2, by rw [near y (List.mem_filter.1 o).1]; rfl⟩) fun d =>
      ((hj.inRound.two ((keyedBy.get (f := fun d => z.links.lookup d) (K.comp (c' := .fst) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩).inRound
        (ev_dkey (ev_snd d.ok.1)) (digest.fine d.ok.1)).comp (c' := .snd) (m' := 1)
        (e' := lateOf ((z.links.lookup d.a).getD 0)) (r' := streams d.a.task) fun _ u => by
          obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 d.ok.2.2
          rw [e] at u ⊢; exact ⟨_, _, rfl, u.2, le_rfl⟩)).two (ev_snd d.ok.1)).comp fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ =>
        e ▸ e' ▸ p.1 ▸ (pad_made k).spec E β π j _ _ _ _ p'' p' d.ok.2.1
    rw [List.map_reverse, List.reverse_reverse] at F
    have M := ev_map (f := fun y => (Counted.told y.1, Counted.vec y.2))
      ((table.get (f := fun j => (z.s.fast.marks.filter (·.1.1 = j)).map fun y => (y.1.2, y.2)) ((S.place (r' := sideHeld β z.s.runs) 6 fun _ u => u.2.2.2.2.2.2.2).comp
        (c' := .comp .snd .snd) fun _ u => ⟨_, 3, rfl, u.2.2, le_rfl⟩) hj).as fun _ u => u.le le_rfl) fun y =>
      codePair (h := ev_told (⟨_, _, rfl, y.ok.1, le_rfl⟩ : Ev E (pair _ y.w) y.a.1 _ (.comp .fst .snd) 3))
        (h' := evVec (h := (⟨_, _, rfl, y.ok.2, le_rfl⟩ : Ev E (pair _ y.w) y.a.2 _ (.comp .snd .snd) 3)))
    simp only [List.length_map, ← List.countP_eq_length_filter] at A D M
    have n₅ : (Stored.linked z.links j).length ≤ n := ((List.length_map _).trans_le (List.length_filter_le ..)).trans few.2.2.1
    have n₆ := (List.countP_le_length (l := z.s.fast.marks) (p := fun y => y.1.1 = j)).trans few.2.2.2.1
    have := Nat.size_le.2 (n₅.trans_lt lt); have := Nat.size_le.2 (n₆.trans_lt lt)
    have n₁ := List.countP_le_length (l := z.w.tables) (p := fun y => j ∈ seats y.1.1)
    have n₂ := List.countP_le_length (l := z.w.runs) (p := fun a => a.party = j)
    have n₃ := List.countP_le_length (l := z.s.runs) (p := fun a => a.party = j)
    have n₄ := List.countP_le_length (l := z.s.stored) (p := fun y => y.1 = j)
    have := Nat.size_le.2 ((n₁.trans (e₃.trans e₁)).trans_lt lt); have := Nat.size_le.2 ((n₄.trans e₂.2).trans_lt lt)
    refine ((codePair (h := A.paid (q := 21 * 2 ^ 40 + 2 ^ 9 * π) (by omega)) (h' := codePair (h := B) (h' := codePair (h := C)
      (h' := codePair (h := D.paid (q := 21 * 2 ^ 40 + 2 ^ 9 * π) (by omega)) (h' := codePair
        (h := F.coded.paid (q := 21 * 2 ^ 40 + 2 ^ 9 * π) (by rw [keyBits]; omega)) (h' := M.paid (q := 21 * 2 ^ 40 + 2 ^ 9 * π) (by omega))))))).tag 1 fun u g => And.intro ?_ ?_).le ?_
    · have r : (z.history j).rows.map rowOf = ((z.w.tables.filter fun y => j ∈ seats y.1.1).map (·.1)).map row := by
        rw [Stand.history, List.map_map, List.map_map, List.filter_congr fun y _ => decide_eq_decide.2 mem_seats.symm]
        exact List.map_congr_left fun y e => by simp only [comp_apply, row, find y (List.mem_filter.1 e).1, Option.getD_some]
      have r' : (z.history j).pads.map padOf = (Stored.linked z.links j).map pad := by
        rw [Stand.history, Stored.linked, List.map_map, List.map_map]
        exact List.map_congr_left fun y e => by simp only [comp_apply, pad, near y (List.mem_filter.1 e).1, Option.getD_some]
      rw [g.1, ← r, ← r']
      simp only [Counted.Call.shown, Option.map_some, Counted.fallen, Stored.begun, Stand.history, List.filter_map, List.map_map, comp_def, List.zip_map']
      rfl
    · have := g.2; have := Nat.mul_le_mul_right β n₅; have := Nat.mul_le_mul_right β n₆
      simp only [Val.size, sizes, replyBits, keyBits, Nat.mul_add, Nat.add_mul, Nat.mul_left_comm _ 88 β, Nat.mul_assoc, Nat.mul_comm β n] at *; omega
    · rw [shows, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.size_one]; omega,
  Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
