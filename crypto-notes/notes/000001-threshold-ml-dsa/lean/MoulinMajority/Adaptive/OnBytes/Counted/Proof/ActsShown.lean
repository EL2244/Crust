import MoulinMajority.Adaptive.Counted.Proof.History
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
/-! # What a fall shows, by pointers into the state -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Acts
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped MoulinMajority.Adaptive.Counted
open OnBytes.Code (rowsAt)
attribute [local irreducible] Counted.tabulated
variable {G : Setup} {α γ ι : Type} {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

/-- The table of the values of g on the members of a list, by their places. -/
theorem ev_ranked {l : List α} {r : Rep α} {s : Rep γ} {g : α → γ} (h : Ev E v l (many r n) c m) (h' : ∀ a w, r a w → Ev E w (g a) s c' m')
    (lt : n < 2 ^ 299) : Ev E v (fun i : ℕ => l[i]?.map g) (table (maybe s)) (.comp .snd (walk c (.pair (.num 0) (.num 0))
      (.pair (ap .add (.comp .fst (.comp .snd .fst)) (.num 1)) (ap .put (.comp .snd (.comp .snd .fst))
        (.pair (.comp .fst (.comp .snd .fst)) (.pair (.num 1) (.comp c' .snd))))))) (m + n * (m' + 1300) + 21) := by
  have := Nat.size_le.2 lt
  refine ((Ev.walk (e := ()) (m'' := m' + 950) (s₁ := fun _ u => table (maybe s) (fun i : ℕ => l[i]?.map g) u.snd)
    (fun d u => u.fst = num d.length ∧ table (maybe s) (fun i : ℕ => d[i]?.map g) u.snd) h (evEnd.two evEnd)
    (by rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨rfl, fun _ => get_zero _⟩) (fun d y t e u x q p => ?_) fun _ p => p.2).comp (m' := 1)
    fun _ p => ⟨_, _, rfl, p, le_rfl⟩).le ?_
  · have : d.length < 2 ^ 299 := by have := h.long; rw [e, List.length_append] at this; omega
    have i : Ev E (pair (pair v x) u) d.length (sized 300) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, ⟨p.1, p.1 ▸ size_le_of_lt this⟩, le_rfl⟩
    refine (((inferInstance : Ev E (pair (pair v x) u) (d.length + 1) _ _ _).two (table.put (f' := fun i : ℕ => (d ++ [y])[i]?.map g)
      (c := .comp .snd (.comp .snd .fst)) (m := 5) ⟨_, _, rfl, p.2, le_rfl⟩ i ((ev_snd q).comp (h' y)).some (by simp)
      fun z e => by rw [push_else e])).as ?_).le (by omega)
    rintro _ ⟨_, _, rfl, a, b⟩
    exact ⟨by rw [List.length_append]; exact a.1, b⟩
  · have := Nat.mul_le_mul_left n (show m' + 950 + n.size + 23 ≤ m' + 1300 by omega); omega
theorem lookup_kept [BEq α] [LawfulBEq α] (p : α → Bool) (f : γ → ι) (x : α) : ∀ l : List (α × γ),
    ((l.filter (p ·.1)).map fun y => (y.1, f y.2)).lookup x = if x ∈ (l.filter (p ·.1)).map (·.1) then (l.lookup x).map f else none
  | [] => rfl
  | (y, a) :: l => by
    have := lookup_kept p f x l
    by_cases e : x = y <;> by_cases e' : p y <;> simp_all [List.lookup_cons, beq_false_of_ne]
    exact this
/-- The streams of party j in one session. -/
theorem row_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] (l : List (SessionId G × Table G)) (j : Party G) I wl wI,
    drawnBy l wl → rid I wI → j ∈ seats I.1 →
    Ev E (pair (pair (code j) wl) wI) ((l.lookup I).map fun T i => (T j i, T i j)) (maybe (atSeats I.1 arcs)) c (2 ^ 32 + 2 * π) :=
  ⟨_, fun E β π _ l j I wl wI h h' e => by
    have hj : Ev E (pair (pair (code j) wl) wI) j seat (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have ht : Ev E (pair (pair (code j) wl) wI) I.1 task (.comp .fst .snd) 3 := ⟨_, _, rfl, h'.2.2, le_rfl⟩
    exact (Ev.caseOption (Option.map fun (T : Table G) i => (T j i, T i j)) (ev_drawn (Ev.soFar h) (ev_snd h')) evNone fun T =>
      ((ev_laidAt (s := 0) (ev (E := E) (v := pair (pair (code j) wl) wI) (seats I.1)).inRound fun i =>
        ev_arcs (atSeats.get (atSeats.get (Ev.soFar T.ok) hj.inRound.inRound e) (ev_snd i.ok.1) i.ok.2)
        (atSeats.get (atSeats.get (Ev.soFar T.ok) (ev_snd i.ok.1) i.ok.2) hj.inRound.inRound e)).as fun _ p => p.1).some).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
/-- The streams of party j in all its sessions, by identifier. -/
theorem rows_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] (l : List (SessionId G × Table G)) (j : Party G) wl, drawnBy l wl →
    l.countP (j ∈ seats ·.1.1) < 2 ^ 299 → Ev E (pair (code j) wl) ((l.filter (j ∈ seats ·.1.1)).map fun y => (y.1, fun i => (y.2 j i, y.2 i j))) rowsAt c
      (l.countP (j ∈ seats ·.1.1) * (2 ^ 33 + 2 * π) + 2 ^ 10) :=
  ⟨_, fun E β π _ l j wl h lt => by
    have := Nat.size_le.2 lt
    let f (I : SessionId G) := (l.lookup I).map fun T i => (T j i, T i j)
    have L := (ev_drawnOf (E := E) (ev_snd (v := code j) h) (⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩ : Ev E (pair (code j) wl) j seat .fst 1)).as fun _ u =>
      many_in (u.le (k' := l.countP (j ∈ seats ·.1.1)) (by rw [List.length_map, List.countP_eq_length_filter])) (P := fun I => j ∈ seats I.1) fun I e => by
        obtain ⟨y, o, rfl⟩ := List.mem_map.1 e; simpa using (List.mem_filter.1 o).2
    exact ((Ev.walk (fun d => keyedBy Seated rkey (fun I => maybe (atSeats I.1 arcs)) fun I => if I ∈ d then f I else none) L evEnd
      (fun _ e => e ▸ keyedBy.zero fun _ _ => rfl) (fun d I _ _ u s q p => (keyedBy.put (Ev.soFar p) ((ev_snd q.1).as fun _ g => g.2.1)
        ((row_made k).spec E β π l j I wl u h q.1 q.2).atCell (fun z g => rkey_one g q.1.1) (by simp [f]) fun z _ e => by simp [e]).as fun _ => id)
      fun _ p I g => by
        have := lookup_kept (fun I : SessionId G => j ∈ seats I.1) (fun (T : Table G) i => (T j i, T i j)) I l
        dsimp only at this ⊢; rw [this]; convert p I g).paid (q := 2 ^ 33 + 2 * π) (by omega)).le (by omega),
  Sized.out.trans (by decide +kernel)⟩
/-- The values of g on the members of l that meet p. -/
theorem ev_kept {c'' : Code} {m'' : ℕ} {p : α → Prop} [DecidablePred p] {l : List α} {g : α → γ} {r : Rep α} {s : Rep γ}
    (h : Ev E v (numbers p l) (many cnt n) c m) (h' : ∀ z : Held (cnt (α := ℕ)), Ev E (pair v z.w) l[z.a]? (maybe r) c' m')
    (h'' : ∀ a w, r a w → Ev E w (g a) s c'' m'') (lt : l.countP p < 2 ^ 299) :
    Ev E v ((l.filter p).map g) (many s (l.countP p)) (walk c (.num 0) (.comp (.ite .fst (.pair (.comp .snd .fst) .snd) .snd)
      (.pair (atCell (onSome c' (.num 0) (.pair (.num 1) (.comp c'' .snd)))) (.comp .snd .fst)))) (m + l.countP p * (m' + m'' + 400) + 17) := by
  have := Nat.size_le.2 lt
  have A := (h.as fun _ u => u.le (numbers_length (i := inferInstance) ..).le).revKeep (f := fun i => l[i]?.map g) fun z =>
    Ev.caseOption (·.map g) (h' z) evNone fun y => ((ev_snd y.ok).comp (h'' _)).some
  rw [← List.map_filterMap, numbers_read, ← List.map_reverse, List.reverse_reverse] at A
  exact (A.paid (q := m' + m'' + 400) (by omega)).le (by omega)
theorem shown_made (k : Kit G) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, n < 2 ^ 299 → z.Tidy → stand β n z wz →
    Ev E (pair (code j) wz) (z.history j) (OnBytes.Code.shown (2 ^ 38 * (n + 1))) c ((shows z j + 1) * (2 ^ 45 + 2 ^ 19 * π)) :=
  ⟨_, fun E β π _ n z j w lt tidy h => by
    have hj : Ev E (pair (code j) w) j seat .fst 1 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have W := stand_world (ev_snd (E := E) (v := code j) h); have S := stand_state (ev_snd (E := E) (v := code j) h)
    have e₁ := h.1.1.2.1; have e₂ := h.2.1.1
    have e₃ := (@World.TidyF.count G (Bad.of z.fallen) _ _ tidy.tidy).2.trans List.countP_le_length
    have n₁ := List.countP_le_length (l := z.w.tables) (p := fun y => j ∈ seats y.1.1)
    have n₂ := List.countP_le_length (l := z.w.runs) (p := fun a => a.party = j)
    have n₃ := List.countP_le_length (l := z.s.runs) (p := fun a => a.party = j)
    have n₄ := List.countP_le_length (l := z.s.stored) (p := fun y => y.1 = j)
    have R := W.place (r' := earlies β) 0 fun _ u => u.2.1
    have L := S.place (r' := lates β) 0 fun _ u => u.2.1
    have A := use2 hj (W.place (r' := drawnBy) 2 fun _ u => u.2.2.2.1) fun _ _ p q => p.1 ▸ (rows_made k).spec E β π _ j _ q (by omega)
    have B := ev_ranked (g := id) (ev_kept (g := fun a => a.own.2) (ev_earliesOf R hj) (fun i => ev_earlyAt R.inRound (ev_snd i.ok))
      (fun a u p => ev_dith (ev_id p)) (by omega)) (fun _ _ => ev_id) (by omega)
    have C := ev_kept (g := fun a => a.own) (s := Cost.both cnt keep) (ev_latesOf L hj)
      (fun i => use2 L.inRound (ev_snd i.ok) ((lateAt_made k).spec E β π _ _ _)) (fun a u p => (ev_id p).place 2 fun _ g => g.2.2.2.1) (by omega)
    have C₁ := ev_ranked (g := fun x => x.2 .wideMask) (s := vals) C
      (fun a u p => have : Ev E u a.2 keep .snd 1 := ⟨_, _, rfl, p.2, le_rfl⟩; inferInstance) (by omega)
    have C₂ := ev_map C fun y => (ev_snd y.ok).comp (Fall.points_made.spec E _)
    have D := ev_map (f := fun y => (y.2.1, Counted.vec y.2.2))
      ((ev_storedOf (S.place 2 fun _ u => u.2.2.2.1) hj).as fun _ u => u.le (List.countP_eq_length_filter ..).ge) fun y =>
      codePair (h := (⟨_, _, rfl, y.ok.2.1.1, le_rfl⟩ : Ev E (pair _ y.w) y.a.2.1 _ (.comp .fst (.comp .snd .snd)) 5))
        (h' := evVec (h := (⟨_, _, rfl, y.ok.2.2, le_rfl⟩ : Ev E (pair _ y.w) y.a.2.2 _ (.comp .snd (.comp .snd .snd)) 5)))
    have := Nat.size_le.2 ((n₃.trans e₂.1).trans_lt lt); have := Nat.size_le.2 ((n₄.trans e₂.2).trans_lt lt)
    refine (ev_five A B C₁ (codePair (h := C₂.paid (q := 2 ^ 38) (by omega)) (h' := D.paid (q := 2 ^ 38) (by omega))) evEnd ?_).le ?_
    · rintro _ _ _ u _ a b c d -
      refine ⟨?_, fun i => ?_, c, d.1.trans ?_, d.2.trans (by omega)⟩
      · rw [Stand.history, ← List.filter_congr fun y _ => decide_eq_decide.2 mem_seats]; exact a
      · have := b i; simp only [Stand.history, List.getElem?_map, Option.map_map, comp_def, id] at this ⊢; exact this
      · simp only [Stand.history, OnBytes.Counted.points, List.map_map]; rfl
    · simp only [shows, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm _ 2 π, Nat.mul_left_comm _ (2 ^ 19) π]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Acts
