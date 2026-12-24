import MoulinHelped.Adaptive.Counted.Proof.HistoryParts
import MoulinHelped.Adaptive.Counted.Proof.WithoutLate
/-! # The state after a fall -/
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
variable {G : Setup} (k : Kit G)

namespace Fall
theorem leave_made : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz a wa, stand β n z wz → earlyRun β a wa →
    Ev E (pair (pair (code j) wz) wa) (z.leave j a) (earlyRun β) c (2 ^ 32 + 2 ^ 20 + 350 * π) :=
  ⟨_, fun E β π _ n z j wz a wa h h' => by
    have O := use2 (stand_world (Ev.soFar (v := code j) (u := wa) h)) (ev_snd h') fun _ _ =>
      @Made.spec _ _ (own_made k) E β π _ (Bad.of z.fallen) n z.w a _ _
    refine' (O.keep fun u ⟨s, _, _, e, o, _⟩ => ?a).le ?b
    case a =>
      have J : Ev E (pair (pair (pair (code j) wz) wa) u) j seat (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
      have A : Ev E (pair (pair (pair (code j) wz) wa) u) a (earlyRun β) _ _ := Ev.soFar h'
      have S : Ev E (pair (pair (pair (code j) wz) wa) u) _ (atSeats a.transcript.task arcs) (.comp .fst .snd) 3 := ⟨s, _, e ▸ rfl, o, le_rfl⟩
      have P := Ev.want (E := E) (v := pair (pair (pair (code j) wz) wa) u) (e := a.party = j) (r := sized 2)
      have N := ev_laidAt (s := 0) (f := (z.leave j a).own.1.named) (ev (seats a.transcript.task)) fun i =>
        have I := ev_snd (E := E) (v := pair (pair (pair (code j) wz) wa) u) i.ok.1
        have := J.inRound (s := i.w); have := A.inRound (s := i.w); have := P.inRound (s := i.w)
        Safe.evIte (Ev.want (e := ¬ a.transcript.past = [] ∧ (i.a = j ∨ a.party = j)) (r := sized 2)) (fun _ => (atSeats.get S.inRound I i.ok.2).some)
          fun _ => atSeats.get (ev_named A).inRound I i.ok.2
      exact ev_running (x := z.leave j a) h'.1.1 (fun e => h'.1.2 (by simp only [Stand.leave] at e; split_ifs at e; exacts [absurd e (by simp), e]))
        (ev a.party) (ev a.transcript) ((ev_pair (N.as fun _ p => p.1) (ev_pair (ev_handed A) (ev_dith A))).as fun _ => id) (ev a.log.head?)
        ((Safe.evIte (d := inferInstance) P (fun _ => evNone) fun _ => ev (waiting a)).as fun _ p => by
          simp only [waiting, Stand.leave] at p ⊢; split_ifs at p ⊢ <;> exact p) (ev a.result)
    case b => omega,
  Sized.out.trans (by decide +kernel)⟩
/-- A run that shares no stream with j is held as before. -/
theorem leave_far {β w} {z : Stand G} {j : Party G} {a : PrepRun G} (h : earlyRun β a w) (e : a.party ≠ j)
    (e' : a.transcript.past ≠ [] → j ∉ seats a.transcript.task) : earlyRun β (z.leave j a) w := by
  have : (z.leave j a).wait = a.wait := if_neg e
  refine ⟨⟨h.1.1, this ▸ h.1.2⟩, h.2.1, h.2.2.1, ⟨fun i o => ?_, h.2.2.2.1.2⟩, h.2.2.2.2.1, by rw [waiting, this]; exact h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have : maybe arcs (a.own.1.named i) _ := h.2.2.2.1.1 i o
  rwa [← show (z.leave j a).own.1.named i = a.own.1.named i from if_neg fun ⟨p, q⟩ => e' p (q.resolve_right e ▸ o)] at this
theorem leaveAt_made : Made (2 ^ 17 + 2 ^ 8) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz b (i : ℕ) u, stand β n z wz → sized b i u →
    Ev E (pair (pair (code j) wz) u) (z.w.runs.map (z.leave j))[i]? (maybe (earlyRun β)) c (2 ^ 32 + 2 ^ 21 + 350 * π + 2 * b) :=
  ⟨_, fun E β π _ n z j wz b i u h q => List.getElem?_map ▸ (Ev.caseOption (·.map (z.leave j))
    (ev_earlyAt ((stand_world (Ev.soFar h)).place 0 fun _ p => p.2.1) (ev_snd q)) evNone fun a =>
      (Ev.atCell ((leave_made k).spec E β π n z j wz _ _ h a.ok)).some).le (by omega), Sized.out.trans (by decide +kernel)⟩
/-- The number of the run of party i in the session I, if its nonce names one. -/
def spot (I : SessionId G) (i : Party G) : ℕ := ((I.2.1 i).bind Sum.getLeft?).getD 0

/-- The code visits the runs of j and, in each session of j, the runs that the nonces name. -/
theorem leaves_made : Made (2 ^ 19) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) w, n < 2 ^ 299 → z.Tidy → stand β n z w →
    Ev E (pair (code j) w) (z.w.runs.map (z.leave j)) (earlies β) c
      ((z.w.tables.countP (fun y => j ∈ seats y.1.1) + z.w.runs.countP (·.party = j)) * (2 ^ 42 + 2 ^ 17 * π) + 2 ^ 11) :=
  ⟨_, fun E β π _ n z j w lt tidy h => by
    have hj : Ev E (pair (code j) w) j seat .fst 1 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have W := (ev_part (E := E) (v := code j) (w := w) 0).place (y := ()) (r' := same (place 0 (place 0 w))) 0 fun _ e => congrArg _ (show _ = _ from e)
    have R := h.1.2.1
    have n₁ := Nat.size_le.2 (((List.countP_le_length (p := fun y => j ∈ seats y.1.1)).trans
      ((@World.TidyF.count G (Bad.of z.fallen) _ _ tidy.tidy).2.trans List.countP_le_length)).trans_lt (h.1.1.2.1.trans_lt lt))
    have n₂ := Nat.size_le.2 ((List.countP_le_length (p := fun a => a.party = j)).trans_lt (h.1.1.2.1.trans_lt lt))
    have T := (ev_touch (r := maybe (earlyRun β)) (f := fun i => (z.w.runs.map (z.leave j))[i]?)
      ((ev_earliesOf (W.holds R) hj).as fun _ g => g.le (numbers_length (i := inferInstance) ..).le) (part 1 .start W)
      fun i _ u => (leaveAt_made k).spec E β π n z j w _ i u h).paid (q := 2 ^ 42 + 2 ^ 17 * π) (by omega)
    have T' := Ev.walk (e := ()) (s₁ := fun _ => Touched (maybe (earlyRun β)) (fun i => (z.w.runs.map (z.leave j))[i]?) (place 1 (place 0 (place 0 w))) _ ())
      (fun d => Touched (maybe (earlyRun β)) (fun i => (z.w.runs.map (z.leave j))[i]?) (place 1 (place 0 (place 0 w)))
        (fun i => (False ∨ i ∈ numbers (·.party = j) z.w.runs) ∨ ∃ I ∈ d, i ∈ ((seats I.1).map (spot I)).reverse) ())
      ((ev_drawnOf ((stand_world (ev_snd h)).place 2 fun _ u => u.2.2.2.1) hj).as fun _ u => u.le le_rfl) T (fun _ g => by simpa using g)
      (fun d I _ _ u s q g => (ev_touch ((ev_noted q).revMap (f := spot I) (s := sized (2 ^ 30)) (c' := .comp .snd .snd) (m' := 3) fun i => by
          obtain ⟨x, e, e', o⟩ := i.ok
          refine ⟨_, _, rfl, ?_, le_rfl⟩
          cases x <;> simp only [spot, e, e', ncode, Sum.elim, Val.snd, Val.size] at o ⊢ <;> exact ⟨rfl, by change _ + 1 ≤ _; simp <;> omega⟩)
        (Ev.soFar g) fun i _ u' q' => Ev.comp (e := ()) (r := same (pair (pair (code j) w) u')) (c := .pair (.comp .fst (.comp .fst .fst)) .snd)
          ⟨_, 7, rfl, rfl, le_rfl⟩ fun _ e => (show _ = _ from e) ▸ (leaveAt_made k).spec E β π n z j w _ i u' h q').as fun _ p => by
        simpa only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc] using p) fun _ => id
    have tf := @World.TidyF.runs G (Bad.of z.fallen) _ _ tidy.tidy
    simp only [List.length_map, ← List.countP_eq_length_filter] at T'
    refine ((ev_three (part (x := ()) (r := fun _ u => u = num z.w.runs.length) 0 R.1 W)
      (T'.paid (q := 2 ^ 42 + 2 ^ 17 * π) (by simp only [sizes]; omega)) (part 2 R.2.2 W)).as ?_).le ?_
    · rintro _ ⟨_, t, _, rfl, p, g, p'⟩
      refine ⟨p.trans (by simp), g.table fun i e => ?_, indexed.congr Run.party (by simp [Stand.leave]) p'⟩
      have := R.2.1 i
      cases q : z.w.runs[i]? with
      | none => simpa only [List.getElem?_map, q, Option.map_none] using this
      | some a =>
        simp only [List.getElem?_map, q] at this ⊢
        refine ⟨this.1, leave_far this.2 (fun o => e (.inl (.inr (mem_numbers.2 ⟨_, q, o⟩)))) fun o o' => e (.inr ?_)⟩
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (@World.FineF.mate G (Bad.of z.fallen) _ _ _ _ (tf i a q) o).2
        obtain ⟨I, sid, hx⟩ := Option.bind_eq_some_iff.1 hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.isSome_idxOf?.1 (Option.isSome_of_mem hx))
        obtain ⟨r, last, sid⟩ := Option.map_eq_some_iff.1 sid
        refine ⟨_, List.mem_map.2 ⟨y, List.mem_filter.2 ⟨List.mem_reverse.1 hy, by simpa [← sid] using o'⟩, rfl⟩, List.mem_reverse.2
          (List.mem_map.2 ⟨a.party, by rw [← sid]; exact this.2.1.1, ?_⟩)⟩
        simp [spot, ← sid, mem_union.1 (mem_seats.1 this.2.1.1), h.1.1.1 i a q r last]
    · simp only [Nat.add_mul (List.countP ..)]; omega,
  Sized.out.trans (by decide +kernel)⟩
end Fall
open Fall

theorem without : Without k :=
  ⟨_, fun E β π _ n z j w lt tidy may h => by
    have hj : Ev E (pair (code j) w) j seat .fst 1 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have Z := ev_snd (E := E) (v := code j) h
    have W := stand_world Z; have S := stand_state Z
    have F : Ev E (pair (code j) w) (@Setup.corrupt (Bad.of (z.without j).fallen) G) flags _ _ :=
      (table.put (f := (· ∈ z.fallen)) (f' := (· ∈ insert j z.fallen)) ((stand_flags Z).as fun _ => id) hj (ev_true trivial) (by simp)
        fun _ e => by simp [e]).as fun _ p => by rw [mem_fallen, Stand.fallen_without]; exact p
    have C : Ev E (pair (code j) w) (fun ρ => #(G.members ρ ∩ z.fallen)) (table (upto 64)) _ _ := Z.place 2 fun _ u => u.2.2.1
    have mine : #(G.members (G.committee j) ∩ insert j z.fallen) = #(G.members (G.committee j) ∩ z.fallen) + 1 := by
      rw [inter_insert_of_mem (by simp [Setup.members]), card_insert_of_notMem fun e => may.1 (mem_inter.1 e).2]
    have old := table.get C (ev (G.committee j))
    have C' := table.put (f' := fun ρ => #(G.members ρ ∩ (z.without j).fallen)) C (ev (G.committee j))
      ((Ev.wantCode (e := #(G.members (G.committee j) ∩ z.fallen) + 1)).as fun _ u => ⟨u.1, by
        have := may.2 (G.committee j); have := f_le (G := G) (ρ := G.committee j) Manned.out; omega⟩)
      (by rw [Stand.fallen_without, mine]) fun ρ e => by rw [Stand.fallen_without, inter_insert_of_notMem (by simpa [Setup.members] using e.symm)]
    have n₁ := h.1.1; have n₂ := h.2.1.1; have short := n₂.1.trans_lt (lt.trans (show _ < 2 ^ 300 by decide))
    have L := hj.two (S.place (r' := lates β) 0 fun _ u => u.2.1)
    have H := S.place (r' := sideHeld β z.s.runs) 6 fun _ u => u.2.2.2.2.2.2.2
    refine (ev_stand (z := z.without j) (@ev_world G β E _ _ _ _ _ _ _ _ _ _ _ (Bad.of _) _ _ (fun i a e r o => ?_) ((List.length_map _).trans_le n₁.2.1) n₁.2.2
        ((leaves_made k).spec E β π n z j w lt tidy h) (W.place 1 fun _ u => u.2.2.1) (W.place 2 fun _ u => u.2.2.2.1) (W.place 3 fun _ u => u.2.2.2.2.1) F)
      (@ev_state G β E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Bad.of _) (z.without j).s _ ((List.length_map _).trans_le n₂.1) n₂.2
        (L.comp fun _ ⟨_, _, e, p, p'⟩ => e ▸ p.1 ▸ (stopped_made G).spec E β _ j _ p' short)
        (S.place 1 fun _ u => u.2.2.1) (S.place 2 fun _ u => u.2.2.2.1) (S.place 3 fun _ u => u.2.2.2.2.1) (S.place 4 fun _ u => u.2.2.2.2.2.1) F _ _
        (ev_sideHeld (use2 L (H.comp (c' := .fst) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩) fun _ _ ⟨_, _, e, p, p'⟩ g =>
          e ▸ p.1 ▸ (unpaused_made G).spec E β z.s.runs _ j _ _ _ (fun _ => decide_eq_true_iff) p' g short) (H.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩)) le_rfl le_rfl)
      C' (Z.place 3 fun _ u => u.2.2.2.1) (Z.place 4 fun _ u => u.2.2.2.2)).le ?_
    · obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
      exact n₁.1 i b e' r o
    · have pay (x : ℕ) {y : ℕ} (e : y ≤ 2 ^ 42 + 2 ^ 17 * π) := Nat.mul_le_mul_left x e
      have := pay (z.w.tables.countP (fun y => j ∈ seats y.1.1) + z.w.runs.countP (·.party = j)) (y := 2 ^ 42 + 2 ^ 17 * π) (by omega)
      have := pay (z.s.runs.countP (·.party = j)) (y := 2 ^ 12) (by omega)
      have : wd 64 ≤ 8 := by decide +kernel
      conv_rhs => rw [shows, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      dsimp only; omega,
  Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
