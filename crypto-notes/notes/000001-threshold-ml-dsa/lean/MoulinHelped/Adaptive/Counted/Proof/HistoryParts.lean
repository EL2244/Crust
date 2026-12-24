import MoulinHelped.Adaptive.Counted.Proof.HistoryBase
import MoulinHelped.Adaptive.Counted.Proof.ShowParts
/-! # What a fall shows of one session, one run and one share -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Fall
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped MoulinHelped.Adaptive.Counted
attribute [local irreducible] Counted.tabulated
variable {G : Setup} {α : Type} {b : ℕ}

theorem many_key {key : α → Val} {r : Rep α} : ∀ {l : List α}, (spine (l.map key)).size ≤ b → (∀ x ∈ l, (key x).size ≤ b → r x (key x)) →
    many r l.length l (spine (l.map key))
  | [], _, _ => many_nil.2 rfl
  | x :: l, h, e => by
    change (key x).size + (spine (l.map key)).size + 1 ≤ b at h
    exact many.cons (e x (by simp) (by omega)) (many_key (by omega) fun y o => e y (by simp [o]))
/-- A party of the session I, held by its nonce. -/
def noted (I : SessionId G) : Rep (Party G) := fun j w => ∃ x, I.2.1 j = some x ∧ w = ncode x ∧ w.size ≤ 2 ^ 30
theorem ev_noted [Fair G] {E v w} {I : SessionId G} (h : rid I w) :
    Ev E (pair v w) (seats I.1) (many (noted I) 256) (.comp .snd (.comp .snd .snd)) 5 := by
  have := h.2.1.2; have := card_old h.2.2.2.1; have := card_new I.1
  obtain rfl := h.2.1.1
  refine ⟨_, _, rfl, (many_key (b := 2 ^ 30) (by simp only [rkey, Val.size] at *; omega) fun j e o => ?_).le
    (by simp [seats, Task.partyList, Task.receiverList]; omega), le_rfl⟩
  obtain ⟨x, q⟩ := Option.isSome_iff_exists.1 ((h.1 j).2 e)
  exact ⟨x, q, by rw [q]; rfl, o⟩

/-- The identifier of a session, and the streams with each of its parties. -/
def rowOf (x : SessionId G × (Party G → PairStreams × PairStreams)) :=
  ((x.1.1, (seats x.1.1).map x.1.2.1, x.1.2.2), (seats x.1.1).map fun j => Counted.strands (x.2 j))
theorem row_made (k : Kit G) : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] (j : Party G) I (T : Table G) wI wT, rid I wI →
    streams I.1 T wT → j ∈ seats I.1 → Ev E (pair (pair (code j) wT) wI) (rowOf (I, fun i => (T j i, T i j))) (sized (2 ^ 43 + 2 ^ 39)) c
      (2 ^ 43 + 2 ^ 20 + 2 * π) :=
  ⟨_, fun E β π _ j I T wI wT h h' e => by
    have ht : Ev E (pair (pair (code j) wT) wI) I.1 task (.comp .fst .snd) 3 := ⟨_, _, rfl, h.2.2, le_rfl⟩
    have hj : Ev E (pair (pair (code j) wT) wI) j seat (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have hT : Ev E (pair (pair (code j) wT) wI) T (streams I.1) _ _ := Ev.soFar h'
    have A : Ev E (pair (pair (code j) wT) wI) _ _ _ _ := ev_map (f := I.2.1) (b := 2 ^ 30 + 6) (ev_noted h) fun z => (ev_snd z.ok).comp
      (c' := .pair (.num 1) (.ite .fst (.pair (.num 0) .snd) (.pair (.num 1) .id))) (m' := 9) fun u ⟨x, q, p, s⟩ => by
        rw [q]; subst p
        refine (codeSome (b := 2 ^ 30 + 3) (m := 6) (h := ?_))
        cases x
        · exact ⟨_, _, run_then (m := 1) (n := 3) rfl (by simp [ncode, Val.fst]) rfl, ⟨rfl, by
            simp only [ncode, Sum.elim_inl, Val.size, Val.snd, sizes] at *; omega⟩, by omega⟩
        · exact ⟨_, _, run_else (m := 1) (n := 4) rfl rfl, ⟨rfl, by simp only [ncode, Sum.elim_inr, Val.size, sizes] at *; omega⟩, le_rfl⟩
    have B : Ev E (pair (pair (code j) wT) wI) I.2.2 (sized _) (.comp .fst (.comp .snd .snd)) 5 :=
      ⟨_, _, rfl, by rw [h.2.1.1]; exact ⟨rfl, Small.out (α := Dig) _⟩, le_rfl⟩
    have C := ev_map (f := fun i => Counted.strands (T j i, T i j)) ((ev (seats I.1) (v := pair (pair (code j) wT) wI) (E := E)).among fun _ => id) fun z => evStrands (h := ev_arcs
      (atSeats.get (atSeats.get hT hj e).inRound (ev_snd z.ok.1) z.ok.2) (atSeats.get (atSeats.get hT.inRound (ev_snd z.ok.1) z.ok.2) hj.inRound e))
    exact (codePair (h := codePair (h := ht.as fun _ u => u.1) (h' := codePair (h := A) (h' := B))) (h' := C)).mono
      (fun _ => sized_le (by decide +kernel)) (by simp only [sizes]; omega),
  Sized.out.trans (by decide +kernel)⟩

/-- The private parts and the dithers of a run. -/
def prepOf (x : Task G × Private G × (ℕ → Pair)) := ((seats x.1).map fun j =>
  ((x.2.1.named j).map Counted.strands, Counted.vec (x.2.1.received false j), Counted.vec (x.2.1.received true j)), Counted.first 64 x.2.2)
theorem prep_made (k : Kit G) : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] (a : PrepRun G) w, earlyRun β a w →
    Ev E w (prepOf (a.transcript.task, a.own)) (sized (2 ^ 43 + 2 ^ 40)) c (2 ^ 43 + 2 ^ 40 + 2 * π) :=
  ⟨_, fun E β π _ a w h => by
    have H := ev_id (E := E) h
    have side (y : Bool) : Ev E w (a.own.1.received y) (atSeats a.transcript.task vals) (.comp (y.rec .fst .snd) _) _ :=
      (ev_handed H).comp (m' := 1) fun u p => by cases y; exacts [⟨_, _, rfl, p.1.1, le_rfl⟩, ⟨_, _, rfl, p.2.1.1, le_rfl⟩]
    have C := ev_map (f := fun j => ((a.own.1.named j).map Counted.strands, Counted.vec (a.own.1.received false j), Counted.vec (a.own.1.received true j)))
      ((ev (seats a.transcript.task) (v := w) (E := E)).among fun _ => id) fun z => codePair
      (h := Ev.caseOption (·.map Counted.strands) (r' := sized (2 ^ 35 + 3)) (atSeats.get (ev_named H).inRound (ev_snd z.ok.1) z.ok.2)
        (evEnd.as fun _ e => ⟨e, e ▸ by decide⟩) fun y => codeSome (h := evStrands (h := ev_snd y.ok)))
      (h' := codePair (h := evVec (h := atSeats.get (side false).inRound (ev_snd z.ok.1) z.ok.2))
        (h' := evVec (h := atSeats.get (side true).inRound (ev_snd z.ok.1) z.ok.2)))
    exact (codePair (h := C) (h' := evDith (h := ev_dith H))).mono (fun _ => sized_le (by decide +kernel)) (by simp only [sizes]; omega),
  Sized.out.trans (by decide +kernel)⟩

/-- The number of a session, and the points of a run after its commit point. -/
def pointsOf (x : ℕ × OutputShares) := (x.1, Counted.outputs.map fun o => Counted.vec (x.2 o))
theorem points_made : Made (2 ^ 12) fun c => ∀ E x w, Cost.both cnt keep x w → Ev E w (pointsOf x) (sized (2 ^ 37)) c (2 ^ 37) :=
  ⟨_, fun E x w h => by
    have e : (code Counted.outputs).size ≤ 1200 ∧ ∀ o ∈ Counted.outputs, o ∈ names :=
      ⟨by decide +kernel, fun o p => mem_names.2 (by rintro i (rfl | rfl | rfl) <;> simpa [Counted.outputs, Counted.first] using p)⟩
    have L : Ev E w Counted.outputs (many titled 107) (quote (code Counted.outputs)) 1200 :=
      ⟨_, _, run_quote E _ _, (many_code fun o p => ⟨rfl, e.2 o p⟩).le (by decide), e.1⟩
    have K : Ev E w x.2 keep .snd 1 := ⟨_, _, rfl, h.2, le_rfl⟩
    exact (codePair (h := (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E w x.1 cnt .fst 1)) (h' := ev_map L fun z => evVec (h := K.inRound.op (k := 20) .get (ev_snd z.ok)
      fun _ _ p q => ⟨q.1 ▸ p.2 z.a inferInstance, Nat.mul_le_mul_left 2 (Narrow'.out _ _ q)⟩))).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩

theorem ev_told {E v c m β} [Fair G] {d : Transcript G} (h : Ev E v d (digest β) c m) :
    Ev E v (Counted.told d) (sized (keyBits β)) (.comp (placeCode 2) c) (m + 6) :=
  (ev_dkey h).as fun _ u => sized_val (u.1.trans rfl) u.2
/-- A transcript, and the streams for pads with each of its signers. -/
def padOf (x : Transcript G × (Party G → PairStreams × PairStreams)) := (Counted.told x.1, (x.1.task.signers.sort (· ≤ ·)).map fun j =>
  (Counted.tabulated (2 ^ 21) (nth ((x.2 j).1 .online)), Counted.tabulated (2 ^ 21) (nth ((x.2 j).2 .online))))
theorem pad_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] (j : Party G) d (T : Table G) wd wT, digest β d wd →
    streams d.task (lateOf T) wT → j ∈ d.task.signers → Ev E (pair (pair (code j) wT) wd) (padOf (d, fun i => (T j i, T i j)))
      (sized (keyBits β + 2 ^ 38)) c (2 ^ 38 + 130 * π) :=
  ⟨_, fun E β π _ j d T wd wT h h' e => by
    have hd := ev_snd (E := E) (v := pair (code j) wT) h
    have hj : Ev E (pair (pair (code j) wT) wd) j seat (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have hT : Ev E (pair (pair (code j) wT) wd) (lateOf T) (streams d.task) _ _ := Ev.soFar h'
    have sub (i) (o : i ∈ d.task.signers) : i ∈ seats d.task := mem_seats.2 (mem_union_left _ (signers_sub _ o))
    have S : Ev E (pair (pair (code j) wT) wd) d.task.signers seatSet _ _ := inferInstance
    have one {v c m a b} (g : Ev E v (lateOf T a b) arc c m) := ev_strand (x := T a b .online)
      ((table.get (x := Use.online) (b := 11) (g.as fun _ u => u.1) ((evTag 4).as fun _ u => ⟨u, u ▸ by decide⟩)).as fun _ u => by simpa only [lateOf, if_true] using u)
    have C := ev_map (f := fun i => (Counted.tabulated (2 ^ 21) (nth (T j i .online)), Counted.tabulated (2 ^ 21) (nth (T i j .online))))
      (S.as fun _ u => many_in (seatSet_sort u u.2) fun i o => sub i ((mem_sort _).1 o)) fun z => codePair
        (h := one (atSeats.get (atSeats.get hT hj (sub j e)).inRound (ev_snd z.ok.1) z.ok.2))
        (h' := one (atSeats.get (atSeats.get hT.inRound (ev_snd z.ok.1) z.ok.2) hj.inRound (sub j e)))
    exact (codePair (h := ev_told hd) (h' := C)).mono (fun _ => sized_le (by omega)) (by simp only [sizes]; omega),
  Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Fall
