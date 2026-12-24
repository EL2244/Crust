import MoulinMajority.Counted.Proof.Coordinator.EndReplay
import MoulinMajority.Counted.Proof.Coordinator.EndShow
import MoulinMajority.Counted.Proof.Coordinator.JudgeCalls
open Cost MoulinMajority.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe (exLe exMap exMapM exAs exPure exBind exIte evAt size_lit evBoth)
variable {G : Setup} {v w : Val} {β : ℕ}

theorem earliest_made : Made 600 fun c => ∀ (G : Setup) E (r : Cost.Rep (Party G))
    (z : Cost.Held (Cost.both (upto 32) (many (Cost.both r (upto 32)) 128))), Ev E z.w (earliest z.a.1 z.a.2) (many r 128) c (2 ^ 21) :=
  ⟨_, fun G E r z => by unfold earliest; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def replayOn (l : Link G) (h : ByteBlame.RoundLog G) (T : Party G → List Bytes × (Party G → Bytes)) : Acts G (List (Party G)) :=
  earliest h.length <$> l.task.partyList.mapM fun i => (fun o => (i, differs h l.task i o)) <$> ownAt l h i (T i).1 (T i).2
variable (k : Kit G)
theorem evDiffers {E π c m} [Lends E G k β π] {t i o} {h : ByteBlame.RoundLog G} (p : Ev E v (t, i, o, h) (scene β) c m) :
    Ev E v (differs h t i o) (upto 32) (.comp (differs_made k).code c) (m + (2 ^ 16 + h.length * perFlight π) + 1) :=
  p.comp ((differs_made k).spec E β π (t, i, o, h))
theorem replayOn_made : Made (2 ^ 25) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ
    (x : Link G × ByteBlame.RoundLog G × (Party G → List Bytes × (Party G → Bytes))) w,
    onLink (fun β t => Cost.both (past β t) (atSeats t (showing t))) β x w →
    Cost.Ex E δ (wiredPort β φ) w (replayOn x.1 x.2.1 x.2.2) (seatsOn x.1.task.committee 128) c
           ((157 * 2 ^ 47 + 2 ^ 30) + (2 ^ 18 + 2 ^ 14) * π + 1441792 * φ.sec + 128 * once π + 128 * (x.2.1.length * perFlight π) +
             128 * (x.2.1.length * perReply π)) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (past β x.1.task) (atSeats x.1.task (showing x.1.task)))) x w := ⟨p⟩
    apply Ex.mono
    · apply exMap (r := many (Cost.both (fun j u => seatIn x.1.task j u ∧ j ∈ x.1.task.partyList) (upto 32)) 128)
      · apply exAll (evOlds Ev.want)
        intro i e
        have := evAt (E := E) (v := pair w i.w) (f := x.2.2) (j := i.a) (t := x.1.task) inferInstance (Ev.want (r := seat)) i.ok.2
        have := ((Ev.want (E := E) (v := pair w i.w) (e := x.1.task) (r := task)).two (Ev.want (e := (x.2.1, i.a))
          (r := Cost.both (past β x.1.task) (seatIn x.1.task)))).comp fun _ ⟨_, _, g, q, q'⟩ => g ▸ (handedTo_made k).spec E β π x.1.task _ _ _ q q'
        dsimp only at this
        apply exMap ((ownOn_runs k).call (x := (x.1, handedTo x.2.1 x.1.task i.a, i.a, x.2.2 i.a))
          ((Ev.want (r := Cost.both (hl β) (Cost.both (handedAt x.1.task) (Cost.both (seatIn x.1.task) (showing x.1.task))))).as fun _ => id))
        intro o
        exact evBoth (ev_snd (w := i.w) ⟨i.ok, e⟩).inRound (evDiffers k ((Ev.want (e := (x.1.task, i.a, o.a, x.2.1))
          (r := Cost.both task (Cost.both (seatIn x.1.task) (Cost.both (own x.1.task) (past β x.1.task))))).as fun _ => id))
      · exact fun d => call1 (f := fun z : ℕ × List (Party G × ℕ) => earliest z.1 z.2) (x := (x.2.1.length, d.a)) (earliest_made.spec G E fun j u => seatIn x.1.task j u ∧ j ∈ x.1.task.partyList) (Ev.want (e := (x.2.1.length, d.a))
          (r := Cost.both (upto 32) (many (Cost.both (fun j u => seatIn x.1.task j u ∧ j ∈ x.1.task.partyList) (upto 32)) 128)))
    · exact fun _ _ q => on_home (hl_ok p.1) q (fun j g => (mem_sort _).1 g) le_rfl
    · norm_num [Poly.at, Poly.pure, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem maybe_none {α : Type} {r r' : _root_.Cost.Rep α} {w} (h : _root_.Cost.maybe r none w) : _root_.Cost.maybe r' none w := h
theorem words_short [Fair G] {l : Link G} {u : Party G → Option Bytes} (p : hl β l v) (h : words β l.task u w)
    (e : ¬ (ByteBlame.sortMessages l u (Shows l)).Nonempty) : brief l.task u w := fun j hj => by
  have g := h j hj
  simp only [Finding.Nonempty, ByteBlame.sortMessages, not_or, not_not, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff] at e
  have e₁ := e.1 j (batch_seats p.2.1 ▸ hj); have e₂ := e.2.1 j (batch_seats p.2.1 ▸ hj)
  rcases q : u j with _ | d <;> rw [q] at g e₁ e₂
  · exact maybe_none g
  · have : Shows l j d := by simp_all
    have := partners_le p j; have := cands_le (hl_ok p)
    exact ⟨g.1, sized_pack.2 ⟨(sized_pack.1 g.2).1, by unfold Shows at *; split_ifs at * <;> omega⟩⟩
def closingOn (l : Link G) (h : ByteBlame.RoundLog G) (T : Party G → List Bytes × (Party G → Bytes)) : Acts G (Finding G) := do
  let names ← l.task.partyList.filterM fun i => unboundOn l h i (T i)
  let pairs ← pure (unpairedOn l.task T)
  if ¬ names = [] ∨ ¬ pairs = [] then pure { blamed := names, disputes := pairs } else (fun y => { blamed := y }) <$> replayOn l h T
theorem closing_on (l : Link G) (h : ByteBlame.RoundLog G) (u : Party G → Option Bytes) : closing l h u =
    pure (ByteBlame.sortMessages l u (Shows l)) >>= fun y => if y.Nonempty then pure y else pure (showsOf l.task u) >>= closingOn l h := by
  simp only [closing, closingOn, pure_bind, ← unpaired_on, ← unbound_on]; rfl
instance {E c m ρ n} {x : List (Finset (Party G))} [h : Ev E v x (pairsOn ρ n) c m] :
    Ev E v (x = []) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  have : Ev E v x (many seatSet n) c m := h.as fun _ p => p.1; inferInstance
theorem exAsRep {X : Type} {E δ φ c n} {p : Acts G X} {r r' : Cost.Rep X} (e : ∀ a w, r a w → r' a w) (h : Cost.Ex E δ (wiredPort β φ) v p r c n) :
    Cost.Ex E δ (wiredPort β φ) v p r' c n := h.mono e le_rfl
theorem closingOn_made : Made (2 ^ 25 + 2 ^ 18) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ
    (x : Link G × ByteBlame.RoundLog G × (Party G → List Bytes × (Party G → Bytes))) w,
    onLink (fun β t => Cost.both (begun β t) (atSeats t (showing t))) β x w →
    Cost.Ex E δ (wiredPort β φ) w (closingOn x.1 x.2.1 x.2.2) (found x.1.task.committee) c
           (158 * 2 ^ 47 + (2 ^ 19 - 2 ^ 11) * π + 1466368 * φ.sec + 128 * once π + 128 * (x.2.1.length * perFlight π) +
             128 * (x.2.1.length * perReply π)) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (begun β x.1.task) (atSeats x.1.task (showing x.1.task)))) x w := ⟨p⟩
    apply exLe
    · apply exBind (r := seatsOn x.1.task.committee 128)
      · apply exAsRep (fun _ _ q => on_home (s' := x.1.task.partyList) (hl_ok p.1) q (fun j g => (mem_sort _).1 g) le_rfl)
        apply exFilterM (evOlds Ev.want)
        intro i e
        have := evAt (E := E) (v := pair w i.w) (f := x.2.2) (j := i.a) (t := x.1.task) inferInstance (Ev.want (r := seat)) i.ok.2
        exact (unboundOn_runs k).call (x := (x.1, x.2.1, i.a, x.2.2 i.a))
          ((Ev.want (r := Cost.both (hl β) (Cost.both (begun β x.1.task) (Cost.both (seatIn x.1.task) (showing x.1.task))))).as fun _ => id)
      intro names
      apply exBind (exPure ((unpairedOn_makes k).call (x := (x.1, x.2.2))
        ((Ev.want (r := Cost.both (hl β) (atSeats x.1.task (showing x.1.task)))).as fun _ => id)))
      intro pairs
      apply exIte Ev.wantCode (fun _ => exPure (evFound Ev.want (ev_snd pairs.ok)))
      intro _
      exact exMap (((replayOn_made k).spec E β π δ φ x w ⟨p.1, p.2.1.1, p.2.2⟩).after (c' := .comp .fst .fst) rfl)
        fun y => evNames (ev_snd y.ok)
    · norm_num [Poly.at, Poly.pure, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem closing_done : Made (2 ^ 27) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ
    (x : Link G × ByteBlame.RoundLog G × (Party G → Option Bytes)) w, onLink (fun β t => Cost.both (begun β t) (words β t)) β x w →
    Cost.Ex E δ (wiredPort β φ) w (closing x.1 x.2.1 x.2.2) (found x.1.task.committee) c
           (closingFee.at β π φ + x.2.1.length * flightFee.pure β π) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (begun β x.1.task) (words β x.1.task))) x w := ⟨p⟩
    rw [closing_on]
    apply exLe
    · apply exBind (r := fun y u => found x.1.task.committee y u ∧ y = ByteBlame.sortMessages x.1 x.2.2 (Shows x.1)) (exPure (((shows_makes k).call
        (x := (x.1, x.2.2)) ((Ev.want (r := Cost.both (hl β) (words β x.1.task))).as fun _ => id)).as fun _ g => ⟨g, rfl⟩))
      intro y
      have : Has (found x.1.task.committee) y.a y.w := ⟨y.ok.1⟩
      apply exIte (Ev.test (call1 (r₁ := found x.1.task.committee) (fun z => some_made.spec G E _ z.a z.w z.ok) (ev_snd y.ok.1)) .rfl)
        fun _ => exPure (ev_snd y.ok.1)
      intro e
      apply exBind (exPure ((showsOf_makes k).call (β := β) (x := (x.1, x.2.2)) ((Ev.want (r := Cost.both (hl β) (words β x.1.task))).as
        fun _ g => ⟨g.1, words_short g.1 g.2 (y.ok.2 ▸ e)⟩)))
      intro T
      have := ((closingOn_made k).spec E β π δ φ (x.1, x.2.1, T.a) (pair w.fst (pair w.snd.fst T.w)) ⟨p.1, p.2.1, T.ok⟩).after
        (c' := .pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) .snd))
        (v := pair (pair w y.w) T.w) rfl
      dsimp only at this
      exact this
    · have : 128 * (x.2.1.length * perFlight π) + 128 * (x.2.1.length * perReply π) ≤ x.2.1.length * flightFee.pure β π := by
        rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (le_of_eq (by simp only [perFlight, perReply, Poly.pure]; ring))
      generalize x.2.1.length * flightFee.pure β π = a, x.2.1.length * perFlight π = b, x.2.1.length * perReply π = c at this ⊢
      norm_num [Poly.at, Poly.pure, size_lit, once]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Ending
