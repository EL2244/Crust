import MoulinHelped.Adaptive.Counted.Proof.AidsCall
import MoulinHelped.Adaptive.Counted.Proof.Code.GameSettle
import MoulinHelped.Adaptive.Counted.Proof.Code.SimVeil
import MoulinHelped.Adaptive.Counted.Proof.RoundBase
/-! # A round of four: its draws, its streams and the message of a signer -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Round
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Simulator Safe Aid
variable {G : Setup} {E : Library} {v : Val} {c : Code} {m β : ℕ} (k : Kit G)

theorem head_made : Made (2 ^ 9) fun g => ∀ E (z : Held tried), Ev E z.w (z.a.getD 0 0 % 32) (sized 300) g (2 ^ 13) :=
  ⟨_, fun E z => (Ev.wantCode.as fun _ => sized_le (by decide +kernel)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem place_made : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] (a : OnlineRun G) wa wn, lateRun β a wa → upto 44 a.log.length wn →
    Ev E (pair wa wn) (a.own.1, a.party, a.place) (sized 999) g (2 ^ 17) :=
  ⟨_, fun E β π l a wa wn ha hn => by
    have : Has _ a wa := ⟨ha⟩; have : Has _ a.log.length wn := ⟨hn⟩
    have := use2 (E := E) (v := pair wa wn) (ev a.transcript) (ev_snd (r := upto 128) ⟨hn.1, hn.2.trans (by decide)⟩)
      fun u w p p' => (pastAt_made G).spec E β a.transcript _ u w (lends_low l (by decide)) p p'
    have O : Ev E (pair wa wn) a.own (Cost.both cnt keep) _ _ := ev a.own
    have A := (call1 (f := fun l => l.getD 0 0 % 32) (head_made.spec E) (ev (a.transcript.past.getD a.log.length {}).request.1 (v := pair wa wn))).fin (i := a.place.1)
      (by rw [OnlineRun.place]; cases (a.transcript.past.getD a.log.length {}).request.1 <;> rfl)
    have B := (Ev.wantCode (E := E) (v := pair wa wn) (e := a.log.length % 4)).fin (i := a.place.2) rfl
    exact ((codePair (h := ev a.own.1) (h' := codePair (h := ev a.party) (h' := codePair (h := A) (h' := B)))).as
      fun _ => sized_le (by decide +kernel)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem nth_zero : (0 : Vals) = nth (0 : Fin (2 ^ 21) → Twin) := by funext i; simp [nth]
theorem spare_zero (t : Task G) : spareAt t 0 (num 0) :=
  ⟨fun _ _ _ _ => by rw [show place 0 (num 0) = num 0 from rfl, get_zero, get_zero]; convert (Blank.out : arc 0 _); funext u; simp [lateOf],
    nth_zero ▸ vals_zero, nth_zero ▸ vals_zero⟩
theorem spare_made : Made (2 ^ 15) fun g => ∀ E β π [Lends E G k β π] δ φ [Bad] n (w : World G) (a : OnlineRun G) ww wa wp, world β n w ww → lateRun β a wa →
    sized 999 (a.own.1, a.party, a.place) wp →
    Cost.Ex E δ (notePort β φ) (tuple [ww, wa, wp]) (Stored.spare w a) (spareAt a.transcript.task) g (2 ^ 31 + 264 * π + φ.sec) :=
  ⟨_, fun E β π l δ φ _ n w a ww wa wp hw ha hp => by
    have : Has _ w ww := ⟨hw⟩; have : Has _ a wa := ⟨ha⟩
    have : Var wp a.place.1 (sized 999) (placeCode 2) 5 := ⟨fun _ => ⟨_, _, run_place 2 _, hp.1 ▸ ⟨rfl, (Small.out _).trans (by decide +kernel)⟩, le_rfl⟩⟩
    have : Var wp a.place.2 (sized 999) (.comp .snd (.comp .snd .snd)) 5 := ⟨fun _ => ⟨_, _, rfl, hp.1 ▸ ⟨rfl, (Small.out _).trans (by decide +kernel)⟩, le_rfl⟩⟩
    have Z {v} : Ev E v 0 (spareAt a.transcript.task) (.num 0) 1 := ⟨_, _, rfl, spare_zero _, le_rfl⟩
    rw [tuple3]
    have O : Ev E (pair ww (pair wa (pair wp (num 0)))) a.own (Cost.both cnt keep) _ _ := ev a.own
    refine' exLe (exAs ((w.committed[a.own.1]?.map (·.1)).elim (pure 0) fun I => (·.elim 0 fun ω => if I.1.attempts ≠ 0 ∧ a.transcript.task = I.1.afterCommit ∧
      a.party ∈ I.1.signers then ω.round a.party a.place.1 a.place.2 else 0) <$> call (Stored.Note.coins I)) (by unfold Stored.spare; cases w.committed[a.own.1]? <;> rfl)
      (exSome (ev_committed (ev w.committed) (ev a.own.1)) (exPure Z) fun I wI _ hI => exMap (ex_coins (ev_snd hI)) fun o =>
        Ev.caseOption (·.elim 0 _) (ev_snd o.ok) Z fun ω => ?x)) ?y
    case x =>
      have : Var wI I.1 task .fst 1 := ⟨fun _ => ⟨_, _, rfl, hI.2.2, le_rfl⟩⟩
      have T := (ev a.transcript.task (E := E) (v := pair (pair (pair (pair ww (pair wa (pair wp (num 0)))) wI) o.w) ω.w) (r := task)).as
        (r' := sized (2 ^ 17)) fun _ p => p.1
      have T' := (ev I.1.afterCommit (E := E) (v := pair (pair (pair (pair ww (pair wa (pair wp (num 0)))) wI) o.w) ω.w) (r := task)).as
        (r' := sized (2 ^ 17)) fun _ p => p.1
      exact evIte Ev.wantCode (fun e => e.2.1 ▸ table.get (table.get (keyedBy.get (P := (· ∈ I.1.signers)) (key := code)
        (r := fun _ => table (table (spareAt I.1.afterCommit))) ((ev_snd ω.ok).place 5 fun _ p => p.2.2.2.2.2 e.1) (ev a.party) e.2.2) (ev a.place.1)) (ev a.place.2))
        fun _ => Z
    case y => omega, Sized.out.trans (by decide +kernel)⟩

abbrev Spot (G : Setup) := ℕ × Party G × Fin 32 × Fin 4
/-- The first step on d takes its streams and its mask. -/
def linkUp (d : Transcript G) (p : Spot G) (l : Stored.Links G × Stored.Side G) (x : Stored.Spare G) : Stored.Links G × Stored.Side G := let u := l.2.used p
  if (l.1.lookup d).isSome then l else (l.1 ++ [(d, if u.1 then 0 else x.1)],
    { l.2 with masks := update l.2.masks d (if u.1 then 0 else nth x.2.2), used := update l.2.used p (true, u.2) })
theorem linkUp_made : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] (d : Transcript G) p l x wd wp wl wx, digest β d wd → sized 999 p wp →
    Cost.both (linkedBy β) (aside β) l wl → spareAt d.task x wx →
    Ev E (pair (pair wd wp) (pair wl wx)) (linkUp d p l x) (Cost.both (linkedBy β) (aside β)) g (490 * 2 ^ 38 + 1190 * π) :=
  ⟨_, fun E β π L d p l x wd wp wl wx hd hp hl hx => by
    have : Has _ d wd := ⟨hd⟩; have : Has _ p wp := ⟨hp⟩; have : Has _ l wl := ⟨hl⟩; have := L.large
    have A : Ev E (pair (pair wd wp) (pair wl wx)) l.1 _ _ _ := ev l.1
    have B : Ev E (pair (pair wd wp) (pair wl wx)) l.2 _ _ _ := ev l.2
    have U := table.get (ev_used B) (ev p)
    have X : Ev E (pair (pair wd wp) (pair wl wx)) (if (l.2.used p).1 then 0 else x) (spareAt d.task) _ _ :=
      evIte (ev ((l.2.used p).1 = true)) (fun _ => evAt (.num 0) (spare_zero _) rfl) fun _ => evAt (.comp .snd .snd) hx rfl
    have C := ev_cellAt B (ev d)
    have K := ev_linkAt A (ev d)
    refine (evIte (ev ((l.1.lookup d).isSome = true)) (fun _ => ev l) fun e => ev_pair
      (use3 A (ev d) (X.place (y := if (l.2.used p).1 then 0 else x.1) (r' := fun T => streams d.task (lateOf T)) 0 fun _ q => by have := q.1; split_ifs at this ⊢ <;> exact this) fun _ _ _ p₀ p₁ p₂ =>
        (linkPush_made k).spec E β π _ d _ _ _ _ p₀ p₁ p₂ (Option.not_isSome_iff_eq_none.1 e))
      (ev_aside (y := { l.2 with masks := update l.2.masks d (if (l.2.used p).1 then 0 else nth x.2.2), used := update l.2.used p (true, (l.2.used p).2) })
        (ev_atDigest (ev_cells B) (ev d) (ev_sideCell (x := (if (l.2.used p).1 then 0 else nth x.2.2, l.2.sums d, l.2.sent d, l.2.spoke d))
        (X.place 2 fun _ q => by have := q.2.2; split_ifs at this ⊢; exacts [nth_zero ▸ this, this])
        (cell_sum (x := cellOf l.2 d) C) (cell_sent (x := cellOf l.2 d) C) (cell_spokes (x := cellOf l.2 d) C)) (by simp [cellOf]) fun z q => by simp [cellOf, q])
        (ev_extra (y := l.2) B) (table.put (ev_used B) (ev p) (ev_pair (ev true) (ev (l.2.used p).2)) (update_self ..) fun _ q => update_of_ne q ..)
        hl.2.quiet)).le ?_
    simp only [keyBits, Code.sizes]; omega, Sized.out.trans (by decide +kernel)⟩

/-- What is left of the sum for the last signer. -/
def rest [Bad] (a : OnlineRun G) (r : Vals × Stored.Side G) : Vals × Stored.Side G :=
  (r.1 - ∑ i ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, r.2.sent a.transcript i, r.2)
theorem rest_made : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) (a : OnlineRun G) r ws wa wr, state β n s ws → lateRun β a wa →
    Cost.both vals (aside β) r wr → Ev E (tuple [ws, wa, wr]) (rest a r) (Cost.both vals (aside β)) g (85 * 2 ^ 38 + 306 * π) :=
  ⟨_, fun E β π L _ n s a r ws wa wr hs ha hr => by
    have : Has _ s ws := ⟨hs⟩; have : Has _ a wa := ⟨ha⟩; have : Has _ r wr := ⟨hr⟩; have := L.large
    rw [tuple3]
    refine' ((cell_sent (x := cellOf r.2 a.transcript) (ev_cellAt (ev r.2) (ev a.transcript))).keep fun u p => ?x).le ?y
    case x =>
      have := state_flags (E := E) (v := pair (pair ws (pair wa (pair wr (num 0)))) u) (ev s)
      exact ev_pair (call2 (f := (· - ·)) (subV.spec E) (ev r.1 (r := vals)) (ev_over (ev ((a.transcript.task.signers \ G.corrupt).erase a.party))
        (card_erase_le.trans (few_signers ha.2.2.1.1.2.1 sdiff_subset)) fun j e => atSeats.get (Ev.soFar p) (ev_snd (r := seat) ⟨rfl, seat_size j⟩)
          (signer_seat (mem_sdiff.1 (mem_of_mem_erase e)).1))) (ev r.2)
    case y => rw [keyBits]; omega, Sized.out.trans (by decide +kernel)⟩
/-- The message leaves, and the tables keep it. -/
def told (i : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (r : Vals × Stored.Side G) : (Vals × State G) × Stored.Side G :=
  (s.formed a f (r.1 + x), { r.2 with
    sent := update r.2.sent a.transcript (update (r.2.sent a.transcript) a.party r.1)
    spoke := update r.2.spoke a.transcript (update (r.2.spoke a.transcript) a.party (some (i, f))) })
theorem told_made : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] [Bad] n i a f x (s : State G) r ws wa wg wx wf wr, state β n s ws → lateRun β a wa →
    gated f.holds f.shown wg → vals x wx → spokeAt β a.transcript a.party (i, f) wf → Cost.both vals (aside β) r wr →
    Ev E (pair (pair (pair ws wa) (pair wg wx)) (pair wf wr)) (told i a f x s r) (Cost.both (Cost.both vals (state β n)) (aside β)) g (572 * 2 ^ 38 + 1232 * π) :=
  ⟨_, fun E β π L _ n i a f x s r ws wa wg wx wf wr hs ha hg hx hf hr => by
    have : Has _ s ws := ⟨hs⟩; have : Has _ a wa := ⟨ha⟩; have : Has _ r wr := ⟨hr⟩; have : Has _ x wx := ⟨hx⟩; have := L.large
    have : Has (fun (_ : Unit) => gated f.holds f.shown) () wg := ⟨hg⟩; have : Has _ (i, f) wf := ⟨hf⟩
    have B : Ev E (pair (pair (pair ws wa) (pair wg wx)) (pair wf wr)) r.2 _ _ _ := ev r.2
    have C := ev_cellAt B (ev a.transcript)
    refine (ev_pair (use2 ((ev s).two (ev a)) ((Ev.want (e := ()) (r := fun _ => gated f.holds f.shown)).two
      (call2 (f := (· + ·)) (addV.spec E) (ev r.1 (r := vals)) (ev x (r := vals)))) (s := Cost.both vals (state β n)) (by
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩; exact (formed_made k).spec E β π n s a f _ _ _ _ _ p₀ p₁ p₂ p₃))
      (ev_aside (y := (told i a f x s r).2) (ev_atDigest (ev_cells B) (ev a.transcript) (ev_sideCell (x := (r.2.masks a.transcript, r.2.sums a.transcript,
        update (r.2.sent a.transcript) a.party r.1, update (r.2.spoke a.transcript) a.party (some (i, f)))) (cell_mask (x := cellOf r.2 _) C)
        (cell_sum (x := cellOf r.2 _) C) (atSeats.put (cell_sent (x := cellOf r.2 _) C) (ev a.party) (ev r.1))
        (spokes.put (cell_spokes (x := cellOf r.2 _) C) (ev a.party) (ev (i, f) (r := spokeAt β a.transcript a.party)).some))
        (by simp [cellOf, told]) fun z q => by simp [cellOf, told, q]) (ev_extra (y := r.2) B) (ev_used (y := r.2) B) hr.2.quiet)).le ?_
    rw [keyBits]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Round
