-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimEnd`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyStub
import MoulinMajority.Adaptive.Counted.Proof.Code.GameOwn
import MoulinMajority.Adaptive.Counted.Proof.Code.SimBefore
import MoulinMajority.Adaptive.Counted.Proof.Code.SimBend
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

variable (k : Kit G)
theorem keys_made : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] (t : Task G) (T : Table G) (j : Party G) wt wT,
    task t wt → streams t T wT → j ∈ seats t →
    Ev E (pair (pair wt wT) (code j)) (fun i => (T j i, T i j)) (atSeats t arcs) g (2 ^ 20 + 2 * π) :=
  ⟨_, fun E β π _ t T j wt wT ht hT hj => by
    have := Has.mk ht
    have J {v} : Ev E (pair (pair v (code j)) v) j seat (.comp .snd .fst) 3 := evAt _ ⟨rfl, seat_size j⟩ rfl
    refine ((evCells (f := fun i => (T j i, T i j)) (r := arcs) (inferInstance : Ev E _ (seats t) _ _ _) fun i e =>
      have X : Ev E (pair (pair (pair wt wT) (code j)) i.w) T (atSeats t (atSeats t arc)) _ _ := evAt (.comp .snd (.comp .fst .fst)) hT rfl
      have J : Ev E (pair (pair (pair wt wT) (code j)) i.w) j seat _ _ := evAt (.comp .snd .fst) ⟨rfl, seat_size j⟩ rfl
      (((X.atParty J hj).atParty (ev_snd i.ok) e).two ((X.atParty (ev_snd i.ok) e).atParty J hj)).as fun _ ⟨x, y, q, p, p'⟩ =>
        q ▸ ⟨⟨p, p'⟩, by have := p.2; have := p'.2; simp only [Val.size]; omega⟩).as fun _ p => p.atSeats).le ?_
    simp only [Code.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem pad_made : Made (2 ^ 12) fun g => ∀ (G : Setup) [Fair G] E (t : Task G) (j : Party G) S keys u u' u'', seat j u → seatSet S u' →
    atSeats t arcs keys u'' → (∀ j ∈ S, j ∈ seats t) → #S ≤ 128 → Ev E (tuple [u, u', u'']) (padOver j S keys .online) vals g (2 ^ 38 + 2 ^ 34) :=
  ⟨_, fun G _ E t j S keys u u' u'' p p' p'' sub e => by
    have B : Early.band t 128 S u' := ⟨_, sort_nodup _ _, sort_toFinset _ _,
      Early.many_of (seatSet_sort p' e) fun j q => sub j ((mem_sort _).1 q)⟩
    have P := Early.ev_padTo (E := E) (v := tuple [u, u', u'']) (u := .online) (evAt (placeCode 1) B (run_place 1 _))
      (evAt (placeCode 0) p (run_place 0 _)) (evAt (placeCode 2) p'' (run_place 2 _))
      (evAt (r := sized 11) (n := 4) (.num 4) ⟨rfl, Small.out _⟩ rfl) (ev_upto (N := 2 ^ 21) (by decide))
    exact (P.comp fun w q => ev_vals (ev_upto (N := 2 ^ 21) (by decide)) (by decide) (fun i l =>
      ev_at (evAt .fst q rfl) ((ev_snd i.ok).as fun _ => upto_sized) l) (Early.padOver_far keys .online)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_pad [Fair G] {t : Task G} {j : Party G} {S keys} {c'' m''} (h : Ev E v j seat c m) (h' : Ev E v S seatSet c' m')
    (h'' : Ev E v keys (atSeats t arcs) c'' m'') (sub : ∀ j ∈ S, j ∈ seats t) (e : #S ≤ 128) : Ev E v (padOver j S keys .online) vals
      (.comp pad_made.code (three c c' c'')) (m + m' + m'' + (2 ^ 38 + 2 ^ 34) + 5) :=
  use3 h h' h'' fun _ _ _ p p' p'' => pad_made.spec G E t j S keys _ _ _ p p' p'' sub e
theorem totals_eq [Bad] (z : World G) (a : PrepRun G) (κ : PrepResult G) (e : a.transcript.task.receivers = ∅) : z.secrets a κ =
    through G.point (least (a.transcript.task.parties \ G.corrupt) a.transcript.task.f).toFinset
      (fun j => ((z.peerRun a.transcript j).map z.own).elim 0 (κ.out j)) 0 := by
  have o (j) : ((z.peerRun a.transcript j).elim 0 fun b => κ.out j (z.own b)) = ((z.peerRun a.transcript j).map z.own).elim 0 (κ.out j) := by
    cases z.peerRun a.transcript j <;> rfl
  funext x; simp only [World.secrets, o, e, ne_eq, not_true, and_false, if_false]; rfl
theorem outs_le (t : Task G) : Early.outsFor t ≤ 129 * 2 ^ 36 := by unfold Early.outsFor; split_ifs <;> omega
theorem outAt_made : Made (2 ^ 24 + 2 ^ 19) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a κ wz wa wκ (j : Party G),
    world β n z wz → earlyRun β a wa → passedBy β a κ wκ → j ∈ seats a.transcript.task → Ev E (pair (tuple [wz, wa, wκ]) (code j))
      (((z.peerRun a.transcript j).map z.own).elim 0 (κ.out j)) keep g (130 * 2 ^ 36 + 2 ^ 10 * π) :=
  ⟨_, fun E β π _ _ n z a κ wz wa wκ j hz ha hκ hj => by
    obtain ⟨l, hl, e⟩ := hκ.played
    have M := evAfter (v := pair (tuple [wz, wa, wκ]) (code j)) (k := 13)
      (c' := three (.comp .fst .fst) (.comp (.comp .fst .snd) .fst) .snd) ((mateOwn_made k).spec E β π n z a j wz wa hz ha) rfl
    have O (o : Held (own a.transcript.task)) := (evAfter (v := pair (pair (tuple [wz, wa, wκ]) (code j)) o.w) (k := 33)
      (c' := .pair (three (.comp (placeCode 0) (.comp (placeCode 1) (.comp (placeCode 1) (.comp .fst .fst)))) (.comp .snd .fst) .snd)
        (.comp .snd (.comp (placeCode 2) (.comp .fst .fst))))
      ((outsFor_made k).spec E β π a.transcript.task a.party j o.a l κ _ o.w _ ha.2.2.1.1 hj o.ok hl e) rfl).comp
      (e' := κ.out j o.a) (r' := keep) fun u p => evAt .snd p.2.1 rfl
    refine (Ev.caseOption (·.elim 0 (κ.out j)) M (Ev.blank (x := (0 : OutputShares))) O).le ?_
    have := outs_le a.transcript.task; omega, Sized.out.trans (by decide +kernel)⟩
theorem crew_made : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) (a : PrepRun G) wz wa, world β n z wz → earlyRun β a wa →
    Ev E (pair wz wa) (a.transcript.task.parties \ G.corrupt, a.transcript.task.f) (Cost.both seatSet (upto 63)) g (2 ^ 19 + 4 * π) :=
  ⟨_, fun E β π _ _ n z a wz wa hz ha => by
    have := world_flags (E := E) (ev_fst' (v := pair wz wa) hz); have := ev_snd (E := E) (v := wz) ha
    exact (ev_pair inferInstance inferInstance).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem totals_made : Made (2 ^ 24 + 2 ^ 20) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a κ wz wa wκ,
    world β n z wz → earlyRun β a wa → passedBy β a κ wκ → a.transcript.task.receivers = ∅ →
    Ev E (tuple [wz, wa, wκ]) (z.secrets a κ) keep g (2 ^ 49 + 2 ^ 48 + 2 ^ 46 + 2 ^ 17 * π) :=
  ⟨_, fun E β π _ _ n z a κ wz wa wκ hz ha hκ e => by
    rw [totals_eq z a κ e]
    exact (ev_total (ev_id (r := same (tuple [wz, wa, wκ])) (x := ()) rfl)
      (use2 (evAt (placeCode 0) hz (run_place 0 _)) (evAt (placeCode 1) ha (run_place 1 _)) ((crew_made k).spec E β π n z a)) fun u p j e =>
      p ▸ (outAt_made k).spec E β π n z a κ wz wa wκ j hz ha hκ (mem_seats.2 (mem_union_left _ (mem_sdiff.1 e).1))).le (by omega),
    Sized.out.trans (by decide +kernel)⟩

def standing [Bad] (z : World G) (d : Transcript G) (h : Party G) (l : ℕ → ℕ) (j : Party G) : OutputShares :=
  if j = h then 0 else ((z.peerRun d j).map z.own).elim 0 fun o => castK o.dither l
theorem others_eq [Bad] (z : World G) (d : Transcript G) (h : Party G) (l : ℕ → ℕ) (τ : ℕ) :
    (∑ j ∈ (least (d.task.parties \ G.corrupt) d.task.f).toFinset, standing z d h l j) (.nonce τ) = casted (z.otherDithers d h (l τ)) := by
  rw [World.otherDithers, casted_sum, Finset.sum_apply, ← filter_ne', sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold standing; split_ifs with e e'
  · exact absurd e e'
  · rfl
  · cases z.peerRun d j; exacts [(by simpa using casted_sub 0 0 : casted 0 = 0).symm, rfl]
theorem standing_made : Made (2 ^ 18 + 2 ^ 14) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) (a : PrepRun G) h l wz wa wl (j : Party G),
    world β n z wz → earlyRun β a wa → lower 32 (upto 63) l wl →
    Ev E (pair (tuple [wz, wa, code h, wl]) (code j)) (standing z a.transcript h l j) keep g (2 ^ 35 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ _ n z a h l wz wa wl j hz ha hl => by
    have M := evAfter (v := pair (tuple [wz, wa, code h, wl]) (code j)) (k := 13)
      (c' := three (.comp .fst .fst) (.comp (.comp .fst .snd) .fst) .snd) ((mateOwn_made k).spec E β π n z a j wz wa hz ha) rfl
    have O (o : Held (own a.transcript.task)) := call2 (f := castK) (castK_made.spec E) (v := pair (pair (tuple [wz, wa, code h, wl]) (code j)) o.w)
      (evAt (r := lower 64 (pairs 70)) (x := o.a.dither) (n := 7) (.comp (placeCode 2) .snd) (u := place 2 o.w)
        (let ⟨_, _, _, e, p⟩ := o.ok; e ▸ p.2.2.2) rfl)
      (evAt (n := 11) (.comp (placeCode 3) (.comp .fst .fst)) hl rfl)
    have J : Ev E (pair (tuple [wz, wa, code h, wl]) (code j)) j seat .snd 1 := ev_snd ⟨rfl, seat_size j⟩
    have H : Ev E (pair (tuple [wz, wa, code h, wl]) (code j)) h seat (.comp (placeCode 2) .fst) 7 := evAt _ ⟨rfl, seat_size h⟩ rfl
    have T : Ev E (pair (tuple [wz, wa, code h, wl]) (code j)) (j = h) _ _ _ := inferInstance
    have N := Ev.caseOption (·.elim 0 fun o => castK o.dither l) M (Ev.blank (x := (0 : OutputShares)) (r := keep))
      fun o => by rw [Option.elim_some]; exact O o
    refine (T.branch (e := standing z a.transcript h l j) (r := keep) (fun _ => test_zero) (fun e => (Ev.blank (x := (0 : OutputShares)) (r := keep)).as
      fun _ p => by rw [standing, if_pos e]; exact p) fun e => N.as fun _ p => by rw [standing, if_neg e]; exact p).le ?_
    clear N T H J O M
    omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Simulator
