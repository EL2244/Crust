import Moulin.Counted.Math
import MoulinHelped.Counted.Proof.Programs.EarlyStub
import MoulinHelped.Counted.Proof.Programs.GameOwn
import MoulinHelped.Counted.Proof.Programs.SimBend
import MoulinHelped.Counted.Proof.Programs.SimRetag
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def moved (t : Task G) (D : OutputShares) (h j : Party G) : OutputShares :=
  if t.cap.1 = 2 then Function.update (Function.update (zAt G t.committee (G.point j) • D) .part (if j = h then D .keyMask else 0)) .keyMask
    (zAt G (far t) (G.point j) • D .keyMask) else zAt G t.committee (G.point j) • D
theorem aimed_eq {t : Task G} {h : Party G} (e : (t.holders \ G.corrupt).min = some h) (tot aim : OutputShares) (j : Party G) :
    shiftTo t tot aim j = moved t (aim - tot) h j := by
  have l : t.IsLeader j ↔ j = h := by rw [Task.IsLeader, e]; exact ⟨fun g => (Option.some.inj g).symm, fun g => g ▸ rfl⟩
  funext x; cases t <;> cases x <;> simp [shiftTo, moved, Task.cap, far, Z_eq, l]
def added (t : Task G) (D : OutputShares) (own : MoulinMajority.Vals) (h : Party G) (S : Finset (Party G) × Finset (Party G)) (T : Table G) (j : Party G) : OutputShares :=
  moved t D h j + Pi.single .pad (padOver j (if j ∈ t.receivers then S.2 else S.1) (fun i => (T j i, T i j)) .online) + Pi.single .wideMask (if j = h then own else 0)
variable (k : Kit G)
theorem moved_made : Made (2 ^ 15) fun g => ∀ E β π [Lends E G k β π] (z : Held (Cost.both task (Cost.both keep (Cost.both (seat (G := G)) seat)))),
    Ev E z.w (moved z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) keep g (2 ^ 42 + 2 ^ 37 + (2 ^ 11 + 4) * π) :=
  ⟨_, fun E β π _ z => by
    have A := ev_zAt (E := E) (v := z.w) (ρ := z.a.1.committee) (x := G.point z.a.2.2.2) inferInstance inferInstance
    have B := ev_zAt (E := E) (v := z.w) (ρ := far z.a.1) (x := G.point z.a.2.2.2) inferInstance inferInstance
    have C : Ev E z.w (zAt G z.a.1.committee (G.point z.a.2.2.2) • z.a.2.1) keep _ _ := inferInstance
    refine (((ev_pair C (ev_pair B (inferInstance : Ev E z.w (z.a.2.1 .keyMask, z.a.1.cap.1 = 2, z.a.2.2.2 = z.a.2.2.1) _ _ _))).once
      (f := fun y => if y.2.2.2.1 then Function.update (Function.update y.1 .part (if y.2.2.2.2 then y.2.2.1 else 0)) .keyMask (y.2.1 • y.2.2.1)
        else y.1) (r' := keep) fun _ => Ev.want).as fun _ p => by unfold moved; convert p).le ?_
    simp only [wd_eq, Programs.sizes, long, Nat.reducePow, Nat.reduceMul]; omega, Sized.out.trans (by decide +kernel)⟩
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
    simp only [Programs.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem pad_made : Made (2 ^ 12) fun g => ∀ (G : Setup) [Fair G] E (t : Task G) (j : Party G) S keys u u' u'', seat j u → seatSet S u' →
    atSeats t arcs keys u'' → (∀ j ∈ S, j ∈ seats t) → #S ≤ 128 → Ev E (tuple [u, u', u'']) (padOver j S keys .online) vals g (2 ^ 38 + 2 ^ 34) :=
  ⟨_, fun G _ E t j S keys u u' u'' p p' p'' sub e => by
    have B : Early.band t 128 S u' := ⟨_, sort_nodup _ _, sort_toFinset _ _,
      many_among (seatSet_sort p' e) fun j q => sub j ((mem_sort _).1 q)⟩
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
theorem join_keep : Made (2 ^ 13) fun g => ∀ E (z : Held (Cost.both keep (Cost.both vals (Cost.both (sized 2 : Cost.Rep Prop) vals)))),
    Ev E z.w (z.a.1 + Pi.single .pad z.a.2.1 + Pi.single .wideMask (if z.a.2.2.1 then z.a.2.2.2 else 0)) keep g (2 ^ 39 + 2 ^ 38) :=
  ⟨_, fun E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem isNew_made : Made (2 ^ 10) fun g => ∀ E β π [Lends E G k β π] (z : Held (Cost.both (task (G := G)) seat)),
    Ev E z.w (z.a.2 ∈ z.a.1.receivers) (sized 2) g (2 ^ 19 + π) := ⟨_, fun E β π _ z => Ev.want.le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem added_made : Made (2 ^ 17) fun g => ∀ E β π [Lends E G k β π] (t : Task G) D own (h : Party G) S T wt wD wo wh wS wT,
    task t wt → keep D wD → vals own wo → seat h wh → Cost.both seatSet seatSet S wS → streams t T wT → S.1 ⊆ t.parties → S.2 ⊆ t.receivers →
    Ev E (tuple [wt, wD, wo, wh, wS, wT]) (added t D own h S T) (atSeats t keep) g (21 * 2 ^ 46 + (2 ^ 19 + 2 ^ 11) * π) :=
  ⟨_, fun E β π _ t D own h S T wt wD wo wh wS wT ht hD ho hh hS hT sub few => by
    have := Has.mk ht; have := Has.mk hD; have := Has.mk ho; have := Has.mk hh
    have T₀ : Ev E (tuple [wt, wD, wo, wh, wS, wT]) t task _ _ := evAt (placeCode 0) ht (run_place 0 _)
    have one (j : Held (seat (G := G))) (e : j.a ∈ seats t) :=
      have at' {α} {r : Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [wt, wD, wo, wh, wS, wT]))) :
        Ev E (pair (tuple [wt, wD, wo, wh, wS, wT]) j.w) x r (.comp (placeCode i) .fst) (1 + (2 * i + 1) + 1) :=
          (evAt (placeCode i) p (run_place i _)).inRound
      have J : Ev E (pair (tuple [wt, wD, wo, wh, wS, wT]) j.w) j.a seat .snd 1 := ev_snd j.ok
      have M := call1 (f := fun z => moved z.1 z.2.1 z.2.2.1 z.2.2.2) ((moved_made k).spec E β π)
        (ev_pair (at' 0 ht) (ev_pair (at' 1 hD) (ev_pair (at' 3 hh) J)))
      have K := use2 ((at' 0 ht).two (at' 5 hT)) J (e := fun i => (T j.a i, T i j.a)) (s := atSeats t arcs)
        fun _ _ ⟨u, u', q, p, p'⟩ p'' => q ▸ p''.1 ▸ (keys_made k).spec E β π t T j.a u u' p p' e
      have H := at' 3 hh
      have N := (call2 (f := fun (t : Task G) j => j ∈ t.receivers) ((isNew_made k).spec E β π) (at' 0 ht) J).branch (p := j.a ∈ t.receivers)
        (e := if j.a ∈ t.receivers then S.2 else S.1) (fun _ => test_zero) (fun q => ((at' 4 hS).comp fun _ p => ev_snd'' p.2).as fun _ p => by rwa [if_pos q])
        fun q => ((at' 4 hS).comp fun _ p => ev_fst' p.1).as fun _ p => by rwa [if_neg q]
      (ev_pair M (ev_pair (ev_pad J N K (fun i q => mem_seats.2 (by
          split_ifs at q; exacts [mem_union_right _ (few q), mem_union_left _ (sub q)])) (by
          split_ifs; exacts [(card_le_card few).trans (card_new t), (card_le_card sub).trans (card_old ht.2.1)])) (ev_pair (inferInstance : Ev E _ (j.a = h) _ _ _) (at' 2 ho)))).comp
        (e' := added t D own h S T j.a) (r' := keep) fun u p => (join_keep.spec E ⟨_, u, p⟩).as fun _ g => by unfold added; convert g
    refine ((evCells (f := added t D own h S T) (inferInstance : Ev E _ (seats t) _ _ _) one).as fun _ p => p.atSeats).le ?_
    simp only [Programs.sizes]; omega, Sized.out.trans (by decide +kernel)⟩

theorem totals_eq (z : World G) (a : PrepRun G) (κ : PrepResult G) : z.secrets a κ =
    let x (j : Party G) := ((z.peerRun a.transcript j).map z.own).elim 0 (κ.out j)
    Function.update (secretOf a.transcript.task.holders a.transcript.task.f x) .keyMask
      (if a.transcript.task.receivers = ∅ then secretOf a.transcript.task.holders a.transcript.task.f x .keyMask else secretOf a.transcript.task.receivers (a.transcript.task.degree true) x .keyMask) := by
  have e (j) : ((z.peerRun a.transcript j).elim 0 fun b => κ.out j (z.own b)) = ((z.peerRun a.transcript j).map z.own).elim 0 (κ.out j) := by
    cases z.peerRun a.transcript j <;> rfl
  funext x; simp only [World.secrets, e]; by_cases h : x = .keyMask <;> by_cases h' : a.transcript.task.receivers = ∅ <;> simp [h, h']
theorem outAt_made : Made (2 ^ 24 + 2 ^ 19) fun g => ∀ E β π [Lends E G k β π] n (z : World G) a κ wz wa wκ (j : Party G),
    world β true n z wz → earlyRun β a wa → passedBy β a κ wκ → j ∈ seats a.transcript.task → Ev E (pair (tuple [wz, wa, wκ]) (code j))
      (((z.peerRun a.transcript j).map z.own).elim 0 (κ.out j)) keep g (Early.outsFor a.transcript.task + 2 ^ 36 + 2 ^ 7 + (2 ^ 13 + 2 ^ 9) * π) :=
  ⟨_, fun E β π _ n z a κ wz wa wκ j hz ha hκ hj => by
    obtain ⟨l, hl, e⟩ := hκ.played
    have M := evAfter (v := pair (tuple [wz, wa, wκ]) (code j)) (k := 13)
      (c' := three (.comp .fst .fst) (.comp (.comp .fst .snd) .fst) .snd) ((mateOwn_made k).spec E β π n z a j wz wa hz ha) rfl
    have O (o : Held (own a.transcript.task)) := (evAfter (v := pair (pair (tuple [wz, wa, wκ]) (code j)) o.w) (k := 33)
      (c' := .pair (three (.comp (placeCode 0) (.comp (placeCode 1) (.comp (placeCode 1) (.comp .fst .fst)))) (.comp .snd .fst) .snd)
        (.comp .snd (.comp (placeCode 2) (.comp .fst .fst))))
      ((outsFor_made k).spec E β π a.transcript.task a.party j o.a l κ _ o.w _ ha.2.2.1.1 hj o.ok hl e) rfl).comp
      (e' := κ.out j o.a) (r' := keep) fun u p => evAt .snd p.2.1 rfl
    refine (Ev.caseOption (·.elim 0 (κ.out j)) M (Ev.blank (x := (0 : OutputShares))) O).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem ev_either {P : Prop} [Decidable P] {e : α} {r : Cost.Rep α} {c'' m''} (h : Ev E v P (sized b) c m) (h' : P → Ev E v e r c' m')
    (h'' : ¬ P → Ev E v e r c'' m'') : Ev E v e r (.ite c c' c'') (m + (if P then m' else m'') + 1) :=
  (h.branch (m' := if P then m' else m'') (m'' := if P then m' else m'') (fun _ => test_zero) (fun g => by rw [if_pos g]; exact h' g)
    fun g => by rw [if_neg g]; exact h'' g).le (by rw [max_self])
theorem totals_made : Made (2 ^ 25 + 2 ^ 21) fun g => ∀ E β π [Lends E G k β π] n (z : World G) a κ wz wa wκ,
    world β true n z wz → earlyRun β a wa → passedBy β a κ wκ → Ev E (tuple [wz, wa, wκ]) (z.secrets a κ) keep g
      (if a.transcript.task.receivers = ∅ then 64 * Early.outsFor a.transcript.task + 2 ^ 48 + 2 ^ 45 + (2 ^ 19 + 2 ^ 15 + 2 ^ 14 + 2 ^ 9) * π
        else 128 * Early.outsFor a.transcript.task + 2 ^ 49 + 2 ^ 46 + (2 ^ 20 + 2 ^ 16 + 2 ^ 15 + 2 ^ 10) * π) := by
  apply Exists.intro; refine ⟨fun E β π _ n z a κ wz wa wκ hz ha hκ => ?_, ?_⟩
  · have A : Ev E (tuple [wz, wa, wκ]) a (earlyRun β) _ _ := evAt (placeCode 1) ha (run_place 1 _)
    have T : Ev E (tuple [wz, wa, wκ]) a.transcript.task task _ _ := inferInstance
    have I : Ev E (tuple [wz, wa, wκ]) () (same (tuple [wz, wa, wκ])) .id 1 := ev_id rfl
    have N : Ev E (tuple [wz, wa, wκ]) (a.transcript.task.receivers = ∅) _ _ _ := inferInstance
    have X := ev_total I (ev_pair (x := a.transcript.task.holders) inferInstance (inferInstance : Ev E _ a.transcript.task.f (upto 63) _ _)) fun u p j e =>
      p ▸ (outAt_made k).spec E β π n z a κ wz wa wκ j hz ha hκ (mem_seats.2 (mem_union_left _ (holders_sub _ e)))
    have Y := ev_total I (ev_pair (x := a.transcript.task.receivers) (y := a.transcript.task.degree true) inferInstance inferInstance) fun u p j e =>
      p ▸ (outAt_made k).spec E β π n z a κ wz wa wκ j hz ha hκ (mem_seats.2 (mem_union_right _ e))
    have W (o : OutputShares) (u) (p : keep o u) := (ev_pair (ev_snd (v := tuple [wz, wa, wκ]) p) Y.inRound).once (r' := keep)
      (f := fun y => Function.update y.1 .keyMask (y.2 .keyMask)) fun _ => Ev.want
    rw [totals_eq]
    refine (X.keep fun u p => ev_either N.inRound (fun e => (ev_snd p).as fun _ g => by simpa only [if_pos e, Function.update_eq_self] using g)
      fun e => (W _ u p).as fun _ g => by simpa only [if_neg e] using g).le ?_
    clear W Y X N I T A
    split_ifs <;> omega
  · exact Sized.out.trans (by decide +kernel)

def standing (z : World G) (d : Transcript G) (h : Party G) (l : ℕ → ℕ) (j : Party G) : OutputShares :=
  if j = h then 0 else ((z.peerRun d j).map z.own).elim 0 fun o => castK o.dither l
theorem others_eq (z : World G) (d : Transcript G) (h : Party G) (l : ℕ → ℕ) (τ : ℕ) :
    (∑ j ∈ (least d.task.holders d.task.f).toFinset, standing z d h l j) (.nonce τ) = casted (z.otherDithers d h (l τ)) := by
  rw [World.otherDithers, casted_sum, Finset.sum_apply, ← filter_ne', sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold standing; split_ifs with e e'
  · exact absurd e e'
  · rfl
  · cases z.peerRun d j; exacts [(by simpa using casted_sub 0 0 : casted 0 = 0).symm, rfl]
theorem standing_made : Made (2 ^ 18 + 2 ^ 14) fun g => ∀ E β π [Lends E G k β π] n (z : World G) (a : PrepRun G) h l wz wa wl (j : Party G),
    world β true n z wz → earlyRun β a wa → lower 32 (upto 63) l wl →
    Ev E (pair (tuple [wz, wa, code h, wl]) (code j)) (standing z a.transcript h l j) keep g (2 ^ 36 + 2 ^ 33 + 2 ^ 13 * π) :=
  ⟨_, fun E β π _ n z a h l wz wa wl j hz ha hl => by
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

theorem doomed_made : Made (2 ^ 16) fun g => ∀ E β π [Lends E G k β π] n (z : World G) (a : PrepRun G) wz wa,
    world β true n z wz → earlyRun β a wa → Ev E (pair wz wa) (z.Doomed a.transcript) (sized 2) g (2 ^ 46 + 2 ^ 40 + (2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π) :=
  ⟨_, fun E β π _ n z a wz wa hz ha => by
    have A : Ev E (pair wz wa) a (earlyRun β) _ _ := ev_snd ha
    have T : Ev E (pair wz wa) a.transcript.task task _ _ := inferInstance
    have few {S U : Finset (Party G)} (e : #U ≤ 128) : ((U \ S).sort (· ≤ ·)).length ≤ 128 := by
      rw [length_sort]; exact (card_le_card sdiff_subset).trans e
    have N := ((inferInstance : Ev E (pair wz wa) ((a.transcript.task.receivers \ G.corrupt).sort (· ≤ ·)) _ _ _).fewer (few (card_new _))).among
      fun j e => mem_seats.2 (mem_union_right _ (mem_sdiff.1 ((mem_sort _).1 e)).1)
    have O := (inferInstance : Ev E (pair wz wa) ((a.transcript.task.parties \ G.corrupt).sort (· ≤ ·)) _ _ _).fewer (few (card_old T.ok))
    have inner (u) (p : many (seatIn a.transcript.task) 128 ((a.transcript.task.receivers \ G.corrupt).sort (· ≤ ·)) u) (i : Held (seat (G := G)))
        (b : Held fun (b : PrepRun G) w => earlyRun β b w ∧ b.transcript.task = a.transcript.task) :=
      have L := evAt (E := E) (v := pair (pair (pair (pair wz wa) u) i.w) b.w) (.comp .snd (.comp .fst .fst)) p rfl
      have (j : Held (seatIn a.transcript.task)) := evAfter (v := pair (pair (pair (pair (pair wz wa) u) i.w) b.w) j.w) (k := 17)
        (c' := three (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.comp .snd .fst) .snd)
        (j.ok.1.1 ▸ (parted_made k).spec E β π n z b.a j.a wz b.w hz b.ok.1 ((congrArg (j.a ∈ seats ·) b.ok.2).mpr j.ok.2)) rfl
      (inferInstance : Ev E (pair (pair (pair (pair wz wa) u) i.w) b.w) (∃ j ∈ (a.transcript.task.receivers \ G.corrupt).sort (· ≤ ·), z.KeysDiffer b.a j) _ _ _)
    have one (u) (p : many (seatIn a.transcript.task) 128 ((a.transcript.task.receivers \ G.corrupt).sort (· ≤ ·)) u) (i : Held (seat (G := G))) :=
      Ev.caseOption (fun o : Option (PrepRun G) => o.elim False fun b => ∃ j ∈ (a.transcript.task.receivers \ G.corrupt).sort (· ≤ ·), z.KeysDiffer b j)
        (evAfter (v := pair (pair (pair wz wa) u) i.w) (k := 19) (c' := three (.comp .fst (.comp .fst .fst))
          (.comp (placeCode 1) (.comp .snd (.comp .fst .fst))) .snd) (i.ok.1 ▸ (mate_made k).spec E β π n z a.transcript i.a wz _ hz ha.2.2.1) rfl)
        (ev_false id) (inner u p i)
    have all (u) (p : many (seatIn a.transcript.task) 128 ((a.transcript.task.receivers \ G.corrupt).sort (· ≤ ·)) u) :=
      have := O.inRound (s := u); have := one u p
      (inferInstance : Ev E (pair (pair wz wa) u) (∃ i ∈ (a.transcript.task.parties \ G.corrupt).sort (· ≤ ·), (z.peerRun a.transcript i).elim False fun b =>
        ∃ j ∈ (a.transcript.task.receivers \ G.corrupt).sort (· ≤ ·), z.KeysDiffer b j) _ _ _)
    refine ((N.keep all).test (exists_congr fun i => and_congr (mem_sort _) ?_)).le ?_
    · cases z.peerRun a.transcript i <;> simp
    · simp only [Programs.sizes]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs.Simulator
