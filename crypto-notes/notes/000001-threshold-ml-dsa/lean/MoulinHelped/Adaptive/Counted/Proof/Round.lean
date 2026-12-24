import MoulinHelped.Adaptive.Counted.Proof.RoundSay
/-! # A round of four -/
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
open Simulator Safe
variable {G : Setup} (k : Kit G)

variable {k} in
theorem say_eq [Bad] (i u) (a : OnlineRun G) (f x s y) : Stored.say i u a f x s y =
    told i a f x s <$> if s.Last a then rest a <$> Stored.close a f s y else pure (u, y) := by
  unfold Stored.say; dsimp only; split_ifs <;> rfl
theorem say_made (H : Closing k) : Made (2 ^ 24 + 2 ^ 16) fun g => ∀ E β π [Lends E G k β π] δ φ [Bad] n i u a f x (s : State G) y ws wa wg wx wf wu wy,
    n < 2 ^ 299 → state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals x wx → spokeAt β a.transcript a.party (i, f) wf → vals u wu → aside β y wy →
    Cost.Ex E δ (notePort β φ) (pair (pair (pair (pair ws wa) (pair wg wx)) wf) (pair wu wy)) (Stored.say i u a f x s y)
      (fun r w => Cost.both (Cost.both vals (state β n)) (aside β) r w ∧ r.1.2.runs = s.runs ∧ r.1.2.fast.waits = s.fast.waits) g
      (closeFee π φ + 740 * 2 ^ 38 + 1850 * π) :=
  ⟨_, fun E β π L δ φ _ n i u a f x s y ws wa wg wx wf wu wy hn hs ha hg hx hf hu hy => by
    have : Has _ s ws := ⟨hs⟩; have : Has _ a wa := ⟨ha⟩; have : Has _ y wy := ⟨hy⟩; have : Has _ (i, f) wf := ⟨hf⟩
    have O : Ev E (pair (pair (pair (pair ws wa) (pair wg wx)) wf) (pair wu wy)) a.own (Cost.both cnt keep) _ _ := ev a.own
    rw [say_eq]
    refine' exLe (exMap (r := Cost.both vals (aside β)) (exIte (use2 (ev s) (ev a) ((isLast_made k).spec E β π n s a)) (fun _ => exMap (Ex.from
      ((ev a.transcript).two ((ev a.own.1).two ((ev (i, f) (r := spokeAt β a.transcript a.party)).two (ev_three (ev a.party) (ev s) (ev y))))) ?x₁)
      fun r => use3 (ev s) (ev a) (ev_snd r.ok) fun _ _ _ => (rest_made k).spec E β π n s a _ _ _ _) fun _ => exPure (ev_snd ⟨hu, hy⟩)) fun r =>
      (evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .snd (.comp .fst .fst)) .snd))
        ((told_made k).spec E β π n i a f x s r.a _ _ _ _ _ _ hs ha hg hx hf r.ok) rfl).as fun _ q => ⟨q, rfl, rfl⟩) ?x₂
    case x₁ =>
      rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, _, rfl, ⟨rfl, -⟩, p₄, p₅⟩
      exact H.spec E β π δ φ n a f s y _ _ _ _ _ hn p₀ p₁ ⟨i, p₂⟩ p₄ p₅
    case x₂ => omega,
  have : Sized (Made.code H) (2 ^ 24) := ⟨H.choose_spec.2⟩; Sized.out.trans (by decide +kernel)⟩
/-- The draw for the message is spent. -/
def spend (p : Spot G) (y : Stored.Side G) : Stored.Side G := { y with used := update y.used p ((y.used p).1, true) }
variable {k} in
theorem round_eq [Bad] (w : World G) (i a f x s l) : Stored.round w i a f x s l = Stored.spare w a >>= fun v =>
    (fun l' => if f.holds (s.last a) then (fun r => (r.1, l'.1, r.2)) <$> Stored.say i (if (l.2.used (a.own.1, a.party, a.place)).2 then 0 else nth v.2.1) a f x s
      (spend (a.own.1, a.party, a.place) l'.2) else pure ((0, s), l')) (linkUp a.transcript (a.own.1, a.party, a.place) l v) := rfl
theorem _root_.MoulinHelped.Adaptive.Code.rounding (H : Closing k) : Rounding k := by
  apply Exists.intro; refine ⟨fun E β π L δ φ _ n w i a f g e x s l ww wi wa wf wx ws wl wn hn hw hi ha hf hx hs hl hm => ?_, ?_⟩
  · have at' {α} {r : Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ww, wi, wa, wf, wx, ws, wl, wn]))) :
      Var (tuple [ww, wi, wa, wf, wx, ws, wl, wn]) x r (placeCode j) (2 * j + 1) := ⟨fun _ => ⟨_, _, run_place j _, p, le_rfl⟩⟩
    have := at' 0 hw; have := at' 1 hi; have := at' 2 ha; have := at' 3 hf; have := at' 4 hx; have := at' 5 hs; have := at' 6 hl; have := at' 7 hm
    clear at'; generalize tuple [ww, wi, wa, wf, wx, ws, wl, wn] = V at *
    rw [round_eq]
    refine' exLe (exKeep (use2 (ev a) (ev a.log.length) ((place_made k).spec E β π a)) fun wp hp => exKeep (ev_sentGate
      (((ev a.transcript).two (ev_three (ev a.party) (ev (PartySteps.send f g)) (Ev.blank (x := (0 : OutputShares)) (r := keep)))).comp ?x₁)) fun wg hg => ?x₂) ?x₃
    case x₁ =>
      rintro _ ⟨_, _, rfl, p₀, _, _, _, rfl, ⟨rfl, -⟩, p₂, p₃⟩
      exact (shortSent_made k).spec E β π _ _ f g e _ _ _ _ p₀ ha.1.1 p₂ p₃
    case x₂ =>
      have : Has _ _ wp := ⟨hp⟩; have : Has (same wg) () wg := ⟨rfl⟩
      refine' exBind (exUse3 (ev w) (ev a) (ev (a.own.1, a.party, a.place)) fun _ _ _ => (spare_made k).spec E β π δ φ n w a _ _ _) fun v =>
        exKeep (use2 ((ev a.transcript).two (ev (a.own.1, a.party, a.place))) ((ev l).two (ev_snd v.ok)) (s := Cost.both (linkedBy β) (aside β)) ?y₁) fun wu hu => ?y₂
      case y₁ =>
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
        exact (linkUp_made k).spec E β π _ _ l v.a _ _ _ _ p₀ p₁ p₂ p₃
      case y₂ =>
      generalize linkUp a.transcript (a.own.1, a.party, a.place) l v.a = u at hu ⊢
      generalize (a.own.1, a.party, a.place) = p at *
      have : Has _ u wu := ⟨hu⟩
      have : Var v.w (nth v.a.2.1) vals (placeCode 1) 3 := ⟨fun _ => ⟨_, _, run_place 1 _, v.ok.2.1, le_rfl⟩⟩
      have U := table.get (ev_used (ev l.2 (E := E) (v := pair (pair (pair (pair V wp) wg) v.w) wu))) (ev p)
      have U' := table.get (ev_used (ev u.2 (E := E) (v := pair (pair (pair (pair V wp) wg) v.w) wu))) (ev p)
      refine' exIte (use2 (Ev.want (e := ()) (r := same wg)) (use2 (ev s) (ev a) ((lastMark_made k).spec E β π n s a))
        fun _ _ q => (show _ = wg from q) ▸ gateHolds_made.spec E _ _ _ _ _ hg) (fun _ => exMap (exUse2
          (s := fun r w => Cost.both (Cost.both vals (state β n)) (aside β) r w ∧ r.1.2.runs = s.runs ∧ r.1.2.fast.waits = s.fast.waits) ((((ev s).two (ev a)).two
          ((Ev.want (e := ()) (r := same wg)).two (ev x))).two ((ev i).two (ev (PartySteps.send f g))))
          ((evIte (ev ((l.2.used p).2 = true)) (fun _ => Ev.blank (r := vals) (x := 0)) fun _ => ev (nth v.a.2.1)).two (use3 (ev u.2) (ev p)
            (ev_pair (ev (u.2.used p).1) (ev true)) fun _ _ _ => (usedPut_made G).spec E β 999 _ p _ _ _ _)) ?z₁) fun r =>
          (ev_pair (evAt (.comp .fst .snd) r.ok.1.1 rfl) (ev_pair (ev u.1) (evAt (.comp .snd .snd) r.ok.1.2 rfl))).as fun _ q => ⟨q, r.ok.2⟩)
        fun _ => exPure ((ev_pair (ev_pair (Ev.blank (r := vals) (x := 0)) (ev s)) (ev u)).as fun _ q => ⟨q, rfl, rfl⟩)
      case z₁ =>
      rintro _ _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, _, _, rfl, rfl, p₃⟩, _, _, rfl, p₄, p₅⟩ ⟨_, _, rfl, p₆, p₇⟩
      exact (say_made k H).spec E β π δ φ n i _ a f x s _ _ _ _ _ _ _ _ hn p₀ p₁ hg p₃ ⟨p₄, ha.1.1, g, e, p₅⟩ p₆ p₇
    case x₃ => simp only [roundFee, wd_eq, Code.sizes]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Round
