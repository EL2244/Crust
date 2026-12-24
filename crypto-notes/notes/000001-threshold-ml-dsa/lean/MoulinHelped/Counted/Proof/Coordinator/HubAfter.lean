import MoulinHelped.Counted.Proof.Coordinator.HubAfterFlight
open Common Cost MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Cheaters.Ending (closingFee flightFee)
open MoulinHelped.Counted.Programs.Safe (exLe exPure exBind exMap exIte evIte)
variable {G : Setup} (k : Kit G)

abbrev Gathered (G : Setup) := Turn G × Link G × (Party G → Option Bytes) × At G × After G
def kindOf : After G → ℕ | .early .. => 0 | .ending _ => 1 | .flight .. => 2 | .last .. => 3
def gathered (i β j : ℕ) : _root_.Cost.Rep (Gathered G) := fun x w =>
  _root_.Cost.both (turn β j) (_root_.Cost.both (along β x.1 (x.2.2.2.2.task x.1)) (_root_.Cost.both (words β (x.2.2.2.2.task x.1)) (_root_.Cost.both spots (after β x.1 x.2.1)))) x w ∧
    kindOf x.2.2.2.2 = i
abbrev stepOf (x : Gathered G) : Acts G (Entry G) := x.2.2.2.2.step x.1 x.2.1 x.2.2.1 x.2.2.2.1
abbrev lastPart : Code := .comp .snd (.comp .snd (.comp .snd .snd))
def opened (n : ℕ) (w : Val) : Val := pair w.fst (pair w.snd.fst (pair w.snd.snd.fst (pair w.snd.snd.snd.fst (nest n w.snd.snd.snd.snd.snd))))
abbrev openCode (n : ℕ) : Code := .pair .fst (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd))
  (.pair (.comp .fst (.comp .snd (.comp .snd .snd))) (.comp (nestCode n) (.comp .snd lastPart)))))
theorem exOpened {X : Type} {E δ φ β w c m} (n : ℕ) {p : Acts G X} {r : _root_.Cost.Rep X} (h : _root_.Cost.Ex E δ (wiredPort β φ) (opened n w) p r c m) :
    _root_.Cost.Ex E δ (wiredPort β φ) w p r (.comp c (openCode n)) (m + (4 * n + 31) + 1) := h.after (by
  simp only [run]
  show (((((run E (nestCode n) w.snd.snd.snd.snd.snd).bind _).bind _).bind _).bind _).bind _ = _
  rw [run_nest]; exact congrArg Prog.ret (Prod.ext rfl (by simp; omega)))
theorem early_plans : Plans k (2 ^ 25 + 2 ^ 24) (gathered 0) stepOf (fun β j _ => entry β j) (heardFee.add (earlyFee.add slack)) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h => ?_, ?_⟩
  · obtain ⟨b, l, y, a, o⟩ := x; obtain ⟨h, e⟩ := h
    obtain ⟨d, s, f, p, r, c, rfl⟩ : ∃ d s f p r c, o = .early d s f p r c := by cases o <;> first | exact ⟨_, _, _, _, _, _, rfl⟩ | cases e
    obtain ⟨hb, hl, hy, ha, -, ⟨hd, hf, hp, hr, hc⟩, e₀⟩ := h
    dsimp only at hb hl hy ha hd hf hp hr hc e₀
    apply exLe
    · apply exOpened 4; simp only [opened, nest, stepOf, After.step]
      rw [show l.task.partyList = b.task.partyList from congrArg _ hl.1.2]
      have : Has _ b _ := ⟨hb⟩; have : Has (follows β b) l _ := ⟨hl⟩; have : Has (words β b.task) y _ := ⟨hy⟩; have : Has spots a _ := ⟨ha⟩
      have : Has _ d _ := ⟨hd⟩; have : Has _ (PartySteps.send s f) _ := ⟨hf⟩; have : Has _ p _ := ⟨hp⟩; have : Has _ r _ := ⟨hr⟩
      have : Has spots c _ := ⟨hc⟩
      refine' Ex.from ((ev b).two ((var l).two ((evHeard (var l) (ev y) (evCrew (ev b))).two
        ((evIte (P := l.n = 0) (r := spots) Ev.wantCode (fun _ => ev a) fun _ => ev c).two ((ev d).two ((ev (PartySteps.send s f)).two
        ((ev p).two (ev r)))))))) ?a
      case a =>
        rintro _ ⟨_, _, rfl, q₀, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, _, _, rfl, q₄, _, _, rfl, q₅, _, _, rfl, q₆, q₇⟩
        exact (early_made k).spec E β π δ φ j b d s f l p r _ _ _ _ _ _ _ _ _ _ q₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ e₀ (shaped_messages l y)
          fun g => first_messages hl.1.1 g y
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ending_made : Made (2 ^ 28) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ j (x : Gathered G) w, gathered 1 β j x w →
    _root_.Cost.Ex E δ (wiredPort β φ) w (stepOf x) (entry β j) c
                  (closingFee.at β π φ + 2 ^ 8 + x.2.2.2.2.past.length * replayFee π) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h => ?_, ?_⟩
  · obtain ⟨b, l, y, a, o⟩ := x; obtain ⟨h, e⟩ := h
    obtain ⟨p, rfl⟩ : ∃ p, o = .ending p := by cases o <;> first | exact ⟨_, rfl⟩ | cases e
    obtain ⟨hb, hl, hy, ha, -, hp⟩ := h
    dsimp only at hb hl hy ha hp
    apply exLe
    · apply exOpened 0; simp only [opened, nest, stepOf, After.step]
      have : Has _ b _ := ⟨hb⟩; have : Has (follows β b) l _ := ⟨hl⟩; have : Has (words β b.task) y _ := ⟨hy⟩; have : Has _ p _ := ⟨hp⟩
      exact exMap (exClosing (var l) (ev y) (ev p)) fun z => evFailed (ev b) (ev_snd z.ok)
    · simp only [After.past]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem flight_plans : Plans k (2 ^ 25) (gathered 2) stepOf (fun β j _ => entry β j) (heardFee.add (lateFee.add slack)) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h => ?_, ?_⟩
  · obtain ⟨b, l, y, a, o⟩ := x; obtain ⟨h, e⟩ := h
    obtain ⟨rid, o, s, f, new, c, due, rfl⟩ : ∃ rid o' s f new c due, o = .flight rid o' s f new c due := by
      cases o <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | cases e
    obtain ⟨hb, hl, hy, ha, -, ⟨hr, ho, hs, hf, hn, hc, hd⟩, e₀⟩ := h
    dsimp only at hb hl hy ha hr ho hs hf hn hc hd e₀
    apply exLe
    · apply exOpened 6; simp only [opened, nest, stepOf, After.step]
      have : Has _ b _ := ⟨hb⟩; have : Has (trails β b) l _ := ⟨hl⟩; have : Has (words β b.task.afterCommit) y _ := ⟨hy⟩
      have : Has spots a _ := ⟨ha⟩
      have : Has _ rid _ := ⟨hr⟩; have : Has _ o _ := ⟨ho⟩; have : Has _ s _ := ⟨hs⟩; have : Has _ (PartySteps.send s f) _ := ⟨hf⟩
      have : Has _ new _ := ⟨hn⟩; have : Has spots c _ := ⟨hc⟩; have : Has _ due _ := ⟨hd⟩
      refine' exIte (P := o.short = true) ((evShort (ev o)).as fun _ q => ⟨q.1.trans (by cases o.short <;> simp [code]), q.2⟩) (fun _ => ?s) fun _ => ?l
      case s =>
        rw [takenOf_eq hl.1.1.2.1]
        have Y {v} : Ev E v true flag (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
        exact exPure (((ev_pair (ev b) (ev_pair (ev rid) (ev o))).two ((var l).two ((evFinding k (ev b) (var l) Y Y (ev y)).two
          ((evIte (P := new = true) (r := spots) Ev.wantCode (fun _ => ev a) fun _ => ev c).two ((ev s).two (ev (PartySteps.send s f))))))).comp
          fun _ ⟨_, _, e₀', q₀, _, _, e₁, q₁, _, _, e₂, q₂, _, _, e₃, q₃, _, _, e₄, q₄, q₅⟩ => e₀' ▸ e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸
            (brief_made k).spec E β π j b rid o s f l _ _ _ _ _ _ _ _ q₀ q₁ q₂ q₃ q₄ q₅ e₀)
      case' l => skip
      refine' Ex.from ((ev_pair (ev b) (ev_pair (ev rid) (ev o))).two ((var l).two ((evHeard (var l) (ev y) (evCrew (ev b))).two
        ((evIte (P := new = true) (r := spots) Ev.wantCode (fun _ => ev a) fun _ => ev c).two ((ev s).two ((ev (PartySteps.send s f)).two
        (ev due))))))) ?a
      case a =>
        rintro _ ⟨_, _, rfl, q₀, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, _, _, rfl, q₄, _, _, rfl, q₅, q₆⟩
        exact (flight_made k).spec E β π δ φ j b rid o s f l _ due _ _ _ _ _ _ _ _ q₀ q₁ q₂ q₃ q₄ q₅ q₆ e₀ (shaped_messages l y)
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evNo' {E v c m} {x : Bool} (h : Ev E v x flag c m) : Ev E v (¬ x = true) (sized 2) (.ite c (.num 0) (.num 1)) (m + 3) :=
  (h.branch (p := x = true) (fun _ => test_bool) (fun e => ev_false (by simp [e])) fun e => ev_true e).le (by simp)
theorem last_plans : Plans k (2 ^ 22) (gathered 3) stepOf (fun β j _ => entry β j) (findingFee.add slack) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h => ?_, ?_⟩
  · obtain ⟨b, l, y, a, o⟩ := x; obtain ⟨h, e⟩ := h
    obtain ⟨rid, o, z, c, rfl⟩ : ∃ rid o' z c, o = .last rid o' z c := by cases o <;> first | exact ⟨_, _, _, _, rfl⟩ | cases e
    obtain ⟨hb, hl, hy, ha, -, ⟨hr, ho, hz, hc⟩, e₀⟩ := h
    dsimp only at hb hl hy ha hr ho hz hc e₀
    apply exLe
    · apply exOpened 3; simp only [opened, nest, stepOf, After.step]
      have : Has _ b _ := ⟨hb⟩; have : Has (trails β b) l _ := ⟨hl⟩; have : Has (words β b.task.afterCommit) y _ := ⟨hy⟩
      have : Has _ rid _ := ⟨hr⟩; have : Has _ o _ := ⟨ho⟩; have : Has _ z _ := ⟨hz⟩; have : Has spots c _ := ⟨hc⟩
      apply exPure
      rw [lastOf_eq hl.1.1.2.1]
      apply Ev.keep (evFinding k (ev b) (var l) (evShort (ev o)) (Ev.bool (p := ¬ o.short = true ∧ ¬ z = none) (a := 2) (x := !o.short && z.isSome)
        ((evNo' (evShort (ev o))).andThen fun _ => Ev.want (r := sized 2))
        (by cases z <;> simp)) (ev y)); intro u hu
      generalize finding l o.short (!o.short && z.isSome) y b.task.partyList = x at hu ⊢
      have : Has _ x u := ⟨hu⟩
      exact evPost k (ev_pair (ev b) (ev_pair (ev rid) (ev o))) (evIte (Ev.want (r := sized 2)) (fun _ => evFailedAt (ev x))
        fun _ => evEnded e₀ (ev_pair (ev z) (ev_pair (var l) (ev c))))
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def unpaid (P : Programs.Poly) : Programs.Poly := { P with a := P.a - flightFee.a, p := P.p - flightFee.p }
def afterFee : Programs.Poly := ((heardFee.add (earlyFee.add slack)).sup
  (unpaid (closingFee.sup ((heardFee.add (lateFee.add slack)).sup (findingFee.add slack))))).add slack
theorem after_paid : Made (2 ^ 28 + 2 ^ 27) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ j (x : Gathered G) w,
    _root_.Cost.both (turn β j) (_root_.Cost.both (along β x.1 (x.2.2.2.2.task x.1)) (_root_.Cost.both (words β (x.2.2.2.2.task x.1)) (_root_.Cost.both spots (after β x.1 x.2.1)))) x w →
    _root_.Cost.Ex E δ (wiredPort β φ) w (stepOf x) (entry β j) c
                  (afterFee.at β π φ + x.2.2.2.2.spend * replayFee π) := by
  refine ⟨.comp (_root_.Cost.pick (.comp .fst lastPart) [Made.code (early_plans k), (ending_made k).code, Made.code (flight_plans k),
    Made.code (last_plans k)] 0) (nestCode 4), fun E β π _ δ φ j x w h => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain ⟨b, l, y, a, o⟩ := x
  have tag (i : ℕ) (e : w.snd.snd.snd.snd.fst = num i) : run E (.comp .fst lastPart) (nest 4 w) = pure (num i, 9) := e ▸ rfl
  have z : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 := by decide
  cases o
  · exact exLe (exOpen 4 (Ex.pick (tag 0 h.2.2.2.2.1) rfl (Made.spec (early_plans k) E β π δ φ j _ _ ⟨h, rfl⟩)))
      (paid_with (P := heardFee.add (earlyFee.add slack)) (2 ^ 9) (by decide +kernel) (by omega))
  · exact exLe (exOpen 4 (Ex.pick (tag 1 h.2.2.2.2.1) rfl ((ending_made k).spec E β π δ φ j _ _ ⟨h, rfl⟩)))
      (paid_by (P := closingFee) (2 ^ 9) (by decide +kernel) (by simp only [After.past]; omega))
  · exact exLe (exOpen 4 (Ex.pick (tag 2 h.2.2.2.2.1) rfl (Made.spec (flight_plans k) E β π δ φ j _ _ ⟨h, rfl⟩)))
      (paid_by (P := heardFee.add (lateFee.add slack)) (x := 0) (2 ^ 9) (by decide +kernel) (by omega))
  · exact exLe (exOpen 4 (Ex.pick (tag 3 h.2.2.2.2.1) rfl (Made.spec (last_plans k) E β π δ φ j _ _ ⟨h, rfl⟩)))
      (paid_by (P := findingFee.add slack) (x := 0) (2 ^ 9) (by decide +kernel) (by omega))
end MoulinHelped.Counted.Cheaters.Coordinator
