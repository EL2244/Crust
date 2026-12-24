import MoulinHelped.Counted.Proof.Coordinator.HubLate
import MoulinHelped.Counted.Proof.Coordinator.HubTask
import MoulinHelped.Counted.Proof.Programs.EarlyStub
import MoulinHelped.Counted.Proof.Programs.GameEnter
import MoulinHelped.Counted.Proof.Programs.GameWOwn
import MoulinHelped.Counted.Proof.Programs.SeatBuild
open Cost MoulinHelped.ByteBlame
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
open MoulinHelped.Counted.Programs.Safe (exLe exPure evIte)
open MoulinHelped.Counted.Cheaters.Ending (begun)
variable {G : Setup} {k : Kit G} {X : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' : Code} {a m m' j n β π : ℕ} {b : Turn G} {l : Link G}

theorem next.mono {x : Next G} (h : next β j x w) : next β (j + 1) x w := by
  cases x; exacts [⟨h.1, stage.mono h.2 j.le_succ⟩, ⟨h.1, turn.mono h.2.1 j.le_succ, h.2.2⟩]
theorem evStop {s : Stage G} (h : Ev E v s (stage β j) c m) : Ev E v (Next.stop s) (next β j) (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ g => ⟨rfl, g⟩).le (by simp; omega)
theorem evBlank {t : Task G} : Ev E v ({} : ByteBlame.View G) (seen t) (.pair (.num 1) (.num 0)) 4 :=
  ⟨_, _, rfl, ⟨⟨⟨rfl, by decide⟩, fun _ => (get_zero _).symm ▸ ⟨none, rfl, rfl⟩⟩, fun _ _ => rfl⟩, le_rfl⟩
theorem evEnding {h : ByteBlame.RoundLog G} {cs : At G} {c₁ c₂ c₃ : Code} {m₁ m₂ m₃ : ℕ} (h₀ : Ev E v b (turn β j) c m) (h₁ : Ev E v l (follows β b) c₁ m₁)
    (h₂ : Ev E v h (begun β b.task) c₂ m₂) (h₃ : Ev E v cs spots c₃ m₃) : Ev E v (endingAt b l h cs) (next β j)
      (.pair (.num 1) (.pair c (.pair c₁ (.pair (.pair (.num 1) (.num 0)) (.pair (.num 0) (.pair (.pair (.num 2) c₃) (.pair (.num 1) c₂)))))))
      (m + m₁ + m₂ + m₃ + 24) :=
  (evGather (ev_pair h₀ (ev_pair h₁ (ev_pair evBlank (ev_pair evNo (ev_pair (h₃.tag 2 (y := Hand.stop cs) fun _ g => ⟨rfl, g⟩)
    (h₂.tag 1 (y := After.ending h) fun _ g => ⟨rfl, g⟩))))))).le (by simp only [sizes]; omega)
theorem nothing_made : Made 1024 fun c => ∀ (G : Setup) E v (t : Task G), Ev E v (⟨0, 0, 0⟩ : PartyState G) (own t) c (2 ^ 25) :=
  ⟨_, fun G E v t => (evOwn (o := ⟨0, 0, 0⟩) (c0 := .num 0) (m0 := 1) ⟨_, _, rfl, fun _ _ => (get_zero _).symm ▸ arcs_zero, le_rfl⟩
    (c1 := .pair (.num 0) (.num 0)) (m1 := 3) ⟨_, _, rfl, ⟨⟨fun _ _ => (get_zero _).symm ▸ vals_zero, by decide⟩,
      ⟨fun _ _ => (get_zero _).symm ▸ vals_zero, by decide⟩, rfl⟩, le_rfl⟩
    (Safe.evDiths fun _ _ => Safe.noPair_made.spec E _)).le (by decide), Sized.out.trans (by decide +kernel)⟩
variable (k) in
theorem before_made : Made (2 ^ 26) fun c => ∀ E β π [Lends E G k β π] (b : Turn G) l q p wl wp, follows β b l wl →
    flowing β b b.task (earlyKind G) 3 q p wp → Ev E (pair wl wp) p (fun p => front (A := Empty) β b.task ⟨0, 0, 0⟩ never never (keptAt b.i ⟨0, 0, 0⟩) (p, [])) c
      (2 ^ 54 + 2 ^ 12 * π) :=
  ⟨_, fun E β π _ b l q p wl wp h ⟨⟨_, _, es, _, _, e, e₁, e₂, _⟩, _⟩ => by
    have h₀ : Var (pair wl wp) l (follows β b) .fst 1 := ⟨fun _ => ⟨_, _, rfl, h, le_rfl⟩⟩
    have A : Ev E (pair wl wp) b.i seat (.comp .fst .fst) 3 := ⟨_, _, rfl, h.2.1 ▸ (h.1.1.1.1.1 : seat l.party _), le_rfl⟩
    have B : Ev E (pair wl wp) es (events β never) (.comp .snd .snd) 3 := ⟨_, _, rfl, e₁, le_rfl⟩
    have T := ev_three (evTask (h₀.out E)) A (nothing_made.spec G E (pair wl wp) b.task)
    apply Ev.le
    · apply use2 T B
      rintro _ u ⟨x, y, z, rfl, p₀, ⟨rfl, -⟩, p₂⟩ p₃
      have := ((member_made k).spec E β π b.task b.i _ _ _ p₀ h.seat p₂).out es _ p₃
      rw [show b.task.plan.party b.task b.i = _ from Eq.symm e] at this
      exact this.as fun _ g => (congrArg (front β b.task _ never never _ · _) e₂).mp g
    · omega, Sized.out.trans (by decide +kernel)⟩
theorem loads_closes (h κ lim) : Closes (hubKind β G).ok ((hubKind β G).P lim) (loads b h κ) :=
  Calls.map ((calls_spread _ _ _ _ _ _).seq fun _ => (calls_ask trivial).seq fun _ => trivial) fun _ => trivial
variable (k) in
theorem entered_made : Made (2 ^ 27 + 2 ^ 24) fun c => ∀ E β π [Lends E G k β π] δ φ j (b : Turn G) d p l h y r cs w,
    entry β j (.early b d p l h y r cs) w → Ex E δ (wiredPort β φ) w.snd (Entry.early b d p l h y r cs).enter (next β j) c
      (2 ^ 54 + 2 ^ 52 + 2 ^ 27 + 5 * 2 ^ 12 * π + 3 * 2 ^ 10 * φ.ora) :=
  ⟨_, fun E β π L δ φ j b d p l h y r cs w ⟨_, g, e₁, e₂, e₃, e₄⟩ => by
    generalize w.snd = w at g
    have : Has _ b w.fst := ⟨g.1⟩; have : Has _ d w.snd.fst := ⟨g.2.1⟩; have : Has _ p w.snd.snd.fst := ⟨g.2.2.1⟩
    have : Has _ l w.snd.snd.snd.fst := ⟨g.2.2.2.1⟩; have : Has _ h w.snd.snd.snd.snd.fst := ⟨g.2.2.2.2.1⟩
    have : Has _ y w.snd.snd.snd.snd.snd.fst := ⟨g.2.2.2.2.2.1⟩; have : Has _ r w.snd.snd.snd.snd.snd.snd.fst := ⟨g.2.2.2.2.2.2.1⟩
    have : Has _ cs w.snd.snd.snd.snd.snd.snd.snd := ⟨g.2.2.2.2.2.2.2⟩
    have : Has _ h w.snd.snd.snd.snd.fst := ⟨g.2.2.2.2.1.1⟩; have : Has _ y w.snd.snd.snd.snd.snd.fst := ⟨g.2.2.2.2.2.1.1⟩
    have := L.large
    apply exLe
    · apply exOpen 7; simp only [nest]
      refine' exFront (use2 (Ev.want (e := l) (r := follows β b)) (ev p) fun _ _ => (before_made k).spec E β π b l _ p _ _)
        (fun κ u e f => ?g0) (fun u e => ?g1) (fun s q u e f => ?g2) (c₃ := .num 0) (n₃ := 0) fun z => z.elim
      case g0 =>
        subst e e₃
        have f₀ : 0 < l.n := Nat.pos_of_ne_zero fun e => by obtain ⟨_, _, e⟩ := e₄ e; cases e
        apply exKeep (use2 (ev b) (Ev.want (e := l) (r := follows β b)) fun _ _ p q => passed_made.spec G E β j b l _ _ p q f₀ e₂); intro wl hl
        simp only [Entry.enter]
        generalize b.passed l = l' at hl ⊢
        refine' Ex.from (ev_pair (ev b) (ev_pair (ev l.sid) (ev_pair (x := Post.loading) (r := post β b) (c := .num 0) (m := 1) ⟨_, _, rfl, rfl, le_rfl⟩
          (ev_pair (going.start (K := hubKind β G) (d := ⟨b.task.afterCommit, []⟩) (j := b.i) 16 ?g3 (late_within _ _ _) (by omega) (by simp) (by omega)
            (loads_closes h κ _) (late_asks ..)) (ev_pair (ev_snd hl.1) (ev_pair (Ev.want (r := seen b.task))
          (ev_pair (Ev.tag 1 (y := Hand.reply cs (lastView h)) (r' := hand β) (ev_pair (ev cs) (Ev.want (r := view))) fun _ q => ⟨rfl, q⟩)
          (ev_pair evNo (ev_pair (ev cs) evNone))))))))) fun _ q => (lates_made k).spec E β π δ φ j b l.sid .loading _ l' _ _ false cs none _
            ⟨⟨q.1, q.2.1, q.2.2.1, ⟨⟨_, q.2.2.2.1⟩, Within.mono (p := loads b h κ) (late_within _ _ _) (show 16 ≤ 64 - l'.n by omega)⟩,
              q.2.2.2.2⟩, hl.2.1, show l'.n ≤ 64 by omega⟩
        case g3 =>
          exact (Ev.tag 1 (ev_three (ev b.c.a.key) (Ev.caseOption (·.elim 0 (·.2.2.2.word)) (Ev.want (e := h[if b.size.slots = 0 then 3 else 6]?)
            (r := maybe (Cost.both (hlOn β b.task) (Cost.both (msgs b.task) (Cost.both view (common β))))))
            (c' := .num 0) (m' := 1) ⟨_, _, rfl, vals_zero, le_rfl⟩ fun z => ev z.a.2.2.2.word) (Ev.comp (r := keptAt b.i ⟨0, 0, 0⟩) (Ev.inRound (ev_snd f))
              (e' := κ.revealed) (r' := table (maybe vecP)) (c' := .fst) (m' := 1) fun _ q => ⟨_, _, rfl, q.1, le_rfl⟩))
            fun _ ⟨_, _, _, e, q₀, q₁, q₂⟩ => ⟨_, rfl, _, _, _, by rw [e]; rfl, q₀, q₁, q₂, f.2.2⟩)
      case g1 => subst e; exact exPure (evEnding (ev b) Ev.want Ev.want (ev cs))
      case g2 =>
        subst e
        exact exPure (evGather (ev_pair (ev b) (ev_pair (Ev.want (r := follows β b)) (ev_pair Ev.want (ev_pair (Ev.bool (p := l.n = 0) Ev.wantCode (by simp))
          (ev_pair (evIte Ev.wantCode (fun _ => Ev.tag 0 (ev d) fun _ q => ⟨rfl, q⟩) fun _ => Ev.tag 1 (ev_pair (ev cs) (Ev.want (r := view)))
            fun _ q => ⟨rfl, q⟩) (Ev.tag 0 (ev_pair (ev d) (ev_pair (ev (PartySteps.send s q)) (ev_pair (Ev.want (e := h) (r := begun β b.task))
              (ev_pair (ev r) (ev cs))))) fun _ q => ⟨rfl, q, e₁⟩)))))))
    · simp only [wd_eq, sizes, show Nat.size 6 = 3 from rfl]; omega, Sized.out.trans (by decide +kernel)⟩
variable (k) in
theorem waves_made : Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] j (b : Turn G) rid l cs n p s w,
    Cost.both (turn β j) (Cost.both dig (waving β b)) (b, rid, l, cs, n, p, s) w →
    Ev E w (if n = 0 then overAt b none s [rid] else .wave b rid l cs (n - 1) p s) (stage β (j + 1)) c (2 ^ 49 + 2 ^ 46 + 2 ^ 14 + 2 ^ 10 * π) :=
  ⟨_, fun E β π _ j b rid l cs n p s w h => by
    have : Has _ b w.fst := ⟨h.1⟩; have : Has _ rid w.snd.fst := ⟨h.2.1⟩; have : Has _ l w.snd.snd.fst := ⟨h.2.2.1.1⟩
    have : Has _ cs w.snd.snd.snd.fst := ⟨h.2.2.1.2.1⟩; have : Has _ n w.snd.snd.snd.snd.fst := ⟨h.2.2.1.2.2.1⟩
    have : Has _ p w.snd.snd.snd.snd.snd.fst := ⟨h.2.2.1.2.2.2.1⟩; have : Has _ s w.snd.snd.snd.snd.snd.snd := ⟨h.2.2.1.2.2.2.2⟩
    apply Ev.le
    · apply evOpen 6; simp only [nest]
      exact evIte Ev.wantCode (fun _ => (over_builds k).call (b, none, s, [rid]) (ev_pair (ev b) (ev_pair (evNone (r := found b.home))
        (ev_pair (ev s) (evOne (ev rid)))))) fun _ => Ev.tag 3 (ev_pair (ev b) (ev_pair (ev rid) (ev_pair (Ev.want (e := l) (r := trails β b))
          (ev_pair (ev cs) (ev_pair (Ev.within (Ev.wantCode (e := n - 1)) le_rfl) (ev_pair (ev p) (ev s)))))))
          fun _ q => ⟨rfl, turn.mono q.1 j.le_succ, q.2.1, q.2.2, h.2.2.2⟩
    · simp only [Poly.pure, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
abbrev enterFee : Programs.Poly := ⟨2 ^ 54 + 2 ^ 52 + 2 ^ 28, 0, 0, 5 * 2 ^ 12, 0, 0, 3 * 2 ^ 10, 0⟩
abbrev onRest (c : Code) : Code := .comp c .snd
variable (k) in
theorem enter_proved : Plans k (2 ^ 28) entry (Entry.enter (G := G)) (fun β j _ => next β (j + 1))
    enterFee := by
  refine ⟨Cost.pick .fst [.pair (.num 0) (onRest (Made.code (over_builds k))), onRest (entered_made k).code,
    .pair (.num 1) (.pair (.comp .fst .snd) (.pair (onRest (placeCode 1)) (.pair (.pair (.num 1) (.num 0)) (.pair (.num 0)
      (.pair (.pair (.num 2) (onRest (.comp .snd (.comp .snd .snd)))) (.pair (.num 1) (onRest (placeCode 2)))))))),
    onRest (lates_made k).code, .pair (.num 0) (onRest (Made.code (lifeAt_builds k))), .pair (.num 0) .id,
    .pair (.num 0) (onRest (waves_made k).code), .pair (.num 0) (.pair (.num 4) .snd), .pair (.num 0) (.pair (.num 6) .snd)] 0, fun E β π L δ φ j x w h => ?_, ?_⟩
  · have tag (i : ℕ) (e : w.fst = num i) : run E .fst w = pure (num i, 1) := e ▸ rfl
    have r : run E .snd w = pure (w.snd, 1) := rfl
    have S {X : Type} {x : X} {r : Cost.Rep X} (g : r x w.snd) : Ev E w x r .snd 1 := ⟨_, _, rfl, g, le_rfl⟩
    focus
      cases x with
      | shut b y s r =>
        exact exLe (Ex.pick (tag 0 h.1) rfl (exPure (evStop ((over_builds k).call (b, y, s, r) (S h.2))))) (by simp only [Poly.at, Poly.pure, sizes]; omega)
      | early b d p l g y s cs =>
        exact (Ex.pick (tag 1 h.1) rfl (((entered_made k).spec E β π δ φ j b d p l g y s cs w h).after r)).mono (fun _ _ => next.mono)
          (by simp only [Poly.at, Poly.pure, sizes]; omega)
      | ending b l g cs =>
        exact (Ex.pick (tag 2 h.1) rfl (exPure (evEnding (c := .comp .fst .snd) (m := 3) ⟨_, _, rfl, h.2.1, le_rfl⟩
          (c₁ := .comp (placeCode 1) .snd) (m₁ := 5) ⟨_, _, rfl, h.2.2.1, le_rfl⟩ (c₂ := .comp (placeCode 2) .snd) (m₂ := 7) ⟨_, _, rfl, h.2.2.2.1, le_rfl⟩
          (c₃ := .comp (.comp .snd (.comp .snd .snd)) .snd) (m₃ := 7) ⟨_, _, rfl, h.2.2.2.2, le_rfl⟩))).mono (fun _ _ => next.mono)
          (by simp only [Poly.at, Poly.pure, sizes]; omega)
      | late b rid o p l y x new cs due =>
        exact (Ex.pick (tag 3 h.1) rfl (((lates_made k).spec E β π δ φ j b rid o p l y x new cs due _ h.2).after r)).mono (fun _ _ => next.mono)
          (by simp only [Poly.at, Poly.pure, sizes]; omega)
      | life c n p =>
        exact (Ex.pick (tag 4 h.1) rfl (exPure (evStop ((lifeAt_builds k).call (c, n, p) (S h.2))))).mono (fun _ _ => next.mono)
          (by simp only [Poly.at, Poly.pure, sizes]; omega)
      | done o =>
        exact (Ex.pick (tag 5 h.1) rfl (exPure (evStop (s := .done o) (ev_id h)))).mono (fun _ _ => next.mono)
          (by simp only [Poly.at, Poly.pure, sizes']; omega)
      | waves b rid l cs n p s =>
        rw [show (Entry.waves b rid l cs n p s).enter = pure (.stop (if n = 0 then overAt b none s [rid] else .wave b rid l cs (n - 1) p s)) from by
          cases n <;> rfl]
        exact exLe (Ex.pick (tag 6 h.1) rfl (exPure (evStop (Ev.comp (S h.2) ((waves_made k).spec E β π j b rid l cs n p s)))))
          (by simp only [Poly.at, Poly.pure, sizes']; omega)
      | asks b rid l cs n p s =>
        exact (Ex.pick (tag 7 h.1) rfl (exPure (evStop (s := .asks b rid l cs n p s) (Ev.tag 4 (S h.2) fun _ q => ⟨rfl, q⟩)))).mono
          (fun _ _ => next.mono) (by simp only [Poly.at, Poly.pure, sizes, sizes']; omega)
      | sums b rid o s f l cs =>
        exact (Ex.pick (tag 8 h.1) rfl (exPure (evStop (s := .sums b rid o s f l cs) (Ev.tag 6 (S h.2) fun _ q => ⟨rfl, q⟩)))).mono
          (fun _ _ => next.mono) (by simp only [Poly.at, Poly.pure, show Nat.size 8 = 4 ∧ Nat.size 6 = 3 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
