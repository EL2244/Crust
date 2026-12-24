import MoulinMajority.Counted.Proof.Coordinator.HubAfterCall
import MoulinMajority.Counted.Proof.Coordinator.HubPost
open Common Cost MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Cheaters.Ending (begun namesFee dithersFee)
open MoulinMajority.Counted.Programs.Safe (exLe exPure exBind exMap exIte evIte)
variable {G : Setup} (k : Kit G)

theorem exHold {Q X Y : Type} {R : Q → Type} {J : Port Q R} {E δ v c c' m n} {x : X} {r : _root_.Cost.Rep X} {p : Prog Q R Y} {r' : _root_.Cost.Rep Y}
    (h : Ev E v x r c m) (h' : ∀ u, r x u → _root_.Cost.Ex E δ J (pair v u) p r' c' n) : _root_.Cost.Ex E δ J v p r' (.comp c' (.pair .id c)) (m + n + 3) :=
  exLe (Ex.from ((ev_id (r := same v) (x := ()) rfl).two h) fun _ ⟨_, u, e, g, g'⟩ => e ▸ g ▸ h' u g') (by omega)

abbrev slack : Programs.Poly := ⟨2 ^ 16, 0, 0, 0, 0, 0, 0, 0⟩

abbrev earlyFee : Programs.Poly := (wordFee.add (answerFee.add takingFee)).add ((squaresFee.add (namesFee.add (dithersFee.add auditsFee))).add slack)
theorem early_made : Made (2 ^ 25) fun g => ∀ E β π [Lends E G k β π] δ φ j (b : Turn G) d s f l h r c y wb wl wy wc wd wf wh wr,
    turn β j b wb → follows β b l wl → _root_.Cost.both (found b.home) (msgs b.task) y wy → spots c wc → short β d wd →
    earlyFlow β b l (.send s f) wf → begun β b.task h wh → common β r wr → l.n = h.length → Shaped l y.2 →
    (l.n = 0 → ∀ i, ∀ x ∈ (y.2 i)[0]?, x.1 = .nonces) →
    _root_.Cost.Ex E δ (wiredPort β φ) (pair wb (pair wl (pair wy (pair wc (pair wd (pair wf (pair wh wr))))))) (earlyStep b d f l h r c y) (entry β j) g
                  (earlyFee.at β π φ) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j b d s f l h r c y wb wl wy wc wd wf wh wr hb hl hy hc hd hf hh hr e₀ e₁ e₂ => ?_, ?_⟩
  · have : Has _ b wb := ⟨hb⟩; have : Has _ l wl := ⟨hl⟩; have : Has _ y wy := ⟨hy⟩; have : Has spots c wc := ⟨hc⟩
    have : Has _ d wd := ⟨hd⟩; have : Has _ (PartySteps.send s f) wf := ⟨hf⟩; have : Has _ h wh := ⟨hh⟩; have : Has _ r wr := ⟨hr⟩
    have room := flowing.room hf
    have pastOf : ∀ {v c m}, Ev E v h (begun β b.task) c m → Ev E v h (past β b.task) c m := fun g => g.as fun _ q => q.1
    apply exLe
    · unfold earlyStep
      apply exIte (Ev.want (r := sized 2)) (fun _ => exPure (evFailed (ev b) (ev y.1))); intro _
      apply exBind (exWord (var l) (ev_pair (ev b.c.a.key) (ev_pair (pastOf (ev h)) (ev_pair (ev r) (ev y.2))))); intro word
      dsimp only
      apply exHold (evAnswer (var l) e₁ (ev_pair (pastOf (ev h)) (ev_pair (ev y.2) (ev_snd word.ok)))); intro wv hv
      generalize answer l h y.2 word.a = v at hv ⊢
      have : Has _ v wv := ⟨hv⟩
      apply exBind (exTaking (var l) (by omega) (ev v)); rintro ⟨x, wx, hx, e₃⟩
      dsimp only
      have : Has _ x wx := ⟨hx⟩
      apply exHold (r := begun β b.task) (Ev.as (use2 (pastOf (ev h)) (ev_pair (Ev.as (var l) fun _ q => q.1) (ev_pair (ev y.2)
        (ev_pair (Ev.as (ev v) fun _ q => q.1) (ev x.2.1)))) fun _ _ p q => past_made.spec G E β _ h (l, y.2, v, x.2.1) _ _ p (by omega) q)
        fun _ q => ⟨q, first_append hh.2 fun g => e₂ (by rw [e₀, g]; rfl)⟩); intro wp hp
      have e₄ : (h ++ [(l, y.2, v, x.2.1)]).length = x.1.n := by simp; omega
      have e₅ : v = lastView (h ++ [(l, y.2, v, x.2.1)]) := by simp [lastView]
      generalize h ++ [(l, y.2, v, x.2.1)] = p at hp e₄ e₅ ⊢
      have : Has _ p wp := ⟨hp⟩
      apply exHold (x := Entry.early b d (f x.2.1 x.2.1.list) x.1 p v x.2.1 c) (r := entry β j)
        (Ev.tag 1 (ev_pair (ev b) (ev_pair (ev d) (ev_pair (evReplied (q' := 30 - x.1.n) (ev (PartySteps.send s f)) (ev x.2.1) (ev x.2.1.list)
          (by omega)) (ev_pair (ev x.1 (r := follows β b)) (ev_pair (ev p) (ev_pair (ev v) (ev_pair (ev x.2.1) (ev c))))))))
          fun _ q => ⟨rfl, q, e₄.symm, by omega, e₅, fun g => by omega⟩); intro wn hn
      generalize Entry.early b d (f x.2.1 x.2.1.list) x.1 p v x.2.1 c = next at hn ⊢
      have : Has _ next wn := ⟨hn⟩
      have E₂ : ∀ {v c₀ c₁ c₂ c₃ m₀ m₁ m₂ m₃}, Ev E v b (turn β j) c₀ m₀ → Ev E v l (follows β b) c₁ m₁ → Ev E v p (begun β b.task) c₂ m₂ →
          Ev E v c spots c₃ m₃ → Ev E v (Entry.ending b l p c) (entry β j) (.pair (.num 2) (.pair c₀ (.pair c₁ (.pair c₂ c₃))))
            (m₀ + m₁ + m₂ + m₃ + 7) := fun g₀ g₁ g₂ g₃ =>
        (Ev.tag 2 (ev_pair g₀ (ev_pair g₁ (ev_pair g₂ g₃))) fun _ q => ⟨rfl, q⟩).le (by simp only [sizes]; omega)
      refine' exIte ((Ev.wantCode (e := l.n = 2)).andThen fun _ => ?sq) (fun _ => exPure (E₂ (ev b) (var l) (ev p) (ev c))) fun _ => ?rest
      case sq =>
        apply Ev.keep (evSquares (var l) (ev_pair (pastOf (ev h)) (ev y.2))); intro wa ha
        have : Has _ _ wa := ⟨ha⟩
        exact Ev.want (r := sized 2)
      case' rest => skip
      refine' exIte Ev.wantCode (fun _ => ?a) fun _ => exPure (ev next)
      case a =>
        apply exBind (exNames (var l) (ev_pair (ev h) (ev y.2))); intro names
        refine' exIte Ev.wantCode (fun _ => exPure (evFailed (ev b) (Ending.evNames (ev_snd names.ok)))) fun _ => ?b
        case b =>
          apply exMap (exDithers (var l) (ev y.2)); intro z
          apply Ev.keep (evAudits (var l) (ev_pair (pastOf (ev h)) (ev_pair (ev r) (ev_pair (ev y.2) (ev_snd z.ok))))); intro wa ha
          have : Has _ _ wa := ⟨ha⟩
          exact evIte Ev.wantCode (fun _ => E₂ (ev b) (var l) (ev p) (ev c)) fun _ => ev next
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

abbrev regroup : Code := .pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) .snd))
theorem evRegroup {X Y Z W : Type} {E v c c' m m'} {x : X} {y : Y} {z : Z} {a : W} {r r' r'' s} (h : Ev E v (x, y, z) (_root_.Cost.both r (_root_.Cost.both r' r'')) c m)
    (h' : Ev E v a s c' m') : Ev E v (x, y, z, a) (_root_.Cost.both r (_root_.Cost.both r' (_root_.Cost.both r'' s))) (.comp regroup (.pair c c')) (m + m' + 1 + 17 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, p, q⟩ => ⟨pair u.fst (pair u.snd.fst (pair u.snd.snd w)), 17, e ▸ rfl, ⟨p.1, p.2.1, p.2.2, q⟩, le_rfl⟩
theorem evPost {E v β π j c c' m m'} [Lends E G k β π] {b : Turn G} {rid o} {y : Ended G}
    (h : Ev E v (b, rid, o) (_root_.Cost.both (turn β j) (_root_.Cost.both dig (post β b))) c m) (h' : Ev E v y (ended β b o) c' m') :
    Ev E v (o.entry b rid y) (entry β j) (.comp (Made.code (post_proved k)) (.comp regroup (.pair c c'))) (m + m' + 2 ^ 9) :=
  ((post_proved k).call (b, rid, o, y) (evRegroup h h')).le (by simp only [Poly.pure]; omega)
theorem evEnded {E v β c m} {b : Turn G} {o : Post G} {l : Link G} {y a} (e : o.Fits l)
    (h : Ev E v (y, l, a) (_root_.Cost.both (maybe (maybe pool)) (_root_.Cost.both (trails β b) spots)) c m) :
    Ev E v (Sum.inr (y, l, a)) (ended β b o) (.pair (.num 1) c) (m + 3) := (h.tag 1 fun _ q => ⟨rfl, q, e⟩).le (by simp; omega)
abbrev lateFee : Programs.Poly := (testedFee.add (formedFee.add takingFee)).add slack
theorem flight_made : Made (2 ^ 24) fun g => ∀ E β π [Lends E G k β π] δ φ j (b : Turn G) rid o s f l c due y wo wl wy wc ws wf wd,
    _root_.Cost.both (turn β j) (_root_.Cost.both dig (post β b)) (b, rid, o) wo → trails β b l wl → _root_.Cost.both (found b.home) (msgs b.task.afterCommit) y wy → spots c wc →
    sent b.task.afterCommit 0 s ws → lateFlow β b o l 3 (.send s f) wf → maybe vals due wd → o.Fits l → Shaped l y.2 →
    _root_.Cost.Ex E δ (wiredPort β φ) (pair wo (pair wl (pair wy (pair wc (pair ws (pair wf wd)))))) (flightStep b rid o s f l c due y) (entry β j) g
                  (lateFee.at β π φ) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j b rid o s f l c due y wo wl wy wc ws wf wd ho hl hy hc hs hf hd e₀ e₁ => ?_, ?_⟩
  · have : Has _ (b, rid, o) wo := ⟨ho⟩; have : Has _ l wl := ⟨hl⟩; have : Has _ y wy := ⟨hy⟩; have : Has spots c wc := ⟨hc⟩
    have : Has _ s ws := ⟨hs⟩; have : Has _ (PartySteps.send s f) wf := ⟨hf⟩; have : Has _ due wd := ⟨hd⟩
    have room := flowing.room hf
    have cap : o.cap ≤ 128 := by cases o <;> simp [Post.cap]
    have failed : ∀ {v c m} {x : Finding G}, Ev E v x (found b.home) c m → Ev E v (Sum.inl x) (ended β b o) (.pair (.num 0) c) (m + 3) :=
      fun g => (g.tag 0 fun _ q => ⟨rfl, q⟩).le (by simp; omega)
    apply exLe
    · unfold flightStep
      apply exIte (Ev.want (r := sized 2)) (fun _ => exPure (evPost k (ev (b, rid, o)) (failed (ev y.1)))); intro _
      apply exHold (Ev.want (e := s.echo = ∅) (r := sized 2)); intro wq hq
      have : Has _ _ wq := ⟨hq⟩
      refine' Ex.caseSum (Sum.elim _ _) (evTested (var l) (ev_pair (ev s.spread) (ev_pair (ev s.lists) (ev_pair (ev_snd hq)
        (ev_pair (ev y.2) (ev due)))))) (fun z => ?bad) ?good
      case bad => exact exPure (evPost k (ev (b, rid, o)) (failed (ev_snd z.ok)))
      case' good => skip
      rintro ⟨z, wz, hz⟩
      have : Has _ z wz := ⟨hz⟩
      dsimp only [Sum.elim_inr]
      refine' exIte (var (s.echo = ∅)) (fun _ => ?quiet) fun _ => ?loud
      case quiet => exact exPure (evPost k (ev (b, rid, o)) (evEnded e₀ (ev_pair evNone (ev_pair (var l) (ev c)))))
      case' loud => skip
      apply exHold (evFormed (b := b) (t := b.task.afterCommit) (var l) e₁ (after_facts _ _ b.size).2.2.2 (ev y.2) (x := []) (c'' := .num 1) (m'' := 2) ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩); intro wv hv
      generalize ByteBlame.formReply l y.2 [] = v at hv ⊢
      have : Has _ v wv := ⟨hv⟩
      apply exMap (exTaking (var l) (e₀.2.trans cap) (ev v)); rintro ⟨x, wx, hx, e₃⟩
      dsimp only
      have : Has _ x wx := ⟨hx⟩
      refine' Ev.tag 3 (evRegroup (ev (b, rid, o)) (ev_pair (evReplied (q' := o.cap - x.1.n) (ev (PartySteps.send s f)) (ev x.2.1)
        (evIte Ev.wantCode (fun _ => ev z.2.2) fun _ => ev x.2.1.list) (by omega)) (ev_pair (evTaken (ev x.1) (ev z.2.1)) (ev_pair (ev v)
        (ev_pair (Ev.tag 1 (y := Hand.reply c v) (r' := hand β) (ev_pair (ev c) (Ev.as (ev v) fun _ q => q.1)) fun _ q => ⟨rfl, q⟩)
        (ev_pair noFlag (ev_pair (ev c) (evIte (r := maybe vals) Ev.wantCode (fun _ => Ev.some (ev z.1)) fun _ => evNone))))))))
        fun _ q => ⟨rfl, q, ?fits⟩
      case fits => have := e₀.1; exact ⟨show 0 < x.1.n by omega, show x.1.n ≤ _ by omega⟩
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

end MoulinMajority.Counted.Cheaters.Coordinator
