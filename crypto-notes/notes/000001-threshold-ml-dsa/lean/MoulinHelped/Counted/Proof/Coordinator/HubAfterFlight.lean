import MoulinHelped.Counted.Proof.Coordinator.HubAfterCall
import MoulinHelped.Counted.Proof.Coordinator.HubPost
open Common Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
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
open MoulinHelped.Counted.Cheaters.Ending (begun namesFee dithersFee)
open MoulinHelped.Counted.Programs.Safe (exLe exPure exBind exMap exIte evIte)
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
def finding (l : Link G) (short keep : Bool) (w : Party G → Option Bytes) (S : List (Party G)) : Finding G :=
  Form.sift (Form.Keeps l.task.signers short keep ·) (heard l (if short then Form.onlyOf l.task.signers w else w) S).1
theorem takenOf_eq {l : Link G} (B : Batch l) (w S) : takenOf l l.task.signers w S = finding l true true w S :=
  (Form.taken_among B (signers_sub _) w _ S).1.trans (by simp [finding, heard, Form.Keeps])
theorem lastOf_eq {l : Link G} (B : Batch l) (s d : Bool) (w S) : lastOf l s d w S = finding l s (!s && d) w S := by
  have A := Form.taken_among B (signers_sub l.task) w (fun _ _ => True) S
  have C := Form.taken_among B (sdiff_subset (t := l.task.signers)) w (fun j d => (ByteBlame.parts l j d).isSome) S
  have off (L : List (Party G)) (e : L ⊆ l.task.partyList) : L.filter (· ∈ l.task.parties \ l.task.signers) = L.filter (Form.Keeps l.task.signers false true ·) :=
    List.filter_congr fun j q => by simp [Form.Keeps, Form.mem_olds.1 (e q)]
  have sub (P) : (ByteBlame.sortMessages l w P S).blamed ⊆ l.task.partyList ∧ (ByteBlame.sortMessages l w P S).silent ⊆ l.task.partyList :=
    ⟨List.filter_subset_self _, List.filter_subset_self _⟩
  cases s <;> cases d
  · simp [lastOf, finding, crowd, Form.sift, Form.Keeps, heard, ByteBlame.sortMessages]
  · simp only [lastOf, takenOf, finding, Form.sift, heard, Bool.false_eq_true, not_false_eq_true, and_self, if_true, if_false, C.2.1, C.2.2,
      Bool.not_false, Bool.and_self]
    rw [off _ (sub _).1, off _ (sub _).2]; rfl
  all_goals
    have := congrArg Finding.disputes A.1
    simp only [lastOf, not_true, false_and, if_false, finding, Form.sift, Form.Keeps, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      decide_false, List.filter_false, if_true]
    exact congrArg (fun x => ({ disputes := x } : Finding G)) this
abbrev findingFee : Programs.Poly := heardFee.add ⟨2 ^ 28, 0, 0, 2 ^ 9, 0, 0, 0, 0⟩
theorem finding_made : Made (65 * 2 ^ 15) fun g => ∀ E β π [Lends E G k β π] j (b : Turn G) l s o y wb wl ws wo wy,
    turn β j b wb → trails β b l wl → flag s ws → flag o wo → words β b.task.afterCommit y wy →
    Ev E (pair wb (pair wl (pair ws (pair wo wy)))) (finding l s o y b.task.partyList) (found b.home) g (findingFee.pure β π) := by
  apply Exists.intro; refine ⟨fun E β π _ j b l s o y wb wl ws wo wy hb hl hs ho hy => ?_, ?_⟩
  · have : Has _ b wb := ⟨hb⟩; have : Has _ l wl := ⟨hl⟩; have : Has _ s ws := ⟨hs⟩; have : Has _ o wo := ⟨ho⟩; have : Has _ y wy := ⟨hy⟩
    have T := evTask (E := E) (v := pair wb (pair wl (pair ws (pair wo wy)))) (var l)
    have K : Ev E _ l.task.signers seatSet _ _ := hl.1.2 ▸ (signers_made G).ev T
    have H := evHeard (E := E) (v := pair wb (pair wl (pair ws (pair wo wy)))) (var l) (evIte (P := s = true) (d := inferInstance) Ev.wantCode (fun _ => evOnly (var l) (ev y)) fun _ => ev y) (evCrew (ev b))
    apply Ev.le
    · exact use2 (K.two ((ev s).two (ev o))) (H.comp (c' := .fst) (m' := 1) fun _ q => ⟨_, _, rfl, q.1, le_rfl⟩)
        fun _ _ ⟨_, _, e, p₀, _, _, e', p₁, p₂⟩ q => e ▸ e' ▸ Form.sift_made.spec G E _ _ s o _ _ _ _ _ p₀ p₁ p₂ q
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evFinding {E v β π j c₀ c₁ c₂ c₃ c₄ m₀ m₁ m₂ m₃ m₄} [Lends E G k β π] {b : Turn G} {l s o y} (h₀ : Ev E v b (turn β j) c₀ m₀)
    (h₁ : Ev E v l (trails β b) c₁ m₁) (h₂ : Ev E v s flag c₂ m₂) (h₃ : Ev E v o flag c₃ m₃) (h₄ : Ev E v y (words β b.task.afterCommit) c₄ m₄) :
    Ev E v (finding l s o y b.task.partyList) (found b.home) (.comp (finding_made k).code (.pair c₀ (.pair c₁ (.pair c₂ (.pair c₃ c₄)))))
      (m₀ + m₁ + m₂ + m₃ + m₄ + 5 + findingFee.pure β π) :=
  ((h₀.two (h₁.two (h₂.two (h₃.two h₄)))).comp fun _ ⟨_, _, e₀, p₀, _, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, p₄⟩ =>
    e₀ ▸ e₁ ▸ e₂ ▸ e₃ ▸ (finding_made k).spec E β π j b l s o y _ _ _ _ _ p₀ p₁ p₂ p₃ p₄).le (by omega)
def stepTag : Step → ℕ | .other => 0 | .commit => 1 | .w .. => 2 | .testValue _ => 3 | .accept _ => 4 | .release _ => 5 | .tag .. => 6
theorem evShuts {E v c m} {s : Step} (h : Ev E v s Programs.step c m) : Ev E v (stepTag s = 5) (sized 2) (ap .eq (.comp .fst c) (.num 5)) (m + 20) := by
  have A : Ev E v (stepTag s) (sized 4) (.comp .fst c) (m + 1 + 1) := h.comp fun w p => ⟨_, 1, rfl, by
    have q := p.2
    have : w.fst = num (stepTag s) := by
      cases s
      case tag => obtain ⟨_, _, _, _, _, rfl, -⟩ := q; rfl
      all_goals first | exact q.1 | exact q
    rw [show w.fst = _ from this]; exact ⟨rfl, by cases s <;> simp only [stepTag] <;> decide⟩, le_rfl⟩
  have B : Ev E v 5 (sized 4) (.num 5) 4 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
  exact (inferInstance : Ev E v (stepTag s = 5) (sized 2) _ _).le (by omega)
theorem evFailedAt {E v β c m} {b : Turn G} {o : Post G} {x : Finding G} (h : Ev E v x (found b.home) c m) :
    Ev E v (Sum.inl x) (ended β b o) (.pair (.num 0) c) (m + 3) := (h.tag 0 fun _ q => ⟨rfl, q⟩).le (by simp; omega)
theorem brief_made : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] j (b : Turn G) rid o s f l c y wo wl wy wc ws wf,
    _root_.Cost.both (turn β j) (_root_.Cost.both dig (post β b)) (b, rid, o) wo → trails β b l wl → found b.home y wy → spots c wc →
    sent b.task.afterCommit 0 s ws → lateFlow β b o l 3 (.send s f) wf → o.Fits l →
    Ev E (pair wo (pair wl (pair wy (pair wc (pair ws wf))))) (shortStep b rid o s f l c y) (entry β j) g (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun E β π _ j b rid o s f l c y wo wl wy wc ws wf ho hl hy hc hs hf e₀ => ?_, ?_⟩
  · have : Has _ (b, rid, o) wo := ⟨ho⟩; have : Has _ l wl := ⟨hl⟩; have : Has _ y wy := ⟨hy⟩; have : Has spots c wc := ⟨hc⟩
    have : Has _ s ws := ⟨hs⟩; have : Has _ (PartySteps.send s f) wf := ⟨hf⟩
    apply Ev.le
    · unfold shortStep
      exact evIte (Ev.want (r := sized 2)) (fun _ => evPost k (ev (b, rid, o)) (evFailedAt (ev y))) fun _ =>
        evIte ((evShuts (ev s.step)).test (by cases s.step <;> simp [stepTag])) (fun _ => evPost k (ev (b, rid, o)) (evEnded e₀ (ev_pair evNone (ev_pair (var l) (ev c))))) fun _ =>
          Ev.tag 8 (evRegroup (ev (b, rid, o)) (ev_pair (ev (PartySteps.send s f)) (ev_pair (var l) (ev c)))) fun _ q => ⟨rfl, q, e₀⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
