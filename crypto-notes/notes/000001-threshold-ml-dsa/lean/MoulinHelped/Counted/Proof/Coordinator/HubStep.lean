import MoulinHelped.Counted.Proof.Coordinator.HubAfter
import MoulinHelped.Counted.Proof.Coordinator.HubStepWave
open Common Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Safe (exLe exPure)
variable {G : Setup} {k : Kit G} {E : Library} {δ : ENNReal} {φ : Fees} {v w wa : Val} {c c' : Code} {m n j β π : ℕ} {z : ℕ → Search G}
  {a : ByteBlame.CorruptReply G}

theorem tries_made : Made 512 fun c => ∀ E β (n : ℕ) w, sized β n w → Ev E w (triesOf n) (upto 32) c (2 ^ 9 + 8 * β) :=
  ⟨_, fun E β n w h => by
    have : Has (sized β) n w := ⟨h⟩
    have A : Ev E w (n = 8 ∨ n = 12 ∨ n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 28 ∨ n = 32) (sized 2) _ _ := Ev.want
    exact (A.branch (e := triesOf n) (r := upto 32) (c' := .id) (m' := 1) (c'' := .num 4) (m'' := 4) (fun _ => test_zero)
      (fun e => ⟨_, _, rfl, by rw [triesOf, if_pos (by simpa using e)]; exact ⟨h.1, by omega⟩, le_rfl⟩) fun e =>
        ⟨_, _, rfl, by rw [triesOf, if_neg (by simpa using e)]; exact ⟨rfl, by decide⟩, le_rfl⟩).le (by simp only [wd_eq, sizes, sizes', Safe.size_lit]; norm_num; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem tries_ok (n : ℕ) : 4 ≤ triesOf n ∧ 4 ∣ triesOf n := by
  unfold triesOf; split_ifs with e
  · simp at e; omega
  · decide
theorem exEither {Q X : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R X} {r : _root_.Cost.Rep X} {P : Prop} {t : Val} {c'' : Code} {n' : ℕ}
    (h : Ev E v () (same t) c m) (e : t = num 0 ↔ ¬ P) (h' : P → _root_.Cost.Ex E δ J v p r c' n) (h'' : ¬ P → _root_.Cost.Ex E δ J v p r c'' n') :
    _root_.Cost.Ex E δ J v p r (.ite (.ite c (.num 1) (.num 0)) c' c'') (m + max 2 1 + 1 + max n n' + 1) :=
  Safe.exAs (if P then p else p) (ite_self _).symm
    (Safe.exIte (h.branch (e := P) (r := sized 2) (by rintro _ rfl; exact e) ev_true ev_false) h' h'')
variable (k)
def Steps (s : ℕ) (P : Stage G → Prop) (p : Programs.Poly) (q : ℕ) : Prop := Made s fun c => ∀ E β π [Lends E G k β π] δ φ z m ψ [Searches E z m ψ] j
  (a : ByteBlame.CorruptReply G) (s : Stage G) wa ws, m + 2 ^ 30 ≤ β → act z m a wa → stage β j s ws → P s →
    _root_.Cost.Ex E δ (wiredPort β φ) (pair wa ws) (s.step a) (entry β j) c (p.at β π φ + q * ψ + s.spend * replayFee π)
instance {s P p q} {H : Steps k s P p q} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
theorem first_steps : Steps k (2 ^ 10) (· matches .first _) ⟨2 ^ 10, 8, 0, 0, 0, 0, 0, 0⟩ 0 := by
  apply Exists.intro; refine ⟨fun E β π L δ φ z m ψ _ j a s wa ws e ha hs hP => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, s = .first n := by cases s <;> simp_all
    obtain ⟨i, -, ha, hb⟩ := ha
    have W : Ev E (pair wa ws) () (same wa) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have e' : m ≤ β := by omega
    have Z : Ev E (pair wa ws) ({} : Selector G) (planner a.key.committee) (quote (tuple [num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0])) 19 :=
      ⟨_, _, run_quote .., planner_start, by decide⟩
    have : Sized (quote (tuple [num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0])) 19 := ⟨(size_quote _).trans_le (by decide)⟩
    refine exLe (exPure (Ev.tag 4 (ev_pair (ev_pair (Programs.part 2 ha.2.2.1 W) (ev_pair (Ev.comp (Programs.part 5 (sized_le e' ha.2.2.2.2.2.1) W)
      (tries_made.spec E β _)) (ev_pair (Programs.part 3 (sized_le e' ha.2.2.2.1) W) (ev_pair (Programs.part 4 (sized_le e' ha.2.2.2.2.1) W)
      (ev_pair (evNil (r := any (α := Unit)) (k := 0)) (evNil (r := any (α := Unit)) (k := 0))))))) (ev_pair (r := left) (x := n) (c := .comp .snd .snd)
        ⟨_, 3, rfl, hs.2, le_rfl⟩ Z)) fun _ ⟨⟨q₀, q₁, q₂, q₃, q₄, q₅⟩, q⟩ => ⟨rfl, ⟨⟨q₀, q₁, q₂, q₃, many_nil.2 (many_nil.1 q₄),
          many_nil.2 (many_nil.1 q₅)⟩, tries_ok _, by change (code a.committee).size + (code a.name).size + _ ≤ _; omega⟩, q⟩)) ?_
    simp only [Poly.at, Poly.pure, sizes]; omega
  · have : Sized (quote (tuple [num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0, num 0])) 19 := ⟨(size_quote _).trans_le (by decide)⟩
    exact Sized.out.trans (by decide +kernel)
theorem pick_steps : Steps k (2 ^ 17) (· matches .pick ..) ⟨2 ^ 43 + 2 ^ 41, 2 ^ 11, 0, 2 ^ 10, 0, 0, 3, 0⟩ (2 ^ 9) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ z m ψ _ j a s wa ws e ha hs hP => ?_, ?_⟩
  · obtain ⟨c, n, p, rfl⟩ : ∃ c n p, s = .pick c n p := by cases s <;> simp_all
    obtain ⟨i, hi, ha, -⟩ := ha
    have C : ∀ u, Ev E (pair (pair wa ws) u) c (life β j) (.comp (.comp (placeCode 1) .snd) .fst) 7 := fun _ => ⟨_, _, rfl, hs.2.1, le_rfl⟩
    have N : ∀ u, Ev E (pair (pair wa ws) u) n left (.comp (.comp (placeCode 2) .snd) .fst) 9 := fun _ => ⟨_, _, rfl, hs.2.2.1, le_rfl⟩
    have P : ∀ u, Ev E (pair (pair wa ws) u) p (planner c.a.key.committee) (.comp (.comp (.comp .snd (.comp .snd .snd)) .snd) .fst) 9 :=
      fun _ => ⟨_, _, rfl, hs.2.2.2, le_rfl⟩
    have A : Ev E (pair wa ws) (p.pick c.a.key.committee (z i)) (picking c.a.key.committee) _ _ := ev_pick
      (ev_recHome (c := .comp .fst (.comp (placeCode 1) .snd)) (m := 7) ⟨_, _, rfl, hs.2.1.1.1, le_rfl⟩)
      (c' := .comp (placeCode 8) .fst) (m' := 19) ⟨_, _, rfl, ha.2.2.2.2.2.2.2.2.1, le_rfl⟩ (c'' := .comp (.comp .snd (.comp .snd .snd)) .snd) (m'' := 7) ⟨_, _, rfl, hs.2.2.2, le_rfl⟩
    apply exLe
    · change _root_.Cost.Ex _ _ _ _ (pickStep c n p a.signers (p.pick _ a.search)) _ _ _
      rw [hi]
      apply exKeep A
      generalize p.pick c.a.key.committee (z i) = y
      intro u hu
      obtain ⟨q, o⟩ := y
      refine' exEither (P := ∃ i S, o = some (i :: S)) (t := u.snd.snd) (c := .comp .snd (.comp .snd .snd)) (m := 5) ⟨_, _, rfl, rfl, le_rfl⟩
        ?t (fun g => ?y) fun g => ?n
      case t =>
        rcases o with _ | _ | ⟨i, S⟩
        · have : u.snd = num 0 := hu.2
          exact ⟨fun _ => by simp, fun _ => by rw [this]; rfl⟩
        · simpa using many_nil.1 hu.2.2.1.1
        · obtain ⟨_, _, e, -⟩ := hu.2.2.1.1.split
          simp [e]
      case y =>
        obtain ⟨i, S, rfl⟩ := g
        have Q : Ev E (pair (pair wa ws) u) q (planner c.a.key.committee) (.comp .fst .snd) 3 := ⟨_, _, rfl, hu.1 rfl, le_rfl⟩
        have V : Ev E (pair (pair wa ws) u) (i :: S) (picked c.a.key.committee q) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, hu.2.2, le_rfl⟩
        have K : Ev E (pair (pair wa ws) u) (a.signers.sort (· ≤ ·)) (sized β) (.comp (placeCode 9) (.comp .fst .fst)) 23 :=
          ⟨_, _, rfl, sized_le (by omega) ha.2.2.2.2.2.2.2.2.2.1, le_rfl⟩
        have T := use2 (ev_recHome ((C u).place 0 fun _ g => g.1.1)) (V.two K) fun _ _ g ⟨_, _, e, g', g''⟩ =>
          e ▸ (chosen_made k).spec E β π _ q _ a.signers _ _ _ g g' g''
        exact (opens_plans k).call (j := j) ⟨c, n, q, i, S, _⟩ (Ev.as (r' := turn β j) (ev_pair (C u) (ev_pair (ev_pair (N u) T) (ev_pair Q
          (ev_pair (ev_widen (ev_recHome ((C u).place 0 fun _ g => g.1.1)) Q V) V)))) fun _ g => g)
      case n =>
        rw [show pickStep c n p a.signers (q, o) = pure (.done (c.a.key, p, c.failed, c.rids)) from by
          rcases o with _ | _ | ⟨i, S⟩; exacts [rfl, rfl, absurd ⟨i, S, rfl⟩ g]]
        exact exPure ((evResult (C u) (P u)).tag 5 fun _ g => ⟨rfl, g⟩)
    · simp only [Poly.at, Poly.pure, sizes, sizes']; omega
  · exact Sized.out.trans (by decide +kernel)
theorem wave_steps : Steps k (2 ^ 14) (· matches .wave ..) ⟨2 ^ 23 + 2 ^ 18, 2 ^ 11, 0, 0, 0, 0, 1, 0⟩ 0 := by
  apply Exists.intro; refine ⟨fun E β π L δ φ z m ψ _ j a s wa ws e ha hs hP => ?_, ?_⟩
  · obtain ⟨b, rid, l, c, n, p, s, rfl⟩ : ∃ b rid l c n p s', s = .wave b rid l c n p s' := by cases s <;> simp_all
    obtain ⟨i, -, ha, -⟩ := ha
    have B : ∀ v, Ev E (pair (pair wa ws) v) b (turn β j) (.comp (.comp (placeCode 1) .snd) .fst) 7 := fun _ => ⟨_, _, rfl, hs.2.1, le_rfl⟩
    have R : ∀ v, Ev E (pair (pair wa ws) v) rid dig (.comp (.comp (placeCode 2) .snd) .fst) 9 := fun _ => ⟨_, _, rfl, hs.2.2.1, le_rfl⟩
    have W : ∀ v, Ev E (pair (pair wa ws) v) (l, c, n, p, s) (waving β b) (.comp (.comp (.comp .snd (.comp .snd .snd)) .snd) .fst) 9 :=
      fun _ => ⟨_, _, rfl, hs.2.2.2, le_rfl⟩
    have S : ∀ v, Ev E (pair (pair wa ws) v) (Entry.shut b none s [rid]) (entry β j) _ _ := fun v =>
      Ev.tag 0 (ev_pair (B v) (ev_pair (evNone (r := found b.home)) (ev_pair ((W v).comp (c' := .comp (.comp .snd .snd) (.comp .snd .snd)) (m' := 7)
        fun _ g => ⟨_, _, rfl, g.1.2.2.2.2, le_rfl⟩) (((R v).two evEnd).as (e' := [rid]) (r' := many dig 1) fun _ ⟨_, _, e, g, g'⟩ =>
          e ▸ g' ▸ many.cons g (many_nil.2 rfl))))) fun _ g => ⟨rfl, g⟩
    have O : Ev E (pair wa ws) a.request (maybe (sized m)) (.comp (placeCode 6) .fst) 15 := ⟨_, _, rfl, Sub.out (r := sized m) _ _ ha.2.2.2.2.2.2.1, le_rfl⟩
    apply exLe
    · change _root_.Cost.Ex _ _ _ _ ((a.request.filter (Opens p ·)).elim _ _) _ _ _
      apply exKeep O
      generalize a.request = o
      intro u hu
      refine' exEither (P := o.isSome) (t := u) (c := .snd) (m := 1) ⟨_, _, rfl, rfl, le_rfl⟩ ?t (fun g => ?y) fun g => ?n
      case t => cases o; exacts [by simpa [maybe] using hu, by simp; rintro rfl; simpa [Val.fst] using hu.1]
      case n => obtain rfl := Option.not_isSome_iff_eq_none.1 g; exact exPure (S u)
      case y =>
        obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 g
        have Y : Ev E (pair (pair wa ws) u) y (sized m) (.comp .snd .snd) 3 := ⟨_, _, rfl, hu.2, le_rfl⟩
        have hp := hs.2.2.2.1.2.2.2.1
        rw [show ((some y).filter (Opens p ·)).elim (pure (Entry.shut b none s [rid])) (waveStep b rid l c n p s a.fast) =
          if Opens p y then waveStep b rid l c n p s a.fast y else pure (Entry.shut b none s [rid]) from by
            by_cases g : Opens p y <;> simp [Option.filter, g]]
        exact Safe.exIte (use2 ((W u).place 3 fun _ g => g.1.2.2.2.1) (Y.as fun _ => sized_le (by omega)) fun _ _ =>
          opens_made.spec E β p y _ _ L.large.2.2) (fun g => (wave_plans k).call (j := j) (b, (rid, a.fast), (l, c, n, p, s), y)
            (ev_pair (B u) (ev_pair (ev_pair (R u) (c' := .comp (placeCode 10) (.comp .fst .fst)) (m' := 25)
              ⟨_, _, rfl, ha.2.2.2.2.2.2.2.2.2.2.1, le_rfl⟩) (ev_pair (W u) (Y.as (r' := opening β) fun _ q => by
              have r := le_pair (q.1 ▸ q.2); have lt := fun τ e => image_lt hp (g.2.2 τ e)
              rw [q.1]
              exact ⟨⟨(many_imp (many_of_code y.1 r.1).1 fun x hx u r => ⟨r.1, r.1 ▸ size_le_of_lt (d := 8) ((lt x hx).trans (by decide))⟩).le
                (few_tries g.2.1 lt), lt⟩, rfl, r.2.trans (by omega)⟩))))) fun _ => exPure (S u)
    · simp only [Poly.at, Poly.pure, sizes, sizes']; omega
  · exact Sized.out.trans (by decide +kernel)
theorem asks_steps : Steps k (2 ^ 8) (· matches .asks ..) ⟨2 ^ 8, 0, 0, 0, 0, 0, 0, 0⟩ 0 := by
  apply Exists.intro; refine ⟨fun E β π L δ φ z m ψ _ j a s wa ws e ha hs hP => ?_, ?_⟩
  · obtain ⟨b, rid, l, c, n, p, s, rfl⟩ : ∃ b rid l c n p s', s = .asks b rid l c n p s' := by cases s <;> simp_all
    obtain ⟨i, -, ha, -⟩ := ha
    have W : Ev E (pair wa ws) () (same ws.snd.snd.snd) (.comp (.comp .snd (.comp .snd .snd)) .snd) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
    have S : Ev E (pair wa ws) s flag _ _ := W.comp (c' := .comp (.comp .snd .snd) (.comp .snd .snd)) (m' := 7)
      fun _ g => ⟨_, _, rfl, (show _ = _ from g) ▸ hs.2.2.2.1.2.2.2.2, le_rfl⟩
    have T : Ev E (pair wa ws) a.signed flag (.comp (placeCode 7) .fst) 17 := ⟨_, _, rfl, ha.2.2.2.2.2.2.2.1, le_rfl⟩
    have U : Ev E (pair wa ws) (decide (s = true ∨ a.signed = true)) flag _ _ := S.branch (p := s = true) (fun _ => test_bool)
      (fun g => S.as fun _ q => by simpa [g] using q) fun g => T.as fun _ q => by simpa [g] using q
    have h := hs.2.2.2
    have B : Ev E (pair wa ws) b (turn β j) (.comp (placeCode 1) .snd) 5 := ⟨_, _, rfl, hs.2.1, le_rfl⟩
    have R : Ev E (pair wa ws) rid dig (.comp (placeCode 2) .snd) 7 := ⟨_, _, rfl, hs.2.2.1, le_rfl⟩
    have A₀ : Ev E (pair wa ws) l (trails β b) _ _ := Programs.part 0 h.1.1 W
    have A₁ : Ev E (pair wa ws) c spots _ _ := Programs.part 1 h.1.2.1 W
    have A₂ : Ev E (pair wa ws) n left _ _ := Programs.part 2 h.1.2.2.1 W
    have A₃ : Ev E (pair wa ws) p pool _ _ := Programs.part 3 h.1.2.2.2.1 W
    have F : Ev E (pair wa ws) (Entry.waves b rid l c n p (s ∨ a.signed)) (entry β j) _ _ :=
      (ev_pair B (ev_pair R (ev_pair A₀ (ev_pair A₁ (ev_pair A₂ (ev_pair A₃ U)))))).tag 6 fun _ g => ⟨rfl, g.1, g.2.1, g.2.2, h.2⟩
    exact exLe (exPure F) (by clear * -; simp only [Poly.at, Poly.pure, sizes']; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem done_steps : Steps k 1 (· matches .done _) ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ 0 :=
  ⟨.snd, fun E β π L δ φ z m ψ _ j a s wa ws e ha hs hP => by
    obtain ⟨o, rfl⟩ : ∃ o, s = .done o := by cases s <;> simp_all
    exact exLe (exPure (ev_snd (r := entry β j) (x := .done o) hs)) (by simp only [Poly.at, Poly.pure]; omega), le_rfl⟩
abbrev sumFee : Programs.Poly := (summedFee.add takingFee).add slack
theorem sums_steps : Steps k (2 ^ 22) (· matches .sums ..) sumFee 0 := by
  apply Exists.intro; refine ⟨fun E β π L δ φ z m ψ _ j a s wa ws e ha hs hP => ?_, ?_⟩
  · obtain ⟨b, rid, o, s, f, l, c, rfl⟩ : ∃ b rid o s' f l c, s = .sums b rid o s' f l c := by cases s <;> simp_all
    obtain ⟨i, -, ha, -⟩ := ha
    obtain ⟨-, ⟨hb, hr, ho, hf, hl, hc⟩, e₀⟩ := hs
    dsimp only at hb hr ho hf hl hc e₀
    have room := flowing.room hf
    have cap : o.cap ≤ 128 := by cases o <;> simp [Post.cap]
    apply exLe
    · have A : Ev E (pair wa ws) a.sum listing (.comp (.comp (.comp .snd (.comp .snd .snd)) (.comp (.comp (.comp .snd .snd) (.comp .snd .snd))
          (.comp (.comp .snd .snd) (.comp .snd .snd)))) .fst) 23 := ⟨_, _, rfl, ha.2.2.2.2.2.2.2.2.2.2.2, le_rfl⟩
      have B : Ev E (pair wa ws) () (same (nest 5 ws.snd)) (.comp (nestCode 5) (.comp .snd .snd)) 40 := ⟨_, _, rfl, rfl, by decide⟩
      refine' Ex.from (A.two B) ?a
      case' a => rintro _ ⟨u, _, rfl, hu, rfl⟩
      simp only [nest, Stage.step, sumStep]
      have : Has listing a.sum u := ⟨hu⟩
      have : Has _ b _ := ⟨hb⟩; have : Has _ rid _ := ⟨hr⟩; have : Has _ o _ := ⟨ho⟩; have : Has _ (PartySteps.send s f) _ := ⟨hf⟩
      have : Has (trails β b) l _ := ⟨hl⟩; have : Has spots c _ := ⟨hc⟩
      apply exHold (evSummed (var l) (var a.sum)); intro wv hv
      generalize summed l a.sum = v at hv ⊢
      have : Has _ v wv := ⟨hv⟩
      apply Safe.exMap (exTaking (var l) (e₀.2.trans cap) (ev v)); rintro ⟨x, wx, hx, e₃⟩
      dsimp only
      have : Has _ x wx := ⟨hx⟩
      refine' Ev.tag 3 (ev_pair (ev b) (ev_pair (ev rid) (ev_pair (ev o) (ev_pair (evReplied (q' := o.cap - x.1.n) (ev (PartySteps.send s f))
        (ev x.2.1) (Ev.want (e := 0) (r := sparse 0 vals)) (by omega)) (ev_pair (ev x.1 (r := trails β b)) (ev_pair (ev v)
        (ev_pair (Ev.tag 1 (y := Hand.reply c v) (r' := hand β) (ev_pair (ev c) (Ev.as (ev v) fun _ q => q.1)) fun _ q => ⟨rfl, q⟩)
        (ev_pair noFlag (ev_pair (ev c) evNone))))))))) fun _ q => ⟨rfl, q, ?fits⟩
      case fits => have := e₀.1; exact ⟨show 0 < x.1.n by omega, show x.1.n ≤ _ by omega⟩
    · rw [Nat.zero_mul ψ, Nat.add_zero, ← Nat.add_zero (Poly.at ..)]
      exact Nat.le_add_right_of_le (Programs.paid E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
abbrev gatheredFee : Programs.Poly := afterFee.add ⟨2 ^ 24 + 2 ^ 8, 0, 0, 2 ^ 8, 0, 0, 0, 0⟩
theorem gathered_steps : Steps k (2 ^ 28 + 2 ^ 27 + 2 ^ 13) (· matches .gathered ..) gatheredFee 0 := by
  apply Exists.intro; refine ⟨fun E β π L δ φ z m ψ _ j a s wa ws e ha hs hP => ?_, ?_⟩
  · obtain ⟨b, l, v, opens, y, o, rfl⟩ : ∃ b l v opens y o, s = .gathered b l v opens y o := by cases s <;> simp_all
    have W : Ev E (pair wa ws) () (same ws.snd) (.comp .snd .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have A : Ev E (pair wa ws) l (along β b (o.task b)) _ _ := Programs.part 1 hs.2.2.1 W
    have Y : Ev E (pair wa ws) y (heardAt (o.task b)) _ _ := Programs.part 4 hs.2.2.2.2.2.1 W
    have V : Ev E (pair wa ws) (wordsOf a y) (words β (o.task b)) _ _ := use2 (c := .fst) (m := 1) (r := act z m) ⟨_, _, rfl, ha, le_rfl⟩
      ((evTask A).two Y) fun _ _ p ⟨_, _, g, q, q'⟩ => g ▸ (words_proved k).spec E β π z m a (o.task b) y _ _ _ e p q (Homed.new b) q'
    refine exLe (Ex.from (x := (b, l, wordsOf a y, fun j => (y j).2, o)) (ev_pair (Programs.part 0 hs.2.1 W) (ev_pair A (ev_pair V (ev_pair
      (Y.as (r' := spots) fun _ g i => (g.1 i).2) (W.comp (r' := after β b l) (c' := .comp .snd (.comp (.comp .snd .snd) (.comp .snd .snd))) (m' := 9)
        fun _ g => ⟨_, _, rfl, (show _ = _ from g) ▸ hs.2.2.2.2.2.2, le_rfl⟩)))))
      ((after_paid k).spec E β π δ φ j (b, l, wordsOf a y, fun j => (y j).2, o))) ?_
    rw [at_add]; generalize afterFee.at β π φ = n; simp only [Poly.at, Poly.pure, Stage.spend]; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev stepFee : Programs.Poly := (gatheredFee.sup ⟨0, 2 ^ 11, 0, 0, 0, 0, 0, 0⟩).add slack
theorem step_proved : Made (2 ^ 28 + 2 ^ 27 + 2 ^ 23) fun c => ∀ E β π [Lends E G k β π] δ φ z m ψ [Searches E z m ψ] j (a : ByteBlame.CorruptReply G)
    (s : Stage G) wa ws, m + 2 ^ 30 ≤ β → act z m a wa → stage β j s ws → _root_.Cost.Ex E δ (wiredPort β φ) (pair wa ws) (s.step a) (entry β j) c
      (stepFee.at β π φ + (2 ^ 9 * ψ + s.spend * replayFee π)) := by
  refine ⟨_root_.Cost.pick (.comp .fst .snd) [Made.code (first_steps k), Made.code (pick_steps k), Made.code (gathered_steps k), Made.code (wave_steps k),
    Made.code (asks_steps k), Made.code (done_steps k), Made.code (sums_steps k)] 0, fun E β π L δ φ z m ψ _ j a s wa ws e ha hs => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have tag (i : ℕ) (e : ws.fst = num i) : run E (.comp .fst .snd) (pair wa ws) = pure (num i, 3) := e ▸ rfl
  cases s
  · exact exLe (Ex.pick (tag 0 hs.1) rfl (Made.spec (first_steps k) E β π δ φ z m ψ j a _ wa ws e ha hs rfl))
      (paid_with (P := ⟨2 ^ 10, 8, 0, 0, 0, 0, 0, 0⟩) (2 ^ 8) (by decide +kernel) (by simp only [sizes, sizes']; omega))
  · exact exLe (Ex.pick (tag 1 hs.1) rfl (Made.spec (pick_steps k) E β π δ φ z m ψ j a _ wa ws e ha hs rfl))
      (paid_with (P := ⟨2 ^ 43 + 2 ^ 41, 2 ^ 11, 0, 2 ^ 10, 0, 0, 3, 0⟩) (2 ^ 8) (by decide +kernel) (by simp only [sizes, sizes']; omega))
  · exact exLe (Ex.pick (tag 2 hs.1) rfl (Made.spec (gathered_steps k) E β π δ φ z m ψ j a _ wa ws e ha hs rfl))
      (paid_with (P := gatheredFee) (2 ^ 8) (by decide +kernel) (by simp only [sizes, sizes']; omega))
  · exact exLe (Ex.pick (tag 3 hs.1) rfl (Made.spec (wave_steps k) E β π δ φ z m ψ j a _ wa ws e ha hs rfl))
      (paid_with (P := ⟨2 ^ 23 + 2 ^ 18, 2 ^ 11, 0, 0, 0, 0, 1, 0⟩) (2 ^ 8) (by decide +kernel) (by simp only [sizes, sizes']; omega))
  · exact exLe (Ex.pick (tag 4 hs.1) rfl (Made.spec (asks_steps k) E β π δ φ z m ψ j a _ wa ws e ha hs rfl))
      (paid_with (P := ⟨2 ^ 8, 0, 0, 0, 0, 0, 0, 0⟩) (2 ^ 8) (by decide +kernel) (by simp only [sizes, sizes']; omega))
  · exact exLe (Ex.pick (tag 5 hs.1) rfl (Made.spec (done_steps k) E β π δ φ z m ψ j a _ wa ws e ha hs rfl))
      (paid_with (P := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩) (2 ^ 8) (by decide +kernel) (by simp only [sizes, sizes']; omega))
  · exact exLe (Ex.pick (tag 6 hs.1) rfl (Made.spec (sums_steps k) E β π δ φ z m ψ j a _ wa ws e ha hs rfl))
      (paid_with (P := sumFee) (2 ^ 8) (by decide +kernel) (by simp only [show Nat.size 6 = 3 by decide]; omega))
end MoulinHelped.Counted.Cheaters.Coordinator
