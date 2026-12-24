import MoulinHelped.Counted.Proof.Programs.GamePeek
import MoulinHelped.Counted.Proof.Programs.GameShort
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Counted.Programs.Game MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
variable {G : Setup} {Q : Type} {R : Q → Type} (k : Kit G) (H W B F : Code)

def onReply (η : Hooks G (Prog Q R)) (c : ℕ) (r : Broadcast G) (a : OnlineRun G) (s : State G) (y : Response G ⊕ PostCommit G (Option ReadyBatch)) :
    Prog Q R (Response G × State G) :=
  let s := { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
  y.elim (fun x => pure (x, s)) (State.settle η c · s)
variable {k} in
def nextBy (η : Hooks G (Prog Q R)) (more : OnlineRun G → (Party G → Vals) → Party G → Prop) (c : ℕ) (r : Broadcast G) (p : Private G) (s : State G) :
    Prog Q R (Response G × State G) :=
  s.runs[c]?.elim (pure (.quiet, s)) fun a => (takeBy a (more a) r p).elim (pure (.quiet, s)) (onReply η c r a s)
theorem nextBy_made (U T : Code) : Made (3 * 2 ^ 26 + 3 * H.size + 3 * B.size + U.size + T.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n (more : OnlineRun G → (Party G → Vals) → Party G → Prop) c r p s wc wr wp ws (rU : OnlineRun G → Cost.Rep Unit) nU nT, n + 4 < 2 ^ 299 →
    cnt c wc → common β r wr → priv p wp → state β n s ws →
    (∀ a wa, lateRun β a wa → Ev E (pair ws wa) () (rU a) U nU) →
    (∀ a u l wl j, rU a () u → sparse 0 vals l wl → j ∈ seats a.transcript.task → Ev E (pair u (pair wl (code j))) (more a l j) (sized 2) T nT) →
    Cost.Ex E δ J (pair (tuple [wc, wr, wp]) ws) (nextBy η more c r p s) (Cost.both said (state β (n + 4))) g
           (6876 * 2 ^ 38 + 12779 * π + 2 ^ 11 * f + nB + nU + 256 * nT) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk n more c r p s wc wr wp ws rU nU nT hn h₀ h₁ h₂ h₃ hU hT => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has _ p wp := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large
    have quiet : ∀ v c m, Ev E v s (state β n) c m → Cost.Ex E δ J v (pure ((Response.quiet : Response G), s)) (Cost.both said (state β (n + 4))) _ _ :=
      fun v c m h => exPure (ev_pair ev_quiet (h.as fun _ q => state.mono (n := n) q (by omega)))
    rw [tuple3, nextBy]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ (ev s)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      have gs : Ev E (pair (pair (pair wc (pair wr (pair wp (num 0)))) ws) wa) () (rU a) (.comp U (.pair (.comp .snd .fst) .snd)) (5 + nU + 1) :=
        Ev.comp (e := ()) (r := same (pair ws wa)) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ q => q ▸ hU a wa ha
      refine' exSome (r := fun y w => Cost.either said (going β (lateKind β G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3) y w ∧
          a.transcript.past.length < 44 ∧ a.result.join = none ∧ s.fast.waits.lookup c = none) ((use2 gs ((ev a).two ((ev r).two (ev p))) ?x₃).as ?x₄) (quiet _ _ _ (ev s)) fun y wy _ hy => ?x₅
      case x₃ =>
        rintro _ _ q ⟨_, _, rfl, p₀, _, _, rfl, p₁, p₂⟩
        exact (taking_made k T).spec E β π _ _ _ _ _ _ _ _ _ a (more a) r p _ nT _ _ _ p₀ p₁ p₂ fun l wl j => hT a _ l wl j q
      case x₄ =>
        have g : (takeBy a (more a) r p).isSome → s.fast.waits.lookup c = none := fun g =>
          h₃.2.2.2.2.2.2.2.busy e (.inl (by cases u : a.wait; exacts [by simp [takeBy, u] at g, rfl]))
        generalize takeBy a (more a) r p = o at g
        cases o; exacts [fun _ q => q.1, fun _ q => ⟨q.1.1, q.1.2, (q.2 rfl).1, (q.2 rfl).2, g rfl⟩]
      case x₅ =>
        refine' exKeep (use3 (s := state β n) (ev s) (ev c) (ev_running (K := lateKind β G) (rH := fun _ => Cost.both cnt keep) (rK := ready) (x := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) ha.1.1 nofun
          (ev a.party) (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ hy.2.1) (ev a.own) (ev a.log.head?) evNone
          ((ev a.result).as fun _ q => ⟨q.1, by simp [hy.2.2.1]⟩))
          fun _ _ _ p₀ p₁ p₂ => (setLate_made k).spec E β π n s c _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩ hy.2.2.2) fun wz hz => ?x₆
        case x₆ =>
          refine' Ex.caseSum (onReply η c r a s) ((ev_snd hy.1).inRound) (fun z => exPure (ev_pair (ev_snd z.ok)
            ((ev_snd hz).inRound.as fun _ q => state.mono (n := n) q (by omega)))) fun z =>
            (exUse2 (ev c) ((ev_snd z.ok).two (ev_snd hz).inRound) ?x₇ (s := Cost.both said (state β (n + 2)))).mono (fun _ _ q => ⟨q.1, state.mono (n := n + 2) q.2 (by omega)⟩) le_rfl
          case x₇ =>
            rintro _ _ p₀ ⟨_, _, rfl, p₁, p₂⟩
            exact (settle_made k H W B F).spec 2 le_rfl E β π δ Q R J ideal η first u f nW nB nF hk n _ c _ _ _ _ _ _ _ (by omega) p₀ p₁.twice p₂
              ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, rfl, rfl, rfl, hy.2.2⟩
    case x₂ => exact billed β π f nB nU nT L.large.2.1 (by decide +kernel),
  by have : Sized T T.size := ⟨le_rfl⟩; have : Sized U U.size := ⟨le_rfl⟩; exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
variable {k} in
theorem next_eq [Fair G] (η : Hooks G (Prog Q R)) (c r p) (s : State G) :
    State.answer η (.next c r p) s = nextBy η (fun a l j => False ∨ untagged a s.tags l j) c r p s := by
  rw [State.answer, nextBy]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some, take_eq]
    cases takeBy a _ r p <;> rfl
def lookUp : Code := .pair (ap .get (.comp (placeCode 1) .fst) (.comp (placeCode 2) (.comp (placeCode 1) .snd))) (.comp (placeCode 0) .snd)
abbrev tagLess (b : ℕ) : Code := .ite (ap .sub (.comp .fst .fst) (.num 27)) (ap .sub (.comp .fst .fst) (.num (18 + b))) (ap .sub (.comp .fst .fst) (.num b))
omit k in
theorem exTagged {E δ} {J : Port Q R} {γ : Type} {p : Prog Q R γ} {r : Cost.Rep γ} {wx wz : Val} {cs : List Code} {c : Code} {n : ℕ} (b j : ℕ) (hb : b < 8)
    (hj : j < 32) (h : wx.fst = num j) (hc : cs[if 27 < j then j - (18 + b) else j - b]? = some c) (H : Cost.Ex E δ J (pair wx wz) p r c n) :
    Cost.Ex E δ J (pair wx wz) p r (Cost.pick (tagLess b) cs 0) (n + 2 ^ 11) := by
  have g (y : ℕ) (hy : y < 32) : Ev E (pair wx wz) () (fun _ u => u = num (j - y)) (ap .sub (.comp .fst .fst) (.num y)) 22 :=
    ⟨_, 3 + (y.size + 1) + 1 + (j.size + y.size + 1) + 1, by
      change Prog.ret (num (wx.fst.nat - y), 3 + (y.size + 1) + 1 + (wx.fst.nat.size + y.size + 1) + 1) = _; rw [h]; rfl, rfl, by
      have : y.size ≤ 5 := Nat.size_le.2 hy
      have : j.size ≤ 5 := Nat.size_le.2 hj
      omega⟩
  obtain ⟨_, m, e, rfl, hm⟩ := ((g 27 (by decide)).branch (p := 27 < j) (e := ()) (r := fun _ u => u = num (if 27 < j then j - (18 + b) else j - b))
    (fun _ q => by rw [q]; simp; omega) (fun q => (g (18 + b) (by omega)).as fun _ u => by rwa [if_pos q]) fun q => (g b (by omega)).as fun _ u => by rwa [if_neg q]).out
  have lt : (if 27 < j then j - (18 + b) else j - b) < 2 ^ 5 - 4 := by split_ifs <;> omega
  have := Nat.size_le.2 (lt.trans (by decide : _ < 2 ^ 5))
  exact exLe (Ex.pick e hc H) (Nat.add_le_add_left ((Nat.mul_le_mul (Nat.succ_le_of_lt lt) (by omega : _ ≤ 66)).trans (by decide)) _)
omit k in
def shortCall : OnlineMove G → Bool | .fastSign .. | .fastNext .. => true | _ => false
theorem after_made (P : Code) : Made (2 ^ 29 + 12 * H.size + 6 * B.size + 4 * P.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ nP n (x : OnlineMove G) s wx ws, (shortCall x → Padded β E δ J η.pad P nP) →
    n + 4 < 2 ^ 299 → afterCall β x wx → ¬ x matches .ora _ → state β n s ws →
    Cost.Ex E δ J (pair wx ws) (State.answer η x s) (Cost.both (afterReply x) (state β (if x matches .look then n else n + 4))) c
           (if x matches .look then 2 ^ 13 - 2 ^ 10 else 6963 * 2 ^ 38 + 12955 * π + 2 ^ 11 * f + if shortCall x then nP else nB) :=
  ⟨Cost.pick (tagLess 5) [.comp (.pair (look_made G).code .id) .snd,
      .comp (nextBy_made k H W B F lookUp (untagged_made G).code).code (.pair (.comp .snd .fst) .snd),
      .comp (wave_made k H W B F).code (.pair (.comp .snd .fst) .snd), .id, .id,
      .comp (shortOpen_made k H W B F P).code (.pair (.comp .snd .fst) .snd), .comp (shortOn_made k H W B F P).code (.pair (.comp .snd .fst) .snd),
      .comp (peekOn_made k H W B F).code (.pair (.comp .snd .fst) .snd)] 0,
    fun E β π L δ Q R J ideal η first u f nW nB nF hk nP n x s wx ws hP hn h₀ e h₁ => by
    have := L.large
    cases x with
    | ora => exact absurd rfl e
    | look =>
      obtain rfl : wx = _ := h₀
      exact exLe (exTagged 5 5 (by decide) (by decide) rfl rfl ((exPure (ev_pair (r := afterReply .look)
        (((look_made G).spec E β n s ws (by omega) h₁).as fun _ => id) (ev_id h₁))).after rfl)) (by simp only [sizes', if_true]; omega)
    | next c r p =>
      obtain ⟨a, b, d, rfl, p₀, p₁, p₂⟩ := h₀
      rw [next_eq]
      refine exLe (exTagged 5 6 (by decide) (by decide) rfl rfl (((nextBy_made k H W B F _ _).spec E β π δ Q R J ideal η first u f nW nB nF hk n _ c r p s
        a b d ws (fun x _ u => tagsAt x.transcript (tagParts s.tags x.transcript) u.fst ∧ cnt x.party u.snd ∧ x.party ∈ seats x.transcript.task ∧ u = pair u.fst u.snd)
        (2 * keyBits β + 32) (5 * 2 ^ 30 + 2 ^ 12) hn p₀ p₁ p₂ h₁ (fun x wx hx => ?_) fun x u l wl j q q' _ => ?_).after rfl)) ?_
      · have : Has _ x wx := ⟨hx⟩; have : Has _ s ws := ⟨h₁⟩
        refine (((ev_tagsAt (ev s.tags) (ev x.transcript)).two (ev x.party)).as ?_).le (by omega)
        rintro _ ⟨_, _, rfl, q, q'⟩; exact ⟨q, q', hx.1.1, rfl⟩
      · exact q.2.2.2 ▸ ((untagged_made G).spec E _ _ _ _ _ x s.tags l j _ _ wl q.1 q.2.1 q.2.2.1 q').test (false_or _).symm.to_iff
      · simp only [sizes', keyBits, shortCall, Bool.false_eq_true, if_false]; omega
    | sign c ts msg =>
      obtain ⟨a, b, d, rfl, p₀, p₁, p₂⟩ := h₀
      exact exLe (exTagged 5 7 (by decide) (by decide) rfl rfl (((wave_made k H W B F).spec E β π δ Q R J ideal η first u f nW nB nF hk n c ts msg s
        a b d ws hn p₀ p₁.1 p₂ h₁).after rfl)) (by simp only [sizes', shortCall, Bool.false_eq_true, if_false]; omega)
    | fastSign c ts msg x =>
      obtain ⟨a, b, d, y, rfl, p₀, p₁, p₂, p₃⟩ := h₀
      exact exLe (exTagged 5 28 (by decide) (by decide) rfl rfl (((shortOpen_made k H W B F P).spec E β π δ Q R J ideal η first u f nW nB nF hk nP (hP rfl)
        n c ts msg x s a b d y ws hn p₀ p₁.1 p₂ p₃ h₁).after rfl)) (by simp only [sizes', shortCall, Bool.false_eq_true, if_false, if_true]; omega)
    | fastNext c r x =>
      obtain ⟨a, b, y, rfl, p₀, p₁, p₂⟩ := h₀
      exact exLe (exTagged 5 29 (by decide) (by decide) rfl rfl (((shortOn_made k H W B F P).spec E β π δ Q R J ideal η first u f nW nB nF hk nP (hP rfl)
        n c r x s a b y ws hn p₀ p₁ p₂ h₁).after rfl)) (by simp only [sizes', shortCall, Bool.false_eq_true, if_false, if_true]; omega)
    | peek c r =>
      obtain ⟨a, b, rfl, p₀, p₁⟩ := h₀
      exact exLe (exTagged 5 30 (by decide) (by decide) rfl rfl (((peekOn_made k H W B F).spec E β π δ Q R J ideal η first u f nW nB nF hk
        n c r s a b ws hn p₀ p₁ h₁).after rfl)) (by simp only [sizes', shortCall, Bool.false_eq_true, if_false]; omega), by
    have : Sized lookUp 64 := ⟨by decide⟩
    have : Sized (tagLess 5) 64 := ⟨by decide +kernel⟩
    have : Sized (nextBy_made k H W B F lookUp (untagged_made G).code).code (3 * 2 ^ 26 + 3 * H.size + 3 * B.size + 2 ^ 11) :=
      ⟨Sized.out.trans (by have := (untagged_made G).choose_spec.2; have : lookUp.size ≤ 64 := Sized.out; unfold Made.code; omega)⟩
    exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
end MoulinHelped.Counted.Programs
