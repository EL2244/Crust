import MoulinMajority.Counted.Proof.Programs.GameWave
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Counted.Programs.Game MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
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
           (4492 * 2 ^ 38 + 8107 * π + 2 ^ 11 * f + nB + nU + 256 * nT) :=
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
      refine' exSome (r := fun y w => either said (going β (lateKind β G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3) y w ∧
          a.transcript.past.length < 44 ∧ a.result.join = none) ((use2 gs ((ev a).two ((ev r).two (ev p))) ?x₃).as ?x₄) (quiet _ _ _ (ev s)) fun y wy _ hy => ?x₅
      case x₃ =>
        rintro _ _ q ⟨_, _, rfl, p₀, _, _, rfl, p₁, p₂⟩
        exact (taking_made k T).spec E β π _ _ _ _ _ _ _ _ _ a (more a) r p _ nT _ _ _ p₀ p₁ p₂ fun l wl j => hT a _ l wl j q
      case x₄ =>
        generalize takeBy a (more a) r p = o
        cases o; exacts [fun _ q => q.1, fun _ q => ⟨q.1.1, q.1.2, q.2 rfl⟩]
      case x₅ =>
        refine' exKeep (use3 (s := state β n) (ev s) (ev c) (ev_running (K := lateKind β G) (rH := fun _ => Cost.both cnt keep) (rK := ready) (x := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) ha.1.1 nofun
          (ev a.party) (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ hy.2.1) (ev a.own) (ev a.log.head?) evNone
          ((ev a.result).as fun _ q => ⟨q.1, by simp [hy.2.2]⟩))
          fun _ _ _ p₀ p₁ p₂ => (setLate_made k).spec E β π n s c _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩) fun wz hz => ?x₆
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
theorem after_made : Made (2 ^ 29 + 6 * H.size + 6 * B.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n (x : OnlineMove G) s wx ws, n + 4 < 2 ^ 299 → afterCall β x wx →
    ¬ x matches .ora _ → state β n s ws →
    Cost.Ex E δ J (pair wx ws) (State.answer η x s) (Cost.both (afterReply x) (state β (if x matches .look then n else n + 4))) c
           (if x matches .look then 2 ^ 13 - 2 ^ 10 else 4579 * 2 ^ 38 + 8283 * π + 2 ^ 11 * f + nB) :=
  ⟨Cost.pick (.comp .fst .fst) [.id, .id, .id, .id, .id, .comp (.pair (look_made G).code .id) .snd,
      .comp (nextBy_made k H W B F lookUp (untagged_made G).code).code (.pair (.comp .snd .fst) .snd),
      .comp (wave_made k H W B F).code (.pair (.comp .snd .fst) .snd)] 0,
    fun E β π L δ Q R J ideal η first u f nW nB nF hk n x s wx ws hn h₀ e h₁ => by
    have := L.large
    cases x with
    | ora => exact absurd rfl e
    | look =>
      obtain rfl : wx = _ := h₀
      exact exLe (Ex.pick (k := 5) (m := 3) rfl rfl ((exPure (ev_pair (r := afterReply .look)
        (((look_made G).spec E β n s ws (by omega) h₁).as fun _ => id) (ev_id h₁))).after rfl)) (by simp only [sizes', if_true]; omega)
    | next c r p =>
      obtain ⟨a, b, d, rfl, p₀, p₁, p₂⟩ := h₀
      rw [next_eq]
      refine exLe (Ex.pick (k := 6) (m := 3) rfl rfl (((nextBy_made k H W B F _ _).spec E β π δ Q R J ideal η first u f nW nB nF hk n _ c r p s
        a b d ws (fun x _ u => tagsAt x.transcript (tagParts s.tags x.transcript) u.fst ∧ cnt x.party u.snd ∧ x.party ∈ seats x.transcript.task ∧ u = pair u.fst u.snd)
        (2 * keyBits β + 32) (5 * 2 ^ 30 + 2 ^ 12) hn p₀ p₁ p₂ h₁ (fun x wx hx => ?_) fun x u l wl j q q' _ => ?_).after rfl)) ?_
      · have : Has _ x wx := ⟨hx⟩; have : Has _ s ws := ⟨h₁⟩
        refine (((ev_tagsAt (ev s.tags) (ev x.transcript)).two (ev x.party)).as ?_).le (by omega)
        rintro _ ⟨_, _, rfl, q, q'⟩; exact ⟨q, q', hx.1.1, rfl⟩
      · exact q.2.2.2 ▸ ((untagged_made G).spec E _ _ _ _ _ x s.tags l j _ _ wl q.1 q.2.1 q.2.2.1 q').test (false_or _).symm.to_iff
      · simp only [sizes', keyBits, Bool.false_eq_true, if_false]; omega
    | sign c ts msg =>
      obtain ⟨a, b, d, rfl, p₀, p₁, p₂⟩ := h₀
      exact exLe (Ex.pick (k := 7) (m := 3) rfl rfl (((wave_made k H W B F).spec E β π δ Q R J ideal η first u f nW nB nF hk n c ts msg s
        a b d ws hn p₀ p₁.1 p₂ h₁).after rfl)) (by simp only [sizes', Bool.false_eq_true, if_false]; omega), by
    have : Sized lookUp 64 := ⟨by decide⟩
    have : Sized (nextBy_made k H W B F lookUp (untagged_made G).code).code (3 * 2 ^ 26 + 3 * H.size + 3 * B.size + 2 ^ 11) :=
      ⟨Sized.out.trans (by have := (untagged_made G).choose_spec.2; have : lookUp.size ≤ 64 := Sized.out; unfold Made.code; omega)⟩
    exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
end MoulinMajority.Counted.Programs
