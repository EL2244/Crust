-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameLate`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GamePeek
import MoulinHelped.Adaptive.Counted.Proof.Code.GameWave
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Adaptive.Code.Game MoulinHelped.Adaptive.Code.Safe MoulinHelped.Safe
variable {G : Setup} {Q : Type} {R : Q → Type} (k : Kit G) (C : Codes)

def onReply (η : Hooks G (Prog Q R)) (c : ℕ) (r : Broadcast G) (a : OnlineRun G) (s : State G) (y : Response G ⊕ PostCommit G (Option ReadyBatch)) :
    Prog Q R (Response G × State G) :=
  let s := { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
  y.elim (fun x => pure (x, s)) (State.settle η c · s)
/-- Party j stands and has no tag that fits. -/
def unheard [Bad] (a : OnlineRun G) (tags : List (Tag G)) (l : Party G → Vals) (j : Party G) : Prop := j ∉ G.corrupt ∧ (False ∨ untagged a tags l j)
theorem unheard_made (G : Setup) : Made (2 ^ 11) fun g => ∀ E [Fair G] [Bad] (a : OnlineRun G) tags l j wF wt wi wl, flags G.corrupt wF →
    tagsAt a.transcript (tagParts tags a.transcript) wt → cnt a.party wi → a.party ∈ seats a.transcript.task → sparse 0 vals l wl →
    Ev E (pair (pair wF (pair wt wi)) (pair wl (code j))) (unheard a tags l j) (sized 2) g (5 * 2 ^ 30 + 2 ^ 13) :=
  ⟨_, fun E _ _ a tags l j wF wt wi wl h₀ h₁ h₂ e h₃ => by
    have : Has seat j (code j) := ⟨rfl, seat_size j⟩; have : Has _ G.corrupt wF := ⟨h₀⟩
    have : Ev E (pair (pair wF (pair wt wi)) (pair wl (code j))) (j ∈ G.corrupt) (sized 2) _ _ := evFlag (g := ev _) (h := ev j)
    have := evAfter ((untagged_made G).spec E _ _ _ _ _ a tags l j wt wi wl h₁ h₂ e h₃) (v := pair (pair wF (pair wt wi)) (pair wl (code j)))
      (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl
    exact ((ev (¬ j ∈ G.corrupt ∧ untagged a tags l j)).test (by rw [unheard, false_or])).le (by omega), Sized.out.trans (by decide +kernel)⟩
variable {k} in
theorem next_eq [Fair G] [Bad] (η : Hooks G (Prog Q R)) (c r p) (s : State G) : State.answer η (.next c r p) s =
    s.runs[c]?.elim (pure (.quiet, s)) fun a => (takeBy a (unheard a s.tags) r p).elim (pure (.quiet, s)) (onReply η c r a s) := by
  rw [State.answer]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some, show a.take s.tags (fun _ => False) r p = takeBy a (unheard a s.tags) r p from take_eq ..]
    cases takeBy a _ r p <;> rfl
theorem next_made : Made (3 * 2 ^ 26 + 3 * C.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N,
    Hooked β E δ J Y C N → ∀ n c r p s wc wr wp ws, n + 4 < 2 ^ 299 → cnt c wc → common β r wr → priv p wp → state β n s ws →
    Cost.Ex E δ J (pair (tuple [wc, wr, wp]) ws) (State.answer Y.η (.next c r p) s) (Cost.both said (state β (n + 4))) g
      (7000 * 2 ^ 38 + 13100 * π + 2 ^ 11 * N.f + N.B) :=
  ⟨_, fun E β π L δ Q R J _ Y N hk n c r p s wc wr wp ws hn h₀ h₁ h₂ h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has _ p wp := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large
    have quiet : ∀ v c m, Ev E v s (state β n) c m → Cost.Ex E δ J v (pure ((Response.quiet : Response G), s)) (Cost.both said (state β (n + 4))) _ _ :=
      fun v c m h => exPure (ev_pair ev_quiet (h.as fun _ q => state.mono (n := n) q (by omega)))
    rw [tuple3, next_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ (ev s)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (r := fun y w => Cost.either said (going β (lateKind β G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3) y w ∧
          a.transcript.past.length < 44 ∧ a.result.join = none ∧ s.fast.waits.lookup c = none) ((use2 ((state_flags (ev s)).two ((ev_tagsAt (ev s.tags) (ev a.transcript)).two (ev a.party)))
            ((ev a).two ((ev r).two (ev p))) ?x₃).as ?x₄) (quiet _ _ _ (ev s)) fun y wy _ hy => ?x₅
      case x₃ =>
        rintro _ _ ⟨_, _, rfl, q₀, _, _, rfl, q₁, q₂⟩ ⟨_, _, rfl, p₀, _, _, rfl, p₁, p₂⟩
        exact (taking_made k _).spec E β π _ _ _ _ _ _ _ _ _ a (unheard a s.tags) r p _ _ _ _ _ p₀ p₁ p₂ fun l wl j q _ =>
          (unheard_made G).spec E a _ l j _ _ _ wl q₀ q₁ q₂ ha.1.1 q
      case x₄ =>
        have g : (takeBy a (unheard a s.tags) r p).isSome → s.fast.waits.lookup c = none := fun g =>
          h₃.2.2.2.2.2.2.2.busy e (.inl (by cases u : a.wait; exacts [by simp [takeBy, u] at g, rfl]))
        generalize takeBy a (unheard a s.tags) r p = o at g
        cases o; exacts [fun _ q => q.1, fun _ q => ⟨q.1.1, q.1.2, (q.2 rfl).1, (q.2 rfl).2, g rfl⟩]
      case x₅ =>
        refine' exKeep (use3 (s := state β n) (ev s) (ev c) (ev_running (K := lateKind β G) (rH := fun _ => Cost.both cnt keep) (rK := ready) (x := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) ha.1.1 nofun
          (ev a.party) (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ hy.2.1) (ev a.own) (ev a.log.head?) evNone
          ((ev a.result).as fun _ q => ⟨q.1, by simp [hy.2.2.1]⟩))
          fun _ _ _ p₀ p₁ p₂ => (setLate_made k).spec E β π n s c _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩ hy.2.2.2) fun wz hz => ?x₆
        case x₆ =>
          refine' Ex.caseSum (onReply Y.η c r a s) ((ev_snd hy.1).inRound) (fun z => exPure (ev_pair (ev_snd z.ok)
            ((ev_snd hz).inRound.as fun _ q => state.mono (n := n) q (by omega)))) fun z =>
            (exUse2 (ev c) ((ev_snd z.ok).two (ev_snd hz).inRound) ?x₇ (s := Cost.both said (state β (n + 2)))).mono (fun _ _ q => ⟨q.1, state.mono (n := n + 2) q.2 (by omega)⟩) le_rfl
          case x₇ =>
            rintro _ _ p₀ ⟨_, _, rfl, p₁, p₂⟩
            exact (settle_made k C).spec 2 le_rfl E β π δ Q R J Y N hk n _ c _ _ _ _ _ _ _ (by omega) p₀ p₁.twice p₂
              ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, rfl, rfl, rfl, hy.2.2⟩
    case x₂ => simp only [keyBits]; exact billed β π N.f N.B 0 0 L.large.2.1 (by decide +kernel),
  Sized.out.trans (by have : (unheard_made G).code.size ≤ 2 ^ 11 := Sized.out; simp only [sizes, sizes', Codes.size]; omega)⟩
theorem look_made (G : Setup) : Made (2 ^ 8) fun g => ∀ E β [Bad] n (s : State G) w, n < 2 ^ 299 → s.tags.length ≤ n → state β n s w →
    Ev E w (s.tags, s.runs.map (·.log.head?.elim Step.other (·.1.step)), s.stored.map fun y => (y.1, y.2.1)) (watched β n) g (2 ^ 8) :=
  ⟨_, fun E β _ n s w hn e h => by
    have : Has _ s w := ⟨h⟩
    refine (ev_five (ev_logged (ev s.tags) e) ((ev_lates (ev s.runs) h.1.1).cnt (by omega)) (ev_steps (ev s.runs)) (ev_keys (ev s.stored) h.1.2) evEnd
      fun _ _ _ _ _ p₀ p₁ p₂ p₃ _ => ⟨p₀, by rwa [List.length_map], fun i x g => ?_, p₃⟩).le (by omega)
    rw [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at g
    obtain ⟨a, g, rfl⟩ := g
    have := p₂ i; simp only [g] at this; exact this, Sized.out.trans (by decide +kernel)⟩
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
/-- A reply to a run after the commit point, a look or a peek. -/
theorem after_made : Made (2 ^ 28 + 5 * C.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N,
    Hooked β E δ J Y C N → ∀ n (x : OnlineMove G) (z : GameState G) wx ws, n + 4 < 2 ^ 299 → afterCall β x wx →
    ¬ x matches .ora _ → ¬ x matches .sign .. → ¬ (x matches .fastSign .. | .fastNext ..) →
    z.2.tags.length ≤ n → state β n z.2 ws →
    Cost.Ex E δ J (pair wx ws) (State.answer Y.η x z.2) (Cost.both (heard β n z (.online x)) (state β (n + 4))) c
      (7 * 2 ^ 48 + 2 ^ 14 * π + 2 ^ 11 * N.f + N.B) :=
  ⟨Cost.pick (tagLess 5) [.comp (.pair (look_made G).code .id) .snd, .comp (next_made k C).code (.pair (.comp .snd .fst) .snd), .id, .id, .id, .id, .id,
      .comp (peekOn_made k C).code (.pair (.comp .snd .fst) .snd)] 0,
    fun E β π L δ Q R J _ Y N hk n x z wx ws hn h₀ e e' e₁ e'' h₁ => by
    cases x with
    | ora => exact absurd rfl e
    | sign => exact absurd rfl e'
    | look =>
      obtain rfl : wx = _ := h₀
      exact exLe (exTagged 5 5 (by decide) (by decide) rfl rfl ((exPure (ev_pair (r := heard β n z (.online .look))
        ((look_made G).spec E β n z.2 ws (by omega) e'' h₁) (ev_id (h₁.mono (by omega))))).after rfl)) (by omega)
    | next c r p =>
      obtain ⟨a, b, d, rfl, p₀, p₁, p₂⟩ := h₀
      exact exLe (exTagged 5 6 (by decide) (by decide) rfl rfl (((next_made k C).spec E β π δ Q R J Y N hk n c r p z.2 a b d ws hn p₀ p₁ p₂ h₁).after rfl))
        (by omega)
    | fastSign => exact absurd rfl e₁
    | fastNext => exact absurd rfl e₁
    | peek c r =>
      obtain ⟨a, b, rfl, p₀, p₁⟩ := h₀
      exact exLe (exTagged 5 30 (by decide) (by decide) rfl rfl (((peekOn_made k C).spec E β π δ Q R J Y N hk n c r z.2 a b ws hn p₀ p₁ h₁).after rfl))
        (by omega), by
    have : Sized (tagLess 5) 64 := ⟨by decide +kernel⟩
    exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
end MoulinHelped.Adaptive.Code
