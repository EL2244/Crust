import MoulinHelped.Counted.Proof.Programs.GameSettle
import MoulinHelped.Counted.Proof.Programs.GameSide
open Cost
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
variable {G : Setup} {Q : Type} {R : Q → Type} {β : ℕ} (k : Kit G) (H W B F : Code)

def Peeks (i : ℕ) (c : Code) : Prop := ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
  Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n (s : State G) p (a b : OnlineRun G) wa wb wp ws, n < 2 ^ 299 → b.own = a.own →
  lateRun β a wa → lateRun β b wb → going β (shortKind β G) b.transcript b.party i p wp → state β n s ws →
  _root_.Cost.Ex E δ J (pair (pair wa wb) (pair wp ws)) (State.peek η a s p) step c (9 * 2 ^ 38 + 142 * π + i * (522 * 2 ^ 38 + 270 * π + 2 ^ 10 * f))
theorem peek_step (next : Code) : Made (2 ^ 21 + H.size + next.size) fun c =>
    ∀ i, (∀ j, i = j + 1 → Peeks k H W B F j next) → Peeks k H W B F i c :=
  ⟨_, fun i ih E β π _ δ Q R J ideal η first u f nW nB nF hk n s p a b wa wb wp ws hn e ha hb h₁ h₂ => by
    have : Has _ a wa := ⟨ha⟩; have : Has _ b wb := ⟨hb⟩; have : Has _ p wp := ⟨h₁⟩; have : Has _ s ws := ⟨h₂⟩
    have ga : Ev E (pair (pair wa wb) (pair wp ws)) a (lateRun β) (.comp .fst .fst) 3 := ⟨_, _, rfl, ha, le_rfl⟩
    have gb : Ev E (pair (pair wa wb) (pair wp ws)) b (lateRun β) (.comp .snd .fst) 3 := ⟨_, _, rfl, hb, le_rfl⟩
    have go : Ev E (pair (pair wa wb) (pair wp ws)) b.own (_root_.Cost.both cnt keep) _ _ := ev b.own
    refine' exLe (exFront (use3 gb (ev p) (ev b.own.2) ((shortAt_made k).spec E β π b _ i _)) (fun _ _ g _ => ?c) (fun _ g => ?d)
      (fun z g wz q hz => ?e) (n₃ := 2 ^ 20 + i * (522 * 2 ^ 38 + 270 * π + 2 ^ 10 * f)) fun z g wz q hz => ?f) ?b
    case c => subst g; exact exPure ev_other
    case d => subst g; exact exPure ev_other
    case e =>
      subst q
      exact exPure ((ev_snd (r := flown b.transcript.task) (x := (z, z.body b.own.2)) hz).place 4 (y := z.step) (r' := step) fun _ ⟨_, _, _, _, e, u⟩ => e ▸ u.2.2.2.1)
    case f =>
      subst q
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := let ⟨_, _, _, _, _, _, _, _, _, _, _, _, q⟩ := h₁; ⟨i - 1, by have := q.1; omega⟩
      have ok : (lateKind β G).ok z := let ⟨_, _, _, _, _, _, _, _, _, _, _, q, _⟩ := h₁; q.1
      rw [State.peek]
      refine' exLe (exBind (hk.lift _ _ _ _ _ (exUse3 (ev s) ga.inRound (ev_snd hz) fun _ _ _ p₀ p₁ p₂ =>
        (serve_made k).spec E β π δ f n s a z _ _ _ hn p₀ p₁ (e ▸ p₂) ok)) fun t => ?h) ?i
      case h =>
        obtain ⟨⟨y', s'⟩, wt, ht⟩ := t
        obtain ⟨⟨o, q, q₀⟩, -⟩ := id ht
        obtain rfl : Answer.get z o = y' := q
        have g₀ : Ev E (pair (pair (pair (pair wa wb) (pair wp ws)) wz) wt) o answer (.comp .fst .snd) 3 := ⟨_, _, rfl, q₀, le_rfl⟩
        exact exUse2 (ga.two gb).inRound.inRound ((going.answer (K := shortKind β G) (ev (PartySteps.ask z g)) g₀).two (ev s))
          fun _ _ ⟨_, _, e₀, p₀, p₃⟩ ⟨_, _, e', p₁, p₂⟩ => e₀ ▸ e' ▸ ih j rfl E β π δ Q R J ideal η first u f nW nB nF hk n s _ a b
            _ _ _ _ hn e p₀ p₃ p₁ p₂
      case i => rw [Nat.add_mul j 1, one_mul]; omega
    case b => omega, by
      have : Sized H H.size := ⟨le_rfl⟩; have : Sized next next.size := ⟨le_rfl⟩
      exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
theorem peeks_made : Made (2 ^ 22 + 1 + 2 * H.size) (Peeks k H W B F 1) :=
  have h₀ := peek_step k H W B F (.num 0); have h₁ := peek_step k H W B F h₀.code
  ⟨h₁.code, h₁.spec 1 fun j e₁ => h₀.spec j fun _ e₃ => by omega, by
    have := h₀.choose_spec.2; have := h₁.choose_spec.2
    simp only [Made.code, Code.size, sizes] at *; omega⟩
variable {k} in
theorem peek_eq (η : Hooks G (Prog Q R)) (c r) (s : State G) : State.answer η (.peek c r) s =
    s.runs[c]?.elim (pure (.other, s)) fun a => (paused s.runs s.fast.waits c).elim (pure (.other, s)) fun y =>
      (·, s) <$> State.peek η a s (y.2.2 r 0) := by
  rw [State.answer, paused]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> rfl
theorem peekOn_made : Made (2 ^ 22 + 2 ^ 20 + 2 * H.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n c r (s : State G) wc wr ws, n + 4 < 2 ^ 299 →
    cnt c wc → common β r wr → state β n s ws →
    _root_.Cost.Ex E δ J (pair (tuple [wc, wr]) ws) (State.answer η (.peek c r) s) (_root_.Cost.both step (state β (n + 4))) g (542 * 2 ^ 38 + 1602 * π + 2 ^ 10 * f) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk n c r s wc wr ws hn h₀ h₁ h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large
    have up : ∀ v c m, Ev E v s (state β n) c m → Ev E v s (state β (n + 4)) c m := fun v c m h => h.as fun _ q => state.mono (n := n) q (by omega)
    have quiet : ∀ v c m, Ev E v s (state β n) c m → _root_.Cost.Ex E δ J v (pure (Step.other, s)) (_root_.Cost.both step (state β (n + 4))) _ _ :=
      fun v c m h => exPure (ev_pair ev_other (up v c m h))
    change _root_.Cost.Ex E δ J (pair (pair wc (pair wr (num 0))) ws) _ _ _ _
    rw [peek_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ (ev s)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (table.get (f := paused s.runs s.fast.waits) ((ev s.fast.waits).as fun _ q => q.2) (ev c)) (quiet _ _ _ (ev s)) fun y wy e' hy => ?x₃
      case x₃ =>
        obtain ⟨g, e₀, rfl⟩ : ∃ g, s.fast.waits.lookup c = some g ∧ (a.transcript, a.party, g) = y := by
          simpa [paused, e, Option.bind_eq_some_iff] using e'
        obtain ⟨z, hz⟩ := hy
        obtain ⟨a₀, q₀, q₁, q₂⟩ := h₃.2.2.2.2.2.2.2.1.1 c (by simp [e₀])
        obtain rfl := Option.some.inj (e.symm.trans q₀)
        let a' : OnlineRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
        refine' exMap (exUse2 ((ev a).two (ev_running (K := lateKind β G) (rH := fun _ => _root_.Cost.both cnt keep) (rK := ready) (x := a') ha.1.1 (by simp [a', q₁]) (ev a.party) (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ =>
          (longer_made G).spec E β _ _ _ _ p₀ p₁ hz.room) (ev a.own) (ev a.log.head?) (evNone.as fun _ q => by simpa [waiting, a', q₁] using q)
          ((ev a.result).as fun _ q => ⟨q.1, by simp [a', q₂]⟩)))
          (((going.reply (ev_snd hz) (ev r) (evEnd.as fun _ q => q ▸ sparse_zero vals_zero)).as fun _ => going.once).two (ev s)) (s := step) ?x₅)
          fun t => ev_pair (ev_snd t.ok) (up _ _ _ (ev s))
        case x₅ =>
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (peeks_made k H W B F).spec E β π δ Q R J ideal η first u f nW nB nF hk n s _ a a' _ _ _ _ (by omega) rfl p₀ p₁ p₂ p₃
    case x₂ => exact billed β π f nB nW G.n L.large.2.1 (by decide +kernel),
  Sized.out.trans (by simp only [sizes]; omega)⟩
end MoulinHelped.Counted.Programs
