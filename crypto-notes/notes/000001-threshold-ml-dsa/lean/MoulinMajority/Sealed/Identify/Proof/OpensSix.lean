import MoulinMajority.Sealed.Proof.CorePhaseB
import MoulinMajority.Proof.Blame.Alike
import MoulinMajority.Proof.Blame.LateBase
import MoulinMajority.Proof.Correct.Phase
/-! # The six messages of an online phase -/
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Hop
open MoulinMajority.Sessions (Phase asked answered word)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Shared.Gauss (Chal)
open Moulin.Engine (nth)
variable {G : Setup} {β : Type} {o : Oracles} {t : Task G} {i : Party G} {a : Phase G} {ts : List ℕ} {msg : Bytes} {X : List (Party G → Vals)}

theorem asked_run (p : PostCommit G β) : Hop.eval o (asked p) = p.run o := by
  induction p with
  | ask x k ih => rw [Sessions.eval_asked, show answered x = x.code by cases x <;> rfl]; exact ih _
  | _ => rfl
theorem offsets_at (r A mu wt) : (Ask.offsets r A mu wt).at o = (Ask.offsets r A mu wt).ans o := by
  have e : fixed o (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) =
      PMF.pure fun τ : Fin 32 => (wt τ).bind (Up.Table.pick o r A mu) := Up.fixed_each_pure o fun τ => by
    cases wt τ with
    | none => rfl
    | some x => exact Up.fixed_steer o _ A _ x
  have h := Hop.fixed_eval o (noDraw_code (.offsets r A mu wt))
  rw [Ask.code, Up.fixed_map, e, PMF.pure_map] at h
  have := congrArg PMF.support h
  simp only [PMF.support_pure, Set.singleton_eq_singleton_iff] at this
  exact this.symm.trans (funext fun τ => by simp only [Ask.ans, dite_eq_ite])
/-- A reply that passes leads to the next message. -/
theorem Said.next {e k s y} (h : Said (phaseAt o t a ts msg (e :: X))) (w : (phaseAt o t a ts msg X).2.wait = some k) {L}
    (hl : (phaseAt o t a ts msg X).2.log = (s, y) :: L) (own : (phaseAt o t a ts msg X).2.own = a.own) :
    (s.lists → readIn s e (phaseAt o t a ts msg X).2.party = y.entry (phaseAt o t a ts msg X).2.party) ∧
    ∃ s' k', (k (formed s e).1 (readIn s e)).run o = .send s' k' ∧ (phaseAt o t a ts msg (e :: X)).2.wait = some k' ∧
      (phaseAt o t a ts msg (e :: X)).2.log = (s', s'.body a.own) :: (s, y) :: L ∧ (phaseAt o t a ts msg (e :: X)).2.own = a.own ∧
      (phaseAt o t a ts msg (e :: X)).1.1 = .sent (s'.body a.own) := by
  have hd : (phaseAt o t a ts msg X).2.log.head? = some (s, y) := by rw [hl]; rfl
  obtain ⟨b, hb⟩ := h
  rw [phase_cons w hd] at hb ⊢
  by_cases c : s.lists ∧ readIn s e (phaseAt o t a ts msg X).2.party ≠ y.entry (phaseAt o t a ts msg X).2.party
  · rw [if_pos c] at hb; cases hb
  rw [if_neg c] at hb ⊢
  refine ⟨fun l => by_contra fun n => c ⟨l, n⟩, ?_⟩
  rw [asked_run] at hb ⊢
  generalize PartySteps.run o _ = q at hb ⊢
  cases q with
  | send s' k' => exact ⟨s', k', rfl, rfl, by rw [← own, ← hl]; rfl, own, by rw [← own]; rfl⟩
  | _ => cases hb
theorem fit_some {u : Task G} {l : Party G → Vals} {k : (ℕ → Vals) → PostCommit G Unit} {s k'}
    (h : PartySteps.run o ((fun _ => none) <$> (fit G.point u.parties u.f l).elim .fail k : PostCommit G (Option ReadyBatch)) = .send s k') :
    ∃ c, fit G.point u.parties u.f l = some c ∧ PartySteps.run o ((fun _ => none) <$> k c : PostCommit G (Option ReadyBatch)) = .send s k' := by
  cases e : fit G.point u.parties u.f l with
  | none => rw [e] at h; cases h
  | some c => rw [e] at h; exact ⟨c, rfl, h⟩
/-- What party i sent in a phase that took five replies, with the polynomials through the lists that it read. -/
structure Six (o : Oracles) (u : Task G) (i : Party G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) (own : OutputShares) (e₂ e₃ e₅ : Party G → Vals)
    (b₂ b₃ b₅ : Message G) (L : List (Outgoing G OutputShares × Message G)) (c₂ c₃ c₅ : ℕ → Vals) (gv : ℕ → Option Moulin.Fp) : Prop where
  (fit₂ : fit G.point u.parties u.f e₂ = some c₂) (fit₃ : fit G.point u.parties u.f e₃ = some c₃) (fit₅ : fit G.point u.parties u.f e₅ = some c₅)
  two : b₂ = (spreadFlight u (0, 1536 * ts.length) (signW pool.A ts) .other).body own
  three : b₃.entry = fun _ => cat (blocks u (0, 1536 * ts.length)) (c₂ 0) 0
  rest : let pick := (Ask.offsets u.row pool.A (Up.Table.mu o (pool.key.pk pool.A) msg) (tildes pool ts (restOf u (0, 1536 * ts.length) c₃).1)).ans o
    let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
    (b₅.entry = fun _ => accPoints u live gv own) ∧ e₅ i = accPoints u live gv own ∧
    ∃ y₁ s₂ y₃ y₄ s₅ s₆, s₂.step = .w pool.A (pool.on ts) ∧ L = [(s₆, { toCoordinator := ofQ (byAttempt (live.filter fun τ => (c₅ 0 (live.idxOf τ)).1 = 1) 1280
      fun τ => nth (signZ c own τ)) }), (s₅, b₅), y₄, y₃, (s₂, b₂), y₁]
theorem six (ld : Loaded t i a) {pool} (hp : a.result = some (some pool)) {e₁ e₂ e₃ e₄ e₅} (h : Said (phaseAt o t a ts msg [e₅, e₄, e₃, e₂, e₁])) :
    ∃ b₂ b₃ b₅ c₂ c₃ c₅ gv, (phaseAt o t a ts msg [e₁]).1.1 = .sent b₂ ∧ (phaseAt o t a ts msg [e₂, e₁]).1.1 = .sent b₃ ∧
      (phaseAt o t a ts msg [e₄, e₃, e₂, e₁]).1.1 = .sent b₅ ∧
      Six o a.transcript.task i pool ts msg a.own e₂ e₃ e₅ b₂ b₃ b₅ (phaseAt o t a ts msg [e₅, e₄, e₃, e₂, e₁]).2.log c₂ c₃ c₅ gv := by
  have h₄ := h.tail ld; have h₃ := h₄.tail ld; have h₂ := h₃.tail ld; have h₁ := h₂.tail ld
  have hi : i ∈ a.transcript.task.parties := by rw [ld.2.1, Task.after_old]; exact ld.2.2.2.2.1
  have pi : a.party = i := ld.1
  set u := a.transcript.task with hu
  set n : ℕ × ℕ := (0, 1536 * ts.length)
  set mu := Up.Table.mu o (pool.key.pk pool.A) msg
  have z : (phaseAt o t a ts msg []).2 = ⟨i, ⟨u, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [({ echo := u.parties }, {})],
      some fun _ _ => (fun _ => none) <$> (openBatched u i n (signW pool.A ts) 0 (.w pool.A (pool.on ts)) >>= signGv u i pool ts mu), none⟩ := by
    rw [phaseAt, eval_goOn, hp, asked_run, pi]; rfl
  obtain ⟨-, s₂, k₂, r₂, w₁, l₁, o₁, m₁⟩ := h₁.next (by rw [z]) (by rw [z]) (by rw [z])
  rw [spread_bind] at r₂
  cases r₂
  obtain ⟨-, s₃, k₃, r₃, w₂, l₂, o₂, m₂⟩ := h₂.next w₁ l₁ o₁
  obtain ⟨c₂, f₂, r₃⟩ := fit_some r₃
  cases r₃
  obtain ⟨-, s₄, k₄, r₄, w₃, l₃, o₃, -⟩ := h₃.next w₂ l₂ o₂
  obtain ⟨c₃, f₃, r₄⟩ := fit_some r₄
  have gv (z : Vals × Vals) : PartySteps.run o ((fun _ => none) <$> signGv u i pool ts mu z : PostCommit G (Option ReadyBatch)) =
      let pick := (Ask.offsets u.row pool.A mu (tildes pool ts z.1)).ans o
      let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
      PartySteps.run o ((fun _ => none) <$> (require (live ≠ []) >>= fun _ => openChecked u i (gvPoints u pool.maskedKey c live) (.testValue c) >>= signAcc u i c live)) := by
    rw [← offsets_at]; rfl
  rw [gv] at r₄
  dsimp only at r₄
  rw [st_require_bind] at r₄
  split_ifs at r₄
  swap; · cases r₄
  rw [opened_bind] at r₄
  cases r₄
  obtain ⟨-, s₅, k₅, r₅, w₄, l₄, o₄, m₄⟩ := h₄.next w₃ l₃ o₃
  obtain ⟨c₄, -, r₅⟩ := fit_some r₅
  rw [signAcc, opened_bind] at r₅
  cases r₅
  obtain ⟨own, s₆, k₆, r₆, -, l₅, -, -⟩ := h.next w₄ l₄ o₄
  obtain ⟨c₅, f₅, r₆⟩ := fit_some r₆
  rw [signEnd, st_require_bind] at r₆
  split_ifs at r₆
  swap; · cases r₆
  cases r₆
  have li (x st e) : readIn (listFlight u i x st) e = e := by simp [readIn, formed, listFlight, hi]
  rw [li] at f₃ f₅ own
  rw [(phase_form ld _).1] at own
  exact ⟨_, _, _, c₂, c₃, c₅, _, m₁, m₂, m₄, f₂, f₃, f₅, rfl, funext fun _ => if_pos hi, funext fun _ => if_pos hi,
    (own (decide_eq_true hi)).trans (if_pos hi), _, _, _, _, _, _, rfl, l₅⟩
end MoulinMajority.Sealed.Core
