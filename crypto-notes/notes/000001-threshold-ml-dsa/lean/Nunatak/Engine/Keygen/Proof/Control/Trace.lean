import Nunatak.Engine.Keygen.Proof.Completes
import Nunatak.Engine.Keygen.Proof.Sound.Frame
/-! # The steps of an honest run, one round after another

If decapsulation gives the encapsulated secret on each link, an honest run on fixed answers is a chain of ten rounds. In each
round every party answers the messages of the round before, no party sends a message to itself or stops, and from round 2 on
all parties hold one name of the run. The chain ends in states that agree on a key. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Control
open Classical Finset Function Common Nunatak.Protocol Honest

variable {G : FieldQ} {κ : Kem} {Yb α : Type}

theorem ok_of_ev {h : (x : PCall G κ) → x.Reply} {p : PProg G κ α} {a : α} (e : ev h p = some a) :
    Sound.Ok (fun x y => y = h x) p a := by
  have key {β : Type} (q : Prog (PCall G κ) PCall.Reply β) (b : β) (e : result h q = some b) :
      Sound.Ev (fun x y => y = h x) q b := by
    induction q with
    | ret c => exact Option.some.inj e
    | draw l k ih => cases e
    | ask x k ih => exact ⟨h x, rfl, ih _ e⟩
  refine key _ _ ?_
  unfold ev at e
  cases e' : result h p.run with
  | none => simp [e'] at e
  | some o => simp only [e', Option.bind_some, id] at e; rw [e]

variable (w : Setup G κ Yb)

/-- Each party answers the messages of `s`, and `s'` holds the new states and messages. -/
def Steps (s s' : Stand G κ) : Prop :=
  ∀ i, ev (w.ans i) ((s.1 i).step (fun _ => none) w.expandA fun j => s.2 j i) = some (s'.2 i, s'.1 i)
/-- Each party has answered `r` rounds and has not stopped, and from the third round on it holds the name of the run. -/
def Fine (r : ℕ) (s : Stand G κ) : Prop :=
  ∀ i, (s.1 i).stage = r ∧ (s.1 i).stopped = false ∧ (3 ≤ r → (s.1 i).sid = w.sid)
/-- From `s`, after `r` rounds, `n` more rounds lead to states that agree on a key. -/
def Leads : ℕ → ℕ → Stand G κ → Prop
  | 0, _, s => Agree w.expandA s.1
  | n + 1, r, s => (∀ i, s.2 i i = none) ∧ ∃ s', Steps w s s' ∧ Fine w (r + 1) s' ∧ Leads n (r + 1) s'

variable {w}
theorem Fine.next {r : ℕ} {s s' : Stand G κ} (h : Fine w r s) (e : Steps w s s') (hs : r = 2 → ∀ i, (s'.1 i).sid = w.sid) :
    Fine w (r + 1) s' := fun i => by
  obtain ⟨⟨-, -, -, h1⟩, h2, h3⟩ := Sound.post_step _ _ _ _ _ _ (ok_of_ev (e i))
  refine ⟨by rw [h2, (h i).1], by rw [h1, (h i).2.1], fun hr => ?_⟩
  by_cases e : r = 2
  · exact hs e i
  · have hr' : 3 ≤ r := by omega
    rw [(h3 (by rw [(h i).1]; exact hr')).1, (h i).2.2 hr']

theorem phase_self {r : ℕ} {s : Stand G κ} (h : w.Phase r s) (i : Party) : s.2 i i = none := by
  simp [h.2, Setup.out, Setup.msg, Setup.body]

theorem phase_of {r : ℕ} {s : Stand G κ}
    (h : ∀ i, Answers w i ((s.1 i).step (fun _ => none) w.expandA fun j => s.2 j i) (w.roles.symm i) r) :
    ∃ s', Steps w s s' ∧ w.Phase r s' := by
  choose st e k using h
  exact ⟨(st, fun i => w.out r (w.roles.symm i)), e, k, rfl⟩

theorem advance {r : ℕ} (h : ∀ i b st, Knows w st b r [] → st.stage = r + 1 →
      Answers w i (st.step (fun _ => none) w.expandA (w.inbox r b)) b (r + 1)) {s : Stand G κ} (hs : w.Phase r s) :
    ∃ s', Steps w s s' ∧ w.Phase (r + 1) s' :=
  phase_of fun i => by rw [hs.2]; exact h i _ _ (hs.1 i).1 (hs.1 i).2

/-- The start of a run. -/
def start (w : Setup G κ Yb) : Stand G κ := (fun i => .init i w.roles (w.fresh i), fun _ _ => none)

theorem fine_start : Fine w 0 (start w) := fun _ => ⟨rfl, rfl, fun h => absurd h (by decide)⟩

/-- If decapsulation gives the encapsulated secret on each link, ten rounds lead from the start to states that agree. -/
theorem leads (hg : w.Good) : Leads w 10 0 (start w) := by
  choose st₀ e₀ me₀ roles₀ stage₀ heard₀ using w.round₀
  have f₀ : Steps w (start w) (st₀, w.first) := e₀
  choose st₁ e₁ me₁ roles₁ stage₁ heard₁ heard₁' using fun i => w.round₁ (me₀ i) (roles₀ i) (heard₀ i)
  have f₁ : Steps w (st₀, w.first) (st₁, w.second) := fun i => by rw [PState.step, stage₀]; exact e₁ i
  obtain ⟨s₂, f₂, p₂⟩ := phase_of (w := w) (r := 2) (s := (st₁, w.second)) fun i => by
    obtain ⟨b, rfl⟩ := w.roles.surjective i
    rw [PState.step, stage₁, Equiv.symm_apply_apply]
    exact w.round₂ hg (me₁ _) (roles₁ _) (heard₁ _) (heard₁' _)
  obtain ⟨s₃, f₃, p₃⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₃) p₂
  obtain ⟨s₄, f₄, p₄⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₄) p₃
  obtain ⟨s₅, f₅, p₅⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₅) p₄
  obtain ⟨s₆, f₆, p₆⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₆) p₅
  obtain ⟨s₇, f₇, p₇⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₇) p₆
  obtain ⟨s₈, f₈, p₈⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₈) p₇
  choose out st₉ e₉ kept using fun i => (p₈.1 i).1.last (i := i)
  have f₉ : Steps w s₈ (st₉, out) := fun i => by rw [PState.step, (p₈.1 i).2, p₈.2]; exact e₉ i
  have g₀ := fine_start.next f₀ (by omega)
  have g₁ := g₀.next f₁ (by omega)
  have g₂ := g₁.next f₂ fun _ i => (p₂.1 i).1.sid
  have g₃ := g₂.next f₃ (by omega)
  have g₄ := g₃.next f₄ (by omega)
  have g₅ := g₄.next f₅ (by omega)
  have g₆ := g₅.next f₆ (by omega)
  have g₇ := g₆.next f₇ (by omega)
  have g₈ := g₇.next f₈ (by omega)
  have g₉ := g₈.next f₉ (by omega)
  exact ⟨fun _ => rfl, _, f₀, g₀, fun _ => if_pos rfl, _, f₁, g₁, fun _ => if_pos rfl, _, f₂, g₂, phase_self p₂, _, f₃, g₃,
    phase_self p₃, _, f₄, g₄, phase_self p₄, _, f₅, g₅, phase_self p₅, _, f₆, g₆, phase_self p₆, _, f₇, g₇,
    phase_self p₇, _, f₈, g₈, phase_self p₈, _, f₉, g₉, Setup.agree fun i => by simpa using kept i⟩

end Nunatak.Engine.Keygen.Control
