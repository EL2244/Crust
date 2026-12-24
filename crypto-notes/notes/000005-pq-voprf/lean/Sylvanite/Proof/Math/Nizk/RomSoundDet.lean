import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.Merkle
import Sylvanite.Spec.Lemmas.Math.Nizk.RomSoundDet
import Sylvanite.Spec.Lemmas.Eqns.Math.Nizk.RomSoundDet
/-!
What a partial table of hash values determines: the unique transcripts that lead to a chain value, which a replay
extends and which a grown table has already unless they end at the new digest.
-/
namespace Sylvanite.Nizk
variable {St Wit Coins Msg Part Leaf X D : Type}

/-- The number of rounds absorbed in a chain value that this input produces. -/
def HQ.depth : HQ St Msg Leaf D → ℕ
  | .absorb i _ _ => i + 1
  | _ => 0

/-- The table leads from the statement, the root and the messages to the chain value `h`, and
`xs` are the challenges that `xf` assigns on the way. -/
inductive Chain (H : HTab St Msg Leaf D) (xf : ℕ → D → X) (st : St) (rt : D) :
    List Msg → List X → D → Prop
  | base {h₀ h₁} : H (.init st) = some h₀ → H (.root h₀ rt) = some h₁ → Chain H xf st rt [] [] h₁
  | step {ms xs h m h'} : Chain H xf st rt ms xs h → H (.absorb xs.length h m) = some h' →
      Chain H xf st rt (ms ++ [m]) (xs ++ [xf xs.length h]) h'

namespace Chain
variable {H H' : HTab St Msg Leaf D} {xf xf' : ℕ → D → X} {st st' : St} {rt rt' h : D}
  {ms ms' : List Msg} {xs xs' : List X}

theorem length_eq (c : Chain H xf st rt ms xs h) : ms.length = xs.length := by
  induction c <;> simp_all

theorem last (c : Chain H xf st rt ms xs h) : ∃ q, H q = some h ∧ q.depth = xs.length := by
  cases c with
  | base _ h2 => exact ⟨_, h2, rfl⟩
  | step _ h2 => exact ⟨_, h2, by simp [HQ.depth]⟩

theorem root (c : Chain H xf st rt ms xs h) : ∃ h₀ h₁, H (.root h₀ rt) = some h₁ := by
  induction c with
  | base _ h2 => exact ⟨_, _, h2⟩
  | step _ _ ih => exact ih

theorem congr (c : Chain H xf st rt ms xs h) (e : ∀ i < xs.length, xf i = xf' i) :
    Chain H xf' st rt ms xs h := by
  induction c with
  | base h1 h2 => exact .base h1 h2
  | step _ h2 ih =>
    rw [e _ (by simp)]
    exact .step (ih fun i hi => e i (by simp; omega)) h2

theorem unique (hi : H.Inj) (c : Chain H xf st rt ms xs h) (c' : Chain H xf st' rt' ms' xs' h) :
    st = st' ∧ rt = rt' ∧ ms = ms' ∧ xs = xs' := by
  induction c generalizing ms' xs' with
  | base h1 h2 =>
    cases c' with
    | base h1' h2' =>
      have := hi _ _ _ h2 h2'
      injection this with e1 e2
      subst e1
      have := hi _ _ _ h1 h1'
      injection this with e3
      exact ⟨e3, e2, rfl, rfl⟩
    | step _ h2' => cases hi _ _ _ h2 h2'
  | step c h2 ih =>
    cases c' with
    | base _ h2' => cases hi _ _ _ h2 h2'
    | step c' h2' =>
      have := hi _ _ _ h2 h2'
      injection this with e1 e2 e3
      subst e2 e3
      obtain ⟨a, b, c, d⟩ := ih c'
      exact ⟨a, b, by rw [c], by rw [d]⟩

theorem take (c : Chain H xf st rt ms xs h) {i x} (hx : xs[i]? = some x) :
    ∃ h', Chain H xf st rt (ms.take i) (xs.take i) h' ∧ x = xf i h' := by
  induction c with
  | base => simp at hx
  | @step ms xs h m h' c h2 ih =>
    have hl := c.length_eq
    rcases lt_trichotomy i xs.length with hlt | rfl | hgt
    · rw [List.getElem?_append_left hlt] at hx
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      exact ih hx
    · refine ⟨h, ?_, by simpa using hx.symm⟩
      rw [List.take_left' hl, List.take_left' rfl]
      exact c
    · rw [List.getElem?_eq_none (by simp; omega)] at hx
      cases hx

end Chain

namespace Grows
variable {H H' : HTab St Msg Leaf D} {d : D} (G : Grows H H' d)
include G

theorem root_ne {xf : ℕ → D → X} {st rt ms xs h} (c : Chain H' xf st rt ms xs h) : rt ≠ d := by
  obtain ⟨_, _, e⟩ := c.root
  have := G.unused _ _ e
  simp only [HQ.refs, List.mem_cons, not_or] at this
  exact fun e => this.2.1 e.symm

theorem chain {xf : ℕ → D → X} {st rt ms xs h} (c : Chain H' xf st rt ms xs h) (hh : h ≠ d) :
    Chain H xf st rt ms xs h := by
  induction c with
  | base h1 h2 =>
    have := G.unused _ _ h2
    simp only [HQ.refs, List.mem_cons, not_or] at this
    exact .base (G.new _ _ h1 fun e => this.1 e.symm) (G.new _ _ h2 hh)
  | step _ h2 ih =>
    have := G.unused _ _ h2
    simp only [HQ.refs, List.mem_cons, not_or] at this
    exact .step (ih fun e => this.1 e.symm) (G.new _ _ h2 hh)

end Grows

/-- A replay on partial tables extends a chain. -/
theorem replay_chain {H : HTab St Msg Leaf D} {Xt : XQ D → Option X} {xf : ℕ → D → X} {n : ℕ}
    (hx : ∀ i < n, ∀ h x, Xt (.chal i h) = some x → xf i h = x) {st : St} {rt : D}
    {ms ms₀ : List Msg} {xs xs' : List X} {h h' : D} (c : Chain H xf st rt ms₀ xs h)
    (hn : xs.length + ms.length ≤ n)
    (e : Iop.replay (m := Option) ⟨H, Xt⟩ h xs ms = some (h', xs')) :
    Chain H xf st rt (ms₀ ++ ms) xs' h' := by
  induction ms generalizing ms₀ xs h with
  | nil =>
    simp only [Iop.replay, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simpa using c
  | cons m ms ih =>
    simp only [Iop.replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, e1, h2, e2, e3⟩ := e
    simp only [List.length_cons] at hn
    have := hx _ (by omega) _ _ e1
    subst this
    have := ih (c.step e2) (by simp; omega) e3
    simpa using this

end Sylvanite.Nizk
