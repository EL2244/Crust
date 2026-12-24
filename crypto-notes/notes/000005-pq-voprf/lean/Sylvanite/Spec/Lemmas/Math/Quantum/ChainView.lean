import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
import Sylvanite.Spec.Math.Nizk.RomSound
/-!
Transcript chains `LChain` through a hash table, with length, monotonicity, prefix and uniqueness facts; the predicate
`BadAt` and a bound on its probability.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy Quantum
variable {St Wit Coins Msg Part Leaf X D Lk : Type}

/-- A transcript in the table, with all its challenges and matching links. -/
inductive LChain (H : HTab St (Lk × Msg) Leaf D) (S : XQ D → Option (X × Lk)) (st : St) (rt : D) :
    List Msg → List X → D → Prop
  | base {h₀ h₁} : H (.init st) = some h₀ → H (.root h₀ rt) = some h₁ → LChain H S st rt [] [] h₁
  | step {ms xs h m x k h'} : LChain H S st rt ms xs h → S (.chal xs.length h) = some (x, k) →
      H (.absorb xs.length h (k, m)) = some h' → LChain H S st rt (ms ++ [m]) (xs ++ [x]) h'

namespace LChain
variable {H H' : HTab St (Lk × Msg) Leaf D} {S S' : XQ D → Option (X × Lk)} {st st' : St}
  {rt rt' h : D} {ms ms' : List Msg} {xs xs' : List X}

theorem length_eq (c : LChain H S st rt ms xs h) : ms.length = xs.length := by
  induction c <;> simp_all

theorem root (c : LChain H S st rt ms xs h) : ∃ h₀ h₁, H (.root h₀ rt) = some h₁ := by
  induction c with
  | base _ h2 => exact ⟨_, _, h2⟩
  | step _ _ _ ih => exact ih

theorem mono (c : LChain H S st rt ms xs h) (hH : ∀ q d, H q = some d → H' q = some d)
    (hS : ∀ q d, S q = some d → S' q = some d) : LChain H' S' st rt ms xs h := by
  induction c with
  | base h1 h2 => exact .base (hH _ _ h1) (hH _ _ h2)
  | step _ h1 h2 ih => exact .step ih (hS _ _ h1) (hH _ _ h2)

theorem unique (hi : H.Inj) (c : LChain H S st rt ms xs h) (c' : LChain H S st' rt' ms' xs' h) :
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
    | step _ _ h2' => cases hi _ _ _ h2 h2'
  | step c h1 h2 ih =>
    cases c' with
    | base _ h2' => cases hi _ _ _ h2 h2'
    | step c' h1' h2' =>
      have := hi _ _ _ h2 h2'
      injection this with e1 e2 e3
      subst e2
      obtain ⟨a, b, c, d⟩ := ih c'
      subst d
      rw [h1] at h1'
      cases h1'
      cases e3
      exact ⟨a, b, by rw [c], rfl⟩

theorem take (c : LChain H S st rt ms xs h) {i x} (hx : xs[i]? = some x) :
    ∃ h' k, LChain H S st rt (ms.take i) (xs.take i) h' ∧
      S (.chal (xs.take i).length h') = some (x, k) := by
  induction c with
  | base => simp at hx
  | @step ms xs h m y k h' c h1 h2 ih =>
    have hl := c.length_eq
    rcases lt_trichotomy i xs.length with hlt | rfl | hgt
    · rw [List.getElem?_append_left hlt] at hx
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      exact ih hx
    · rw [List.take_left' hl, List.take_left' rfl]
      obtain rfl : y = x := by simpa using hx
      exact ⟨h, k, c, h1⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hx
      cases hx

theorem grows {d : D} (G : Grows H H' d) (c : LChain H' S st rt ms xs h) (hh : h ≠ d) :
    LChain H S st rt ms xs h := by
  induction c with
  | base h1 h2 =>
    have := G.unused _ _ h2
    simp only [HQ.refs, List.mem_cons, not_or] at this
    exact .base (G.new _ _ h1 fun e => this.1 e.symm) (G.new _ _ h2 hh)
  | step _ h1 h2 ih =>
    have := G.unused _ _ h2
    simp only [HQ.refs, List.mem_cons, not_or] at this
    exact .step (ih fun e => this.1 e.symm) h1 (G.new _ _ h2 hh)

theorem root_ne {d : D} (G : Grows H H' d) (c : LChain H' S st rt ms xs h) : rt ≠ d := by
  obtain ⟨_, _, e⟩ := c.root
  have := G.unused _ _ e
  simp only [HQ.refs, List.mem_cons, not_or] at this
  exact fun e => this.2.1 e.symm

/-- A new stream entry whose link is absorbed nowhere lies inside no chain. -/
theorem fresh {c₀ : XQ D} {k₀ : Lk} (hS : ∀ q o, S' q = some o → S q = some o ∨ (q = c₀ ∧ o.2 = k₀))
    (hk : ∀ i h m, H (.absorb i h (k₀, m)) = none) (c : LChain H S' st rt ms xs h) :
    LChain H S st rt ms xs h := by
  induction c with
  | base h1 h2 => exact .base h1 h2
  | step _ h1 h2 ih =>
    rcases hS _ _ h1 with e | ⟨-, e⟩
    · exact .step ih e h2
    · simp only at e; subst e; rw [hk] at h2; cases h2

end LChain

variable [Fintype X] [Nonempty X] {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop}
  {ε : ℕ → ℝ≥0∞} {a : ℕ}

/-- The stream value `x` at `c` is bad for a chain of a statement in `A` that leads to `c`. -/
def BadAt (r : Rbr P Rel ε a) (A : St → Prop) (H : HTab St (Lk × Msg) Leaf D)
    (S : XQ D → Option (X × Lk)) : XQ D → X → Prop
  | .chal i h, x => ∃ st rt ms xs, A st ∧ LChain H S st rt ms xs h ∧ xs.length = i ∧ i < P.n ∧
      r.bad st (committedIn H P.logN rt) ms xs x
  | .query h _, x => ∃ st rt ms xs, A st ∧ LChain H S st rt ms xs h ∧ xs.length = P.n ∧
      (P.agree st (committedIn H P.logN rt) ms xs).card ≤ a ∧ P.grind x = true ∧
      ∃ T, P.pos x = some T ∧ ∀ i ∈ T, i ∈ P.agree st (committedIn H P.logN rt) ms xs

variable {r : Rbr P Rel ε a} {A : St → Prop}

theorem BadAt.imp {H H' : HTab St (Lk × Msg) Leaf D} {S S' : XQ D → Option (X × Lk)} {c x}
    (b : BadAt r A H S c x)
    (h : ∀ st rt ms xs, LChain H S st rt ms xs (match c with | .chal _ h => h | .query h _ => h) →
      LChain H' S' st rt ms xs (match c with | .chal _ h => h | .query h _ => h) ∧
      committedIn H' P.logN rt = committedIn H P.logN rt) : BadAt r A H' S' c x := by
  cases c with
  | chal i h₀ =>
    obtain ⟨st, rt, ms, xs, h1, h2, h3⟩ := b
    obtain ⟨e1, e2⟩ := h _ _ _ _ h2
    exact ⟨st, rt, ms, xs, h1, e1, e2 ▸ h3⟩
  | query h₀ s =>
    obtain ⟨st, rt, ms, xs, h1, h2, h3⟩ := b
    obtain ⟨e1, e2⟩ := h _ _ _ _ h2
    exact ⟨st, rt, ms, xs, h1, e1, e2 ▸ h3⟩

theorem badAt_le {l g : ℕ} {εm} (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    {H : HTab St (Lk × Msg) Leaf D} (hi : H.Inj) (S : XQ D → Option (X × Lk)) (c) :
    Pr (U X) (BadAt r A H S c) ≤ εm := by
  by_cases hex : ∃ x, BadAt r A H S c x
  · cases c with
    | chal i h =>
      obtain ⟨_, st, rt, ms, xs, -, c, rfl, hn, -⟩ := hex
      refine le_trans (Pr_mono _ fun x _ hw => ?_)
        ((r.round st (committedIn H P.logN rt) ms xs c.length_eq hn).trans (hε _ hn))
      obtain ⟨_, _, _, _, -, c', -, -, hw⟩ := hw
      obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique hi c'
      exact hw
    | query h s =>
      obtain ⟨_, st, rt, ms, xs, -, c, -, ha, -⟩ := hex
      refine le_trans (Pr_mono _ fun x _ hw => ?_) ((hp.query_le ha).trans hq)
      obtain ⟨_, _, _, _, -, c', -, -, hw⟩ := hw
      obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique hi c'
      exact hw
  · exact (Pr_mono _ fun x _ hw => hex ⟨x, hw⟩).trans (by rw [Pr_false]; simp)

end Sylvanite.Nizk
