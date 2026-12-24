import ExactSeeds.Proof.GuessPlan
/-! # One step of a simulated run: what it changes, and what it reads of one attempt -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Online
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain law_bind law_map law_pure law_ret law_draw)
open scoped BigOperators ENNReal

theorem mem_law_bind {α β : Type} {p : Plain α} {f : α → Plain β} {r : β} :
    r ∈ (law (p >>= f)).support ↔ ∃ a ∈ (law p).support, r ∈ (law (f a)).support := by
  rw [law_bind, PMF.mem_support_bind_iff]
theorem mem_law_pure {α : Type} {a r : α} : r ∈ (law (pure a : Plain α)).support ↔ r = a := by
  rw [law_pure, PMF.mem_support_pure_iff]

theorem modify_set_ne {α : Type} (l : List α) {a τ : ℕ} (h : a ≠ τ) (f : α → α) (r : α) :
    (l.modify τ f).set a r = (l.set a r).modify τ f := List.ext_getElem? fun i => by
  simp only [List.getElem?_modify, List.getElem?_set, List.length_modify]
  split_ifs <;> simp_all
theorem modify_set_self {α : Type} (l : List α) (τ : ℕ) (f : α → α) (r : α) :
    (l.modify τ f).set τ (f r) = (l.set τ r).modify τ f := List.ext_getElem? fun i => by
  simp only [List.getElem?_modify, List.getElem?_set, List.length_modify]
  split_ifs <;> simp_all
theorem modify_append {α : Type} (l l' : List α) {τ : ℕ} (h : τ < l.length) (f : α → α) :
    l.modify τ f ++ l' = (l ++ l').modify τ f := List.ext_getElem? fun i => by
  simp only [List.getElem?_modify, List.getElem?_append, List.length_modify]
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega
  · simp

/-- The state with the plan `p` in place of that of attempt `τ`. -/
def swap (τ : ℕ) (p : Plan) (st : State Plan) : State Plan :=
  ⟨st.attempts.modify τ fun r => { r with hidden := p }, st.log⟩
theorem swap_at {τ : ℕ} {st : State Plan} {p0 : Plan} {g : Stage} {m : Bytes} (h : st.attempts[τ]? = some ⟨p0, g, m⟩)
    (p : Plan) : (swap τ p st).attempts[τ]? = some ⟨p, g, m⟩ := by
  simp [swap, h]
theorem swap_ne {τ i : ℕ} (h : i ≠ τ) (p : Plan) (st : State Plan) : (swap τ p st).attempts[i]? = st.attempts[i]? := by
  simp [swap, h.symm]
theorem swap_put_ne {τ i : ℕ} (h : i ≠ τ) (p : Plan) (st : State Plan) (r : Rec Plan) (more : Log) :
    (swap τ p st).put i r more = swap τ p (st.put i r more) := by
  simp only [swap, State.put, modify_set_ne _ h]
theorem swap_put (τ : ℕ) (p p0 : Plan) (st : State Plan) (g : Stage) (m : Bytes) (more : Log) :
    (swap τ p st).put τ ⟨p, g, m⟩ more = swap τ p (st.put τ ⟨p0, g, m⟩ more) := by
  simp only [swap, State.put, ← modify_set_self]
theorem put_swap (τ : ℕ) (p p0 : Plan) (st : State Plan) (g : Stage) (m : Bytes) (more : Log) :
    st.put τ ⟨p, g, m⟩ more = swap τ p (st.put τ ⟨p0, g, m⟩ more) := by
  simp only [swap, State.put, ← modify_set_self]
  refine congrArg (State.mk · _) (List.ext_getElem? fun i => ?_)
  simp only [List.getElem?_modify, List.getElem?_set, List.length_modify]
  split_ifs <;> simp_all
theorem put_at {τ : ℕ} {st : State Plan} {r : Rec Plan} (h : st.attempts[τ]? = some r) (r' : Rec Plan) (more : Log) :
    (st.put τ r' more).attempts[τ]? = some r' := List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1

/-- The low part has opened, or the attempt is closed. -/
def GuessLate : Stage → Prop
  | .opened _ | .closed => True
  | _ => False
/-- The changes that one step can make. -/
inductive Moves (st : State Plan) : Ask → State Plan → Prop
  | same (x) : Moves st x st
  | fresh : Moves st (.attempt none) ⟨st.attempts ++ [⟨.blank, .ready, []⟩], st.log⟩
  | carry (i r) (h : st.attempts[i]? = some r) :
      Moves st (.attempt (some i)) ⟨st.attempts.set i { r with stage := .closed } ++ [⟨.blank, .ready, []⟩], st.log⟩
  | next (x i p g g' m more) (h : st.attempts[i]? = some ⟨p, g, m⟩) (hg : g' ≠ .ready) (hl : GuessLate g → GuessLate g') :
      Moves st x (st.put i ⟨p, g', m⟩ more)
  | top (i p m p' msg) (h : st.attempts[i]? = some ⟨p, .ready, m⟩) :
      Moves st (.top i msg) (st.put i ⟨p', .topped, msg⟩ [(msg, none)])

variable (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (signer : Bytes → Plain (Option Sig))
/-- The host of a simulated run. -/
abbrev simHost := host (Q₀ := Empty) (R₀ := fun _ => Unit) S (fun y => call y) (simulated (fixedHash H) S L a t signer)

theorem moves (x : Ask) (st : State Plan) :
    ∀ o ∈ (law (simHost H S L a t signer (.inr x) st)).support, Moves st x o.2 := by
  intro o ho
  rcases x with (_ | i) | i | ⟨i, msg⟩ | ⟨i, lie⟩ | ⟨i, lie⟩ | ⟨i, n⟩ | i
  · obtain rfl := mem_law_pure.1 ho
    exact .fresh
  all_goals
    simp only [host] at ho
    split at ho
    rotate_left
    · obtain rfl := mem_law_pure.1 ho
      exact .same _
  · split at ho
    · obtain rfl := mem_law_pure.1 ho
      exact .carry _ _ ‹_›
    · obtain rfl := mem_law_pure.1 ho
      exact .same _
  · obtain ⟨y, -, hy⟩ := mem_law_bind.1 ho
    obtain rfl := mem_law_pure.1 hy
    exact .next _ _ _ _ _ _ _ ‹_› (by simp) fun _ => trivial
  · obtain ⟨y, -, hy⟩ := mem_law_bind.1 ho
    obtain rfl := mem_law_pure.1 hy
    exact .top _ _ _ _ _ ‹_›
  · obtain ⟨y, -, hy⟩ := mem_law_bind.1 ho
    obtain rfl := mem_law_pure.1 hy
    exact .next _ _ _ _ _ _ _ ‹_› (by simp) False.elim
  · obtain ⟨y, -, hy⟩ := mem_law_bind.1 ho
    obtain rfl := mem_law_pure.1 hy
    exact .next _ _ _ _ _ _ _ ‹_› (by simp) False.elim
  · split at ho
    · obtain ⟨y, -, hy⟩ := mem_law_bind.1 ho
      obtain rfl := mem_law_pure.1 hy
      exact .next _ _ _ _ _ _ _ ‹_› (by simp) False.elim
    · obtain rfl := mem_law_pure.1 ho
      exact .same _
  · obtain rfl := mem_law_pure.1 ho
    exact .next _ _ _ _ _ _ _ ‹_› (by simp) fun _ => trivial
end ExactSeeds.Proof
