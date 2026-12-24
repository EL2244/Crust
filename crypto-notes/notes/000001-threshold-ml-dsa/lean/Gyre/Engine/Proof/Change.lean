import Gyre.Engine.Proof.Inv
/-! # The changes of state that one move of the real game can make -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup}

def State.next (s : State p) (n : ℕ) (x : Proc p) (e : Event p) : State p :=
  { s with procs := s.procs.set n { x with view := x.view ++ [e] } }
def State.halt (s : State p) (n : ℕ) (x : Proc p) : State p := { s with procs := s.procs.set n { x with halted := true } }
def State.say (s : State p) (j : Party p) (sid : Sid p) (y : Statement p) : State p := { s with said := (j, sid, y) :: s.said }
/-- The list of first releases after a release at `V` with a note of `k` attempts. -/
def State.mark (s : State p) (sid : Sid p) (V : View p) (k : ℕ) : State p :=
  { s with first := if ∃ k, (sid, V, k) ∈ s.first then s.first else (sid, V, k) :: s.first }
def State.keep (s : State p) (j : Party p) (name : Name p) (v : Vec 5 Fq) : State p := { s with disk := s.disk ++ [(j, name, v)] }
/-- Process `n` is `x`, and it has joined the batch with the members `M`. -/
structure Acts (s : State p) (n : ℕ) (x : Proc p) (M : Members p) : Prop where
  proc : s.procs[n]? = some x
  joined : x.members = some M
/-- Member `j` accepts the header `k` of dealer `i`. -/
def Fine (ω : Coins p) (s : State p) (M : Members p) (h : Party p → Option (Header p)) (j i : Party p) (k : Header p) : Prop :=
  (if i ∈ p.C then k.points.isSome = true else ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y.members = some M ∧ y.own = some k) ∧
  ∑ e, point j ^ e.val • k.sigma e = total k.gamma (pointsOf ω M h i j)
/-- The rule of a robust opening at member `j`. -/
structure Takes (s : State p) (sid : Sid p) (j : Party p) (V : View p) (v : List Fq) (P : List (Poly p)) : Prop where
  length : P.length = v.length
  own : s.valid sid (.shares V (P.map (·.at j))) j
  many : 2 * p.f + 1 ≤ #{i | s.valid sid (.shares V (P.map (·.at i))) i}

variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p)
inductive Change (s : State p) : State p → Prop
  | same : Change s s
  | start (i task) : i ∉ p.C → s.procs.length < p.procs → (∀ name w B, task = .sign name w B → (s.stored i name).isSome) →
      Change s { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] }
  | deal (n : ℕ) (x : Proc p) (M γ) : s.procs[n]? = some x → x.members = none → M x.party = some n →
      p.T ≤ #{i | (M i).isSome} → #{i | (M i).isSome} ≤ p.T + p.f →
      (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) →
      Change s { s with procs := s.procs.set n { x with members := some M, own := some (header (rowsOf (x.task, M)) (ω.of n) γ) } }
  | vote (n x M) : Acts s n x M → (node Γ H E ω s (x.task, M) x.party x.view).2 = false →
      Change s ((s.halt n x).say x.party (x.task, M) .vote)
  | disclose (n x M) : Acts s n x M → (x.party, (x.task, M), .vote) ∈ s.said → p.T ≤ s.count (x.task, M) .vote →
      Change s { s with disclosed := (x.party, (x.task, M)) :: s.disclosed }
  | refuse (n x M) : Acts s n x M → x.halted = false → x.view = [] → Change s (s.halt n x)
  | test (n x M D h) : Acts s n x M → x.halted = false → x.view = [] → x.party ∈ D → p.T ≤ #D →
      (∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, Fine ω s M h x.party i k else h i = none) →
      Change s (s.next n x (.dealt D h))
  | sums (n x M o v k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .sum v k →
      o.length = v.length → Change s (s.next n x (.sums o))
  | coin (n x M r k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .coin k →
      Change s (s.next n x (.coin r))
  | vouch (n x M k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .echo k →
      Change s (s.say x.party (x.task, M) (.vouch x.view))
  | pass (n x M k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .echo k →
      (x.party, (x.task, M), .vouch x.view) ∈ s.said → p.T ≤ s.count (x.task, M) (.vouch x.view) →
      Change s (s.next n x .echoed)
  | message (n x M m k) : Acts s n x M → x.halted = false → (node Γ H E ω s (x.task, M) x.party x.view).1 = .ask k →
      Change s (s.next n x (.message m))
  | showOpen (n x M v note k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, false) →
      Change s (s.say x.party (x.task, M) (.shares x.view v))
  | showLocked (n x M v note k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, true) →
      Change s ((s.mark (x.task, M) x.view note.length).say x.party (x.task, M) (.shares x.view v))
  | tellOpen (n x M v k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, false) →
      Change s ((s.next n x .told).say x.party (x.task, M) (.shares x.view v))
  | tellLocked (n x M v k) : Acts s n x M → x.halted = false →
      node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true) →
      Change s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view v))
  | take (n x M P v note k) : Acts s n x M → x.halted = false →
      (node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k → Takes s (x.task, M) x.party x.view v P →
      (∀ rho t s1, k (P.map (· 0)) ≠ .store rho t s1) → Change s (s.next n x (.shown (P.map (· 0))))
  | store (n x M P v note k rho t s1) : Acts s n x M → x.halted = false →
      (node Γ H E ω s (x.task, M) x.party x.view).1 = .show v note k → Takes s (x.task, M) x.party x.view v P →
      k (P.map (· 0)) = .store rho t s1 →
      Change s ((s.next n x (.shown (P.map (· 0)))).keep x.party ⟨M, x.view ++ [.shown (P.map (· 0))], rho, t⟩ s1)

section Returns
variable {Z β β' : Type} {V : Z → Type}
/-- The program can return `y`. -/
def Returns (c : Prog Z V β) (y : β) : Prop := ¬ Leaves (· ≠ y) c
theorem returns_pure {a y : β} : Returns (pure a : Prog Z V β) y ↔ a = y := by
  change ¬ (a ≠ y) ↔ _; simp
theorem returns_bind {c : Prog Z V β} {f : β → Prog Z V β'} {y : β'} (h : Returns (c >>= f) y) : ∃ a, Returns (f a) y := by
  induction c with
  | ret a => exact ⟨a, h⟩
  | draw q k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ y) ((k b).bind f) from h)
    exact ih b hb
  | ask x k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ y) ((k b).bind f) from h)
    exact ih b hb
theorem returns_map {c : Prog Z V β} {f : β → β'} {y : β'} (h : Returns (f <$> c) y) : ∃ a, f a = y := by
  obtain ⟨a, ha⟩ := returns_bind (c := c) (f := fun a => pure (f a)) h
  exact ⟨a, returns_pure.1 ha⟩
end Returns

theorem state_of_pure {r r' : List Fq} {a b : State p} {Z : Type} {V : Z → Type}
    (h : Returns (pure (r, a, ()) : Prog Z V _) (r', b, ())) : b = a := by
  have := returns_pure.1 h; simp only [Prod.mk.injEq] at this; exact this.2.1.symm
theorem state_of_map {β : Type} {r' : List Fq} {b : State p} {Z : Type} {V : Z → Type} {c : Prog Z V β}
    {f : β → List Fq × State p × Unit} (h : Returns (f <$> c) (r', b, ())) : ∃ a, b = (f a).2.1 := by
  obtain ⟨a, ha⟩ := returns_map h; exact ⟨a, by rw [ha]⟩
theorem step_change {s s' : State p} {n x M mv r} (hA : Acts s n x M)
    (h : Returns (step (Q := Empty) (R := fun _ => Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω n x (x.task, M) mv s ()) (r, s', ())) :
    Change Γ H E ω s s' := by
  unfold step at h
  rcases hn : node Γ H E ω s (x.task, M) x.party x.view with ⟨c, locked⟩
  simp only [hn] at h
  split at h
  · obtain rfl := state_of_pure h
    split
    · exact .same
    · exact .vote n x M hA (by simp_all)
  · have := returns_pure.1 h
    split at this
    · rename_i hc; simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl, -⟩ := this; exact .disclose n x M hA hc.1 hc.2
    · simp only [Prod.mk.injEq] at this; obtain ⟨-, rfl, -⟩ := this; exact .same
  · split at h
    · obtain rfl := state_of_pure h; exact .same
    · rename_i D hd hc
      obtain ⟨γ, h⟩ := returns_bind h
      obtain rfl := state_of_pure h
      have h1 : x.halted = false := by simpa using fun hx => hc (Or.inl hx)
      have h2 : x.view = [] := by by_contra hv; exact hc (Or.inr hv)
      split
      · rename_i hk
        refine .test n x M D hd hA h1 h2 hk.1 hk.2.1 fun i => ?_
        have := hk.2.2 i
        split
        · rename_i hi
          rw [if_pos hi] at this
          obtain ⟨a, k, hk1, b, c⟩ := this
          refine ⟨a, k, hk1, ?_, c⟩
          by_cases hC : i ∈ p.C
          · rw [if_pos hC] at b ⊢; exact b.1
          · rw [if_neg hC] at b ⊢; exact b
        · rename_i hi; rwa [if_neg hi] at this
      · exact .refuse n x M hA h1 h2
  split at h
  · obtain rfl := state_of_pure h; exact .same
  rename_i hh
  have h1 : x.halted = false := by simpa using hh
  split at h
  · split at h
    · obtain ⟨a, rfl⟩ := state_of_map h; exact .same
    · obtain rfl := state_of_pure h; exact .same
  · obtain rfl := state_of_pure h
    split
    · rename_i ho; exact .sums n x M _ _ _ hA h1 (by rw [hn]) ho
    · exact .same
  · obtain ⟨a, rfl⟩ := state_of_map h; exact .coin n x M _ _ hA h1 (by rw [hn])
  · obtain rfl := state_of_pure h; exact .vouch n x M _ hA h1 (by rw [hn])
  · obtain rfl := state_of_pure h
    split
    · rename_i ho; exact .pass n x M _ hA h1 (by rw [hn]) ho.1 ho.2
    · exact .same
  · obtain rfl := state_of_pure h; exact .message n x M _ _ hA h1 (by rw [hn])
  · cases locked
    · obtain rfl := state_of_pure h; exact .showOpen n x M _ _ _ hA h1 hn
    · obtain rfl := state_of_pure h; exact .showLocked n x M _ _ _ hA h1 hn
  · cases locked
    · obtain rfl := state_of_pure h; exact .tellOpen n x M _ _ hA h1 hn
    · obtain rfl := state_of_pure h; exact .tellLocked n x M _ _ hA h1 hn
  · obtain rfl := state_of_pure h
    split
    · rename_i ho
      split
      · rename_i hs; exact .store n x M _ _ _ _ _ _ _ hA h1 (by rw [hn]) ⟨ho.1, ho.2.1, ho.2.2⟩ hs
      · rename_i hs; exact .take n x M _ _ _ _ hA h1 (by rw [hn]) ⟨ho.1, ho.2.1, ho.2.2⟩ hs
    · exact .same
  · obtain rfl := state_of_pure h; exact .same

theorem ite_ind {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {a b : β} (h : c → P a) (h' : ¬ c → P b) :
    P (if c then a else b) := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem elim_cases {Z β γ : Type} {V : Z → Type} {o : Option γ} {a : Prog Z V β} {f : γ → Prog Z V β} {y : β}
    (h : Returns (o.elim a f) y) : o = none ∧ Returns a y ∨ ∃ m, o = some m ∧ Returns (f m) y := by
  cases o
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨_, rfl, h⟩
theorem change_of_next {s s' : State p} (h : Next Γ H E ω s s') : Change Γ H E ω s s' := by
  obtain ⟨mv, r, h⟩ := h
  change Returns _ _ at h
  unfold answer at h
  split at h
  · rename_i he; cases he; obtain ⟨a, rfl⟩ := state_of_map h; exact .same
  · rename_i he; cases he
    dsimp only at h
    split at h
    · obtain ⟨a, rfl⟩ := state_of_map h; exact .same
    · obtain rfl := state_of_pure h; exact .same
  · rename_i he; cases he
    obtain rfl := state_of_pure h
    refine ite_ind (P := Change Γ H E ω s) (fun hc => .start _ _ hc.1 hc.2.1 ?_) fun _ => .same
    rintro name w B rfl; exact hc.2.2
  · rename_i he; cases he
    split at h
    · obtain rfl := state_of_pure h; exact .same
    · split at h
      · rename_i hc
        obtain ⟨γ, h⟩ := returns_bind h
        obtain rfl := state_of_pure h
        exact .deal _ _ _ γ (by assumption) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
      · obtain rfl := state_of_pure h; exact .same
    · obtain ⟨hm, h⟩ | ⟨M, hm, h⟩ := elim_cases h
      · obtain rfl := state_of_pure h; exact .same
      · exact step_change Γ H E ω ⟨by assumption, hm⟩ h
end Gyre.Engine
