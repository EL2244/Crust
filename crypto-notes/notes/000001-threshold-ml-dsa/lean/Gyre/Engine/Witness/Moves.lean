import Gyre.Engine.Proof.Change
/-! # Moves that the rules allow -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p} {n : ℕ} {x : Proc p} {M : Members p}

abbrev realHook : Hook p Empty (fun _ => Unit) Unit := fun _ _ _ _ _ v z => pure (v, z)
theorem next_of (mv : Move p) {r s'} (h : Returns (answer Γ H E realHook ω mv (s, ())) (r, s', ())) : Next Γ H E ω s s' :=
  ⟨mv, r, h⟩
theorem answer_step (A : Acts s n x M) (mv : Move p) (hn : mv.proc = n)
    (hm : match mv with | .hash _ | .pad _ | .start .. | .deal .. => False | _ => True) :
    answer Γ H E realHook ω mv (s, ()) = step Γ H E realHook ω n x (x.task, M) mv s () := by
  subst hn
  cases mv <;> first | exact hm.elim | simp only [answer, A.proc, A.joined, Option.elim_some]
theorem returns_ask {Z β : Type} {V : Z → Type} {z : Z} {k : V z → Prog Z V β} {y : β} (r : V z) (h : Returns (k r) y) :
    Returns (.ask z k) y := fun a => h (a r)
theorem returns_seq {Z β β' : Type} {V : Z → Type} {c : Prog Z V β} {f : β → Prog Z V β'} {a y} (h : Returns c a)
    (h' : Returns (f a) y) : Returns (c >>= f) y := by
  induction c with
  | ret b => obtain rfl := returns_pure.1 h; exact h'
  | draw l k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ a) (k b) from h)
    exact fun w => ih b hb (w b)
  | ask z k ih =>
    obtain ⟨b, hb⟩ := not_forall.1 (show ¬ ∀ b, Leaves (· ≠ a) (k b) from h)
    exact fun w => ih b hb (w b)
theorem returns_each {Z β : Type} {V : Z → Type} {m : ℕ} {f : Fin m → Prog Z V β} {v : Fin m → β} (h : ∀ i, Returns (f i) (v i)) :
    Returns (each m f) v := by
  induction m with
  | zero => exact returns_pure.2 (Subsingleton.elim _ _)
  | succ m ih => exact returns_seq (h 0) (returns_seq (ih fun i => h i.succ) (returns_pure.2 (Fin.cons_self_tail v)))

theorem next_start (i task) (hi : i ∉ p.C) (hl : s.procs.length < p.procs)
    (hs : ∀ name w B, task = .sign name w B → (s.stored i name).isSome) :
    Next Γ H E ω s { s with procs := s.procs ++ [⟨i, task, none, [], false, none⟩] } := by
  refine next_of (.start i task) (r := []) (returns_pure.2 ?_)
  rw [if_pos ⟨hi, hl, by cases task; trivial; exact hs _ _ _ rfl⟩]
theorem next_deal (γ) (hx : s.procs[n]? = some x) (h1 : x.members = none) (h2 : M x.party = some n)
    (h3 : p.T ≤ #{i | (M i).isSome}) (h4 : #{i | (M i).isSome} ≤ p.T + p.f)
    (h5 : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) :
    Next Γ H E ω s { s with procs := s.procs.set n { x with members := some M, own := some (header (rowsOf (x.task, M)) (ω.of n) γ) } } := by
  refine next_of (.deal n M) (r := p.C.toList.flatMap (fun i => List.ofFn fun t => (trim (rowsOf (x.task, M)) (ω.of n) t).at i) ++
    (List.ofFn (header (rowsOf (x.task, M)) (ω.of n) γ).sigma).flatMap List.ofFn) ?_
  simp only [answer, Move.proc, hx]
  rw [if_pos ⟨h1, h2, h3, h4, h5⟩]
  exact returns_ask γ (returns_pure.2 rfl)
variable (A : Acts s n x M) (h0 : x.halted = false)
include A h0
theorem next_test (D h) (hv : x.view = []) (hj : x.party ∈ D) (hD : p.T ≤ #D) (hC : ∀ i ∈ D, i ∉ p.C)
    (hh : ∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, Fine ω s M h x.party i k else h i = none) :
    Next Γ H E ω s (s.next n x (.dealt D h)) := by
  refine next_of (.test n D h) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, h0, hv, Bool.false_eq_true, ne_eq, not_true, or_self, if_false]
  refine returns_seq (returns_each (v := fun i => ((h i).map (·.gamma)).getD 0) fun i => returns_ask _ (returns_pure.2 rfl))
    (returns_pure.2 ?_)
  rw [if_pos]
  · simp only [State.next, hv, h0]
  refine ⟨hj, hD, fun i => ?_⟩
  have := hh i
  split
  · rename_i hi
    rw [if_pos hi] at this
    obtain ⟨a, k, hk, b, c⟩ := this
    rw [if_neg (hC i hi)] at b
    exact ⟨a, k, hk, by rw [if_neg (hC i hi)]; exact b, c⟩
  · rename_i hi; rwa [if_neg hi] at this
theorem next_sums {v k b} (o) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.sum v k, b)) (ho : o.length = v.length) :
    Next Γ H E ω s (s.next n x (.sums o)) := by
  refine next_of (.sums n o) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, ho, Bool.false_eq_true, if_false, if_true]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem next_coin {k b} (r) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.coin k, b)) :
    Next Γ H E ω s (s.next n x (.coin r)) := by
  refine next_of (.coin n) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_ask r (returns_pure.2 (by simp only [State.next, h0]))
theorem next_vouch {k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.echo k, b)) :
    Next Γ H E ω s (s.say x.party (x.task, M) (.vouch x.view)) := by
  refine next_of (.vouch n) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_pure.2 rfl
theorem next_pass {k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.echo k, b))
    (h1 : (x.party, (x.task, M), .vouch x.view) ∈ s.said) (h2 : p.T ≤ s.count (x.task, M) (.vouch x.view)) :
    Next Γ H E ω s (s.next n x .echoed) := by
  refine next_of (.pass n) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, h1, h2, Bool.false_eq_true, if_false, and_self, if_true]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem next_message {k b} (m) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.ask k, b)) :
    Next Γ H E ω s (s.next n x (.message m)) := by
  refine next_of (.message n m) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  exact returns_pure.2 (by simp only [State.next, h0])
theorem next_show {v note k b} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, b)) :
    Next Γ H E ω s ((if b then s.mark (x.task, M) x.view note.length else s).say x.party (x.task, M) (.shares x.view v)) := by
  refine next_of (.release n) (r := v) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  cases b <;> exact returns_pure.2 rfl
theorem next_tell {v k} (hn : node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true)) :
    Next Γ H E ω s (((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view v)) := by
  refine next_of (.release n) (r := v) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false, if_true]
  exact returns_pure.2 (by simp only [State.next, State.mark, State.say, h0]; rfl)
theorem next_take {v note k b} (P) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.show v note k, b))
    (hT : Takes s (x.task, M) x.party x.view v P) :
    Next Γ H E ω s (match k (P.map (· 0)) with
      | .store rho t s1 => (s.next n x (.shown (P.map (· 0)))).keep x.party ⟨M, x.view ++ [.shown (P.map (· 0))], rho, t⟩ s1
      | _ => s.next n x (.shown (P.map (· 0)))) := by
  refine next_of (.take n P) (r := []) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  rw [if_pos ⟨hT.length, hT.own, hT.many⟩]
  refine returns_pure.2 ?_
  cases k (P.map (· 0)) <;> simp only [State.next, State.keep, h0]
omit h0 in
theorem next_disclose (h1 : (x.party, (x.task, M), .vote) ∈ s.said) (h2 : p.T ≤ s.count (x.task, M) .vote) :
    Next Γ H E ω s { s with disclosed := (x.party, (x.task, M)) :: s.disclosed } := by
  refine next_of (.disclose n) (r := (List.ofFn (ω.of n)).flatMap List.ofFn) ?_
  rw [answer_step A _ rfl trivial]
  simp only [step, h1, h2, and_self, if_true]
  exact returns_pure.2 rfl
end Gyre.Engine.Witness
