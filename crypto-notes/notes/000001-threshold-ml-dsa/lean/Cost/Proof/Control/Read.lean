import Cost.Proof.Control.Grow
/-! # Control: a quantifier over held data costs the data

N bits lie anywhere in the input, in a list, a table or any other tree. A run of m steps with no draw, call or box
reads at most 2 m of them. So code that decides whether one of them is set takes N/2 steps. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)
variable {N : ℕ} {g : Fin N → Bool} {τ ξ : (Fin N → Bool) → Val}

/-- A tree whose leaves are fixed, or hold one of the bits. -/
inductive Shaped : ((Fin N → Bool) → Val) → Prop
  | fixed (v : Val) : Shaped fun _ => v
  | bit (i : Fin N) : Shaped fun g => num (g i).toNat
  | pair {a b : (Fin N → Bool) → Val} : Shaped a → Shaped b → Shaped fun g => Val.pair (a g) (b g)
/-- P holds for all bits that agree with g at some k places. -/
def Pins (g : Fin N → Bool) (k : ℕ) (P : (Fin N → Bool) → Prop) : Prop :=
  ∃ S : Finset (Fin N), S.card ≤ k ∧ ∀ g', (∀ i ∈ S, g' i = g i) → P g'
theorem Pins.and {k k' P P'} (h : Pins g k P) (h' : Pins g k' P') : Pins g (k + k') fun g' => P g' ∧ P' g' := by
  obtain ⟨S, a, b⟩ := h; obtain ⟨S', a', b'⟩ := h'
  exact ⟨S ∪ S', (Finset.card_union_le _ _).trans (add_le_add a a'), fun g' e =>
    ⟨b g' fun i hi => e i (Finset.mem_union_left _ hi), b' g' fun i hi => e i (Finset.mem_union_right _ hi)⟩⟩
theorem Pins.mono {k k' P P'} (h : Pins g k P) (hk : k ≤ k') (hP : ∀ g', P g' → P' g') : Pins g k' P' := by
  obtain ⟨S, a, b⟩ := h; exact ⟨S, a.trans hk, fun g' e => hP g' (b g' e)⟩
theorem Pins.self {k P} (h : Pins g k P) : P g := h.choose_spec.2 g fun _ _ => rfl
theorem Pins.all {k} {P : (Fin N → Bool) → Prop} (h : ∀ g', P g') : Pins g k P := ⟨∅, Nat.zero_le _, fun g' _ => h g'⟩
theorem Pins.one (i : Fin N) : Pins g 1 fun g' => g' i = g i := ⟨{i}, le_rfl, fun _ e => e i (by simp)⟩
namespace Shaped
theorem fst (h : Shaped τ) : Shaped fun g => (τ g).fst := by
  cases h with | fixed v => exact .fixed _ | bit i => exact .fixed (num 0) | pair a _ => exact a
theorem snd (h : Shaped τ) : Shaped fun g => (τ g).snd := by
  cases h with | fixed v => exact .fixed _ | bit i => exact .fixed (num 0) | pair _ b => exact b
theorem get (h : Shaped τ) (p : List Bool) : Shaped fun g => (τ g).get p := by
  induction p generalizing τ with
  | nil => exact h
  | cons b p ih => cases b; exacts [ih h.fst, ih h.snd]
theorem put (h : Shaped τ) (p : List Bool) (h' : Shaped ξ) : Shaped fun g => (τ g).put p (ξ g) := by
  induction p generalizing τ with
  | nil => exact h'
  | cons b p ih => cases b; exacts [.pair (ih h.fst) h.snd, .pair h.fst (ih h.snd)]
theorem nat (h : Shaped τ) : Pins g 1 fun g' => (τ g').nat = (τ g).nat := by
  cases h with
  | fixed v | pair _ _ => exact .all fun _ => rfl
  | bit i => exact (Pins.one i).mono le_rfl fun _ e => by simp only [e]
theorem zero (h : Shaped τ) : Pins g 1 fun g' => τ g' = num 0 ↔ τ g = num 0 := by
  cases h with
  | fixed v => exact .all fun _ => Iff.rfl
  | pair _ _ => exact .all fun _ => by simp
  | bit i => exact (Pins.one i).mono le_rfl fun _ e => by simp only [e]
theorem rounds (h : Shaped τ) : Pins g 1 fun g' => (τ g').rounds = (τ g).rounds := by
  induction h with
  | fixed v => exact .all fun _ => rfl
  | bit i => exact (Pins.one i).mono le_rfl fun _ e => by simp only [e]
  | pair _ _ _ ih => exact ih.mono le_rfl fun _ e => congrArg (· + 1) e
theorem whole (h : Shaped τ) : Pins g (τ g).size fun g' => τ g' = τ g := by
  induction h with
  | fixed v => exact .all fun _ => rfl
  | bit i => exact (Pins.one i).mono (Nat.le_add_left _ _) fun _ e => by simp only [e]
  | pair _ _ a b => exact (a.and b).mono (Nat.le_succ _) fun _ e => by simp only [e.1, e.2]
end Shaped
/-- The run gives a tree of the same kind, and 2 m bits fix its course. -/
def Reads (g : Fin N → Bool) (f : (Fin N → Bool) → Run (Val × ℕ)) (spare : ℕ) : Prop :=
  ∃ ξ m k, Shaped ξ ∧ k + spare ≤ 2 * m ∧ Pins g k fun g' => f g' = pure (ξ g', m)
theorem op_reads (o : Op) (h : Shaped τ) : Reads g (fun g' => pure (o.run (τ g').fst (τ g').snd)) 0 := by
  have two := (h.fst.nat (g := g)).and h.snd.nat
  cases o
  case eq =>
    exact ⟨fun _ => num (if (τ g).fst = (τ g).snd then 1 else 0), (τ g).fst.size + (τ g).snd.size, _, .fixed _, by omega,
      (h.fst.whole.and h.snd.whole).mono le_rfl fun _ e => by simp only [Op.run, e.1, e.2]⟩
  case get =>
    exact ⟨_, 2 * (τ g).snd.size, _, h.fst.get (τ g).snd.path, by omega,
      h.snd.whole.mono le_rfl fun _ e => by simp only [Op.run, e]⟩
  case put =>
    exact ⟨_, 2 * (τ g).snd.fst.size, _, h.fst.put (τ g).snd.fst.path h.snd.snd, by omega,
      h.snd.fst.whole.mono le_rfl fun _ e => by simp only [Op.run, e]⟩
  all_goals
    refine ⟨_, _, _, .fixed _, ?_, two.mono le_rfl fun _ e => by simp only [Op.run]; rw [e.1, e.2]⟩
    first | omega | nlinarith
theorem again_reads (f : Val → Run (Val × ℕ)) (hf : ∀ τ, Shaped τ → Reads g (fun g' => f (τ g')) 0) (n : ℕ)
    (h : Shaped τ) : Reads g (fun g' => again f n (τ g')) 1 := by
  induction n generalizing τ with
  | zero => exact ⟨τ, 1, 0, h, by omega, .all fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨ξ, a, k, hξ, hk, e⟩ := hf τ h; have pos : 0 < (n + 1).size := Nat.size_pos.2 n.succ_pos
    by_cases h0 : (ξ g).fst = num 0
    · exact ⟨_, a + 0 + (n + 1).size, _, hξ.snd, by omega, (e.and hξ.fst.zero).mono le_rfl fun g' e => by
        beta_reduce at *; rw [again, e.1]; show Prog.bind (ite _ _ _) _ = _; rw [if_pos (e.2.2 h0)]; rfl⟩
    · obtain ⟨ζ, b, k', hζ, hk', e'⟩ := ih hξ.snd
      exact ⟨ζ, a + b + (n + 1).size, _, hζ, by omega, ((e.and hξ.fst.zero).and e').mono le_rfl fun g' e => by
        beta_reduce at *; rw [again, e.1.1]; show Prog.bind (ite _ _ _) _ = _; rw [if_neg fun z => h0 (e.1.2.1 z), e.2]; rfl⟩
theorem run_reads (E : Library) (c : Code) (hc : c.Still) (h : Shaped τ) : Reads g (fun g' => run E c (τ g')) 0 := by
  induction c generalizing τ with
  | id => exact ⟨_, 1, 0, h, by omega, .all fun _ => rfl⟩
  | fst => exact ⟨_, 1, 0, h.fst, by omega, .all fun _ => rfl⟩
  | snd => exact ⟨_, 1, 0, h.snd, by omega, .all fun _ => rfl⟩
  | num n => exact ⟨_, _, 0, .fixed _, by omega, .all fun _ => rfl⟩
  | op o => exact op_reads o h
  | pair f f' ih ih' =>
    obtain ⟨a, m, k, ha, hk, e⟩ := ih hc.1 h; obtain ⟨b, n, k', hb, hk', e'⟩ := ih' hc.2 h
    exact ⟨_, m + n + 1, _, ha.pair hb, by omega, (e.and e').mono le_rfl fun g' e => by beta_reduce at *; rw [run, e.1, e.2]; rfl⟩
  | comp f f' ih ih' =>
    obtain ⟨a, m, k, ha, hk, e⟩ := ih' hc.2 h; obtain ⟨b, n, k', hb, hk', e'⟩ := ih hc.1 ha
    exact ⟨_, m + n + 1, _, hb, by omega, (e.and e').mono le_rfl fun g' e => by
      beta_reduce at *; rw [run, e.1]; show Prog.bind (run E f _) _ = _; rw [e.2]; rfl⟩
  | ite c t e ihc iht ihe =>
    obtain ⟨a, m, k, ha, hk, e1⟩ := ihc hc.1 h
    by_cases h0 : a g = num 0
    · obtain ⟨b, n, k', hb, hk', e2⟩ := ihe hc.2.2 h
      exact ⟨b, m + n + 1, _, hb, by omega, ((e1.and ha.zero).and e2).mono le_rfl fun g' x => by
        beta_reduce at *; rw [run, x.1.1]; show Prog.bind (ite _ _ _) _ = _; rw [if_pos (x.1.2.2 h0), x.2]; rfl⟩
    · obtain ⟨b, n, k', hb, hk', e2⟩ := iht hc.2.1 h
      exact ⟨b, m + n + 1, _, hb, by omega, ((e1.and ha.zero).and e2).mono le_rfl fun g' x => by
        beta_reduce at *; rw [run, x.1.1]; show Prog.bind (ite _ _ _) _ = _; rw [if_neg fun z => h0 (x.1.2.1 z), x.2]; rfl⟩
  | loop b ih =>
    obtain ⟨ξ, m, k, hξ, hk, e⟩ := again_reads (g := g) _ (fun _ => ih hc) (τ g).fst.rounds h.snd
    exact ⟨ξ, m, _, hξ, by omega, (e.and h.fst.rounds).mono le_rfl fun g' x => by beta_reduce at *; rw [run, x.2, x.1]⟩
  | ask | draw _ | keep _ | box _ => exact hc.elim
  | serve e _ ihe _ =>
    obtain ⟨a, m, k, ha, hk, e1⟩ := ihe hc.1 h.fst
    exact ⟨_, m + 0 + 1, _, ha.pair h.snd, by omega, e1.mono le_rfl fun g' x => by beta_reduce at *; rw [run, x]; rfl⟩
/-- Code that gives 0 exactly when no bit is set takes (N - 1)/2 steps when none is set. -/
theorem quantifier_costs (E : Library) (c : Code) (hc : c.Still) (h : Shaped τ)
    (right : ∀ g w m, run E c (τ g) = pure (w, m) → (w = num 0 ↔ ¬ ∃ i, g i)) (w : Val) (m : ℕ)
    (e : run E c (τ fun _ => false) = pure (w, m)) : N ≤ 2 * m + 1 := by
  obtain ⟨a, n, k, ha, hk, pin⟩ := run_reads (g := fun _ => false) E c hc h
  have hm : n = m := (Prod.mk.inj (Prog.ret.inj (pin.self.symm.trans e))).2
  have z := (right _ _ _ pin.self).2 (by simp)
  obtain ⟨S, hS, pin'⟩ := pin.and ha.zero
  by_contra hN
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card fun i (_ : i ∈ Finset.univ) => hall i
    simp at this; omega
  obtain ⟨e1, e2⟩ := pin' (fun l => l = i) fun l hl => by simpa using fun z : l = i => hi (z ▸ hl)
  exact (right _ _ _ e1).1 (e2.2 z) ⟨i, by simp⟩
/-- The code of N bits is such a tree. -/
theorem shaped_code : Shaped fun g : Fin N → Bool => code g := by
  have (m : ℕ) (f : Fin m → Fin N) : Shaped fun g : Fin N → Bool => code (List.ofFn fun i => g (f i)) := by
    induction m with
    | zero => exact .fixed (num 0)
    | succ m ih => simp only [List.ofFn_succ]; exact (Shaped.bit (f 0)).pair (ih fun i => f i.succ)
  exact this N id
end Cost
