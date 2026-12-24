import Refine.RimeEarned.Statement.HostBound
/-! # Lists, and what the steps of a party do to the process -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped Relation Host
namespace Rations

/-! ## Lists -/
section
variable {α : Type} {p : α × α → Bool} (f : α → ℕ)
theorem count_prefix (hp : ∀ x, p (x, x) = false) (l t : List α) : (l.zip (l ++ t)).countP p = 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.cons_append, List.zip_cons_cons, List.countP_cons, hp, ih]; simp
theorem count_set (hp : ∀ x, p (x, x) = false) (l : List α) (i) (hi : i < l.length) (y) :
    (l.zip (l.set i y)).countP p = if p (l[i], y) then 1 else 0 := by
  induction l generalizing i with
  | nil => cases hi
  | cons x l ih => cases i with
    | zero =>
      have := count_prefix hp l []
      rw [List.append_nil] at this
      simp only [List.set_cons_zero, List.zip_cons_cons, List.countP_cons, this, List.getElem_cons_zero, Nat.zero_add]
    | succ i =>
      simp only [List.set_cons_succ, List.zip_cons_cons, List.countP_cons, hp, ih i (by simpa using hi), List.getElem_cons_succ]; simp
theorem sum_set (l : List α) (i) (hi : i < l.length) (y) : ((l.set i y).map f).sum + f l[i] = (l.map f).sum + f y := by
  induction l generalizing i with
  | nil => cases hi
  | cons x l ih => cases i with
    | zero => simp; omega
    | succ i => have := ih i (by simpa using hi); simp at this ⊢; omega
theorem modify_le {g : α → α} {n} (h : ∀ x, f (g x) ≤ f x + n) (l : List α) (i) : ((l.modify i g).map f).sum ≤ (l.map f).sum + n := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i with
    | zero => have := h x; simp; omega
    | succ i => have := ih i; simp at this ⊢; omega
theorem modify_spend [Inhabited α] {g : α → α} {n} (h : ∀ x, f (g x) = f x - n) (h0 : f default = 0) (l : List α) (i : ℕ)
    (hn : n ≤ f l[i]!) : ((l.modify i g).map f).sum + n ≤ (l.map f).sum := by
  induction l generalizing i with
  | nil => simp [h0] at hn; simp [hn]
  | cons x l ih => cases i with
    | zero => have := h x; simp at hn ⊢; omega
    | succ i => have := ih i (by simpa using hn); simp at this ⊢; omega
theorem filter_le (q : α → Bool) (l : List α) : ((l.filter q).map f).sum ≤ (l.map f).sum :=
  (List.filter_sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _
end

/-! ## The steps of a party -/
variable {φ : Fns} {rowOf : Bytes → Row} {p : Process} {account gid b : Bytes}
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem must_ok {α : Type} {w} {o : Option α} {a} (h : must w o = .ok a) : o = some a := by
  cases o <;> cases h; rfl
theorem key_some {k} (h : p.key gid = some k) : k ∈ p.keys ∧ k.a.g.gid = gid :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
def Rows (rowOf : Bytes → Row) (p : Process) : Prop := ∀ k ∈ p.keys, k.a.g.ρ = rowOf k.a.g.gid
theorem Rows.row (h : Rows rowOf p) {x} (hx : p.key gid = some x) : x.a.g.ρ = rowOf gid := by
  obtain ⟨m, rfl⟩ := key_some hx; exact h x m
theorem fits_ok {n : Name} {k a} (h : n.fits p k b = .ok a) : ∃ x, p.key n.gid = some x ∧ x.a = a := by
  obtain ⟨x, hx, h⟩ := bind_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
  exact ⟨x, must_ok hx, by cases h; rfl⟩
theorem runs_cases {α : Type} (n : Name) (p account) (r : Except Why (α × Bytes × Process)) :
    ((∀ x z, (n.runs p account r).1 ≠ .next x z) ∧ (n.runs p account r).2 = p) ∨
    ∃ x z q, account = n.account ∧ r = .ok (x, z, q) ∧ n.runs p account r = (.next x z, q) := by
  unfold Name.runs
  split_ifs with e
  · exact .inl ⟨fun _ _ => nofun, rfl⟩
  · rcases r with w | ⟨x, z, q⟩
    · exact .inl ⟨fun _ _ => nofun, rfl⟩
    · exact .inr ⟨x, z, q, not_not.1 e, rfl, rfl⟩
theorem map_stays {α β : Type} {f : α → β} {s : Step α} (h : ∀ x z, s ≠ .next x z) : ∀ x z, s.map f ≠ .next x z := by
  cases s with
  | next x z => exact (h x z rfl).elim
  | _ => exact fun _ _ => nofun
theorem set_same : p.set gid account (p.credit gid account) = p := by
  unfold Process.set
  congr; funext g c; split_ifs with e
  · rw [e.1, e.2]
  · rfl
/-- The state lies under the key of this name. -/
def Under (gid : Bytes) : State → Prop
  | .committed d => d.owner.gid = gid | .opened d => d.owner.gid = gid | .refined d => d.owner.gid = gid
  | .revealed d => d.owner.gid = gid | .flagged d => d.owner.gid = gid | .ended => True
/-- A step that gives no next state leaves the process. Any other earns at most K at Open and pays at Respond. -/
def Moves (ρ : Row) (p : Process) (account gid : Bytes) (n step : ℕ) (r : Step State × Process) : Prop :=
  ((∀ x z, r.1 ≠ .next x z) ∧ r.2 = p) ∨ ∃ x z v, r = (.next x z, p.set gid account v) ∧ Under gid x ∧ x.waits ≠ 2 ∧
    v + (if step = 6 then n * ρ.D else 0) ≤ p.credit gid account + if step = 2 then ρ.K else 0
theorem step_cases (h : Host) (hr : Rows rowOf h.proc) (a : ℕ) (st : State) (hu : Under gid st) :
    Moves (rowOf gid) h.proc account gid ((b.length - 73) / 2) st.waits (h.step φ account gid a b st) := by
  cases st with
  | committed d =>
    obtain rfl : d.owner.gid = gid := hu
    unfold Host.step
    dsimp only
    split
    swap
    · exact .inl ⟨fun _ _ => nofun, rfl⟩
    unfold Committed.open
    refine (runs_cases _ _ _ _).imp (fun c => ⟨map_stays c.1, c.2⟩) fun ⟨o, z, q, _, k, e⟩ => ?_
    rw [e]
    obtain ⟨a, ha, k⟩ := bind_ok k
    obtain ⟨x, hx, rfl⟩ := fits_ok ha
    iterate 6 obtain ⟨_, -, k⟩ := bind_ok k
    cases k
    exact ⟨_, _, _, rfl, rfl, nofun, by rw [hr.row hx]; simp [State.waits]⟩
  | opened d =>
    obtain rfl : d.owner.gid = gid := hu
    unfold Host.step
    dsimp only
    cases h.file a d.owner.gid d.fd with
    | none => exact .inl ⟨fun _ _ => nofun, rfl⟩
    | some F =>
      unfold Opened.refine
      refine (runs_cases _ _ _ _).imp (fun c => ⟨map_stays c.1, rfl⟩) fun ⟨o, z, q, _, k, e⟩ => ?_
      rw [Option.elim_some, e]
      iterate 6 obtain ⟨_, -, k⟩ := bind_ok k
      cases k
      exact ⟨_, _, _, Prod.ext rfl set_same.symm, rfl, nofun, by simp [State.waits]⟩
  | refined d =>
    obtain rfl : d.owner.gid = gid := hu
    unfold Host.step
    dsimp only
    generalize Option.filter _ _ = o
    cases o with
    | none => exact .inl ⟨fun _ _ => nofun, rfl⟩
    | some F =>
      unfold Refined.reveal
      refine (runs_cases _ _ _ _).imp (fun c => ⟨map_stays c.1, rfl⟩) fun ⟨o, z, q, _, k, e⟩ => ?_
      rw [Option.elim_some, e]
      iterate 6 obtain ⟨_, -, k⟩ := bind_ok k
      cases k
      exact ⟨_, _, _, Prod.ext rfl set_same.symm, rfl, nofun, by simp [State.waits]⟩
  | revealed d =>
    obtain rfl : d.owner.gid = gid := hu
    unfold Host.step Revealed.sign
    refine (runs_cases _ _ _ _).imp (fun c => ⟨map_stays c.1, rfl⟩) fun ⟨o, z, q, _, k, e⟩ => ?_
    dsimp only
    rw [e]
    iterate 4 obtain ⟨_, -, k⟩ := bind_ok k
    cases k
    exact ⟨_, _, _, Prod.ext rfl set_same.symm, rfl, nofun, by simp [State.waits]⟩
  | flagged d =>
    obtain rfl : d.owner.gid = gid := hu
    unfold Host.step Flagged.respond
    dsimp only
    split_ifs with c
    · exact .inl ⟨fun _ _ => nofun, rfl⟩
    refine (runs_cases _ _ _ _).imp (fun c => ⟨map_stays c.1, c.2⟩) fun ⟨o, z, q, own, k, e⟩ => ?_
    rw [e]
    obtain ⟨a, ha, k⟩ := bind_ok k
    obtain ⟨x, hx, rfl⟩ := fits_ok ha
    obtain ⟨l, hl, k⟩ := bind_ok k
    iterate 2 obtain ⟨_, -, k⟩ := bind_ok k
    have len : l.length = (b.length - 73) / 2 := by
      have hl := must_ok hl
      unfold decode at hl
      split at hl
      · next ex =>
        have := congrArg List.length ex.choose_spec.2
        rw [Option.some.inj hl] at this
        simp [List.length_flatMap, le] at this
        omega
      · cases hl
    cases k
    have := not_not.1 (fun n => c ⟨own, n⟩) x hx
    rw [hr.row hx] at this
    exact ⟨_, _, _, rfl, rfl, nofun, by rw [hr.row hx, len]; simp [State.waits]; omega⟩
  | ended => exact .inl ⟨fun _ _ => nofun, rfl⟩
theorem commit_cases (fresh) : let r := commit φ p account fresh b
    r.2.keys = p.keys ∧ r.2.credit = p.credit ∧ ∀ d z, r.1 = .ok (d, z) → d.owner.gid = part b 1 64 := by
  unfold commit
  dsimp only
  split
  · exact ⟨rfl, rfl, fun _ _ => nofun⟩
  next x hx =>
  refine ⟨rfl, rfl, fun d z k => ?_⟩
  iterate 2 obtain ⟨_, -, hx⟩ := bind_ok hx
  obtain ⟨y, hy, hx⟩ := bind_ok hx
  obtain ⟨_, -, hx⟩ := bind_ok hx
  cases hx
  obtain ⟨_, -, k⟩ := bind_ok k
  obtain ⟨⟨_, _⟩, -, k⟩ := bind_ok k
  obtain ⟨⟨_, _, _⟩, -, k⟩ := bind_ok k
  cases k
  exact (key_some (must_ok hy)).2
end Rations
end Refine.RimeEarned
