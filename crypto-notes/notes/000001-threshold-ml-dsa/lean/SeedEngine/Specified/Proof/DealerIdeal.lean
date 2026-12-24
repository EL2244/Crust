import SeedEngine.Specified.Proof.DealerSteps
/-! Uniform names and keys give the ideal step on dealt pair keys, until a name repeats. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Deals
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing Promise
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {P : Setup.Setting} (D : Dealing P)

/-- The keys that corrupt holders see come from `k`, and the others from `t`. -/
def merge (τ : P.Terms) (k t : Dealt P → P.K) : Dealt P → P.K := fun y => if Shown τ y then k y else t y
/-- A run of the simulator with the hidden keys of its name. -/
def filled (N : Names P) : Taker P → Taker P
  | .sent h k => .sent h (merge h.terms k ((N h.name).getD 0))
  | .stored h k => .stored h (merge h.terms k ((N h.name).getD 0))
  | r => r

/-- The run has joined its name with all honest holders. -/
structure Joined (f : P.Func) (N : Names P) (K : P.Dg → Dealt P → P.K) (m : P.Id) (h : P.Head) (k : Dealt P → P.K) : Prop where
  opened : f.opened m = some (h.party, h.terms)
  name : f.name m = some h.name
  table : N h.name ≠ none
  keys : k = K h.name
  honest : h.party ∉ P.corrupt
  holds : h.party ∈ P.holders h.terms
  all : ∀ j ∈ P.holders h.terms, j ∉ P.corrupt → ∃ m', f.opened m' = some (j, h.terms) ∧ f.name m' = some h.name

/-- The ideal step follows the run. -/
def Fit (f : P.Func) (N : Names P) (K : P.Dg → Dealt P → P.K) (m : P.Id) : Taker P → Prop
  | .unused => f.opened m = none ∧ f.name m = none ∧ ¬ f.stored m
  | .waiting i τ => f.opened m = some (i, τ) ∧ f.name m = none ∧ ¬ f.stored m
  | .sent h k => Joined f N K m h k ∧ ¬ f.stored m
  | .stored h k => Joined f N K m h k ∧ f.stored m ∧ f.named h.name ≠ none

/-- Both worlds agree, and `n` of `d` deals are left. -/
structure Agree (d n : ℕ) (u : St P × Tab (Hash.Ans D)) (v : Far D × Names P) : Prop where
  tab : u.2 = v.1.1.2
  runs : ∀ m, u.1.2 m = filled v.2 (v.1.1.1.2 m)
  fit : ∃ K, (∀ m, Fit v.1.2 v.2 K m (v.1.1.1.2 m)) ∧ ∀ x w, v.1.2.named x = some w → w = values D x (K x) ∧ v.2 x ≠ none
  size : Tab.size v.2 + n ≤ d

variable {f f' : P.Func} {N N' : Names P} {K K' : P.Dg → Dealt P → P.K} {m : P.Id} {r : Taker P}

theorem Joined.mono {h k} (j : Joined f N K m h k) (l : Le f f') (t : N' h.name = N h.name) (e : K' h.name = K h.name) :
    Joined f' N' K' m h k :=
  ⟨l.opened _ _ j.opened, l.name _ _ j.name, t ▸ j.table, e ▸ j.keys, j.honest, j.holds, fun i a b =>
    let ⟨m', c, d⟩ := j.all i a b; ⟨m', l.opened _ _ c, l.name _ _ d⟩⟩
theorem Fit.mono (j : Fit f N K m r) (l : Le f f') (a : f'.opened m = f.opened m) (b : f'.name m = f.name m)
    (c : f'.stored m ↔ f.stored m) (t : ∀ x, N x ≠ none → N' x = N x ∧ K' x = K x) : Fit f' N' K' m r := by
  cases r with
  | unused | waiting => exact ⟨a.trans j.1, b.trans j.2.1, fun e => j.2.2 (c.1 e)⟩
  | sent h k => exact ⟨j.1.mono l (t _ j.1.table).1 (t _ j.1.table).2, fun e => j.2 (c.1 e)⟩
  | stored h k =>
    refine ⟨j.1.mono l (t _ j.1.table).1 (t _ j.1.table).2, c.2 j.2.1, ?_⟩
    obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 j.2.2
    rw [l.named _ _ e]; nofun
theorem Fit.filled (j : Fit f N K m r) (t : ∀ x, N x ≠ none → N' x = N x) : filled N' r = filled N r := by
  cases r with
  | unused | waiting => rfl
  | sent h k | stored h k => simp only [Deals.filled, t _ j.1.table]
theorem Fit.named (j : Fit f N K m r) {x} (e : f.name m = some x) : N x ≠ none := by
  cases r with
  | unused | waiting => exact absurd (j.2.1.symm.trans e) nofun
  | sent h k | stored h k => exact Option.some.inj (j.1.name.symm.trans e) ▸ j.1.table
theorem filled_unused : filled N r = .unused ↔ r = .unused := by cases r <;> simp [filled]
theorem filled_waiting {i τ} : filled N r = .waiting i τ ↔ r = .waiting i τ := by cases r <;> simp [filled]
theorem filled_stored {h} : (∃ k, filled N r = .stored h k) ↔ ∃ k, r = .stored h k := by cases r <;> simp [filled]

/-- Under a new name all runs of a deal join. -/
theorem joins_eq {runs : P.H → P.Id} {x τ} {l : List P.H} (nd : l.Nodup) (a : ∀ j ∈ l, f.opened (runs j) = some (j, τ) ∧ f.name (runs j) = none)
    (b : ∀ m, f.name m = some x → ∃ i ∉ l, f.opened m = some (i, τ)) :
    joins runs x l f = { f with name := fun m => if ∃ j ∈ l, runs j = m then some x else f.name m } := by
  induction l generalizing f with
  | nil => simp [joins]
  | cons j l ih =>
    obtain ⟨o, n⟩ := a j (List.mem_cons_self ..)
    have nj := (List.nodup_cons.1 nd).1
    have e : next (.inr (.join (runs j) x)) f = { f with name := update f.name (runs j) (some x) } := by
      refine if_pos ⟨n, j, τ, o, fun m' i' τ' c d => ?_⟩
      obtain ⟨i, hi, e⟩ := b m' c
      cases e.symm.trans d
      exact ⟨rfl, fun k => hi (k ▸ List.mem_cons_self ..)⟩
    have ne {i} (hi : i ∈ l) : runs i ≠ runs j := fun k => by
      have := (a i (List.mem_cons_of_mem _ hi)).1
      rw [k, o] at this; cases this; exact nj hi
    rw [joins, List.foldl_cons, e]
    refine (ih (f := { f with name := update f.name (runs j) (some x) }) (List.nodup_cons.1 nd).2 (fun i hi => ⟨(a i (List.mem_cons_of_mem _ hi)).1, ?_⟩) fun m c => ?_).trans ?_
    · exact (update_of_ne (ne hi) ..).trans (a i (List.mem_cons_of_mem _ hi)).2
    · by_cases k : m = runs j
      · exact ⟨j, nj, k ▸ o⟩
      · obtain ⟨i, hi, e⟩ := b m ((update_of_ne k ..).symm.trans c)
        exact ⟨i, fun z => hi (List.mem_cons_of_mem _ z), e⟩
    · congr 1
      funext m
      by_cases k : runs j = m
      · subst k; simp
      · simp [k, Ne.symm k]

/-- Keys from two uniform tables are uniform. -/
theorem mean_merge (τ : P.Terms) (φ : (Dealt P → P.K) → ℝ≥0∞) :
    mean (unif (Dealt P → P.K)) φ = mean (unif (Dealt P → P.K)) fun k => mean (unif (Dealt P → P.K)) fun t => φ (merge τ k t) := by
  let g (z : (Dealt P → P.K) × (Dealt P → P.K)) := (merge τ z.1 z.2, merge τ z.2 z.1)
  have inv : Involutive g := fun z => Prod.ext (funext fun y => by simp only [g, merge]; split_ifs <;> rfl)
    (funext fun y => by simp only [g, merge]; split_ifs <;> rfl)
  have h := mean_unif_equiv inv.toPerm fun z => φ z.1
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

end SeedEngine.Specified.Proof.Deals
