import ExactSeeds.SlotBatch.Proof.Joined.RelRules
import ExactSeeds.Proof.RulesBase
/-! # Single changes of a memory under other numbers of batches -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common
open Protocol (Local Hold Item Run partsOf newOf)

variable {N : ℕ} {φ : ℕ → ℕ} {n : ℕ} {p p' : Local N}

/-- The numbers below `n` stay apart. -/
def Apart (φ : ℕ → ℕ) (n : ℕ) : Prop := ∀ b < n, ∀ b' < n, φ b = φ b' → b = b'
theorem Apart.name (h : Apart φ n) {x y : Name} (hx : x.1 < n) (hy : y.1 < n) : onName φ x = onName φ y ↔ x = y :=
  ⟨fun e => Prod.ext (h _ hx _ hy (congrArg Prod.fst e)) (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
theorem Apart.mem (h : Apart φ n) {l : List Name} (hl : ∀ x ∈ l, x.1 < n) {x : Name} (hx : x.1 < n) :
    onName φ x ∈ l.map (onName φ) ↔ x ∈ l := by
  rw [List.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => (h.name (hl y hy) hx).1 e ▸ hy, fun m => ⟨x, m, rfl⟩⟩
theorem Apart.idxOf (h : Apart φ n) {l : List Name} (hl : ∀ x ∈ l, x.1 < n) {x : Name} (hx : x.1 < n) :
    (l.map (onName φ)).idxOf (onName φ x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have := h.name (hl y List.mem_cons_self) hx
    by_cases e : y = x
    · subst e; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (mt this.1 e), List.idxOf_cons_ne _ e,
        ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]
theorem Apart.nodup (h : Apart φ n) {l : List Name} (hl : ∀ x ∈ l, x.1 < n) : (l.map (onName φ)).Nodup ↔ l.Nodup :=
  ⟨List.Nodup.of_map _, List.Nodup.map_on fun x hx y hy => (h.name (hl x hx) (hl y hy)).1⟩
theorem not_mem_outside {l : List Name} (hl : ∀ x ∈ l, x.1 < n) {b' j : ℕ} (ho : ∀ b < n, φ b ≠ b') :
    (b', j) ∉ l.map (onName φ) := fun m => by
  obtain ⟨y, hy, e⟩ := List.mem_map.1 m
  exact ho _ (hl y hy) (congrArg Prod.fst e)
theorem onHold_free {k : Item} {x : Hold} : onHold φ k x = .free ↔ x = .free := by cases x <;> simp [onHold]
theorem onHold_gate {x : Hold} {m : ℕ} : onHold φ .gate x = .locked m ↔ x = .locked m := by cases x <;> simp [onHold]

namespace Minds
variable (h : Minds φ n p p')
include h
theorem hold {x : Name} (hx : x.1 < n) (k : Item) : p'.hold k (onName φ x) = onHold φ k (p.hold k x) := (h.within _ hx).1 k _
theorem ready {x : Name} (hx : x.1 < n) : p'.ready (onName φ x) = p.ready x := (h.within _ hx).2.1 _
theorem bound_iff {as : List Name} (ha : ∀ x ∈ as, x.1 < n) {x : Name} (hx : x.1 < n) (k : Item) :
    (∃ a ∈ as.map (onName φ), p'.hold k (onName φ x) = .bound a) ↔ ∃ a ∈ as, p.hold k x = .bound a := by
  rw [h.hold hx]
  cases e : p.hold k x with
  | bound a =>
    simp only [onHold, Hold.bound.injEq, exists_eq_right']
    exact Apart.mem h.inj ha (h.inside.1 k x a e)
  | _ => simp [onHold]
theorem locked_iff {x : Name} (hx : x.1 < n) {k : Item} (hk : k ≠ .gate) {b : ℕ} (hb : b < n) :
    p'.hold k (onName φ x) = .locked (φ b) ↔ p.hold k x = .locked b := by
  rw [h.hold hx]
  cases e : p.hold k x with
  | locked m =>
    simp only [onHold, if_neg hk, Hold.locked.injEq]
    exact ⟨h.inj _ (h.inside.2.1 k x m hk e) _ hb, fun e => e ▸ rfl⟩
  | _ => simp [onHold]
theorem run (m : ℕ) : p'.runs[m]? = p.runs[m]?.map fun u => { u with req := onRun φ u.req } := by
  rw [h.runs, List.getElem?_map]
theorem names {u : Run N} (hu : u ∈ p.runs) : (∀ x ∈ u.req.attempts, x.1 < n) ∧ ∀ x ∈ u.req.gates, x.1 < n :=
  ⟨fun x hx => h.inside.2.2 u hu x (List.mem_append_left _ hx), fun x hx => h.inside.2.2 u hu x (List.mem_append_right _ hx)⟩

theorem holdIf {P P' : Item → Name → Prop} {v v' : Item → Name → Hold} {d : ∀ k x, Decidable (P k x)}
    {d' : ∀ k x, Decidable (P' k x)} (hP : ∀ k x, x.1 < n → (P' k (onName φ x) ↔ P k x))
    (hv : ∀ k x, x.1 < n → P k x → v' k (onName φ x) = onHold φ k (v k x))
    (ho : ∀ b', (∀ b < n, φ b ≠ b') → ∀ k j, P' k (b', j) → v' k (b', j) = .gone)
    (ha : ∀ k x, n ≤ x.1 → P k x → v k x = .gone) (hb : ∀ k x a, P k x → v k x = .bound a → a.1 < n)
    (hl : ∀ k x b, k ≠ .gate → P k x → v k x = .locked b → b < n) :
    Minds φ n { p with hold := fun k x => @ite _ (P k x) (d k x) (v k x) (p.hold k x) }
      { p' with hold := fun k x => @ite _ (P' k x) (d' k x) (v' k x) (p'.hold k x) } where
  inj := h.inj
  approves := h.approves
  tokens := h.tokens
  runs := h.runs
  within b l := by
    refine ⟨fun k j => ?_, (h.within b l).2⟩
    by_cases c : P k (b, j)
    · exact (if_pos ((hP k (b, j) l).2 c)).trans ((hv k (b, j) l c).trans (congrArg _ (if_pos c).symm))
    · exact (if_neg (mt (hP k (b, j) l).1 c)).trans (((h.within b l).1 k j).trans (congrArg _ (if_neg c).symm))
  outside b' o := by
    refine ⟨fun k j => ?_, (h.outside b' o).2⟩
    by_cases c : P' k (b', j)
    · exact (if_pos c).trans (ho b' o k j c)
    · exact (if_neg c).trans ((h.outside b' o).1 k j)
  above b l := by
    refine ⟨fun k j => ?_, (h.above b l).2⟩
    by_cases c : P k (b, j)
    · exact (if_pos c).trans (ha k (b, j) l c)
    · exact (if_neg c).trans ((h.above b l).1 k j)
  inside := by
    refine ⟨fun k x a e => ?_, fun k x b hk e => ?_, h.inside.2.2⟩
    · by_cases c : P k x
      · exact hb k x a c ((if_pos c).symm.trans e)
      · exact h.inside.1 k x a ((if_neg c).symm.trans e)
    · by_cases c : P k x
      · exact hl k x b hk c ((if_pos c).symm.trans e)
      · exact h.inside.2.1 k x b hk ((if_neg c).symm.trans e)
/-- Items are erased. -/
theorem erase {P P' : Item → Name → Prop} {d : ∀ k x, Decidable (P k x)} {d' : ∀ k x, Decidable (P' k x)}
    (hP : ∀ k x, x.1 < n → (P' k (onName φ x) ↔ P k x)) :
    Minds φ n { p with hold := fun k x => @ite _ (P k x) (d k x) .gone (p.hold k x) }
      { p' with hold := fun k x => @ite _ (P' k x) (d' k x) .gone (p'.hold k x) } :=
  h.holdIf hP (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ e => nomatch e)
    fun _ _ _ _ _ e => nomatch e
theorem readyIf {P P' : Name → Prop} {v : Bool} {d : ∀ x, Decidable (P x)} {d' : ∀ x, Decidable (P' x)}
    (hP : ∀ x, x.1 < n → (P' (onName φ x) ↔ P x)) (ho : ∀ b', (∀ b < n, φ b ≠ b') → ∀ j, P' (b', j) → v = false)
    (ha : ∀ x, n ≤ x.1 → P x → v = false) :
    Minds φ n { p with ready := fun x => @ite _ (P x) (d x) v (p.ready x) }
      { p' with ready := fun x => @ite _ (P' x) (d' x) v (p'.ready x) } where
  inj := h.inj
  approves := h.approves
  tokens := h.tokens
  runs := h.runs
  within b l := by
    refine ⟨(h.within b l).1, fun j => ?_, (h.within b l).2.2⟩
    by_cases c : P (b, j)
    · exact (if_pos ((hP (b, j) l).2 c)).trans (if_pos c).symm
    · exact (if_neg (mt (hP (b, j) l).1 c)).trans (((h.within b l).2.1 j).trans (if_neg c).symm)
  outside b' o := by
    refine ⟨(h.outside b' o).1, fun j => ?_, (h.outside b' o).2.2⟩
    by_cases c : P' (b', j)
    · exact (if_pos c).trans (ho b' o j c)
    · exact (if_neg c).trans ((h.outside b' o).2.1 j)
  above b l := by
    refine ⟨(h.above b l).1, fun j => ?_, (h.above b l).2.2⟩
    by_cases c : P (b, j)
    · exact (if_pos c).trans (ha (b, j) l c)
    · exact (if_neg c).trans ((h.above b l).2.1 j)
  inside := h.inside
theorem setJoined {b : ℕ} (hb : b < n) (v : Bool) :
    Minds φ n { p with joined := update p.joined b (some v) } { p' with joined := update p'.joined (φ b) (some v) } where
  inj := h.inj
  approves := h.approves
  tokens := h.tokens
  runs := h.runs
  within c l := by
    refine ⟨(h.within c l).1, (h.within c l).2.1, ?_⟩
    by_cases e : c = b
    · subst e; simp
    · simpa [update_of_ne e, update_of_ne (mt (h.inj _ l _ hb) e)] using (h.within c l).2.2
  outside b' o := ⟨(h.outside b' o).1, (h.outside b' o).2.1, (update_of_ne (o b hb).symm _ _).trans (h.outside b' o).2.2⟩
  above c l := ⟨(h.above c l).1, (h.above c l).2.1, (update_of_ne (by omega) _ _).trans (h.above c l).2.2⟩
  inside := h.inside
theorem setRuns {l l' : List (Run N)} (e : l' = l.map fun u => { u with req := onRun φ u.req })
    (hl : ∀ u ∈ l, ∀ x ∈ u.req.attempts ++ u.req.gates, x.1 < n) : Minds φ n { p with runs := l } { p' with runs := l' } :=
  { h with runs := e, inside := ⟨h.inside.1, h.inside.2.1, hl⟩ }
theorem setRun (m : ℕ) {u : Run N} (hu : ∀ x ∈ u.req.attempts ++ u.req.gates, x.1 < n) :
    Minds φ n { p with runs := p.runs.set m u } { p' with runs := p'.runs.set m { u with req := onRun φ u.req } } :=
  h.setRuns (by rw [h.runs, List.map_set]) fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h.inside.2.2 y) fun e => e ▸ hu
theorem addToken (t : Bytes × Finset (Fin N) × Finset (Fin N)) :
    Minds φ n { p with tokens := t :: p.tokens } { p' with tokens := t :: p'.tokens } := { h with tokens := congrArg (t :: ·) h.tokens }
theorem approve (m : Bytes) : Minds φ n { p with approves := m :: p.approves } { p' with approves := m :: p'.approves } :=
  { h with approves := congrArg (m :: ·) h.approves }
end Minds
end ExactSeeds.SlotBatch.Joined.Proof
