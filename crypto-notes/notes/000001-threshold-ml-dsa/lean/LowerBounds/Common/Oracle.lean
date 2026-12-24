import Common.Oracle
/-! # Runs, the points they query, and uniform oracles

The lower bounds of this folder speak of one run of a program whose calls go to an oracle. This file gives that run
with the oracle fixed, together with the list of points that it queried, in two forms: for deterministic query trees
(`Tree`, with `Tree.run` and `Tree.tr`), and for the programs of `Common.Prog`, which may also draw (`runT`). It proves
that a run which never queries a point cannot see the oracle's value there (`Tree.run_update`, `runT_update`): this is
the omitted-query argument in its plainest form. It then gives three facts on uniform choices: an event's probability
is a count (`unif_event`), a bijection keeps counts and the uniform distribution (`count_bij`, `map_unif`, with swaps of
two values as a case), and redrawing one value of a uniform oracle leaves it uniform (`resample`).

An oracle that is drawn whole at the start stands for a random oracle on a finite set of points, such as the challenge
points $(\mu, \mathbf{w}_1)$ that a bound speaks of, with every other input and every coin fixed. Several oracles are
one oracle on a sigma type of points. -/
noncomputable section
namespace LowerBounds.Oracle
open Classical Function Common
open scoped ENNReal

/-! ## Deterministic query trees -/

/-- A deterministic program that queries an oracle `X → Y` and returns a value of `O`. Each query carries a tag of `L`,
such as whether an honest party or the adversary made it. Coins, if any, are fixed in the tree. -/
inductive Tree (L X Y O : Type) : Type
  | ret (o : O)
  | ask (l : L) (x : X) (k : Y → Tree L X Y O)

namespace Tree
variable {L X Y O : Type}

/-- The result of the run when the oracle is `H`. -/
def run (H : X → Y) : Tree L X Y O → O
  | ret o => o
  | ask _ x k => run H (k (H x))

/-- The points that the run queries, in order, each with its tag. -/
def tr (H : X → Y) : Tree L X Y O → List (X × L)
  | ret _ => []
  | ask l x k => (x, l) :: tr H (k (H x))

/-- Two oracles that agree on the points of a run give the same run. -/
theorem run_congr (H H' : X → Y) : ∀ P : Tree L X Y O, (∀ q ∈ tr H P, H q.1 = H' q.1) →
    run H P = run H' P ∧ tr H P = tr H' P
  | ret o, _ => ⟨rfl, rfl⟩
  | ask l x k, h => by
    have hx : H x = H' x := h (x, l) (by simp [tr])
    have ih := run_congr H H' (k (H x)) fun q hq => h q (by simp [tr, hq])
    simp only [run, tr, ← hx]; exact ⟨ih.1, by rw [ih.2]⟩

/-- **A skipped point.** If the run never queries `x`, changing the oracle at `x` changes neither the result nor the
points queried. -/
theorem run_update [DecidableEq X] (H : X → Y) (x : X) (y : Y) (P : Tree L X Y O) (h : ∀ q ∈ tr H P, q.1 ≠ x) :
    run (update H x y) P = run H P ∧ tr (update H x y) P = tr H P := by
  have := run_congr H (update H x y) P fun q hq => (update_of_ne (h q hq) y H).symm
  exact ⟨this.1.symm, this.2.symm⟩

/-- The first `t + 1` points of a run depend only on the answers to the first `t`. -/
theorem tr_take_congr (H H' : X → Y) : ∀ (P : Tree L X Y O) (t : ℕ),
    (∀ q ∈ (tr H P).take t, H q.1 = H' q.1) → (tr H P).take (t + 1) = (tr H' P).take (t + 1)
  | ret o, _, _ => rfl
  | ask l x k, 0, _ => by simp [tr]
  | ask l x k, t + 1, h => by
    have hx : H x = H' x := h (x, l) (by simp [tr])
    simp only [tr, List.take_succ_cons]
    rw [← hx, tr_take_congr H H' (k (H x)) t fun q hq => h q (by simp [tr, hq])]

/-- The same program as a `Common.Prog` that draws nothing; the tags are dropped. -/
def toProg : Tree L X Y O → Prog X (fun _ => Y) O
  | ret o => .ret o
  | ask _ x k => .ask x fun y => toProg (k y)
end Tree


namespace Tree
variable {L X Y O O' L' X' : Type}

/-- Runs `P`, then the program that its result names. -/
def bind : Tree L X Y O → (O → Tree L X Y O') → Tree L X Y O'
  | ret o, f => f o
  | ask l x k, f => ask l x fun y => bind (k y) f

/-- Applies `f` to the result. -/
def map (f : O → O') (P : Tree L X Y O) : Tree L X Y O' := P.bind fun o => ret (f o)

/-- The same program with each tag replaced by `tag` of it and each point by `e` of it, such as the point `x` of one
message's row becoming the point `(μ, x)` of the whole oracle. -/
def relabel (tag : L → L') (e : X → X') : Tree L X Y O → Tree L' X' Y O
  | ret o => ret o
  | ask l x k => ask (tag l) (e x) fun y => relabel tag e (k y)

/-- The same program, which also returns each query it made, in order, with its tag and its answer. -/
def logged : Tree L X Y O → Tree L X Y (O × List (X × L × Y))
  | ret o => ret (o, [])
  | ask l x k => ask l x fun y => (logged (k y)).map fun r => (r.1, (x, l, y) :: r.2)

/-- Runs `n` programs in turn and collects their results. -/
def all : (n : ℕ) → (Fin n → Tree L X Y O) → Tree L X Y (Fin n → O)
  | 0, _ => ret Fin.elim0
  | n + 1, f => (f 0).bind fun a => (all n fun i => f i.succ).map (Fin.cons a)

theorem run_bind (H : X → Y) (P : Tree L X Y O) (f : O → Tree L X Y O') :
    run H (P.bind f) = run H (f (run H P)) := by
  induction P with
  | ret o => rfl
  | ask l x k ih => exact ih (H x)

theorem tr_bind (H : X → Y) (P : Tree L X Y O) (f : O → Tree L X Y O') :
    tr H (P.bind f) = tr H P ++ tr H (f (run H P)) := by
  induction P with
  | ret o => rfl
  | ask l x k ih => simp [bind, tr, run, ih]

theorem run_map (H : X → Y) (f : O → O') (P : Tree L X Y O) : run H (P.map f) = f (run H P) := by
  simp [map, run_bind, run]

theorem tr_map (H : X → Y) (f : O → O') (P : Tree L X Y O) : tr H (P.map f) = tr H P := by
  simp [map, tr_bind, tr]

theorem run_relabel (H : X' → Y) (tag : L → L') (e : X → X') (P : Tree L X Y O) :
    run H (P.relabel tag e) = run (H ∘ e) P := by
  induction P with
  | ret o => rfl
  | ask l x k ih => exact ih (H (e x))

theorem tr_relabel (H : X' → Y) (tag : L → L') (e : X → X') (P : Tree L X Y O) :
    tr H (P.relabel tag e) = (tr (H ∘ e) P).map fun q => (e q.1, tag q.2) := by
  induction P with
  | ret o => rfl
  | ask l x k ih => simp [relabel, tr, ih]

theorem run_logged (H : X → Y) (P : Tree L X Y O) :
    run H P.logged = (run H P, (tr H P).map fun q => (q.1, q.2, H q.1)) := by
  induction P with
  | ret o => rfl
  | ask l x k ih => simp [logged, run, tr, run_map, ih]

theorem run_all (H : X → Y) : ∀ (n : ℕ) (f : Fin n → Tree L X Y O), run H (all n f) = fun i => run H (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    rw [all, run_bind, run_map, run_all H n]
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

theorem tr_all (H : X → Y) : ∀ (n : ℕ) (f : Fin n → Tree L X Y O),
    tr H (all n f) = (List.ofFn fun i => tr H (f i)).flatten
  | 0, _ => rfl
  | n + 1, f => by rw [all, tr_bind, tr_map, tr_all H n, List.ofFn_succ, List.flatten_cons]

theorem tr_logged (H : X → Y) (P : Tree L X Y O) : tr H P.logged = tr H P := by
  induction P with
  | ret o => rfl
  | ask l x k ih => simp [logged, tr, tr_map, ih]
end Tree

/-! ## Probability as a share -/

/-- The probability of `E` when the point is drawn uniformly from a finite type: the share of the points where it holds. -/
def pr {α : Type} [Fintype α] (E : α → Prop) : ℝ := ((Finset.univ.filter E).card : ℝ) / Fintype.card α

/-! ## Runs of programs that may draw -/
section Run
variable {Z α : Type} {V : Z → Type}

/-- One run with the oracles fixed to `g`: the distribution of the result together with the points queried, in order. -/
def runT (g : (z : Z) → V z) : Prog Z V α → PMF (α × List Z)
  | .ret a => .pure (a, [])
  | .draw p k => p.bind fun b => runT g (k b)
  | .ask z k => (runT g (k (g z))).map fun r => (r.1, z :: r.2)

/-- Forgetting the list of points gives `Common.fixed`. -/
theorem runT_fst (g : (z : Z) → V z) (p : Prog Z V α) : (runT g p).map Prod.fst = fixed g p := by
  induction p with
  | ret a => simp [runT, fixed, PMF.pure_map]
  | draw q k ih => simp only [runT, fixed, PMF.map_bind, ih]
  | ask z k ih => rw [runT, fixed, PMF.map_comp]; exact ih _

/-- A tree's run, as a program, is certain. -/
theorem runT_toProg {L X Y O : Type} (H : X → Y) (P : Tree L X Y O) :
    runT H P.toProg = PMF.pure (P.run H, (P.tr H).map Prod.fst) := by
  induction P with
  | ret o => rfl
  | ask l x k ih => simp [runT, Tree.toProg, Tree.run, Tree.tr, ih, PMF.pure_map]

/-- **A skipped point.** A run that never queries `x` has the same probability whatever the oracle answers at `x`. -/
theorem runT_update (g : (z : Z) → V z) (x : Z) (v : V x) (p : Prog Z V α) {a : α} {l : List Z} (h : x ∉ l) :
    runT (update g x v) p (a, l) = runT g p (a, l) := by
  induction p generalizing a l with
  | ret b => rfl
  | draw q k ih => simp only [runT, PMF.bind_apply]; congr 1; ext b; rw [ih b h]
  | ask z k ih =>
    simp only [runT, PMF.map_apply]
    congr 1; ext ⟨b, l'⟩
    by_cases hr : (a, l) = (b, z :: l')
    · have hl : l = z :: l' := (Prod.mk.inj hr).2
      have hz : z ≠ x := by rintro rfl; exact h (hl ▸ List.mem_cons_self ..)
      have hx : x ∉ l' := fun m => h (hl ▸ List.mem_cons_of_mem _ m)
      simp only [if_pos hr, update_of_ne hz]
      exact ih _ hx
    · simp only [if_neg hr]

/-- The runs that avoid `x` and meet `E` have the same probability whatever the oracle answers at `x`. -/
theorem avoid_update (g : (z : Z) → V z) (x : Z) (v : V x) (p : Prog Z V α) (E : α × List Z → Prop) :
    (runT (update g x v) p).toOuterMeasure {r | x ∉ r.2 ∧ E r} =
      (runT g p).toOuterMeasure {r | x ∉ r.2 ∧ E r} := by
  simp only [PMF.toOuterMeasure_apply]
  congr 1; ext ⟨a, l⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · exact runT_update g x v p h.1
  · rfl

/-- A program that makes at most `m` calls on each path queries at most `m` points in any run. -/
theorem runT_length (g : (z : Z) → V z) (p : Prog Z V α) (m : ℕ) (hp : p.Calls (fun _ => true) m) :
    ∀ r ∈ (runT g p).support, r.2.length ≤ m := by
  induction p generalizing m with
  | ret a => intro r hr; simp [runT] at hr; simp [hr]
  | draw q k ih =>
    intro r hr
    rw [runT, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    exact ih b m (hp b) r hb
  | ask z k ih =>
    intro r hr
    rw [runT, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have h1 : 1 ≤ m := by simpa using hp.1
    have := ih (g z) (m - 1) (by simpa using hp.2 (g z)) r' hr'
    simp only [List.length_cons]; omega
end Run

/-! ## Uniform choices -/
section Uniform
variable {β : Type} [Fintype β] [Nonempty β]

/-- Under a uniform choice, an event's probability is the share of the points where it holds. -/
theorem unif_event (E : β → Prop) :
    (unif β).toOuterMeasure {b | E b} = (Finset.univ.filter E).card / Fintype.card β := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_ofFinset]
  rfl

omit [Nonempty β] in
/-- A bijection keeps counts: an event and its pull-back along a bijection hold at equally many points. -/
theorem count_bij {Φ : β → β} (hΦ : Bijective Φ) (E : β → Prop) :
    (Finset.univ.filter fun b => E (Φ b)).card = (Finset.univ.filter E).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.ofBijective Φ hΦ).subtypeEquiv fun _ => Iff.rfl)

/-- A bijection of a finite type keeps the uniform distribution. -/
theorem map_unif {Φ : β → β} (hΦ : Bijective Φ) : (unif β).map Φ = unif β := by
  ext b
  obtain ⟨a, rfl⟩ := hΦ.2 b
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'
    simp [hΦ.1.eq_iff, Ne.symm ha']

/-- Swapping the values of a uniform oracle at two points leaves it uniform. -/
theorem swap_unif {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [Nonempty Y] (x y : Z) :
    (unif (Z → Y)).map (fun g => g ∘ Equiv.swap x y) = unif (Z → Y) := by
  apply map_unif
  apply Involutive.bijective
  intro g; funext z; simp

variable {Z : Type} {V : Z → Type} [Fintype Z] [DecidableEq Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]

/-- Redrawing the value of a uniform oracle at one point leaves it uniform. -/
theorem resample (x : Z) :
    ((unif ((z : Z) → V z)).bind fun g => (unif (V x)).map fun v => update g x v) = unif ((z : Z) → V z) := by
  -- The map (g, v) ↦ (update g x v, g x) undoes itself, so it permutes the pairs.
  let Ψ : ((z : Z) → V z) × V x → ((z : Z) → V z) × V x := fun p => (update p.1 x p.2, p.1 x)
  have hΨ : Involutive Ψ := by
    rintro ⟨g, v⟩; simp [Ψ]
  ext f
  set c : ℝ≥0∞ := (Fintype.card ((z : Z) → V z) : ℝ≥0∞)⁻¹ * (Fintype.card (V x) : ℝ≥0∞)⁻¹ with hc
  have step : ∀ g, (unif ((z : Z) → V z)) g * ((unif (V x)).map fun v => update g x v) f =
      ∑ v : V x, if f = (Ψ (g, v)).1 then c else 0 := by
    intro g
    rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [PMF.uniformOfFintype_apply, Ψ, hc]
    split_ifs <;> simp
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_congr rfl fun g _ => step g]
  rw [← Fintype.sum_prod_type' (f := fun g v => if f = (Ψ (g, v)).1 then c else 0)]
  rw [show (∑ p : ((z : Z) → V z) × V x, if f = (Ψ p).1 then c else 0) =
      ∑ p : ((z : Z) → V z) × V x, if f = p.1 then c else 0 from
    Equiv.sum_comp hΨ.toPerm (fun p => if f = p.1 then c else 0)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single f]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PMF.uniformOfFintype_apply, hc]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  · intro g _ hg; simp [Ne.symm hg]
  · simp
end Uniform
end LowerBounds.Oracle
