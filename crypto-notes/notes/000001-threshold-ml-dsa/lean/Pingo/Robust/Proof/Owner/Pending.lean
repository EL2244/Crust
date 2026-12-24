import Common.Tools.OracleTable
import Common.Hops.Proof.Basic

/-! # Rare values of a random oracle that are judged against other values, drawn or not yet drawn

Each point `z` has a program `c z` that reads other points, and a test of the value at `z` against its result. A run may draw
these other points before or after `z`. The proof charges each new point the mean of its test over the values that are not yet drawn.
No later call changes this mean, so `n` calls cost `n ε`. -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The chance of a true result from the table `T`. -/
def chance (G : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) G T) fun r => ind r.1

lemma chance_call (G : Prog Z V Prop) (x : Z) (T : Tab V) : mean (ro ν x T) (fun r => chance ν G r.2) = chance ν G T := by
  rcases h : T x with _ | v
  · rw [ro_none ν h, mean_map]
    exact (ro_early ν x G T h fun _ _ _ => rfl).symm
  · rw [ro_some ν h, mean_pure]

lemma mean_tsum (p : PMF α) (g : Z → α → ℝ≥0∞) : mean p (fun a => ∑' z, g z a) = ∑' z, mean p (g z) := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

lemma pending (G : Z → Prog Z V Prop) {ε : ℝ≥0∞} (hG : ∀ z T, T z = none → chance ν (G z) T ≤ ε) (p : Prog Z V α) {n : ℕ}
    (hp : Law.Calls (fun _ => true) p n) :
    mean (lawWith (ro ν) p fun _ => none) (fun r => ∑' z, ind (r.2 z ≠ none) * chance ν (G z) r.2) ≤ n * ε := by
  have := mean_lawWith_le_calls (h := ro ν) (Ψ := fun T => ∑' z, ind (T z ≠ none) * chance ν (G z) T) (δ := ε)
    (Inv := fun _ _ => True) (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => ?_) hp
    (Prog.Calls.none p 0).law (s := fun _ => none) trivial
  · simpa using this
  simp only [Bool.toNat_true, Nat.cast_one, one_mul]
  by_cases h : T x = none
  swap
  · obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.1 h
    rw [ro_some ν h, mean_pure]
    exact le_self_add
  calc _ ≤ mean (ro ν x T) fun r => ∑' z, ind (T z ≠ none) * chance ν (G z) r.2 + chance ν (G x) r.2 := by
        refine mean_mono _ fun r hr => ?_
        rw [← tsum_ite_eq x fun _ => chance ν (G x) r.2, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun z => ?_
        by_cases c : z = x
        · subst c
          rw [if_pos rfl]
          exact (mul_le_of_le_one_left' (ind_le_one _)).trans le_add_self
        · rw [(mem_ro ν hr).1, update_of_ne c]
          exact le_self_add
    _ ≤ _ := by
        rw [mean_add, mean_tsum, chance_call]
        simp only [mean_mul, chance_call]
        exact add_le_add_right (hG x T h) _

/-- The table `T'` keeps the values of `T`. -/
def Extends (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
/-- On the table `T` the program draws nothing new and returns `b`. -/
def Gives (c : Prog Z V β) (T : Tab V) (b : β) : Prop := lawWith (ro ν) c T = .pure (b, T)

variable {ν}
lemma Extends.trans {T T' T'' : Tab V} (h : Extends T T') (h' : Extends T' T'') : Extends T T'' :=
  fun z v e => h' z v (h z v e)

lemma extends_run {p : Prog Z V α} {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support) : Extends T r.2 := by
  refine lawWith_inv (Inv := Extends T) (fun x s hs y hy z v e => ?_) p (fun _ _ e => e) r hr
  obtain ⟨a, b⟩ := mem_ro ν hy
  rw [a]
  by_cases c : z = x
  · subst c
    rw [update_self, b v (hs z v e)]
  · rw [update_of_ne c, hs z v e]

lemma read_call {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (lawWith (ro ν) (call z) T).support) : r.2 z = some r.1 := by
  rw [lawWith_call] at hr
  rw [(mem_ro ν hr).1, update_self]

lemma gives_call {z : Z} {T : Tab V} {v : V z} (h : T z = some v) : Gives ν (call z) T v :=
  (lawWith_call ..).trans (ro_some ν h)

lemma gives_each {n : ℕ} {c : Fin n → Prog Z V β} {T : Tab V} {b : Fin n → β} (h : ∀ i, Gives ν (c i) T (b i)) :
    Gives ν (each n c) T b := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, T)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Gives, each_succ, lawWith_seq, h 0, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, T)) (Fin.cons_self_tail b)

/-- What each of several programs leaves in the table stays there. -/
lemma read_each {n : ℕ} {c : Fin n → Prog Z V β} {P : Fin n → β → Tab V → Prop}
    (h : ∀ i T, ∀ r ∈ (lawWith (ro ν) (c i) T).support, ∀ T', Extends r.2 T' → P i r.1 T') {T : Tab V} :
    ∀ r ∈ (lawWith (ro ν) (each n c) T).support, ∀ i T', Extends r.2 T' → P i (r.1 i) T' := by
  induction n generalizing T with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr i T' e
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h 0 T x hx T' ((extends_run hy).trans e)
    · exact ih (P := fun i => P i.succ) (fun i => h i.succ) y hy i T' e

variable (ν)
/-- **Rare values against pending values.** Let `c z` not read `z`, and let a new value at `z` meet `B z b` with chance at most `ε` for each `b`.
An event that needs a point whose value meets `B` on the result of its program has chance at most `n ε` in a run with `n` calls. -/
theorem rare_pending (c : Z → Prog Z V β) (hc : ∀ z, Law.Calls (· = z) (c z) 0) (B : (z : Z) → β → V z → Prop) {ε : ℝ≥0∞}
    (hB : ∀ z b, mean (ν z) (fun v => ind (B z b v)) ≤ ε) (p : Prog Z V Prop) {n : ℕ} (hp : Law.Calls (fun _ => true) p n)
    (win : ∀ r ∈ (lawWith (ro ν) p fun _ => none).support, r.1 → ∃ z v b, r.2 z = some v ∧ Gives ν (c z) r.2 b ∧ B z b v) :
    (Env.random ν).law p True ≤ n * ε := by
  refine le_trans ?_ (pending ν (fun z => c z >>= fun b => call z >>= fun v => pure (B z b v)) (fun z T h => ?_) p hp)
  · rw [Env.law_true]
    refine (mean_pure _ _).le.trans (mean_mono _ fun r hr => ?_)
    by_cases w : r.1
    · obtain ⟨z, v, b, e, g, hb⟩ := win r hr w
      refine le_trans ?_ (ENNReal.le_tsum z)
      rw [chance, mean_lawWith_seq, g, mean_pure, mean_lawWith_call_seq, ro_some ν e, mean_pure, mean_lawWith_pure,
        ind_pos w, ind_pos hb, ind_pos (by simp [e]), one_mul]
    · rw [ind_neg w]
      exact zero_le
  · rw [chance, mean_lawWith_seq]
    refine mean_le _ fun r hr => ?_
    obtain ⟨m, -, e⟩ := lawWith_inv_calls (h := ro ν) (Inv := fun m T => m = 0 ∧ T z = none) (fun x s m l i y hy => by
      have : x ≠ z := by rintro rfl; simp [i.1] at l
      exact ⟨by simp [i.1], by rw [(mem_ro ν hy).1, update_of_ne this.symm, i.2]⟩) (hc z) ⟨rfl, h⟩ r hr
    rw [mean_lawWith_call_seq, ro_none ν e, mean_map]
    simpa only [mean_lawWith_pure] using hB z r.1

end Pingo.Robust.Proof.Owner
