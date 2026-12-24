import Selection.Proof.Threshold.Basic
/-! An inequality that holds for all fixed functions holds when the last hash and the `g_j` are random oracles. -/
namespace Selection.Transfer
open Faest
open Faest.Prog hiding pure bind
open Selection.Thr Scheme
variable {S : Scheme} (f : S.Others) {α : Type}

def look (c : S.Cache) : (q : S.All.Q) → Option (S.All.R q)
  | .other q => some (f q)
  | .g j x => c.g.lookup (j, x)
  | .last ι μ ctr => c.last.lookup (ι, μ, ctr)

def put (c : S.Cache) : (q : S.All.Q) → S.All.R q → S.Cache
  | .other _, _ => c
  | .g j x, y => { c with g := ((j, x), y) :: c.g }
  | .last ι μ ctr, y => { c with last := ((ι, μ, ctr), y) :: c.last }

def draw : (q : S.All.Q) → Prog Sig.empty (S.All.R q)
  | .other q => .pure (f q)
  | .g .. => bits _
  | .last .. => bits _

noncomputable def answers : (q : S.All.Q) → List (S.All.R q)
  | .other q => [f q]
  | .g .. => (Enum.elems : List (BitVec _))
  | .last .. => (Enum.elems : List (BitVec _))

def fixed (c : S.Cache) : S.Functions
  | .other q => f q
  | .g j x => (c.g.lookup (j, x)).getD 0
  | .last ι μ ctr => (c.last.lookup (ι, μ, ctr)).getD 0

variable {f}
theorem look_same {c : S.Cache} {q} (h : look f c q = none) (a) : look f (put c q a) q = some a := by
  cases q with
  | other => cases h
  | _ => exact List.lookup_cons_self
theorem look_other {c : S.Cache} {q x} (h : q ≠ x) (a) : look f (put c x a) q = look f c q := by
  cases q <;> cases x <;> first
    | rfl
    | (simp only [look, put, List.lookup_cons]; rw [beq_false_of_ne fun e => h (by cases e; rfl)])
theorem look_mem {c : S.Cache} {q a} (h : look f c q = some a) : a ∈ answers f q ∧ fixed f c q = a := by
  cases q with
  | other => cases h; exact ⟨List.mem_cons_self, rfl⟩
  | _ => exact ⟨Enum.complete (α := BitVec _) a, by simp only [look] at h; simp only [fixed, h]; rfl⟩

variable (f)
def run (p : Prog S.All α) (c : S.Cache) (U : α → Rat) : Rat := ex f (p.simulate S.lazy c) fun r => U r.1

variable {f}
theorem run_unif (n) (k : Fin (n + 1) → Prog S.All α) (c U) : run f (.unif n k) c U = avg fun i => run f (k i) c U := by
  simp only [run, simulate_unif, ex_unif]
theorem run_hit {q a c} (h : look f c q = some a) (k : S.All.R q → Prog S.All α) (U) :
    run f (.query q k) c U = run f (k a) c U := by
  cases q with
  | other => cases h; rfl
  | _ => simp only [look] at h; simp only [run, simulate_query, lazy, h, pure_eq, pure_bind']
theorem run_miss {q c} (h : look f c q = none) (k : S.All.R q → Prog S.All α) (U) :
    run f (.query q k) c U = (draw f q).expect fun a => run f (k a) (put c q a) U := by
  cases q with
  | other => cases h
  | _ =>
    simp only [look] at h
    simp only [run, simulate_query, lazy, h, pure_eq, bind_eq, ex_bind, ex_pure, draw, put, expect_bits,
      ex_samples f (Faest.Thr.samples_bits _)]

theorem run_congr (p : Prog S.All α) (U) {c c'} (h : ∀ q, look f c q = look f c' q) : run f p c U = run f p c' U := by
  induction p generalizing c c' with
  | pure a => rfl
  | unif n k ih => simp only [run_unif]; exact avg_congr fun i => ih i h
  | query q k ih =>
    cases hq : look f c q with
    | some a => rw [run_hit hq, run_hit ((h q).symm.trans hq)]; exact ih a h
    | none =>
      have hq' := (h q).symm.trans hq
      rw [run_miss hq, run_miss hq']
      refine congrArg _ (funext fun a => ih a fun x => ?_)
      by_cases e : x = q
      · subst e; rw [look_same hq, look_same hq']
      · rw [look_other e, look_other e, h]

theorem run_early (p : Prog S.All α) (U) {x c} (hx : look f c x = none) :
    run f p c U = (draw f x).expect fun b => run f p (put c x b) U := by
  induction p generalizing c with
  | pure a => exact (expect_const _ _).symm
  | unif n k ih => simp only [run_unif]; rw [expect_avg_comm]; exact avg_congr fun i => ih i hx
  | query q k ih =>
    by_cases e : q = x
    · subst e
      rw [run_miss hx]
      exact congrArg _ (funext fun b => (run_hit (look_same hx b) k U).symm)
    cases hq : look f c q with
    | some a => rw [run_hit hq, ih a hx]; exact congrArg _ (funext fun b => (run_hit ((look_other e b).trans hq) k U).symm)
    | none =>
      simp only [run_miss hq, fun b => run_miss ((look_other e b).trans hq) k U]
      rw [expect_comm]
      refine congrArg _ (funext fun a => ?_)
      have hx' := (look_other (Ne.symm e) a).trans hx
      rw [ih a hx']
      refine congrArg _ (funext fun b => run_congr _ _ fun y => ?_)
      by_cases e1 : y = x
      · subst e1; rw [look_same hx', look_other (Ne.symm e), look_same hx]
      by_cases e2 : y = q
      · subst e2; rw [look_other e1, look_same hq, look_same ((look_other e1 b).trans hq)]
      · rw [look_other e1, look_other e2, look_other e2, look_other e1]

variable (f) in
/-- Every call on every path. -/
noncomputable def queries : Prog S.All α → List S.All.Q
  | .pure _ => []
  | .unif n k => (List.finRange (n + 1)).flatMap fun i => queries (k i)
  | .query q k => q :: (answers f q).flatMap fun a => queries (k a)

theorem run_full (p : Prog S.All α) (U) {c} (h : ∀ q ∈ queries f p, (look f c q).isSome) : run f p c U = ex (fixed f c) p U := by
  induction p with
  | pure a => rfl
  | unif n k ih =>
    rw [run_unif, ex_unif]
    exact avg_congr fun i => ih i fun q hq => h q (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hq⟩)
  | query q k ih =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h q List.mem_cons_self)
    rw [run_hit ha, ex_query, (look_mem ha).2]
    exact ih a fun x hx => h x (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, (look_mem ha).1, hx⟩))

theorem probROM_eq (p : Prog S.All Bool) : S.probROM f p = run f p {} fun b => ind (b = true) := by
  show (under f _).prob = _
  rw [prob_eq]
  exact ex_bind f _ _ _

/-- The probabilities of `ps`, with weights `cs` of any sign, sum to at most `ε`. -/
theorem transfer (ps : List (Rat × Prog S.All Bool)) {ε : Rat} (h : ∀ F, lsum ps (fun x => x.1 * S.probWith F x.2) ≤ ε) :
    lsum ps (fun x => x.1 * S.probROM f x.2) ≤ ε := by
  suffices ∀ (l : List S.All.Q) c, (∀ x ∈ ps, ∀ q ∈ queries f x.2, q ∈ l ∨ (look f c q).isSome) →
      lsum ps (fun x => x.1 * run f x.2 c fun b => ind (b = true)) ≤ ε by
    simp only [probROM_eq]
    exact this (ps.flatMap fun x => queries f x.2) {} fun x hx q hq => .inl (List.mem_flatMap.2 ⟨x, hx, hq⟩)
  intro l
  induction l with
  | nil =>
    intro c hc
    rw [lsum_congr fun x hx => by rw [run_full x.2 _ fun q hq => (hc x hx q hq).resolve_left nofun, ← probWith_eq]]
    exact h _
  | cons y l ih =>
    intro c hc
    cases hy : look f c y with
    | some a =>
      exact ih c fun x hx q hq => (hc x hx q hq).elim
        (fun m => (List.mem_cons.1 m).elim (fun e => .inr (by rw [e, hy]; rfl)) .inl) .inr
    | none =>
      simp only [fun p : Prog S.All Bool => run_early p (fun b => ind (b = true)) hy, ← expect_mul_left]
      rw [← expect_lsum (draw f y) ps fun b x => x.1 * run f x.2 (put c y b) fun b => ind (b = true)]
      refine expect_le _ fun b => ih _ fun x hx q hq => ?_
      by_cases e : q = y
      · subst e; rw [look_same hy]; exact .inr rfl
      · rw [look_other e]
        exact (hc x hx q hq).imp_left fun m => (List.mem_cons.1 m).resolve_left e

end Selection.Transfer
