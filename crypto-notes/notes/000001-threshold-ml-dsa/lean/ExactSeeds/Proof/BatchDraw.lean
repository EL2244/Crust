import ExactSeeds.Statement.Batch
import ExactSeeds.Proof.LinesFill
import LowerBounds.Exact.Proof.Law
import Common.Tools.Same
import Common.Tools.Prog
/-! # Independent draws at the first indices, as distributions -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Batch
open Common hiding shown law
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal
variable {α β Q σ : Type} {R : Q → Type}

/-- A vector on the first `n` indices, and `d` elsewhere. -/
def spread {n : ℕ} (d : α) (v : Fin n → α) (i : ℕ) : α := if h : i < n then v ⟨i, h⟩ else d
/-- `n` independent draws, and a fixed value at the other indices. -/
def many (n : ℕ) (p : PMF α) (d : α) : PMF (ℕ → α) := law (several n p d)

theorem mean_each_succ {n : ℕ} (p : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) g = mean (p 0) fun a => mean (each n fun i => p i.succ) fun v => g (Fin.cons a v) := by
  simp only [each_succ, mean_bind', mean_pure']
theorem each_unif [Fintype α] [Nonempty α] (n : ℕ) : (each n fun _ => unif α) = unif (Fin n → α) := by
  induction n with
  | zero =>
    refine ext_mean fun g => ?_
    rw [each_zero, mean_pure', mean_congr _ (g' := fun _ => g Fin.elim0) fun v _ => congrArg g (Subsingleton.elim _ _),
      mean_const]
  | succ n ih => exact ext_mean fun g => by rw [mean_each_succ, mean_unif_succ, ih]

/-! ## Programs that only draw -/

theorem same_bind {p : Prog Q R α} {μ : PMF α} {f : α → Prog Q R β} {ν : α → PMF β} (h : p.Same (sample μ))
    (h' : ∀ a, (f a).Same (sample (ν a))) : (p >>= f).Same (sample (μ.bind ν)) := fun τ g s => by
  rw [h.bind h' τ g s, lawWith_sample_seq, lawWith_sample, PMF.map_bind]
  rfl
theorem same_pure (a : α) : (pure a : Prog Q R α).Same (sample (PMF.pure a)) := fun τ g s => by
  rw [lawWith_pure, lawWith_sample, PMF.pure_map]
theorem same_map {p : Prog Q R α} {μ : PMF α} (h : p.Same (sample μ)) (f : α → β) : (f <$> p).Same (sample (μ.map f)) :=
  same_bind h fun a => same_pure (f a)
theorem same_each {n : ℕ} {p : Fin n → Prog Q R α} {μ : Fin n → PMF α} (h : ∀ i, (p i).Same (sample (μ i))) :
    (each n p).Same (sample (each n μ)) := by
  induction n with
  | zero => exact same_pure _
  | succ n ih => exact same_bind (h 0) fun a => same_bind (ih fun i => h i.succ) fun v => same_pure _
theorem law_of_same {p : Prog Empty (fun _ => Unit) α} {μ : PMF α} (h : p.Same (sample μ)) : law p = μ :=
  (h.env_law _).trans (Env.law_sample _ μ)
theorem lawWith_of_same {p : Prog Q R α} {μ : PMF α} (h : p.Same (sample μ)) (g : (x : Q) → σ → PMF (R x × σ))
    (f : α → Prog Q R β) (s : σ) : lawWith g (p >>= f) s = μ.bind fun v => lawWith g (f v) s :=
  h.left f σ g s

theorem several_each (n : ℕ) (p : PMF α) (d : α) :
    (several n p d : Prog Q R _).Same (sample ((each n fun _ => p).map (spread d))) :=
  same_map (same_each fun _ => Prog.Same.refl _) _
theorem many_eq (n : ℕ) (p : PMF α) (d : α) : many n p d = (each n fun _ => p).map (spread d) :=
  law_of_same (several_each n p d)
theorem several_same (n : ℕ) (p : PMF α) (d : α) : (several n p d : Prog Q R _).Same (sample (many n p d)) :=
  many_eq n p d ▸ several_each n p d
theorem lawWith_several (g : (x : Q) → σ → PMF (R x × σ)) (n : ℕ) (p : PMF α) (d : α) (f : (ℕ → α) → Prog Q R β) (s : σ) :
    lawWith g (several n p d >>= f) s = (many n p d).bind fun v => lawWith g (f v) s :=
  lawWith_of_same (several_same n p d) g f s
theorem masks_exists {N : ℕ} (S : Slots) (r : BatchReq N) : ∃ μ : PMF (ℕ → PerSlot Fp),
    ∀ (Q : Type) (R : Q → Type), (masks S r : Prog Q R _).Same (sample μ) :=
  ⟨_, fun _ _ => same_map (same_each fun _ => same_bind (several_same _ _ _) fun _ => same_bind (several_same _ _ _) fun _ =>
    same_bind (several_same _ _ _) fun _ => same_pure _) _⟩
theorem masks_same {N : ℕ} (S : Slots) (r : BatchReq N) : (masks S r : Prog Q R _).Same (sample (law (masks S r))) := by
  obtain ⟨μ, h⟩ := masks_exists S r
  rw [law_of_same (h _ _)]; exact h _ _
theorem lawWith_masks {N : ℕ} (g : (x : Q) → σ → PMF (R x × σ)) (S : Slots) (r : BatchReq N)
    (f : (ℕ → PerSlot Fp) → Prog Q R β) (s : σ) :
    lawWith g (masks S r >>= f) s = (law (masks S r)).bind fun v => lawWith g (f v) s :=
  lawWith_of_same (masks_same S r) g f s

/-! ## The draws of a batch -/

section Draws
variable {N : ℕ} (G : Program N) (r : BatchReq N)
theorem draw_eq : draw G r = (many (G.lines r) (unif Fq) 0).bind fun y =>
    (many r.attempts.length (unif (Vec 6 Fq)) 0).bind fun x =>
    (unif ((u : Use) → Fin (G.digits r u) → Fp)).bind fun d => (law (masks G.slots r)).bind fun ζ =>
    (many r.gates (unif (Vec 6 Fq)) 0).bind fun μ => (many r.gates (unif Gate) 0).bind fun g =>
    PMF.pure ⟨y, x, fun u => spread 0 (d u), ζ, μ, g⟩ :=
  law_of_same (same_bind (several_same _ _ _) fun _ => same_bind (several_same _ _ _) fun _ =>
    same_bind (Prog.Same.refl _) fun _ => same_bind (masks_same _ _) fun _ => same_bind (several_same _ _ _) fun _ =>
    same_bind (several_same _ _ _) fun _ => same_pure _)
theorem ideal_eq : ideal G r = (many r.kept (nonce 3) 0).bind fun k => (many r.fresh (nonce 2) 0).bind fun f =>
    (many r.gates (unif Gate) 0).bind fun g => (law (masks G.slots r)).bind fun ζ => PMF.pure (k, f, g, ζ) :=
  law_of_same (same_bind (several_same _ _ _) fun _ => same_bind (several_same _ _ _) fun _ =>
    same_bind (several_same _ _ _) fun _ => same_bind (masks_same _ _) fun _ => same_pure _)
end Draws

theorem many_support {n : ℕ} {p : PMF α} {d : α} {v : ℕ → α} (h : v ∈ (many n p d).support) {i : ℕ} (hi : n ≤ i) :
    v i = d := by
  rw [many_eq, PMF.mem_support_map_iff] at h
  obtain ⟨w, -, rfl⟩ := h
  exact dif_neg (not_lt.2 hi)
theorem mean_many_unif [Fintype α] [Nonempty α] (n : ℕ) (d : α) (g : (ℕ → α) → ℝ≥0∞) :
    mean (many n (unif α) d) g = mean (unif (Fin n → α)) fun v => g (spread d v) := by
  rw [many_eq, each_unif, mean_map]
theorem mean_each_merge {n : ℕ} (p : Fin n → PMF α) (c : Fin n → Prop) (g : (Fin n → α) → ℝ≥0∞) :
    (mean (each n p) fun v => mean (each n p) fun v' => g fun i => if c i then v i else v' i) = mean (each n p) g := by
  induction n with
  | zero =>
    simp only [each_zero, mean_pure']
    exact congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    have e (a a' : α) (v v' : Fin n → α) : (fun i => if c i then Fin.cons (α := fun _ => α) a v i else
        Fin.cons (α := fun _ => α) a' v' i) = Fin.cons (if c 0 then a else a') fun i => if c i.succ then v i else v' i :=
      funext fun i => by cases i using Fin.cases <;> simp
    simp only [mean_each_succ, e]
    by_cases h : c 0
    · simp only [if_pos h, mean_const]
      exact congrArg _ (funext fun a => ih _ _ fun v => g (Fin.cons a v))
    · simp only [if_neg h, mean_const]
      rw [mean_comm]
      exact congrArg _ (funext fun a => ih _ _ fun v => g (Fin.cons a v))
theorem mean_many_merge (n : ℕ) (p : PMF α) (d : α) (c : ℕ → Prop) [DecidablePred c] (g : (ℕ → α) → ℝ≥0∞) :
    (mean (many n p d) fun v => mean (many n p d) fun v' => g fun i => if c i then v i else v' i) = mean (many n p d) g := by
  simp only [many_eq, mean_map]
  rw [← mean_each_merge _ (fun i => c i.val) fun v => g (spread d v)]
  refine congrArg _ (funext fun v => congrArg _ (funext fun v' => congrArg g (funext fun i => ?_)))
  unfold spread
  split_ifs <;> simp [*]
/-- Two independent draws, joined by a fixed choice at each index, have the distribution of one draw. -/
theorem many_merge (n : ℕ) (p : PMF α) (d : α) (c : ℕ → Prop) [DecidablePred c] :
    ((many n p d).bind fun v => (many n p d).map fun v' i => if c i then v i else v' i) = many n p d :=
  ext_mean fun g => by simp only [mean_bind, mean_map]; exact mean_many_merge n p d c g
end ExactSeeds.Proof.Batch
