import Sylvanite.Spec.Oracle
import Sylvanite.Spec.Sampler
import Sylvanite.Spec.Lemmas.Eqns.Spec.Sampler
/-!
Uniform laws on finite types, monad laws and output distributions of `Sampler` programs, bounds on words read, and
uniformity of the low bits of a uniform word.
-/
open PMF ENNReal
namespace Sylvanite

/-! ## Uniform laws on finite types -/

theorem uniform_map_equiv {α β} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (uniformOfFintype α).map e = uniformOfFintype β := by
  classical
  ext b
  rw [map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    rw [if_neg]; rintro rfl; simp at ha

theorem uniform_prod {α β} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    uniformOfFintype (α × β) =
      (uniformOfFintype α).bind fun a => (uniformOfFintype β).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [bind_apply, tsum_eq_single a]
  · rw [map_apply, tsum_eq_single b]
    · simp [ENNReal.mul_inv]
    · intro b' hb; rw [if_neg]; simpa using hb.symm
  · intro a' ha
    rw [map_apply]; simp [Ne.symm ha]

theorem uniform_map_snd {α β} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (uniformOfFintype (α × β)).map Prod.snd = uniformOfFintype β := by
  rw [uniform_prod, map_bind]
  simp only [map_comp]
  have : ∀ a : α, (Prod.snd ∘ fun b : β => (a, b)) = id := fun _ => rfl
  simp [this, map_id]

theorem uniform_fin_succ {α} [Fintype α] [Nonempty α] (M : ℕ) :
    uniformOfFintype (Fin (M + 1) → α) =
      (uniformOfFintype α).bind fun a =>
        (uniformOfFintype (Fin M → α)).map fun r => (Fin.cons a r : Fin (M + 1) → α) := by
  rw [← uniform_map_equiv (Fin.consEquiv fun _ : Fin (M + 1) => α), uniform_prod, map_bind]
  simp only [map_comp]; rfl

/-- Equal masses on the points of `S` are at most `1 / |S|`. -/
theorem mass_le_inv_card {α} (p : PMF α) (S : Finset α) (c : ℝ≥0∞)
    (h : ∀ a ∈ S, p a = c) : c ≤ (S.card : ℝ≥0∞)⁻¹ := by
  have h1 : ∑ a ∈ S, p a ≤ 1 := (ENNReal.sum_le_tsum S).trans p.tsum_coe.le
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul] at h1
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact h1

namespace Sampler
variable {α β γ : Type}

theorem bind_pure' (p : Sampler α) : p.bind pure = p := by
  induction p with
  | pure a => rfl
  | word k ih => simp [bind, ih]

theorem bind_assoc' (p : Sampler α) (f : α → Sampler β) (g : β → Sampler γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | pure a => rfl
  | word k ih => simp [bind, ih]

instance : LawfulMonad Sampler :=
  LawfulMonad.mk' Sampler (fun p => bind_pure' p) (fun _ _ => rfl) bind_assoc'

@[simp] theorem run_pure (a : α) (s) : (pure a : Sampler α).run s = (a, s) := rfl
@[simp] theorem dist_pure (a : α) : (pure a : Sampler α).dist = PMF.pure a := rfl

theorem run_bind (p : Sampler α) (f : α → Sampler β) (s) :
    (p.bind f).run s = (f (p.run s).1).run (p.run s).2 := by
  induction p generalizing s with
  | pure a => rfl
  | word k ih => simp [bind, run, ih]

theorem dist_bind (p : Sampler α) (f : α → Sampler β) :
    (p.bind f).dist = p.dist.bind fun a => (f a).dist := by
  induction p with
  | pure a => simp [bind, dist]
  | word k ih => simp [bind, dist, ih]

theorem dist_map (p : Sampler α) (f : α → β) :
    (p.bind fun a => pure (f a)).dist = p.dist.map f := by
  rw [dist_bind]; rfl

/-! ## How many words a program reads -/

theorem Reads.mono {p : Sampler α} {n m} (h : Reads p n) (hm : n ≤ m) : Reads p m := by
  induction h generalizing m with
  | pure a n => exact .pure a m
  | word k n _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .word k m fun w => ih w (by omega)

theorem Reads.bind {p : Sampler α} {f : α → Sampler β} {n m} (h : Reads p n)
    (hf : ∀ a, Reads (f a) m) : Reads (p.bind f) (n + m) := by
  induction h with
  | pure a n => exact (hf a).mono (by omega)
  | word k n _ ih => rw [Nat.add_right_comm]; exact .word _ _ ih

theorem reads_words (n) : Reads (words n) n := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih => exact .word _ _ fun _ => ih.bind (m := 0) fun _ => .pure _ _

theorem reads_tries (f : Word → Option α) (t) : Reads (tries f t) t := by
  induction t with
  | zero => exact .pure _ _
  | succ t ih =>
    refine .word _ _ fun w => ?_
    cases f w with
    | none => exact ih
    | some a => exact .pure _ _

theorem reads_many {p : Sampler (Option α)} {c} (h : Reads p c) (n) : Reads (many p n) (n * c) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (_ * _)]
    refine h.bind fun o => ?_
    cases o with
    | none => exact .pure _ _
    | some a => exact ih.bind (m := 0) fun _ => .pure _ _

theorem reads_uniform (q bits) : Reads (uniform q bits) cap := reads_tries _ _
theorem reads_fresh (logN v) : Reads (fresh logN v) cap := reads_tries _ _

theorem reads_positionsFrom (logN l v) : Reads (positionsFrom logN l v) (l * cap) := by
  induction l generalizing v with
  | zero => exact .pure _ _
  | succ l ih =>
    rw [Nat.succ_mul, Nat.add_comm (_ * _)]
    refine (reads_fresh _ _).bind fun o => ?_
    cases o with
    | none => exact .pure _ _
    | some a => exact ih _

theorem reads_positions (logN l) : Reads (positions logN l) (l * cap) := reads_positionsFrom _ _ _

theorem reads_queries (g logN l) : Reads (queries g logN l) (l * cap + 1) := by
  refine .word _ _ fun w => ?_
  split
  · exact reads_positions _ _
  · exact .pure _ _

theorem reads_bin1Matrix (rows cols) : Reads (bin1Matrix rows cols) (rows / 4 * (cols / 8)) :=
  (reads_words _).bind (m := 0) fun _ => .pure _ _

/-- `B` blocks as `B * 17` words. -/
def blocksEquiv (B : ℕ) : (Fin B → Block) ≃ (Fin (B * 17) → Word) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

/-! ## Words -/

theorem run_words (n) (s : ℕ → Word) :
    (words n).run s = (List.ofFn fun i : Fin n => s i, fun i => s (i + n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [words, run, run_bind, ih, List.ofFn_succ, Nat.add_assoc]

/-- The low bits of a uniform word are uniform. -/
theorem map_low {bits} (hb : bits ≤ 64) :
    (uniformOfFintype Word).map (low bits) = (uniformOfFintype (Fin (2 ^ bits))).map Fin.val := by
  have e : 2 ^ 64 = 2 ^ (64 - bits) * 2 ^ bits := by rw [← pow_add]; congr 1; omega
  let E : Word ≃ Fin (2 ^ (64 - bits)) × Fin (2 ^ bits) :=
    BitVec.equivFin.toEquiv.trans ((finCongr e).trans finProdFinEquiv.symm)
  rw [← uniform_map_snd (α := Fin (2 ^ (64 - bits))) (β := Fin (2 ^ bits)), ← uniform_map_equiv E, map_comp, map_comp]
  rfl

theorem map_low_apply {bits} (hb : bits ≤ 64) (v : ℕ) :
    (uniformOfFintype Word).map (low bits) v =
      if v < 2 ^ bits then ((2 : ℝ≥0∞) ^ bits)⁻¹ else 0 := by
  classical
  rw [map_low hb, map_apply]
  split
  · rename_i h
    rw [tsum_eq_single ⟨v, h⟩]
    · simp
    · intro a ha; rw [if_neg]; rintro rfl; exact ha rfl
  · rename_i h
    simp only [ENNReal.tsum_eq_zero]
    intro a; rw [if_neg]; rintro rfl; exact h a.2

end Sampler
end Sylvanite
