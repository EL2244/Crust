import Aggregate.Inner.Statement.RingCheckBase
import Aggregate.Outer.Proof.Opening.Complete
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

section Ring
variable {F : Type} [CommRing F]

def mix (k u : ℕ) (p : ℕ → F) : ℕ → F :=
  fun b => if b < k then (if u.testBit b then 1 else 0) else p b

def cut (n : ℕ) (p : ℕ → F) : ℕ → F := fun b => if b < n then p b else 0

def cube (Φ : (ℕ → F) → F) (k : ℕ) (p : ℕ → F) : F := ∑ u ∈ range (2 ^ k), Φ (mix k u p)

def Deg (d : ℕ) (Φ : (ℕ → F) → F) : Prop :=
  ∀ p k, ∃ h : F[X], h.natDegree ≤ d ∧ ∀ y, Φ (Function.update p k y) = h.eval y

namespace Deg
variable {d e : ℕ} {Φ Ψ : (ℕ → F) → F}

theorem const (d : ℕ) (c : F) : Deg d (fun _ => c) := fun _ _ => ⟨C c, by simp, by simp⟩

theorem mono (h : Deg d Φ) (hde : d ≤ e) : Deg e Φ := fun p k =>
  let ⟨g, hg, he⟩ := h p k; ⟨g, hg.trans hde, he⟩

theorem add (h : Deg d Φ) (h' : Deg d Ψ) : Deg d (fun p => Φ p + Ψ p) := fun p k => by
  obtain ⟨g, hg, he⟩ := h p k
  obtain ⟨g', hg', he'⟩ := h' p k
  exact ⟨g + g', (natDegree_add_le _ _).trans (max_le hg hg'), fun y => by simp [he, he']⟩

theorem mul (h : Deg d Φ) (h' : Deg e Ψ) : Deg (d + e) (fun p => Φ p * Ψ p) := fun p k => by
  obtain ⟨g, hg, he⟩ := h p k
  obtain ⟨g', hg', he'⟩ := h' p k
  exact ⟨g * g', natDegree_mul_le.trans (add_le_add hg hg'), fun y => by simp [he, he']⟩

theorem const_mul (h : Deg d Φ) (c : F) : Deg d (fun p => c * Φ p) := by
  simpa using (const 0 c).mul h

theorem mul_const (h : Deg d Φ) (c : F) : Deg d (fun p => Φ p * c) := by
  simpa using h.mul (const 0 c)

theorem neg (h : Deg d Φ) : Deg d (fun p => -Φ p) := by simpa using h.const_mul (-1)

theorem sub (h : Deg d Φ) (h' : Deg d Ψ) : Deg d (fun p => Φ p - Ψ p) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type} (I : Finset ι) {G : ι → (ℕ → F) → F} (h : ∀ i ∈ I, Deg d (G i)) :
    Deg d (fun p => ∑ i ∈ I, G i p) := by
  induction I using Finset.induction_on with
  | empty => simpa using const d 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod_affine (n : ℕ) (a b : ℕ → F) :
    Deg 1 (fun p => ∏ k ∈ range n, (a k + b k * p k)) := fun p k => by
  by_cases hk : k < n
  · refine ⟨C (∏ j ∈ (range n).erase k, (a j + b j * p j)) * (C (a k) + C (b k) * X), ?_, fun y => ?_⟩
    · compute_degree
    · have hm : k ∈ range n := mem_range.2 hk
      beta_reduce
      rw [← Finset.mul_prod_erase _ _ hm, Function.update_self, mul_comm]
      simp only [eval_mul, eval_add, eval_C, eval_X]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  · refine ⟨C (∏ j ∈ range n, (a j + b j * p j)), by rw [natDegree_C]; exact Nat.zero_le _, fun y => ?_⟩
    rw [eval_C]
    exact prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (by have := mem_range.1 hj; omega)]

theorem eqZ (n j : ℕ) : Deg 1 (fun p : ℕ → F => Inner.eqZ n p j) := by
  have := prod_affine n (fun k => if j.testBit k then (0 : F) else 1)
    (fun k => if j.testBit k then (1 : F) else -1)
  refine fun p k => (this p k).imp fun h hh => ⟨hh.1, fun y => ?_⟩
  rw [← hh.2]
  exact prod_congr rfl fun i _ => by split <;> ring

theorem cut (h : Deg d Φ) (n : ℕ) : Deg d (fun p => Φ (FrontProof.cut n p)) := fun p k => by
  by_cases hk : k < n
  · obtain ⟨g, hg, he⟩ := h (FrontProof.cut n p) k
    refine ⟨g, hg, fun y => ?_⟩
    rw [← he]
    refine congrArg Φ ?_
    funext b
    by_cases hb : b = k
    · subst hb; simp [FrontProof.cut, hk]
    · simp [FrontProof.cut, Function.update_of_ne hb]
  · refine ⟨C (Φ (FrontProof.cut n p)), by simp, fun y => ?_⟩
    rw [eval_C]
    refine congrArg Φ ?_
    funext b
    by_cases hb : b = k
    · subst hb; simp [FrontProof.cut, hk]
    · simp [FrontProof.cut, Function.update_of_ne hb]

end Deg

theorem mix_update (k u : ℕ) (p : ℕ → F) (y : F) :
    mix k u (Function.update p k y) = Function.update (mix k u p) k y := by
  funext b
  by_cases hb : b = k
  · subst hb; simp [mix]
  · simp [mix, Function.update_of_ne hb]

theorem cube_zero (Φ : (ℕ → F) → F) (p : ℕ → F) : cube Φ 0 p = Φ p := by
  have : mix 0 0 p = p := by funext b; simp [mix]
  simp [cube, this]

theorem cube_succ (Φ : (ℕ → F) → F) (k : ℕ) (p : ℕ → F) :
    cube Φ (k + 1) p = cube Φ k (Function.update p k 0) + cube Φ k (Function.update p k 1) := by
  unfold cube
  rw [pow_succ, mul_two, sum_range_add]
  congr 1
  · refine sum_congr rfl fun u hu => congrArg Φ (funext fun b => ?_)
    have hu' := mem_range.1 hu
    by_cases hb : b = k
    · subst hb; simp [mix, Nat.testBit_lt_two_pow hu']
    · by_cases h1 : b < k
      · simp [mix, h1, Nat.lt_succ_of_lt h1]
      · have : ¬ b < k + 1 := by omega
        simp [mix, h1, this, Function.update_of_ne hb]
  · refine sum_congr rfl fun u hu => congrArg Φ (funext fun b => ?_)
    have hu' := mem_range.1 hu
    by_cases hb : b = k
    · subst hb; simp [mix, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu']
    · by_cases h1 : b < k
      · simp [mix, h1, Nat.lt_succ_of_lt h1, Nat.testBit_two_pow_add_gt h1]
      · have : ¬ b < k + 1 := by omega
        simp [mix, h1, this, Function.update_of_ne hb]

theorem Deg.cube {d : ℕ} {Φ : (ℕ → F) → F} (h : Deg d Φ) (k : ℕ) (p : ℕ → F) :
    ∃ g : F[X], g.natDegree ≤ d ∧ (∀ y, FrontProof.cube Φ k (Function.update p k y) = g.eval y) ∧
      g.eval 0 + g.eval 1 = FrontProof.cube Φ (k + 1) p := by
  choose g hg he using fun u => h (mix k u p) k
  have key : ∀ y, FrontProof.cube Φ k (Function.update p k y) = (∑ u ∈ range (2 ^ k), g u).eval y := by
    intro y
    simp only [FrontProof.cube, mix_update, he, eval_finsetSum]
  exact ⟨_, natDegree_sum_le_of_forall_le _ _ fun u _ => hg u, key, by rw [cube_succ, key, key]⟩

theorem cut_mix (n u : ℕ) (p : ℕ → F) : cut n (mix n u p) = mix n u 0 := by
  funext b; by_cases hb : b < n <;> simp [cut, mix, hb]

theorem eqZ_mix {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (p : ℕ → F) :
    eqZ n (mix n i p) j = if i = j then 1 else 0 := by
  unfold eqZ
  split
  · rename_i h; subst h
    exact prod_eq_one fun k hk => by
      have := mem_range.1 hk
      by_cases hb : i.testBit k <;> simp [mix, this, hb]
  · rename_i h
    obtain ⟨k, hk⟩ : ∃ k, i.testBit k ≠ j.testBit k := by
      by_contra hc
      exact h (Nat.eq_of_testBit_eq fun k => by simpa using fun hh => not_exists.1 hc k hh)
    have hkn : k < n := by
      by_contra hc
      have h2 : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hk (by rw [Nat.testBit_lt_two_pow (hi.trans_le h2), Nat.testBit_lt_two_pow (hj.trans_le h2)])
    refine prod_eq_zero (mem_range.2 hkn) ?_
    by_cases hb : i.testBit k <;> by_cases hb' : j.testBit k <;> simp_all [mix]

theorem sum_eqZ_mix {n i : ℕ} (hi : i < 2 ^ n) (p : ℕ → F) (G : ℕ → F) :
    ∑ j ∈ range (2 ^ n), eqZ n (mix n i p) j * G j = G i := by
  rw [sum_eq_single i]
  · rw [eqZ_mix hi hi]; simp
  · intro j hj hne; rw [eqZ_mix hi (mem_range.1 hj)]; simp [hne.symm]
  · intro h; exact absurd (mem_range.2 hi) h

omit [CommRing F] in
theorem rounds_congr {f g : ℕ → F → F} : ∀ (k : ℕ) (c : F), (∀ j < k, f j = g j) →
    rounds f k c = rounds g k c
  | 0, _, _ => rfl
  | k + 1, c, h => by
    simp only [rounds]
    rw [h k (Nat.lt_succ_self k)]
    exact rounds_congr k _ fun j hj => h j (Nat.lt_succ_of_lt hj)

end Ring

theorem domainF (hF : FrontFieldsStmt) (π : Fin 2) : IsDomain (F π) :=
  haveI : Fact (prime π).Prime := ⟨(hF π).1⟩
  AdjoinRoot.isDomain_of_prime (hF π).2.1.prime

theorem eps_nonneg (π : Fin 2) : 0 ≤ eps π := by
  unfold eps
  have : (0 : ℤ) ≤ ⌈(2 : ℚ) ^ 46 / prime π⌉ := Int.ceil_nonneg (by positivity)
  have h2 : (0 : ℚ) ≤ ((⌈(2 : ℚ) ^ 46 / prime π⌉ : ℤ) : ℚ) := by exact_mod_cast this
  positivity

theorem pass_nonneg (g : ℕ) : 0 ≤ pass g := by unfold pass; positivity

section Draws
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem chance_root (hF : FrontFieldsStmt) (hM : MassStmt) (π : Fin 2) {h : (F π)[X]} (h0 : h ≠ 0)
    {d : ℕ} (hd : h.natDegree ≤ d) :
    chance {ws : Fin 9 → K | h.eval (chalF β π (point ws)) = 0} ≤ d * eps π := by
  haveI := domainF hF π
  refine (chance_le_card_mul h.roots.toFinset (fun v => {ws : Fin 9 → K | chalF β π (point ws) = v})
    (fun ws hws => ⟨_, ?_, rfl⟩) (fun v _ => (hM K β π).1 v)).trans ?_
  · exact Multiset.mem_toFinset.2 ((mem_roots h0).2 hws)
  · refine mul_le_mul_of_nonneg_right ?_ (eps_nonneg π)
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' h).trans hd)

end Draws

section Tree
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]

def Agree (k : ℕ) (o s : Rounds K) : Prop := ∀ j, k ≤ j → o.1 j = s.1 j ∧ o.2 j = s.2 j

omit [Field K] [Algebra (ZMod 2) K] [Fintype K] in
theorem Agree.step {k : ℕ} {o s : Rounds K} {m : Items K} {x : ℕ → K}
    (h : Agree k o (Function.update s.1 k m, Function.update s.2 k x)) :
    Agree (k + 1) o s ∧ o.1 k = m ∧ o.2 k = x := by
  refine ⟨fun j hj => ?_, by simpa using (h k le_rfl).1, by simpa using (h k le_rfl).2⟩
  have hjk : j ≠ k := by omega
  simpa [Function.update_of_ne hjk] using h j (by omega)

omit [Field K] [Algebra (ZMod 2) K] [Fintype K] in
theorem comp_update {G : Type} (ch : (ℕ → K) → G) (f : ℕ → ℕ → K) (k : ℕ) (x : ℕ → K) :
    (fun j => ch (Function.update f k x j)) = Function.update (fun j => ch (f j)) k (ch x) := by
  funext b
  by_cases hb : b = k
  · subst hb; simp
  · simp [Function.update_of_ne hb]

theorem rounds_doomed_aux {G : Type} [CommRing G] (rd : Items K → ℕ → G) (ch : (ℕ → K) → G)
    {g a b d : ℕ} {κ ε : ℚ} (hg : g ≤ 56) (hκ : ε * pass g ≤ κ)
    (hroot : ∀ h : G[X], h ≠ 0 → h.natDegree ≤ d →
      chance {ws : Fin 9 → K | h.eval (ch (point ws)) = 0} ≤ ε)
    {Φ : (ℕ → G) → G} (hΦ : Deg d Φ) (step : (ℕ → G) → G → G → G)
    (hstep : ∀ (m : Read K a b) c, ∃ h : G[X], h.natDegree ≤ d ∧ h.eval 0 + h.eval 1 = c ∧
      ∀ x, step (rd m.items) x c = h.eval x) (k : ℕ) :
    ∀ (s : Rounds K) (c : G), c ≠ cube Φ k (fun j => ch (s.2 j)) →
      Doomed (ENNReal.ofReal κ) (fun o : Rounds K => Agree k o s →
        rounds (fun j c => step (rd (o.1 j)) (ch (o.2 j)) c) k c = Φ fun j => ch (o.2 j))
        (roundsTree g a b k s) := by
  induction k with
  | zero =>
    intro s c hc h
    exact hc (by rw [cube_zero]; exact h fun _ _ => ⟨rfl, rfl⟩)
  | succ k ih =>
    intro s c hc m
    obtain ⟨h, hd, h01, hx⟩ := hstep m c
    obtain ⟨t, td, ty, t01⟩ := hΦ.cube k (fun j => ch (s.2 j))
    have hne : h - t ≠ 0 := fun e => hc (by rw [← h01, ← t01, sub_eq_zero.1 e])
    refine doomed_ground_of (by omega) _
      (hroot _ hne ((natDegree_sub_le _ _).trans (max_le hd td))) hκ fun x hxx => ?_
    have hxx' : h.eval (ch (point x)) ≠ t.eval (ch (point x)) := fun e => hxx (by simp [e])
    refine Doomed.mono le_rfl ?_ (ih (Function.update s.1 k m.items, Function.update s.2 k (point x))
      (h.eval (ch (point x))) (by rw [comp_update, ty]; exact hxx'))
    intro o ho hag
    obtain ⟨h1, e1, e2⟩ := hag.step
    have := ho h1
    simp only [rounds] at this
    rw [e1, e2, hx] at this
    exact this

theorem rounds_live_aux {G : Fin 2 → Type} [∀ π, CommRing (G π)] (rd : ∀ π, Items K → ℕ → G π)
    (ch : ∀ π, (ℕ → K) → G π) {g a b : ℕ} {δ : ℚ} (hg : g ≤ 56) (h0 : 0 ≤ δ) (hδ : δ < pass g)
    {d : Fin 2 → ℕ} {Φ : ∀ π, (ℕ → G π) → G π} (hΦ : ∀ π, Deg (d π) (Φ π))
    (step : ∀ π, (ℕ → G π) → G π → G π → G π)
    (hstep : ∀ h : ∀ π, (G π)[X], (∀ π, (h π).natDegree ≤ d π) → ∃ m : Read K a b, ∀ π x,
      step π (rd π m.items) x ((h π).eval 0 + (h π).eval 1) = (h π).eval x) (k : ℕ) :
    ∀ s : Rounds K, ¬ Doomed (ENNReal.ofReal δ) (fun o : Rounds K => Agree k o s ∧
        ∀ π, rounds (fun j c => step π (rd π (o.1 j)) (ch π (o.2 j)) c) k
          (cube (Φ π) k fun j => ch π (s.2 j)) = Φ π fun j => ch π (o.2 j))
        (roundsTree g a b k s) := by
  induction k with
  | zero =>
    intro s h
    exact h ⟨fun _ _ => ⟨rfl, rfl⟩, fun π => cube_zero _ _⟩
  | succ k ih =>
    intro s
    choose t td ty t01 using fun π => (hΦ π).cube k (fun j => ch π (s.2 j))
    obtain ⟨m, hm⟩ := hstep t td
    refine Complete.nd_send m (Complete.nd_ground (by omega) Set.univ h0
      (by rw [Complete.chance_univ, mul_one]; exact hδ) fun x _ hd => ?_)
    refine ih (Function.update s.1 k m.items, Function.update s.2 k (point x))
      (Doomed.mono le_rfl ?_ hd)
    intro o ho
    obtain ⟨h1, e1, e2⟩ := ho.1.step
    refine ⟨h1, fun π => ?_⟩
    have := ho.2 π
    rw [comp_update, ty] at this
    simp only [rounds]
    rw [e1, e2, ← t01, hm]
    exact this

variable (β : Module.Basis (Fin 64) (ZMod 2) K)

noncomputable def xOf (π : Fin 2) (s : Rounds K) : ℕ → F π := fun k => chalF β π (s.2 k)

noncomputable def dOf (π : Fin 2) (s : Rounds K) (k j : ℕ) : F π := readF β π (s.1 k π j)

theorem rounds_doomed (hF : FrontFieldsStmt) (hM : MassStmt) (π : Fin 2) {g a b d : ℕ} {κ : ℚ}
    (hg : g ≤ 56) (hκ : d * eps π * pass g ≤ κ) {Φ : (ℕ → F π) → F π} (hΦ : Deg d Φ)
    (step : (ℕ → F π) → F π → F π → F π)
    (hstep : ∀ (m : Read K a b) c, ∃ h : (F π)[X], h.natDegree ≤ d ∧ h.eval 0 + h.eval 1 = c ∧
      ∀ x, step (fun j => readF β π (m.items π j)) x c = h.eval x)
    (n : ℕ) (c : F π) (hc : c ≠ ∑ u ∈ range (2 ^ n), Φ (mix n u 0)) :
    Doomed (ENNReal.ofReal κ) (fun o : Rounds K =>
      rounds (fun j c => step (dOf β π o j) (xOf β π o j) c) n c = Φ (cut n (xOf β π o)))
      (roundsTree g a b n 0) := by
  refine Doomed.mono le_rfl ?_ (rounds_doomed_aux (fun m j => readF β π (m π j)) (chalF β π) hg hκ
    (fun h h0 hd => chance_root β hF hM π h0 hd) (hΦ.cut n) step hstep n 0 c ?_)
  · intro o ho _; exact ho
  · simpa only [cube, cut_mix] using hc

theorem rounds_live {g a b : ℕ} {δ : ℚ} (hg : g ≤ 56) (h0 : 0 ≤ δ) (hδ : δ < pass g)
    {d : Fin 2 → ℕ} {Φ : ∀ π, (ℕ → F π) → F π} (hΦ : ∀ π, Deg (d π) (Φ π))
    (step : ∀ π, (ℕ → F π) → F π → F π → F π)
    (hstep : ∀ h : ∀ π, (F π)[X], (∀ π, (h π).natDegree ≤ d π) → ∃ m : Read K a b, ∀ π x,
      step π (fun j => readF β π (m.items π j)) x ((h π).eval 0 + (h π).eval 1) = (h π).eval x)
    (n : ℕ) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o : Rounds K =>
      ∀ π, rounds (fun j c => step π (dOf β π o j) (xOf β π o j) c) n
        (∑ u ∈ range (2 ^ n), Φ π (mix n u 0)) = Φ π (cut n (xOf β π o))) (roundsTree g a b n 0) := by
  intro hd
  refine rounds_live_aux (G := F) (fun π m j => readF β π (m π j)) (fun π => chalF β π) hg h0 hδ
    (fun π => (hΦ π).cut n) step hstep n 0 (Doomed.mono le_rfl ?_ hd)
  intro o ho π
  have := ho.2 π
  simp only [cube, cut_mix] at this
  exact this

end Tree

end Aggregate.Iop.Inner.FrontProof
