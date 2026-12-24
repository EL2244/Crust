import QuantumEngine.VanishingGaps
import QuantumEngine.FlatEnergyTheorem
import QuantumEngine.LateReadSingleInstances
/-! On the flat energy: when the gap of Fill and the chance of Find vanish. -/
open Finset hiding dens
open LinearMap hiding range mem_range
open QuantumRewinding hiding Flags
open Classical
noncomputable section
namespace QueryEngine
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
theorem gameU_zero {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
    {S : Supply E F Ω Pl Vv} {ch : Chains Pl Vv Str Dg} {H : E →ₗ[ℂ] E} {P : UP} {h : ℕ → Str → Dg} {k : ℕ}
    (hc : S.IsChains ch h k) (a : Single S) (l j : ℕ) : ∀ μ tb, 0 < μ → ∀ x, (gameU S ch H P l j μ tb).diff x = 0 := by
  induction j with
  | zero =>
    intro μ tb hμ x; rw [gameU]; split_ifs
    · refine diff_bind0 _ _ _ fun _ _ => diff_one (lastU_valid hc l hμ.le tb (fun p => Pos.conj _ test_pos) fun p => avec_eff _ _) fun y => ?_
      have e : ∀ b, (∑ m ∈ univ.filter fun m => ch.lk m l = b, amp (ι := Bx Pl Vv) (S.Th μ tb y.1 m)) ≠ 0 →
          ∃ ω ∈ S.s, y.1 ∈ S.opens ω ∧ ch.lk (S.val ω y.1) l = b := fun b n => by
        obtain ⟨m, hm, n⟩ := exists_ne_zero_of_sum_ne_zero n
        obtain ⟨ω, hω, -⟩ := exists_ne_zero_of_sum_ne_zero (show S.Th μ tb y.1 m ≠ 0 from fun z => n (by
          rw [z]; ext; simp [amp]))
        simp only [mem_filter, Supply.emp] at hω hm
        exact ⟨ω, hω.1.1.1, hω.1.2.1, hω.2 ▸ hm.2⟩
      intro b b' n n'
      obtain ⟨ω, h1, h2, rfl⟩ := e b n
      obtain ⟨ω', h3, h4, rfl⟩ := e b' n'
      rw [a ω h1 ω' h3 _ h2 h4]
    · exact Game.diff_stop _
  | succ j ih =>
    intro μ tb hμ x; rw [gameU]; split_ifs
    exacts [diff_bind0 _ _ _ fun _ _ => ih _ _ (by positivity), Game.diff_stop _]
theorem Eng.flat_zero {U Ω Pl Vv Str Dg O An Out : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
    [Fintype Str] [Fintype O] [Fintype An] {M : Eng E F U Ω Pl Vv Str Dg O} (K : Dc G U (Bx Pl Vv × O) An Out) {P : UP} {Q : EU} {n t : ℝ}
    (n0 : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) {h : ℕ → Str → Dg} {lb : ℕ} (o : M.OkU P h lb t) (hQ : Q.Hyp P)
    (s : ∀ u, M.ψ u ≠ 0 → Single (M.s u).S) (win : Out → Prop) (no : ∀ u tb ω, M.ψ u ≠ 0 → (M.s u).S.ent tb →
      (∃ y ∈ M.𝒦 u, M.Fd ω y ≠ 0) → ∀ k, ¬ win ((K.fin (u, tb, ω)).out k)) :
    (grid P.J lb (M.gameV P (M.priorF K P Q n))).diff 1 = 0 ∧ (M.findF K P Q n).pr win 1 = 0 := by
  have on : ∀ k, (M.priorF K P Q n).K k 1 ≠ 0 → (M.priorF K P Q n).K k 1 ∈ M.𝒦 ((M.priorF K P Q n).out k) ∧
      M.ψ ((M.priorF K P Q n).out k) ≠ 0 := fun ⟨k, k'⟩ ne => by
    obtain ⟨a, -, e, -⟩ := Eng.priorC_out (m := Q.m) (C := Q.C) K n0 w k 1
    refine ⟨(o.cutF hQ _).1 k' _ (by rw [e]; exact Submodule.smul_mem _ _ (o.mem _)), fun z => ne ?_⟩
    show (M.cutF P Q _).K k' ((M.priorC K n Q.m Q.C).K k 1) = 0
    rw [e, show M.ψ ((M.priorC K n Q.m Q.C).out k) = 0 from z, smul_zero, map_zero]
  refine ⟨draw_zero fun _ _ => diff_bind0 _ _ _ fun k ne => gameU_zero (o.chains _) (s _ (on k ne).2) _ _ _ _
    (o.fill ((M.priorF K P Q n).out k)).μ0, ?_⟩
  rw [Eng.findF, Prog.pr, Prog.ex_bind]
  refine sum_eq_zero fun ⟨k, a, ω⟩ _ => ?_
  by_cases z : (M.findV P (M.priorF K P Q n)).K ⟨k, a, ω⟩ 1 = 0
  · simp [z, Prog.ex]
  change ¬ M.Fd ω ((M.fillV P _).K a ((M.priorF K P Q n).K k 1)) = 0 at z
  have n1 : (M.fillV P _).K a ((M.priorF K P Q n).K k 1) ≠ 0 := fun c => z (by rw [c, map_zero])
  have n2 := on k fun c => n1 (by rw [c, map_zero])
  have i := (o.fill _).inv (o.invH _) (o.invV _) _ _ _ (o.fill ((M.priorF K P Q n).out k)).μ0 a _ n2.1
  beta_reduce
  rw [Prog.ex_bind]
  exact sum_eq_zero fun _ _ => sum_eq_zero fun x _ => if_neg (no _ _ _ n2.2 (i.2 (fun _ _ e => by simp at e) n1) ⟨_, i.1, z⟩ x)
theorem Eng.prior_zero {U Ω Pl Vv Str Dg O : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
    [Fintype Str] [Fintype O] {M : Eng E F U Ω Pl Vv Str Dg O} {P : UP} {Q : EU} {n t : ℝ}
    (n0 : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) {h : ℕ → Str → Dg} {lb : ℕ} (o : M.OkU P h lb t) (hQ : Q.Hyp P)
    (s : ∀ u, M.ψ u ≠ 0 → Single (M.s u).S) (win : U × Bx Pl Vv × O → Prop) (no : ∀ u tb ω, M.ψ u ≠ 0 → (M.s u).S.ent tb →
      (∃ y ∈ M.𝒦 u, M.Fd ω y ≠ 0) → ¬ win (u, tb, ω)) :
    (grid P.J lb (M.gameV P (M.priorV P Q n))).diff 1 = 0 ∧ (M.findV P (M.priorV P Q n)).pr win 1 = 0 := by
  have on : ∀ k, (M.priorV P Q n).K k 1 ≠ 0 → (M.priorV P Q n).K k 1 ∈ M.𝒦 ((M.priorV P Q n).out k) ∧
      M.ψ ((M.priorV P Q n).out k) ≠ 0 := fun k ne => by
    obtain ⟨a, b, c, lo⟩ := o.rlz
    obtain ⟨x, e⟩ := EU.amp_out hQ a b (Eng.unit n0 w) k.1.1 1
    have m := (EU.back_spec hQ a b lo).1 M.live (fun v hv u => by
      rw [c]; exact ⟨(M.𝒦 u).smul_mem _ (o.invH u _ (hv u).1), fun z => by simp [Eng.X, (hv u).2 z]⟩) k.1.2 _
      (M.live.smul_mem x (show M.Ψ n ∈ M.live from fun u => ⟨(M.𝒦 u).smul_mem _ (o.mem u), fun z => by simp [Eng.Ψ, z]⟩)) k.2
    rw [← e] at m
    exact ⟨m.1, fun z => ne (m.2 z)⟩
  refine ⟨draw_zero fun _ _ => diff_bind0 _ _ _ fun k ne => gameU_zero (o.chains _) (s _ (on k ne).2) _ _ _ _
    (o.fill ((M.priorV P Q n).out k)).μ0, sum_eq_zero fun ⟨k, a, ω⟩ _ => (@ite_eq_right_iff _ _ (_) _ _).2 fun c => ?_⟩
  by_contra z
  replace z : ¬ M.Fd ω ((M.fillV P _).K a ((M.priorV P Q n).K k 1)) = 0 := fun e => z (by
    rw [show (M.findV P (M.priorV P Q n)).K ⟨k, a, ω⟩ 1 = 0 from e]; simp)
  have n1 : (M.fillV P _).K a ((M.priorV P Q n).K k 1) ≠ 0 := fun c => z (by rw [c, map_zero])
  have n2 := on k fun c => n1 (by rw [c, map_zero])
  have i := (o.fill _).inv (o.invH _) (o.invV _) _ _ _ (o.fill ((M.priorV P Q n).out k)).μ0 a _ n2.1
  exact no _ _ _ n2.2 (i.2 (fun _ _ e => by simp at e) n1) ⟨_, i.1, z⟩ c
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form
/-- If each column has one chain and the decider's program outputs no collision on the labels that occur, the gap of Fill and the chance that Find outputs a collision vanish. -/
theorem flat_zero {σ : Sig} {An : Type} [Fintype An] {I : One σ} {D : Decider G I.M An} {r n t lb : ℕ} {cm : ℕ → ℝ} {P : UP} {Q : EU}
    (o : I.Ok r n t lb cm P) (hQ : Q.Hyp P) (n0 : 0 < n) (s : I.inst.Sole)
    (no : ∀ u f m ρ k, pj (I.M.occ u) I.φ ≠ 0 → ¬ I.M.Coll I.M.h ((D.brk u (I.M.dec u.2.2 f m ρ)).out k)) :
    (grid P.J lb ((I.engK r).gameV P ((I.engK r).priorF (I.inst.dc D) P Q n))).diff 1 = 0 ∧
    ((I.engK r).findF (I.inst.dc D) P Q n).pr (I.M.Coll I.M.h) 1 = 0 := by
  refine Eng.flat_zero (M := I.engK r) (I.inst.dc D) (by exact_mod_cast n0) o.wt o.engK hQ (fun u z => s.single u (o.occurs z)) _
    fun u tb ω z e ⟨y, m, f⟩ => ?_
  have nt := (s.noT (b := ω) (o.occurs z) e ⟨_, m.1, fun c => f (norm_eq_zero.1 (sq_eq_zero_iff.1
    ((One.Fd_norm ω y).trans (by rw [show pj (fun b => b = ω) y.fst = 0 from c]; simp))))⟩).2
  simp only [Inst.dc]
  rw [dif_neg nt]
  exact fun k => no _ _ _ _ k (o.occurs z)
/-- The same for a read at a later round. -/
theorem late_zero {σ : Sig} {I : One σ} {L : Late I.M} {r n t lb : ℕ} {cm : ℕ → ℝ} {P : UP} {Q : EU} (o : L.OkU r n t lb cm P)
    (hQ : Q.Hyp P) (n0 : 0 < n) (s : I.inst.Sole) (no : ∀ u tb b, pj (I.M.occ u) I.φ ≠ 0 → ¬ I.M.CoB u tb b) :
    (grid P.J lb ((L.eng r).gameV P ((L.eng r).priorV P Q n))).diff 1 = 0 ∧
    ((L.eng r).findV P ((L.eng r).priorV P Q n)).pr (fun o => I.M.CoT o.1 o.2.1 o.2.2 ∨ I.M.CoB o.1 o.2.1 o.2.2) 1 = 0 :=
  Eng.prior_zero (M := L.eng r) (by exact_mod_cast n0) o.wt o.eng hQ (fun u z => s.single u (o.occurs z)) _
    fun u tb ω z e ⟨y, m, f⟩ c => c.elim (s.noT (b := ω) (o.occurs z) e ⟨_, m.1, fun c => f (by
      show (pfst : I.Big r →ₗ[ℂ] _)† (pj (fun b => b = ω) y.fst) = 0
      rw [show pj (fun b => b = ω) y.fst = 0 from c, map_zero])⟩).2 (no _ _ _ (o.occurs z))
end QueryEngine
