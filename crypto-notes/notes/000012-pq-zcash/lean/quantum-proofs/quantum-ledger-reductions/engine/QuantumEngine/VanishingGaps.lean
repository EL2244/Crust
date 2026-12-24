import QuantumEngine.DeciderBound
import QuantumEngine.CutFunctionCollisions
/-! When gaps and the chance of Find vanish. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
section fill
variable {U Ω Pl Vv Str Dg O : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  [Fintype O]
theorem diff_one {h : Str → Dg} {g : Game E F Str Dg} (v : g.Valid h)
    (i : ∀ k a a', (g.out k).B a ≠ 0 → (g.out k).B a' ≠ 0 → a = a') (ψ : E) : g.diff ψ = 0 := by
  refine sum_eq_zero fun k _ => ?_
  have p := (v.ok k ψ).pre
  have q := (v.ok k ψ).orth
  have i := i k
  generalize g.K k ψ = y at *
  generalize g.out k = o at *
  show _ - ∑ m, _ = 0
  by_cases e : ∃ m, h m = o.dig ∧ o.B m ≠ 0
  · obtain ⟨m, e, n⟩ := e
    have z : ∀ m', m' ≠ m → o.B m' = 0 := fun m' ne => by by_contra c; exact ne (i _ _ c n)
    rw [sum_eq_single m (fun m' _ ne => by simp [z m' ne]) fun a => (a (mem_filter.2 ⟨mem_univ _, e⟩)).elim] at p
    rw [sum_eq_single m (fun m' _ ne => by simp [z m' ne]) (by simp), p, sub_self]
  · push Not at e
    rw [sum_eq_zero fun m a => by simp [e m (mem_filter.1 a).2]] at p
    simp [← p]
theorem diff_bind0 {α : Type} (p : Prog E F α) (g : α → Game F G Str Dg) (ψ : E)
    (z : ∀ k, p.K k ψ ≠ 0 → ∀ x, (g (p.out k)).diff x = 0) : Game.diff (p.bind g) ψ = 0 := by
  rw [Game.diff_after]
  refine sum_eq_zero fun k _ => ?_
  by_cases c : p.K k ψ = 0
  · simp [c, Game.diff, Prog.ex]
  · exact z k c _
/-- Each place has one value. -/
def Single (S : Supply E F Ω Pl Vv) : Prop := ∀ ω ∈ S.s, ∀ ω' ∈ S.s, ∀ p ∈ S.opens ω, p ∈ S.opens ω' → S.val ω p = S.val ω' p
theorem fill_zero {s : FillIn E F Ω Pl Vv Str Dg} {h : ℕ → Str → Dg} {k : ℕ} (o : s.Ok h k) (a : Single s.S) (j l : ℕ) (x : E) :
    (s.game j l).diff x = 0 := by
  have g : ∀ c dp j μ tb, 0 < μ → ∀ x, (s.S.game s.ch s.H s.ν c dp l j μ tb).diff x = 0 := fun c dp j => by
    induction j with
    | zero =>
      intro μ tb hμ x; rw [Supply.game]; split_ifs
      · refine diff_bind0 _ _ _ fun _ _ => diff_one (Supply.last_valid o.chains l hμ.le tb _) fun y => ?_
        have e : ∀ b, (∑ m ∈ univ.filter fun m => s.ch.lk m l = b, amp (ι := Bx Pl Vv) (s.S.Th μ tb y.1 m)) ≠ 0 →
            ∃ ω ∈ s.S.s, y.1 ∈ s.S.opens ω ∧ s.ch.lk (s.S.val ω y.1) l = b := fun b n => by
          obtain ⟨m, hm, n⟩ := exists_ne_zero_of_sum_ne_zero n
          obtain ⟨ω, hω, -⟩ := exists_ne_zero_of_sum_ne_zero (show s.S.Th μ tb y.1 m ≠ 0 from fun z => n (by
            rw [z]; ext; simp [amp]))
          simp only [mem_filter, Supply.emp] at hω hm
          exact ⟨ω, hω.1.1.1, hω.1.2.1, hω.2 ▸ hm.2⟩
        intro b b' n n'
        obtain ⟨ω, h1, h2, rfl⟩ := e b n
        obtain ⟨ω', h3, h4, rfl⟩ := e b' n'
        rw [a ω h1 ω' h3 _ h2 h4]
      · exact Game.diff_stop _
    | succ j ih =>
      intro μ tb hμ x; rw [Supply.game]; split_ifs
      exacts [diff_bind0 _ _ _ fun _ _ => ih _ _ (by positivity), Game.diff_stop _]
  rw [FillIn.game]; split_ifs
  exacts [g _ _ _ _ _ (div_pos o.par.ζ0 (by linarith [o.par.N1])) x, Game.diff_stop _]
theorem draw_zero {ι : Type} {s : Finset ι} {w : ι → ℝ} {g : ι → Game E F Str Dg} {x : E} (z : ∀ i ∈ s, (g i).diff x = 0) :
    (draw s w g).diff x = 0 := by
  simp only [draw, Game.diff_after, Prog.ex_meas, LinearMap.smul_apply, Game.diff_smul, Module.End.one_apply]
  exact sum_eq_zero fun i _ => by rw [z i i.2, mul_zero]
variable {M : Eng E F U Ω Pl Vv Str Dg O} {h : ℕ → Str → Dg} {lb J : ℕ} {ν ζ : ℝ} (o : M.Ok h lb J ν ζ) {p₀ : Prog ℂ E U}
  {q : U → Prop} (on : ∀ k, p₀.K k 1 ≠ 0 → p₀.K k 1 ∈ M.𝒦 (p₀.out k) ∧ q (p₀.out k))
include o on
theorem Eng.grid_zero (a : ∀ u, q u → Single (M.s u).S) : (grid J lb (M.game p₀)).diff 1 = 0 :=
  draw_zero fun _ _ => diff_bind0 _ _ _ fun k n => fill_zero (o.fill _) (a _ (on k n).2) _ _
theorem Eng.find_supp (k) (n : (M.find p₀).K k 1 ≠ 0) : q ((M.find p₀).out k).1 ∧
    (M.s ((M.find p₀).out k).1).S.ent ((M.find p₀).out k).2.1 ∧
    ∃ y ∈ M.𝒦 ((M.find p₀).out k).1, M.Fd ((M.find p₀).out k).2.2 y ≠ 0 := by
  obtain ⟨k, a, ω⟩ := k
  change M.Fd ω ((M.s (p₀.out k)).fill.K a (p₀.K k 1)) ≠ 0 at n
  have n1 : (M.s (p₀.out k)).fill.K a (p₀.K k 1) ≠ 0 := fun z => n (by rw [z, map_zero])
  have n2 := on k fun z => n1 (by rw [z, map_zero])
  exact ⟨n2.2, (M.s _).S.Fill_ent (o.fill _).pos (o.fill _).le (o.fill _).par a _ n1, _,
    (Eng.spec o _).inv _ (o.invH _) (o.invV _) a _ n2.1, n⟩
end fill

variable {σ : Sig} {Key : Type} [Fintype Key] (π : Key → ℝ) {cm : ℕ → ℝ} {Φ : FPar} {r n t lb : ℕ} {η : ℝ}
/-- On the support of φ the messages under a point are fixed by the other coin cells. -/
theorem advIn_zero' {M : Key → Data σ} (S : ∀ κ, Std (M κ)) (P : ∀ κ, Ops (M κ)) (ft : ∀ κ, (P κ).FT = (S κ).ops.FT) (φ : Key → σ.Hs) (d : ∀ κ z, ((S κ).f z).Diag) (n0 : 0 < n)
    (μ : ∀ κ, σ.Pt → (M κ).Lab → (σ.Pt → σ.Val) → ℕ → (M κ).Msg) (own : ∀ κ z Z g v, μ κ z Z (Function.update g z v) = μ κ z Z g)
    (fix : ∀ κ i z Z b, φ κ b ≠ 0 → (M κ).at' i z Z b → ∀ j ≤ i, (M κ).msg ((M κ).fst z) b j = μ κ z Z b.2 j) :
    AdvIn π (fun κ => ⟨M κ, P κ, φ κ⟩) cm r n 0 0 := by
  have e : ∀ κ i j, ((P κ).entry cm n i j).diff (φ κ) = 0 := fun κ i j => by
    have n1 : (0 : ℝ) < n := by exact_mod_cast n0
    refine (mul_eq_zero.1 ((diagG_diff n1 _).trans (sub_eq_zero.2 (sum_congr rfl fun x _ => ?_)))).resolve_left n1.ne'
    have c : ∀ m y, ev ((S κ).ops.FT x.1 x.2.1) (pj (fun b : σ.Bs => μ κ x.1 x.2.1 b.2 (i - j) = m) y) = _ := fun m =>
      ev_comm (pj_proj _) (((S κ).f _).ft_comm (pj_proj _).sym (pj_comm _ _) ((d κ _).pjc fun g => μ κ x.1 x.2.1 g (i - j) = m)
        (pj_cell_comm _ _ _ fun a g v => by rw [own]) _ _)
    rw [sum_congr rfl fun m _ => by rw [pj_supp (q := fun b : σ.Bs => μ κ x.1 x.2.1 b.2 (i - j) = m) fun b hb => by
      rw [pj_ap] at hb
      split_ifs at hb with a
      exacts [by rw [← fix κ i _ _ b hb a.1 _ (Nat.sub_le _ _)]; rfl, absurd rfl hb]]]
    simp only [ev_smul, ← mul_sum, ft, c]
    rw [← ev_sum, ← sum_mul, pj_sum univ (p := fun m (b : σ.Bs) => μ κ x.1 x.2.1 b.2 (i - j) = m)
      fun _ _ _ _ _ a b => a.symm.trans b, pj_true (p := fun b : σ.Bs => ∃ m ∈ univ, μ κ x.1 x.2.1 b.2 (i - j) = m)
      fun b => ⟨_, mem_univ _, rfl⟩, one_mul]
  constructor <;> exact (abs_eq_zero.2 (sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (draw_zero fun _ _ => e κ _ _))).le
theorem advIn_zero {M : Key → Data σ} (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) (d : ∀ κ z, ((S κ).f z).Diag) (n0 : 0 < n)
    (μ : ∀ κ, σ.Pt → (M κ).Lab → (σ.Pt → σ.Val) → ℕ → (M κ).Msg) (own : ∀ κ z Z g v, μ κ z Z (Function.update g z v) = μ κ z Z g)
    (fix : ∀ κ i z Z b, φ κ b ≠ 0 → (M κ).at' i z Z b → ∀ j ≤ i, (M κ).msg ((M κ).fst z) b j = μ κ z Z b.2 j) :
    AdvIn π (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) cm r n 0 0 := advIn_zero' π S _ (fun _ => rfl) φ d n0 μ own fix
variable {I : Key → Inst σ}
/-- For labels that occur, each column has one chain (as when h is injective on links). -/
def Inst.Sole (I : Inst σ) : Prop := ∀ u, pj (I.M.occ u) I.φ ≠ 0 → ∀ b b', I.M.has u b → I.M.has u b' →
  ∀ p ∈ I.M.opens u.1 b, p ∈ I.M.opens u.1 b' → I.M.val u.1 b p = I.M.val u.1 b' p
theorem Inst.sole_of {I : Inst σ} (h : I.M.Hyp r n t lb) (i : ∀ u, pj (I.M.occ u) I.φ ≠ 0 → ∀ b b', I.M.has u b → I.M.has u b' →
    ∀ p l, ¬ I.M.Coll I.M.h ((I.M.ch u.2.1 u.2.2).lk (I.M.val u.1 b p) l, (I.M.ch u.2.1 u.2.2).lk (I.M.val u.1 b' p) l)) :
    I.Sole := fun u c b b' a a' p o o' => by
  by_contra ne
  obtain ⟨l, -, d⟩ := (h.chains u).collide (mem_filter.2 ⟨mem_univ _, a⟩) (mem_filter.2 ⟨mem_univ _, a'⟩) o o' ne
  exact i u c b b' a a' p l d
theorem Inst.Sole.single {I : Inst σ} (s : I.Sole) (u) (c : pj (I.M.occ u) I.φ ≠ 0) : Single (I.M.supply u) :=
  fun _ a _ a' => s u c _ _ (mem_filter.1 a).2 (mem_filter.1 a').2
theorem Inst.Sole.noT {I : Inst σ} (s : I.Sole) {u tb b} (c : pj (I.M.occ u) I.φ ≠ 0) (e : (I.M.supply u).ent tb)
    (y : ∃ y, pj (I.M.has u) y = y ∧ pj (fun b' => b' = b) y ≠ 0) : I.M.has u b ∧ ¬ I.M.CoT u tb b := by
  obtain ⟨y, hy, n⟩ := y
  obtain ⟨w, n', rfl⟩ := pj_support n
  have a := pj_fix_iff.1 hy _ n'
  refine ⟨a, fun ⟨p, op, v, hv, l, _, d⟩ => ?_⟩
  obtain ⟨ω, m, op', rfl⟩ := e p v hv
  exact d.1 (congrArg ((I.M.ch u.2.1 u.2.2).lk · l) (s u c _ _ (mem_filter.1 m).2 a p op' op))
theorem advRun_zero (o : ∀ κ, (I κ).Ok cm Φ r n t lb η) (n0 : 0 < n) (r0 : 0 < r) {P : EP} (hP : P.Hyp) (hν : P.ν = Φ.ν)
    (s : ∀ κ, (I κ).Sole) (no : ∀ κ u tb b, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ((I κ).M.supply u).ent tb → (I κ).M.has u b →
      ¬ (I κ).M.CoB u tb b) : AdvRun π I Φ lb (fun κ => (I κ).amp Φ P n) 0 0 := by
  have e := fun κ => (o κ).ops.eng (I κ).φ (o κ).hyp (o κ).fit
  have on : ∀ κ k, ((I κ).amp Φ P n).K k 1 ≠ 0 → ((I κ).amp Φ P n).K k 1 ∈ ((I κ).P.eng Φ (I κ).φ).𝒦 (((I κ).amp Φ P n).out k) ∧
      pj ((I κ).M.occ (((I κ).amp Φ P n).out k)) (I κ).φ ≠ 0 := fun κ k ne => by
    have x := Eng.X_eff (hν ▸ e κ) (hν ▸ (o κ).ν_pos r0)
    obtain ⟨a, b, c⟩ := rlz_spec x.1 x.2
    have := EP.entry_inv hP a b (Eng.unit (by exact_mod_cast n0) (o κ).wt) _ (by rw [c]; exact Eng.live_X (hν ▸ e κ))
      (Eng.live_Ψ (e κ) n) k.1 1 k.2
    exact ⟨this.1, fun z => ne (this.2 z)⟩
  refine ⟨by rw [sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (Eng.grid_zero (e κ) (on κ) (s κ).single), abs_zero],
    (sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (sum_eq_zero fun k _ => (@ite_eq_right_iff _ _ (_) _ _).2 fun c => ?_)).le⟩
  by_contra z
  obtain ⟨a, b, d⟩ := Eng.find_supp (q := fun u => pj ((I κ).M.occ u) (I κ).φ ≠ 0) (e κ) (on κ) k fun x => z (by rw [x]; simp)
  exact c.elim ((s κ).noT a b d).2 (no κ _ _ _ a b ((s κ).noT a b d).1)
theorem advK_zero {Ky : Type} [Fintype Ky] [Nonempty Ky] (D : ∀ κ, KeyD (I κ).M Ky) (o : ∀ κ, (I κ).Ok cm Φ r n t lb 0)
    (n0 : 0 < n) {j m : ℕ} (m' : ℕ) (hj : tq Ky j ^ 2 ≤ 1) (s : ∀ κ, (I κ).Sole)
    (no : ∀ κ u tb b, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ((I κ).M.supply u).ent tb → (I κ).M.has u b → ¬ (I κ).M.CoB u tb b)
    (one : ∀ κ u k k', pj ((I κ).M.occ u) (I κ).φ ≠ 0 → (D κ).key u k → (D κ).key u k' → k = k') :
    AdvK π I D Φ n lb j m m' 0 0 := by
  have on : ∀ κ k, (((I κ).engK Φ).priorK ((I κ).keys (D κ)) n j m).K k 1 ≠ 0 →
      (((I κ).engK Φ).priorK ((I κ).keys (D κ)) n j m).K k 1 ∈ ((I κ).engK Φ).𝒦 ((((I κ).engK Φ).priorK ((I κ).keys (D κ)) n j m).out k) ∧
      pj ((I κ).M.occ ((((I κ).engK Φ).priorK ((I κ).keys (D κ)) n j m).out k)) (I κ).φ ≠ 0 := fun κ k ne => by
    obtain ⟨a, -, e, -⟩ := Eng.priorK_K (M := (I κ).engK Φ) ((I κ).keys (D κ)) hj (by exact_mod_cast n0) (o κ).wt k 1
    exact ⟨e ▸ Submodule.smul_mem _ a ((o κ).engK.mem _), fun z => ne (e.trans (smul_eq_zero_of_right a z))⟩
  refine ⟨by rw [sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (Eng.grid_zero (o κ).engK (on κ) (s κ).single), abs_zero],
    (sum_eq_zero fun κ _ => mul_eq_zero_of_right _ ?_).le⟩
  rw [Eng.findK, Prog.pr, Prog.ex_bind]
  refine sum_eq_zero fun k _ => ?_
  by_cases z : (((I κ).engK Φ).find (((I κ).engK Φ).priorK ((I κ).keys (D κ)) n j m)).K k 1 = 0
  · simp [z, Prog.ex]
  obtain ⟨a, b, d⟩ := Eng.find_supp (q := fun u => pj ((I κ).M.occ u) (I κ).φ ≠ 0) (o κ).engK (on κ) k z
  have nd := not_or.2 ⟨((s κ).noT a b d).2, no κ _ _ _ a b ((s κ).noT a b d).1⟩
  beta_reduce
  rw [if_neg (show ¬ ((I κ).keys (D κ)).dir _ from nd)]
  exact sum_eq_zero fun x _ => if_neg fun w => w.elim nd fun w => w.1.2 (one κ _ _ _ a w.1.1 w.2)

end QueryEngine
