import Hiding.Start
import Hiding.Good
import Hiding.LevelTools
/-! The hidden points are hard to guess, and the world with two spare registers. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
def Con (r : X × Θ) (g : S.Rec) : Prop := ∃ f, S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun _ => True) f
def hidP (g : S.Rec) : Fin m → Prop := S.L.hid (S.L.rho g.2.2.2.1)
def Xh (r : X × Θ) (g : S.Rec) : Finset (Option Cu) := if S.Con r g then S.cells (S.dat r g) g.2.2.2.1 g.1 (S.hidP g) else ∅
def Q (r : X × Θ) (g : S.Rec) : (Φ →ₗ[K] Y) → Prop := fun f =>
  S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun _ => True) f ∧ S.has (S.view r g) g.2.2.2.1 g.1 (S.vis g.2.2.2.1) f
def core (r : X × Θ) (g : S.Rec × Sp Cu Y) (u : St C Cu Y M) : St C Cu Y M :=
  slice g.2 (S.prog (S.view r g.1) g.1.2.2.2.1 g.1.1 S.L.cell (S.calls (S.Q r g.1) u))
def aH (ρ : Fin m → Co) : ℂ := amp ({k // S.L.hid ρ k} → Y)
def aB (g : S.Rec) : ℂ := amp (Non × Ω1 × Ω2) * S.aH (S.L.rho g.2.2.2.1)
lemma wB_op (r g) (u : St C Cu Y M) : S.wB.op r g u = S.aB g.1 • S.core r g u := smul_smul ..
def wA : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m) where
  G := (S.Rec × Sp Cu Y) × Sp Cu Y
  pf r g := S.wB.pf r g.1
  op r g u := amp (Non × Ω1 × Ω2) • slice g.2 (S.prog (S.dat r g.1.1) g.1.1.2.2.2.1 g.1.1.1 (S.hidP g.1.1) (S.core r g.1 u))
lemma pt_view (r g v n k) (h : ¬ S.hidP g k) : S.pt (S.view r g) v n k = S.pt (S.dat r g) v n k ∧ S.raw (S.view r g) v n k = S.raw (S.dat r g) v n k := by
  simp only [pt, raw, view, if_neg (show ¬ S.L.hid _ k from h), and_self]
theorem rare_hid (r : X × Θ) (η0 : 0 ≤ η) : Hid (fun g : S.Rec × Sp Cu Y => ‖S.aB g.1‖ ^ 2)
    (fun g => (S.wB.pf r g, fun (u : St C Cu Y M) => S.core r g u)) (fun g => S.Xh r g.1) η := by
  intro φ φ0 i
  let ψ : S.Rec × Sp Cu Y → ℝ := fun g => ‖S.aB g.1‖ ^ 2 * φ (S.wB.pf r g, fun u => S.core r g u)
  have ψ0 : ∀ g, 0 ≤ ψ g := fun g => mul_nonneg (by positivity) (φ0 _)
  by_cases ex : ∃ w0, i = some (S.bits w0)
  swap
  · rw [sum_eq_zero fun g _ => if_neg fun k => ex (by
      simp only [Xh] at k; split_ifs at k
      · obtain ⟨j, -, e⟩ := mem_image.1 k; exact ⟨_, e.symm⟩
      · simp at k)]
    exact mul_nonneg η0 (sum_nonneg fun g _ => ψ0 g)
  obtain ⟨w0, rfl⟩ := ex
  set k0 := S.L.pos w0
  have mem : ∀ g : S.Rec, some (S.bits w0) ∈ S.Xh r g → S.Con r g ∧ S.hidP g k0 ∧ S.L.pnt k0 (S.dat r g k0) (S.L.τ ∘ g.2.2.2.1) S.L.n0 = w0 :=
    fun g k => by
      unfold Xh at k; split_ifs at k with c
      · obtain ⟨j, hj, e⟩ := mem_image.1 k
        have e := S.bits.injective (Option.some.inj e)
        have : j = k0 := by simp only [k0, ← e, S.L.pos_pnt, S.types]
        subst this
        have hj := (mem_filter.1 hj).2
        exact ⟨c, hj, (S.L.tree_non _ _ _ _ _ (S.L.hid_tree _ _ hj)).trans e⟩
      · simp at k
  show ∑ g : S.Rec × Sp Cu Y, (if some (S.bits w0) ∈ S.Xh r g.1 then ψ g else 0) ≤ η * ∑ g, ψ g
  have mn : ∀ {α : Type} [Fintype α] [Nonempty α] {a b : α → ℝ}, mean a ≤ η * mean b → ∑ x, a x ≤ η * ∑ x, b x := fun {α} _ _ a b h => by
    have pos : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    unfold mean at h
    rwa [← mul_div_assoc, div_le_div_iff_of_pos_right pos] at h
  by_cases lf : ∀ j, ¬ S.L.ch k0 j
  · simp only [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun n _ => sum_le_sum fun a _ => ?_
    rw [sum_comm, sum_comm (s := (univ : Finset Ω2))]
    refine sum_le_sum fun v _ => ?_
    rw [sum_comm, sum_comm (s := (univ : Finset Ω2))]
    refine sum_le_sum fun h _ => ?_
    rw [sum_comm, sum_comm (s := (univ : Finset Ω2))]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_sum]
    by_cases c : (∃ f, S.told r a v h (fun _ => True) f) ∧ S.L.hid (S.L.rho v) k0
    swap
    · rw [sum_eq_zero fun b _ => if_neg fun k => c ⟨(mem (n, a, b, v, h) k).1, (mem (n, a, b, v, h) k).2.1⟩]
      exact mul_nonneg η0 (sum_nonneg fun b _ => ψ0 _)
    obtain ⟨⟨f, hf⟩, hk⟩ := c
    obtain rfl : S.hist r a (S.L.rho v) f = h := by rw [told_eq] at hf; exact hf
    have vw : ∀ b, S.view r (n, a, b, v, S.hist r a (S.L.rho v) f) = SimDistance.view S.L (S.prover r) (S.L.rho v) a b f := fun b =>
      funext fun k => by simp only [view, SimDistance.view, dat_hist]
    refine le_trans (sum_le_sum fun b _ => ?_) (mn (cond_le (SimDistance.view S.L (S.prover r) (S.L.rho v) a · f)
      (fun b => ψ ((n, a, b, v, S.hist r a (S.L.rho v) f), e)) (fun _ => ψ0 _) (fun b b' k => by
        have : S.Q r (n, a, b, v, S.hist r a (S.L.rho v) f) = S.Q r (n, a, b', v, S.hist r a (S.L.rho v) f) := by
          unfold Q; simp only [vw, k]
        simp only [ψ, aB, wB, core, vw, k, this])
      (fun b => S.L.pnt k0 ((S.prover r).dat k0 (S.L.rho v) a b f) (S.L.τ ∘ v) S.L.n0 = w0) η
      fun w => (S.h4 r f).salt _ k0 a _ w0 w hk lf))
    split_ifs with x y
    · exact le_rfl
    · exact absurd (by simpa only [dat_hist] using (mem _ x).2.2) y
    · exact ψ0 _
    · exact le_rfl
  · push Not at lf
    obtain ⟨j, hj⟩ := lf
    simp only [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun n _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin m → Y)))]
    refine sum_le_sum fun h _ => ?_
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin m → Y)))]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_sum]
    refine mn ?_
    rw [mean_update j, mean_update j fun v => ψ ((n, a, b, v, h), e), ← mean_cmul]
    refine mean_le fun v => ?_
    by_cases c : ∃ y, S.L.hid (S.L.rho (Function.update v j y)) k0
    swap
    · rw [show (fun y => if some (S.bits w0) ∈ S.Xh r (n, a, b, Function.update v j y, h) then ψ ((n, a, b, Function.update v j y, h), e) else 0) =
        fun _ => 0 from funext fun y => if_neg fun k => c ⟨y, (mem (n, a, b, Function.update v j y, h) k).2.1⟩, mean_const]
      exact mul_nonneg η0 (mean_nonneg fun _ => ψ0 _)
    obtain ⟨y0, hk⟩ := c
    have nc : ¬ S.L.cell j := S.L.tree_ch _ _ (S.L.hid_tree _ _ hk) hj
    have rh : ∀ y, S.L.rho (Function.update v j y) = S.L.rho v := fun y => funext fun k => by
      unfold Lay.rho; split_ifs with x
      · rw [Function.update_of_ne fun e : k = j => nc (e ▸ x)]
      · rfl
    rw [rh] at hk
    have hh := S.L.hid_ch _ _ _ hk hj
    have pv : ∀ y w k, ¬ S.L.hid (S.L.rho v) k → S.L.pnt k w (S.L.τ ∘ Function.update v j y) n = S.L.pnt k w (S.L.τ ∘ v) n := fun y w k x =>
      S.L.pnt_ch _ _ _ _ _ fun j' c => by
        simp only [Function.comp]; rw [Function.update_of_ne fun e : j' = j => x (hh.2 k (e ▸ c) ▸ hk)]
    have uv : ∀ y k, ¬ S.L.hid (S.L.rho v) k → Function.update v j y k = v k := fun y k x => Function.update_of_ne (fun e : k = j => x (e ▸ hh.1)) _ _
    have inv : ∀ y, ψ ((n, a, b, Function.update v j y, h), e) = ψ ((n, a, b, v, h), e) := fun y => by
      have vw : S.view r (n, a, b, Function.update v j y, h) = S.view r (n, a, b, v, h) := by funext k; simp only [view, dat, rh]
      have p1 : ∀ w k, ¬ S.L.hid (S.L.rho v) k → S.pt w (Function.update v j y) n k = S.pt w v n k ∧ S.raw w (Function.update v j y) n k = S.raw w v n k :=
        fun w k x => by simp only [pt, raw, pv y _ k x, uv y k x, and_self]
      have nh : ∀ k, S.L.cell k → ¬ S.L.hid (S.L.rho v) k := fun k x z => S.L.hid_tree _ _ z x
      have e1 : ∀ w, S.cells w (Function.update v j y) n S.L.cell = S.cells w v n S.L.cell := fun w =>
        image_congr fun k x => by simp only [(p1 w k (nh k (mem_filter.1 x).2)).1]
      have e2 : ∀ w, S.spare w (Function.update v j y) n S.L.cell = S.spare w v n S.L.cell := fun w => by
        unfold spare; congr 1; funext z
        exact propext (forall₂_congr fun k x => by rw [(p1 w k (nh k x)).1, (p1 w k (nh k x)).2])
      have e3 : S.Q r (n, a, b, Function.update v j y, h) = S.Q r (n, a, b, v, h) := by
        funext f; simp only [Q, told, has, vis, rh, vw]
        exact propext (and_congr_right fun _ => forall₂_congr fun k x => by rw [(p1 _ k x.2).1, (p1 _ k x.2).2])
      have e4 : S.L.pf (S.view r (n, a, b, v, h)) n (Function.update v j y) = S.L.pf (S.view r (n, a, b, v, h)) n v := by
        simp only [Lay.pf, rh]
        congr 3
        · funext k; split_ifs with x; exacts [rfl, uv y k x]
        · funext k; split_ifs with x
          · rw [Function.update_of_ne fun e : k = j => by obtain ⟨-, k', a, b⟩ := x; exact a (hh.2 k' (e ▸ b) ▸ hk)]
          · rfl
      simp only [ψ, aB, wB, core, prog, rh, vw, e1, e2, e3, e4]
    simp only [inv]
    refine le_trans (mean_le fun y => ?_) (cond_le S.L.kap (fun _ => ψ ((n, a, b, v, h), e)) (fun _ => ψ0 _) (fun _ _ _ => rfl)
      (fun y => S.L.τ y = S.L.sl w0 j) η fun ρ => S.digest _ ρ)
    split_ifs with x z
    · exact le_rfl
    · exact absurd (by rw [← (mem _ x).2.2, S.L.sl_pnt _ _ _ _ _ (S.L.hid_tree _ _ hk) hj]; simp) z
    · exact ψ0 _
    · exact le_rfl
theorem lev_wA (b) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (u) : P.acc (S.lev (S.l + S.height)) b u = P.acc S.wA b u := by
  refine acc_eq (fun r g e α u => ?_) (fun r Ψ u hΨ => ?_) b P u
  · funext x; simp only [wA, core, slice, prog, act, ten, calls_mm, mm, Pi.smul_apply, smul_eq_mul]; ring
  show ∑ g : S.Rec × Sp Cu Y, Ψ (S.L.pf (S.view r g.1) g.1.1 g.1.2.2.2.1) (amp (Non × Ω1 × Ω2) • slice g.2 (S.levOp (S.l + S.height) r g.1
      (u (S.L.pf (S.view r g.1) g.1.1 g.1.2.2.2.1)))) = ∑ g : (S.Rec × Sp Cu Y) × Sp Cu Y, Ψ (S.L.pf (S.view r g.1.1) g.1.1.1 g.1.1.2.2.2.1)
      (amp (Non × Ω1 × Ω2) • slice g.2 (S.prog (S.dat r g.1.1) g.1.1.2.2.2.1 g.1.1.1 (S.hidP g.1.1)
        (S.core r g.1 (u (S.L.pf (S.view r g.1.1) g.1.1.1 g.1.1.2.2.2.1)))))
  simp only [Fintype.sum_prod_type (α₂ := Sp Cu Y)]
  refine sum_congr rfl fun g _ => ?_
  generalize u _ = u
  generalize S.L.pf _ _ _ = p
  obtain ⟨n, a, b, v, h⟩ := g
  set g : S.Rec := (n, a, b, v, h) with hg
  let U := S.cells (S.dat r g) v n (S.hidP g)
  have lv : S.lv (S.l + S.height) v = fun k => S.L.cell k ∨ S.hidP g k := funext fun k => propext
    (or_congr (and_iff_left_of_imp fun c => by have := S.st_cell k c; omega) (and_iff_left_of_imp fun c => by have := S.ht_lt _ k c; omega))
  have key : ∀ x : Sp Cu Y × Sp Cu Y, amp (Non × Ω1 × Ω2) • slice x.2 (S.prog (S.dat r g) v n (S.hidP g) (S.core r (g, x.1) u)) =
      unif (exch U (x.1, x.2)).2 • amp (Non × Ω1 × Ω2) • slice (exch U (x.1, x.2)).1 (S.levOp (S.l + S.height) r g u) := fun ⟨z1, z2⟩ => by
    have nh : ∀ k, S.L.cell k → ¬ S.hidP g k := fun k x z => S.L.hid_tree _ _ z x
    have c1 : S.cells (S.view r g) v n S.L.cell = S.cells (S.dat r g) v n S.L.cell :=
      image_congr fun k x => by simp only [(S.pt_view r g v n k (nh k (mem_filter.1 x).2)).1]
    have c2 : S.spare (S.view r g) v n S.L.cell = S.spare (S.dat r g) v n S.L.cell := by
      unfold spare; congr 1; funext z
      exact propext (forall₂_congr fun k x => by rw [(S.pt_view r g v n k (nh k x)).1, (S.pt_view r g v n k (nh k x)).2])
    have c3 : S.calls (S.Q r g) u = S.calls (S.has (S.dat r g) v n (S.vis v)) (S.calls (S.told r a v h fun _ => True) u) := by
      rw [calls_calls]; refine Lv.ccongr S (fun f => and_comm.trans (and_congr_left fun _ => forall₂_congr fun k x => ?_)) u
      rw [(S.pt_view r g v n k x.2).1, (S.pt_view r g v n k x.2).2]
    have c4 : S.levOp (S.l + S.height) r g u = S.calls (S.has (S.dat r g) v n (S.vis v))
        (S.prog (S.dat r g) v n (fun k => S.L.cell k ∨ S.hidP g k) (S.calls (S.told r a v h fun _ => True) u)) := by
      unfold levOp
      simp only [hg, lv]
      rw [show (fun s : Fin (S.l + 1) => s.1 ≤ S.l + S.height) = fun _ => True from funext fun t => eq_true (by have := t.2; omega)]
      exact Lv.ccongr S (fun f => (and_iff_right fun t x => by have := t.2; omega).trans (forall_congr' fun k => by simp [vis, hidP, not_or])) _
    have c5 : S.cells (S.dat r g) v n (fun k => S.L.cell k ∨ S.hidP g k) = S.cells (S.dat r g) v n S.L.cell ∪ U := by
      ext i; simp only [U, cells, mem_union, mem_image, mem_filter, mem_univ, true_and, or_and_right, exists_or]
    have dj : ∀ i ∈ U, i ∉ S.cells (S.dat r g) v n S.L.cell := fun i x y => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 x
      exact nh k ((Lv.mem_cells S).1 y) (mem_filter.1 hk).2
    rw [c4, Lv.has_prog S _ _ _ fun k x y => y.elim x.1 x.2, ← c3]
    have hc : S.core r (g, z1) u = slice z1 (S.prog (S.dat r g) v n S.L.cell (S.calls (S.Q r g) u)) := by
      show slice z1 (act (fun _ _ => exch (S.cells (S.view r g) v n S.L.cell)) (ten _ fun _ => S.spare (S.view r g) v n S.L.cell)) = _
      rw [c1, c2]; rfl
    rw [hc]
    funext ⟨c, E, m0⟩
    simp only [slice, prog, act, ten, c5, Pi.smul_apply, smul_eq_mul, show S.cells (S.dat r g) v n (S.hidP g) = U from rfl]
    set V := S.cells (S.dat r g) v n S.L.cell with hV
    have e1 : (exch (V ∪ U) (E, (exch U (z1, z2)).1)).1 = (exch V ((exch U (E, z2)).1, z1)).1 := funext fun i => by
      simp only [exch1, mem_union]; by_cases x : i ∈ U
      · simp [x, dj i x]
      · simp [x]
    have e2 : unif (exch U (z1, z2)).2 * unif (exch (V ∪ U) (E, (exch U (z1, z2)).1)).2 =
        unif (exch V ((exch U (E, z2)).1, z1)).2 * unif (exch U (E, z2)).2 := by
      simp only [unif, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      simp only [exch1, exch2, mem_union]
      by_cases x : i ∈ U
      · simp [x, dj i x]
      · by_cases y : i ∈ V <;> simp [x, y, mul_comm]
    have mU : ∀ k, some (S.pt (S.dat r g) v n k) ∈ U ↔ S.hidP g k := fun k => Lv.mem_cells S
    have mV : ∀ k, some (S.pt (S.dat r g) v n k) ∈ V ↔ S.L.cell k := fun k => Lv.mem_cells S
    have e3 : (∀ k, S.L.cell k ∨ S.hidP g k → tab (exch (V ∪ U) (E, (exch U (z1, z2)).1)).2 (S.pt (S.dat r g) v n k) = S.raw (S.dat r g) v n k) ↔
        (∀ k, S.L.cell k → tab (exch V ((exch U (E, z2)).1, z1)).2 (S.pt (S.dat r g) v n k) = S.raw (S.dat r g) v n k) ∧
        ∀ k, S.hidP g k → tab (exch U (E, z2)).2 (S.pt (S.dat r g) v n k) = S.raw (S.dat r g) v n k := by
      simp only [(Lv.tab_exch _ _ _ _).1, (Lv.tab_exch _ _ _ _).2, mem_union, mU, mV, or_imp, forall_and]
      exact and_congr (forall₂_congr fun k x => by simp [x, nh k x]) (forall₂_congr fun k x => by simp [x])
    rw [e1]
    simp only [spare, cut, e3, ite_and]
    split_ifs
    · linear_combination (exp := 1) (-(amp (Non × Ω1 × Ω2) * S.calls (S.Q r g) u (c, (exch V ((exch U (E, z2)).1, z1)).1, m0))) * e2
    all_goals simp
  rw [← Fintype.sum_prod_type' (f := fun z1 z2 => Ψ p (amp (Non × Ω1 × Ω2) • slice z2 (S.prog (S.dat r g) v n (S.hidP g) (S.core r (g, z1) u))))]
  simp only [key, hΨ]
  rw [Equiv.sum_comp (exch U) fun x => ‖unif x.2‖ ^ 2 * (‖amp (Non × Ω1 × Ω2)‖ ^ 2 * Ψ p (slice x.1 (S.levOp (S.l + S.height) r g u))),
    Fintype.sum_prod_type]
  simp only [← sum_mul, show ∑ z : Sp Cu Y, ‖unif z‖ ^ 2 = 1 from Lv.nn_unif, one_mul]
end Zk
end QueryPcd
