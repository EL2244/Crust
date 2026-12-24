import Moulin.QGroupA
import Oracle.RunOutA
/-! The chance to name a bad group of points. -/
namespace Threshold.Moulin.Grp
open Skel Skel.Dist Skel.Prog Skel.Q
open Vecs (askAll)
open Orc (anyBad)
set_option linter.unusedSectionVars false
variable {X Y G α : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq G] {R : Reg X Y} {uY : List Y} {zs : List X}
  {gs : List G} {P : G → List X} {bad : G → List Y → Bool} {β τ : Rat}

theorem Bf_qry (H : Groups uY zs gs P bad β) (hτ : 0 < τ) (ov : Table X Y) (Ψ : Fam R) :
    Bf uY zs gs P bad (fun h => R.orc (over ov h) (Ψ h)) ≤ (1 + τ⁻¹) * Bf uY zs gs P bad Ψ + (1 + τ) * 4 * (β * Nf uY zs Ψ) := by
  have c0 : 0 ≤ (1 + τ) * 4 := by grind
  refine Rat.le_trans (lsum_le fun g hg => mean_le H hg Ψ c0 _ (fun h => R.nrm (mskG (P g) (Ψ h))) (fun _ => R.nrm_nonneg _)
    fun h h' => orc_near hτ (fun z hz => by unfold over; rw [mix_off h h' hz]) _ _) ?_
  rw [lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left, ← E_lsum]
  exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left (E_mono _ fun h => sum_mskG H (Ψ h)) H.b0) c0)
theorem sum_Bx {γ : Type} (l : List γ) (Φ : γ → Fam R) (g : G) : lsum l (fun o => Bx uY zs P bad g (Φ o)) =
    (tabs uY R.y0 zs).E fun h => (tabs uY R.y0 zs).E fun h' =>
      ind (bad g ((P g).map h)) * lsum l fun o => R.nrm fun b => Φ o h b - Φ o (mix (P g) h h') b :=
  (E_lsum _ l fun o h => (tabs uY R.y0 zs).E fun h' =>
      ind (bad g ((P g).map h)) * R.nrm fun b => Φ o h b - Φ o (mix (P g) h h') b).symm.trans
    (E_congr _ fun h => (E_lsum _ l fun o h' => ind (bad g ((P g).map h)) * R.nrm fun b => Φ o h b - Φ o (mix (P g) h h') b).symm.trans
      (E_congr _ fun _ => lsum_mul_left _ _ _))
theorem Bf_meas {γ : Type} (I : Ins R γ) (Ψ : Fam R) :
    lsum I.l (fun o => Bf uY zs gs P bad fun h => R.app (I.M o) (Ψ h)) ≤ Bf uY zs gs P bad Ψ := by
  unfold Bf
  rw [lsum_comm]
  refine lsum_le fun g _ => ?_
  rw [sum_Bx]
  refine E_mono _ fun h => E_mono _ fun h' => Rat.mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
  refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (I.le fun b => Ψ h b - Ψ (mix (P g) h h') b)
  rw [Reg.app_sub]
theorem Bf_read (H : Groups uY zs gs P bad β) (hτ : 0 < τ) (x0 : X) (Ψ : Fam R) :
    lsum uY (fun o => Bf uY zs gs P bad (cut (fun h => h x0) o Ψ)) ≤
      (1 + τ⁻¹) * Bf uY zs gs P bad Ψ + (1 + τ) * 4 * (β * Nf uY zs Ψ) := by
  have c0 : 0 ≤ (1 + τ) * 4 := by grind
  have k0 := Rat.mul_nonneg H.b0 (Nf_nonneg (uY := uY) (zs := zs) Ψ)
  have one : ∀ g ∈ gs, lsum uY (fun o => Bx uY zs P bad g (cut (fun h => h x0) o Ψ)) ≤
      (1 + τ⁻¹) * Bx uY zs P bad g Ψ + (if x0 ∈ P g then (1 + τ) * 4 * (β * Nf uY zs Ψ) else 0) := fun g hg => by
    rw [sum_Bx]
    refine Rat.le_trans (mean_le H hg Ψ (a := 1 + τ⁻¹) (c := if x0 ∈ P g then (1 + τ) * 4 else 0)
      (by split; exact c0; exact Rat.le_refl) _ (fun h => R.nrm (Ψ h)) (fun _ => R.nrm_nonneg _) fun h h' => ?_) ?_
    · refine Rat.le_trans (Srch.cut_pt hτ H.full.nodup (h x0) (mix (P g) h h' x0) (Ψ h) (Ψ (mix (P g) h h'))) (Rat.add_le_add_left.2
        (Rat.mul_le_mul_of_nonneg_right ?_ (R.nrm_nonneg _)))
      by_cases e : x0 ∈ P g
      · rw [if_pos e]; split; exact c0; exact Rat.le_refl
      · rw [if_neg e, mix_off h h' e, if_pos rfl]; exact Rat.le_refl
    · refine Rat.add_le_add_left.2 ?_
      split
      · exact Rat.le_refl
      · exact le_of_eq' (Rat.zero_mul _)
  unfold Bf
  rw [lsum_comm]
  refine Rat.le_trans (lsum_le one) ?_
  rw [lsum_add, lsum_mul_left]
  exact Rat.add_le_add_left.2 (one_group H x0 (Rat.mul_nonneg c0 k0))

theorem any_le (hn : gs.Nodup) (p : G → Bool) {l : List G} (hl : ∀ g ∈ l, g ∈ gs) :
    ind (l.any p) ≤ lsum gs fun g => if g ∈ l then ind (p g) else 0 := by
  have n0 : ∀ g ∈ gs, (0 : Rat) ≤ if g ∈ l then ind (p g) else 0 := fun g _ => by split; exact ind_nonneg _; exact Rat.le_refl
  cases e : l.any p with
  | false => rw [ind_false]; exact lsum_nonneg n0
  | true =>
    obtain ⟨g, hg, pg⟩ := List.any_eq_true.1 e
    have := le_lsum_of_mem n0 (hl g hg)
    rwa [if_pos hg, pg] at this
theorem leaf (H : Groups uY zs gs P bad β) (hτ : 0 < τ) {l : List G} (hl : ∀ g ∈ l, g ∈ gs) {m : Nat} (hm : l.length ≤ m)
    (Ψ : Fam R) : ((tabs uY R.y0 zs).E fun h => R.nrm (Ψ h) * ind (l.any fun g => bad g ((P g).map h))) ≤
      (1 + τ⁻¹) * Bf uY zs gs P bad Ψ + (1 + τ) * ((m : Rat) * (β * Nf uY zs Ψ)) := by
  have k0 := Rat.mul_nonneg H.b0 (Nf_nonneg (uY := uY) (zs := zs) Ψ)
  have t0 : 0 ≤ 1 + τ := by grind
  have one : ∀ g ∈ gs, ((tabs uY R.y0 zs).E fun h => R.nrm (Ψ h) * if g ∈ l then ind (bad g ((P g).map h)) else 0) ≤
      (1 + τ⁻¹) * Bx uY zs P bad g Ψ + if g ∈ l then (1 + τ) * (β * Nf uY zs Ψ) else 0 := fun g hg => by
    by_cases e : g ∈ l
    · simp only [if_pos e]
      have h1 := mean_le (bad := bad) H hg Ψ (a := 1 + τ⁻¹) (c := 1 + τ) t0 (fun h _ => R.nrm (Ψ h))
        (fun h => R.nrm (Ψ h)) (fun _ => R.nrm_nonneg _) fun h h' => by
          have := Reg.nrm_near hτ (Ψ h) (Ψ (mix (P g) h h')); grind
      refine Rat.le_trans (le_of_eq' (E_congr _ fun h => ?_)) h1
      rw [E_const, tabs_mass H.full, Rat.one_mul, Rat.mul_comm]
    · simp only [if_neg e, Rat.mul_zero, E_zero, Rat.add_zero]
      exact Rat.mul_nonneg (inv_add_nn hτ) (Bx_nonneg g Ψ)
  refine Rat.le_trans (E_mono _ fun h => Rat.mul_le_mul_of_nonneg_left (any_le H.gn _ hl) (R.nrm_nonneg _)) ?_
  refine Rat.le_trans (le_of_eq' ((E_congr _ fun h => (lsum_mul_left _ _ _).symm).trans
    (E_lsum _ gs fun g h => R.nrm (Ψ h) * if g ∈ l then ind (bad g ((P g).map h)) else 0))) ?_
  refine Rat.le_trans (lsum_le one) ?_
  rw [lsum_add, lsum_mul_left]
  refine Rat.add_le_add_left.2 (Rat.le_trans (fam_count H.gn l (Rat.mul_nonneg t0 k0)) ?_)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hm) (Rat.mul_nonneg t0 k0)
  grind

def bnd (m n : Nat) (τ B K : Rat) : Rat := ((n : Rat) + 1 + τ) * (τ⁻¹ * B + (4 * n + m) * K)
theorem bnd_nn (m n : Nat) (hτ : 0 < τ) {B K : Rat} (hB : 0 ≤ B) (hK : 0 ≤ K) : 0 ≤ bnd m n τ B K := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have m0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  exact Rat.mul_nonneg (by grind) (Rat.add_nonneg (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hτ)) hB) (Rat.mul_nonneg (by grind) hK))
theorem bnd_leaf (m n : Nat) (hτ : 0 < τ) {B K : Rat} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    (1 + τ⁻¹) * B + (1 + τ) * ((m : Rat) * K) ≤ bnd m n τ B K := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have m0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have e : τ * τ⁻¹ = 1 := Rat.mul_inv_cancel τ (by grind)
  have a := Rat.mul_nonneg n0 (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hτ)) hB)
  have b := Rat.mul_nonneg n0 hK
  have c := Rat.mul_nonneg n0 b
  have d := Rat.mul_nonneg (Rat.le_of_lt hτ) b
  have g := Rat.mul_nonneg m0 b
  have f : τ * (τ⁻¹ * B) = B := by rw [← Rat.mul_assoc, e, Rat.one_mul]
  unfold bnd
  generalize τ⁻¹ = i at *
  grind
theorem bnd_sum {γ : Type} (l : List γ) (m n : Nat) (hτ : 0 < τ) (b0 : 0 ≤ β) {B N : γ → Rat} {B0 N0 : Rat} (hB : lsum l B ≤ B0)
    (hN : lsum l N ≤ N0) : lsum l (fun o => bnd m n τ (B o) (β * N o)) ≤ bnd m n τ B0 (β * N0) := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have m0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  unfold bnd
  rw [lsum_mul_left, lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (by grind)
  have a := Rat.mul_le_mul_of_nonneg_left hB (inv_nonneg' (Rat.le_of_lt hτ))
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left hN b0) (show (0 : Rat) ≤ 4 * n + m by grind)
  grind
theorem bnd_step (m n : Nat) (hτ : 0 < τ) (B K : Rat) :
    bnd m n (τ + 1) ((1 + τ⁻¹) * B + (1 + τ) * 4 * K) K = bnd m (n + 1) τ B K := by
  have e : τ * τ⁻¹ = 1 := Rat.mul_inv_cancel τ (by grind)
  have e' : (τ + 1)⁻¹ * (τ + 1) = 1 := Rat.inv_mul_cancel (τ + 1) (by grind)
  have f : (1 + τ⁻¹) * B + (1 + τ) * 4 * K = (τ + 1) * (τ⁻¹ * B + 4 * K) := by
    generalize τ⁻¹ = i at *; grind
  unfold bnd
  rw [f, ← Rat.mul_assoc (τ + 1)⁻¹, e', Rat.natCast_add]
  generalize τ⁻¹ = i
  grind

theorem bassoc {Q A a b c : Type} (U : Prog Q A a) (f : a → Prog Q A b) (g : b → Prog Q A c) :
    (U.bind f).bind g = U.bind fun x => (f x).bind g := by
  induction U with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem cov_all {γ : Type} (l : List X) (k : List Y → Prog X Y γ) (c : Cov zs (QP.ofProg ((askAll l).bind k) : QP R X Y γ)) :
    (∀ x ∈ l, x ∈ zs) ∧ ∃ ys, Cov zs (QP.ofProg (k ys) : QP R X Y γ) := by
  induction l generalizing k with
  | nil => exact ⟨fun _ h => (nomatch h), [], c⟩
  | cons x l ih =>
    have d : Cov zs (QP.ofProg (((askAll l).map (R.y0 :: ·)).bind k) : QP R X Y γ) := c.2 R.y0
    unfold Prog.map at d
    rw [bassoc] at d
    obtain ⟨a, ys, b⟩ := ih _ d
    exact ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ c.1) (a z), _, b⟩
theorem cov_any {γ : Type} (l : List G) (k : Bool → Prog X Y γ) (c : Cov zs (QP.ofProg ((anyBad P bad l).bind k) : QP R X Y γ)) :
    ∀ g ∈ l, ∀ x ∈ P g, x ∈ zs := by
  induction l generalizing k with
  | nil => exact fun _ h => nomatch h
  | cons g l ih =>
    rw [anyBad, bassoc] at c
    obtain ⟨a, ys, b⟩ := cov_all _ _ c
    unfold Prog.map at b
    rw [bassoc] at b
    exact fun g' hg => (List.mem_cons.1 hg).elim (fun e => e ▸ a) (ih _ b g')
theorem pv_gives {h : X → Y} (g : α → Rat) {U : Prog X Y α} {a : α} (e : Gives h U a) : Skel.Q.pv h g U = g a := by
  induction U with
  | ret b => exact congrArg g (Eq.symm e)
  | ask x k ih => exact ih _ e
  | coin d k ih => exact e.elim

theorem aux (H : Groups uY zs gs P bad β) (hg : ∀ g, (∀ x ∈ P g, x ∈ zs) → g ∈ gs) (f : α → List G) {m : Nat}
    (hm : ∀ a, (f a).length ≤ m) (T : QP R X Y α) :
    ∀ (n : Nat) (τ : Rat) (Ψ : Fam R), T.Budget (fun _ => 1) 1 n →
      Cov zs (T.bind fun a => .ofProg ((anyBad P bad (f a)).bind .ret)) → 0 < τ →
      ((tabs uY R.y0 zs).E fun h => ev h (fun a => ind ((f a).any fun g => bad g ((P g).map h))) T (Ψ h)) ≤
        bnd m n τ (Bf uY zs gs P bad Ψ) (β * Nf uY zs Ψ) := by
  induction T with
  | ret a =>
    exact fun n τ Ψ _ c hτ => Rat.le_trans (leaf H hτ (fun g m => hg g (cov_any _ _ c g m)) (hm a) Ψ)
      (bnd_leaf m n hτ (Bf_nonneg Ψ) (Rat.mul_nonneg H.b0 (Nf_nonneg Ψ)))
  | ask x0 k ih =>
    intro n τ Ψ hb c hτ
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := hb.1; omega⟩
    have t1 : 0 < τ + 1 := by grind
    refine Rat.le_trans (le_of_eq' (E_cut H.full.nodup (fun h => h x0) (fun h => H.full.all _) _
      (fun o h v => ev h (fun a => ind ((f a).any fun g => bad g ((P g).map h))) (k o) v) (fun o h => ev_zero h _ _) Ψ)) ?_
    refine Rat.le_trans (lsum_le fun o _ => ih o j (τ + 1) _ (hb.2 o) (c.2 o) t1) ?_
    rw [← bnd_step m j hτ]
    exact bnd_sum uY m j t1 H.b0 (Bf_read H hτ x0 Ψ) (Nf_cut H.full.nodup _ Ψ)
  | coin d k ih =>
    intro n τ Ψ hb c hτ
    refine Rat.le_trans (le_of_eq' (E_comm _ d fun h b =>
      ev h (fun a => ind ((f a).any fun g => bad g ((P g).map h))) (k b) (Ψ h))) ?_
    exact E_le_const _ (bnd_nn m n hτ (Bf_nonneg Ψ) (Rat.mul_nonneg H.b0 (Nf_nonneg Ψ))) fun b s => ih b n τ Ψ (hb b s) (c b s) hτ
  | meas I k ih =>
    intro n τ Ψ hb c hτ
    refine Rat.le_trans (le_of_eq' (E_lsum _ I.l fun o h =>
      ev h (fun a => ind ((f a).any fun g => bad g ((P g).map h))) (k o) (R.app (I.M o) (Ψ h)))) ?_
    exact Rat.le_trans (lsum_le fun o s => ih o n τ (fun h => R.app (I.M o) (Ψ h)) (hb o) (c o s) hτ)
      (bnd_sum I.l m n hτ H.b0 (Bf_meas I Ψ) (Nf_meas I Ψ))
  | qry ov k ih =>
    intro n τ Ψ hb c hτ
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := hb.1; omega⟩
    have t1 : 0 < τ + 1 := by grind
    refine Rat.le_trans (ih j (τ + 1) (fun h => R.orc (over ov h) (Ψ h)) hb.2 c t1) ?_
    have s := bnd_sum [()] m j t1 H.b0 (B := fun _ => Bf uY zs gs P bad fun h => R.orc (over ov h) (Ψ h))
      (N := fun _ => Nf uY zs fun h => R.orc (over ov h) (Ψ h))
      (by rw [lsum_cons, lsum_nil, Rat.add_zero]; exact Bf_qry H hτ ov Ψ)
      (by rw [lsum_cons, lsum_nil, Rat.add_zero]; exact le_of_eq' (Nf_qry (over ov) Ψ))
    rw [lsum_cons, lsum_nil, Rat.add_zero, bnd_step m j hτ] at s
    exact s

/-- back x lists the groups that can hold the point x. The payoff F a is at most the test of the groups f a, on each table. -/
theorem groups (hY : Full uY) (pn : ∀ g, (P g).Nodup) (dis : ∀ g g' x, x ∈ P g → x ∈ P g' → g = g')
    (rare : ∀ g, (iid (unif uY) (P g).length).E (fun ys => ind (bad g ys)) ≤ β) (b0 : 0 ≤ β) (back : X → List G)
    (hb : ∀ g, ∃ x ∈ P g, g ∈ back x) (f : α → List G) {m q : Nat} (hm : ∀ a, (f a).length ≤ m) (T : QP R X Y α)
    (hT : T.Budget (fun _ => 1) 1 q) (F : α → Prog X Y Bool)
    (hF : ∀ h a, Skel.Q.pv h ind (F a) ≤ ind ((f a).any fun g => bad g ((P g).map h))) :
    val uY [] (T.bind fun a => .ofProg (F a)) ≤ ((q : Rat) + 2) * ((4 * q + m) * β) := by
  obtain ⟨z, -, -, -, c1⟩ := exists_cov hY (T.bind fun a => .ofProg (F a)) []
  obtain ⟨zs, hn, hp, hz, c⟩ := exists_cov hY (T.bind fun a => .ofProg ((anyBad P bad (f a)).bind .ret)) z
  obtain ⟨u, un, hu⟩ := exists_cover (zs.flatMap back)
  have H : Groups uY zs (u.filter fun g => decide (∀ x ∈ P g, x ∈ zs)) P bad β :=
    ⟨hY, hn, un.filter _, pn, fun g m => of_decide_eq_true (List.mem_filter.1 m).2, dis, rare, b0⟩
  have h := aux H (fun g m => by
    obtain ⟨x, a, b⟩ := hb g
    exact List.mem_filter.2 ⟨hu g (List.mem_flatMap.2 ⟨x, m x a, b⟩), decide_eq_true m⟩) f hm T q 1 (fun _ => R.v0) hT c (by decide)
  rw [Bf_const, Nf_v0 hY] at h
  rw [val_eq hY hn hp _ (Cov.mono hz c1)]
  refine Rat.le_trans (E_mono _ fun t => ?_) (Rat.le_trans h (le_of_eq' ?_))
  · rw [over_nil, ev_bind_ofProg]; exact ev_mono t (hF t) T _
  · unfold bnd
    rw [Rat.mul_zero]
    grind
end Threshold.Moulin.Grp
