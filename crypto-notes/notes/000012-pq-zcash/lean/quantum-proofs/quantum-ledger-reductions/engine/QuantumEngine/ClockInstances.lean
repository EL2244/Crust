import QuantumEngine.ClockPayment
import QuantumEngine.RealisationIndependence
import QuantumEngine.KeyBoundsModel
/-! Instances for the clock. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical LayerBudget
theorem testA_std {τ : ℝ} (hτ : 0 < τ) : TestA τ (tpar τ).1 (1 / 140) (tpar τ).2 :=
  have ⟨a, b, c, d⟩ := tpar_spec hτ
  ⟨a, b, c, d.trans exp_five, by norm_num⟩
namespace ClockToy
variable {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
  (x : X) (r0 : Rs) (S : Option X → Finset (Vl K k Rs)) (ε : ℝ)
variable (Y) in
/-- The named toy with zero bits: the rest of the coin is r0. -/
def M : Data (sig2 (Option Y × Option (Vl K k Rs)) X Y (Option Y) K Rs k) :=
  { NamedToy.M Y S ε with ok := fun _ _ => univ ×ˢ {r0} }
variable (Y) in
def U (ψ : AddChar K ℂ) : UseC (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) 1 NamedToy.β :=
  ⟨(toy x).plainFl, M Y r0 S ε, NamedToy.R, univ, ⟨useg (h := 1) (m := 1) (e := 1) one_pos rfl le_rfl, ψ, ε / 100000,
    (tpar (ε / 100000)).1, 1 / 140, (tpar (ε / 100000)).2, fun _ _ => ε, True⟩⟩
variable {S ε}
theorem m1 (d : ℝ) (h : d ≤ 1 / 8) : 3 * √d ≤ 2 ∧ 3 * d ≤ 1 := by
  have : √d ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  constructor <;> linarith
theorem m2 (f : Fin 2 → ℕ) : ∑ j, ((min 2 (f j) : ℕ) : ℝ) ≤ (2 : ℕ) * 2 :=
  (sum_le_card_nsmul _ _ ((2 : ℕ) : ℝ) fun j _ => Nat.cast_le.2 (min_le_left _ _)).trans_eq (by simp)
theorem m3 : ((2 : ℕ) : ℝ) ≤ 2 * 2 := by norm_num
theorem m4 : √(2 * 2 * 2) + √(((0 : ℕ) : ℝ) * 1) + √(((1 : ℕ) : ℝ) * ∑ _i ∈ range 1, (3 : ℝ)) ≤ 5 := by
  have a : √(2 * 2 * 2) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [Nat.cast_zero, zero_mul, Real.sqrt_zero, Nat.cast_one, one_mul, sum_range_one]; linarith
theorem ok (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hK : 256 ≤ Fintype.card K) (hR : 8 ≤ Fintype.card Rs)
    (sub : ∀ Z, ∀ v ∈ S Z, v.2 = r0) (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Fin k → K)) {ψ : AddChar K ℂ}
    (hψ : ψ ≠ 1) {J n C : ℕ} (fp : FillPar 4 (1 / 10) 1 1 J n C) : (U Y x r0 S ε ψ).Ok
      ⟨2, 2, 2, 1, fun _ => 1, 1.03, 3 * ε / 8, ε / 200, 5⟩ (1 / 10) (fun _ => 3) ⟨4, 1 / 10, 1, 1, J, n, C⟩ 1 1 1 1 := by
  have r8 : (8 : ℝ) ≤ Fintype.card Rs := by exact_mod_cast hR
  have k8 : (256 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have a0 : (0 : ℝ) < Fintype.card (Fin k → K) := by positivity
  have cd : (((univ ×ˢ {r0} : Finset (Vl K k Rs)).card : ℕ) : ℝ) = Fintype.card (Fin k → K) := by
    rw [card_product, card_singleton, mul_one, card_univ]
  have dn : ∀ i, dens (fun _ : ℕ => (univ ×ˢ {r0} : Finset (Vl K k Rs))) i ≤ 1 / 8 := fun i => by
    rw [QuantumRewinding.dens, cd, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]; nlinarith
  have h2 := NamedToy.hyp (Y := Y) (S := S) (ε := ε) fun Z => (hS Z).trans (mul_le_mul_of_nonneg_left (by
    rw [Fintype.card_prod, Nat.cast_mul]; nlinarith) ε0.le)
  have hy : (M Y r0 S ε).Hyp 1 1 1 1 := ⟨h2.rd_pos, h2.rd_le, h2.lvl_fst, h2.lvl_below, fun _ _ => ⟨(0, r0), by simp [M]⟩,
    h2.lab_fst, h2.count, h2.pt0, h2.shown, h2.only,
    fun z Z b s i _ => mem_product.2 ⟨mem_univ _, mem_singleton.2 (sub Z _ s.2)⟩, h2.links, h2.dg, h2.chain,
    h2.opens_le, h2.len, h2.tree, h2.inj, h2.check, h2.B_loc, fun Z _ _ _ _ =>
      (Nat.cast_le.2 (card_le_card inter_subset_right)).trans ((hS Z).trans_eq (congrArg _ cd.symm)), h2.CK⟩
  have c3 : ∀ Z i, (U Y x r0 S ε ψ).inst.P.c Z i ≤ 3 := fun Z i => by
    show 1 + ε / ε + (if i = 0 then (@ite ℝ True (propDecidable _) 1 0) else 0) ≤ 3
    rw [div_self ε0.ne', if_pos trivial]; split_ifs <;> norm_num
  exact
    { hyp := hy
      lab := rfl
      pay := fun _ _ _ => mem_univ _
      lvl := fun _ _ => one_pos
      bud := (toy x).plain_bud univ (k := 1) fun _ _ => le_rfl
      width := fun _ _ => by exact card_le_card inter_subset_right
      shown := fun a => by convert NamedToy.one a.1.1 <;> rfl
      round := fun a i => card_le_one.2 fun y hy y' hy' => by
        simp only [mem_filter] at hy hy'
        exact Eq.trans hy.2.1 (Eq.symm hy'.2.1)
      clk :=
        { seg := fun _ => (card_le_univ _).trans_eq (Fintype.card_fin 2)
          τ0 := by show 0 < ε / 100000; positivity
          τβ0 := fun _ _ => ε0
          test := by exact testA_std (τ := ε / 100000) (by positivity)
          Wt := fun _ _ => by
            show 200 * (ε / 100000) * ((1 : ℕ) + 1) * (√((0 : ℕ) + 1) + (2 : ℕ) * 1) ≤ (2 * (2 : ℕ) * 1 + √((0 : ℕ) + 1)) * ε
            norm_num; linarith
          ε0 := fun _ _ => ε0.le
          θ0 := by show 0 ≤ 3 * ε / 8; positivity
          θ := fun Z i => by
            show (U Y x r0 S ε ψ).inst.P.c Z i * ε * dens (fun _ : ℕ => (univ ×ˢ {r0} : Finset (Vl K k Rs))) i ≤ 3 * ε / 8
            exact (mul_le_mul (mul_le_mul_of_nonneg_right (c3 Z i) ε0.le) (dn i) (by unfold QuantumRewinding.dens; positivity)
              (by positivity)).trans_eq (by ring)
          cm0 := fun _ => three_pos
          cm := c3
          read := fun _ => ⟨hψ, by show 4 ≤ Fintype.card K; omega, fun _ _ _ _ h => mem_product.2 ⟨mem_univ _, (mem_product.1 h).2⟩,
            fun _ _ _ _ g => (g.2 0 one_pos g.1).elim, by
              show 4.05 * (ε / 100000) * ((1 : ℕ) + 1) ^ 2 ≤ 1
              norm_num; linarith⟩
          none := fun h => absurd trivial h }
      seg := fun _ => (card_le_univ _).trans_eq (Fintype.card_fin 2)
      Wv := rfl
      steps := by show 2 ≤ 2 * 2; norm_num
      ca := by show ((1 + 1 / 140) / (1 - 1 / 140) : ℝ) ^ 2 ≤ 1.03; norm_num
      δc := by show 4.05 * (ε / 100000) * (2 : ℕ) ^ 2 * 5 ^ 2 ≤ ε / 200; norm_num; linarith
      μ := by
        refine ⟨fun _ => (univ ×ˢ {r0} : Finset (Vl K k Rs)), 2, 1, 2, ?_⟩
        exact ⟨fun _ _ => Subset.rfl, two_pos.le, one_pos.le, fun i _ => ⟨dn i, m1 _ (dn i)⟩, m2 _, m3, m4⟩
      η := by
        show @ite ℝ True (propDecidable _) (1 - (((1 + 1 / 140) / (1 - 1 / 140) : ℝ) ^ 2)⁻¹ + 5 / (Fintype.card K - 1)
          + 3 * √(4.05 * (ε / 100000) * ((1 : ℕ) + 1) ^ 2)) 0 ≤ 1 / 10
        have a : √(4.05 * (ε / 100000) * ((1 : ℕ) + 1) ^ 2) ≤ 0.013 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
        have b : 5 / ((Fintype.card K : ℝ) - 1) ≤ 5 / 255 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have c : 1 - (((1 + 1 / 140) / (1 - 1 / 140) : ℝ) ^ 2)⁻¹ ≤ 0.03 := by norm_num
        rw [if_pos trivial]; linarith
      fit := ⟨fp, by show @ite ℝ True (propDecidable _) 1 0 + ∑ i ∈ range 1, (3 : ℝ) ≤ 4; rw [if_pos trivial]; norm_num,
        by show ((Fintype.card Unit : ℕ) : ℝ) ≤ 1; simp, by simp⟩ }
theorem works (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hK : 256 ≤ Fintype.card K) (hR : 8 ≤ Fintype.card Rs)
    (sub : ∀ Z, ∀ v ∈ S Z, v.2 = r0) (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Fin k → K)) :
    ∃ (ν : Num) (U : Unit → UseC (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) ν.Γ ν.β) (c : CNum), ν.Γ = 1 ∧ (U ()).S.o ∧
    (U ()).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb ∧ Rest (fun _ => 1) ν (fun κ => (U κ).inst) (fun _ _ => True) (fun _ _ => False) ∧
    (∀ S0 : Finset (Vl K k Rs), (∀ Z, S0 ⊆ S Z) →
      (toy (Y := Y) x).Pr (fun w g => g w.1 ∈ S0) ≤ (U ()).inst.p fun _ => True) ∧
    ν.from (c.F1 ν.β ν.Γ (Fintype.card Y)) ≤ 1 / 4 + 20 * ε + 26400 / Fintype.card Y := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨ψ, -, hψ⟩ := trace_char K
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 4) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pC, -, -, hm, hδ, -⟩ := ep_ex (ν := 4) (e1 := 1 / 2) (e2 := 3 / 5) (c0 := 1 / 5) (n := 1)
    (ω0 := 1 / 8) (C := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl
  have o := ok (Y := Y) x r0 ε0 ε1 hK hR sub hS hψ fp
  have st := fun c => (o.inst.starts one_pos one_pos hP pν c).1
  refine ⟨⟨NamedToy.β, 1, 1, 1, 1, 1, 0, 0, 1 / 10, 1 / 8, 0, 0, 0, 0, 0, 0, fun _ => 3, ⟨4, 1 / 10, 1, 1, _, n, C⟩, P⟩,
    fun _ => U Y x r0 S ε ψ, _, rfl, trivial, o, ⟨fun _ u _ _ b w _ v => v.elim, by simp [Inst.p, pj_false],
      one_pos, one_pos, hP, pν, by simp only [p2]; norm_num, pC.ge, by norm_num, by simpa using hm,
      by simp only [p2]; exact hδ.le.trans_eq (by ring), ?_, o.inst.advIn0 Function.injective_id Function.injective_id,
      ⟨grid0 (o.inst.after st).1 Function.injective_id _, ?_⟩⟩, fun S0 h0 => ?_, ?_⟩
  · rw [Fintype.sum_unique, one_mul]; exact (o.inst.ops.eT_zero _ fun _ _ => rfl).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · rw [← (toy x).comp_pr]
    exact (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b c =>
      ⟨(b.1.1.1, (), NamedToy.R.val b.1.1.1 b), trivial, ⟨⟨rfl, h0 _ c⟩, rfl⟩, rfl⟩) _
  · have : (0 : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by positivity
    simp only [CNum.F1, Num.from, Bg.Lam, NamedToy.β, p1, div_eq_mul_inv]
    norm_num
    linarith
/-- Each label has the one key k0; it is valid iff the point names no call. -/
def D {Ky : Type} (k0 : Ky) : KeyD (NamedToy.M Y S ε) Ky :=
  ⟨fun _ => True, fun _ k => k = k0, fun u k => k = k0 ∧ u.2.2 = none, fun _ _ h => h.1, fun _ => k0⟩
theorem keyed {Ky : Type} [Fintype Ky] [Nonempty Ky] (k0 : Ky) (ε0 : 0 < ε)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) : ∃ (Φ : FPar) (j m' : ℕ), Φ.ζ = 1 / 10 ∧
    (NamedToy.U Y x S ε).inst.Ok (fun _ => 2) Φ 1 4 1 1 0 ∧ tq Ky j ^ 2 ≤ 1 ∧ (Fintype.card Ky : ℝ) ≤ 2 * m' ^ 2 ∧
    (NamedToy.U Y x S ε).inst.P.F1 (NamedToy.U Y x S ε).inst.φ ≤ 52 * ε + 264 / Fintype.card Y ∧
    AdvIn (fun _ : Unit => 1) (fun _ => (NamedToy.U Y x S ε).inst) (fun _ => 2) 1 4 0 0 ∧
    (∀ u, (NamedToy.U Y x S ε).inst.M.valid u = ∅) ∧ (NamedToy.U Y x S ε).inst.WK (D k0) ∧
    AdvK (fun _ : Unit => 1) (fun _ => (NamedToy.U Y x S ε).inst) (fun _ => D k0) Φ 4 1 j 1 m' 0 0 ∧
    ∀ u, (NamedToy.U Y x S ε).inst.ΘK (D k0) u ↔ u.2.2 ≠ none := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  have c2 : ∀ Z i, (NamedToy.U Y x S ε).std.ops.c Z i = 2 := fun Z i => by
    simp only [Std.ops, Use.std, NamedToy.U, NamedToy.M, div_self ε0.ne', if_false, ite_self]; norm_num
  have o : (NamedToy.U Y x S ε).Ok (2 * ε) 2 0 (fun _ => 2) ⟨2, 1 / 10, 1, 1, _, n, C⟩ 1 4 1 1 :=
    { hyp := { NamedToy.hyp hS with count := fun b => ((NamedToy.hyp hS).count b).trans (by norm_num) }
      lab := rfl
      pay := fun _ _ _ => mem_univ _
      bud := (toy x).plain_bud univ (k := 1) fun _ _ => le_rfl
      shown := fun a => by convert NamedToy.one a.1.1 <;> rfl
      steps := le_rfl
      zero := ⟨univ, fun _ _ => Subset.rfl, by simp [NamedToy.β]⟩
      τ0 := fun _ _ => ε0
      ε0 := fun _ _ => ε0.le
      e0 := by positivity
      e := fun Z i => by
        have : dens ((NamedToy.U Y x S ε).M.ok Z) i = 1 := div_self (by exact_mod_cast Fintype.card_ne_zero)
        rw [this, c2, mul_one]; rfl
      cm0 := fun _ => two_pos
      cm1 := fun Z i => (c2 Z i).le
      cb := fun _ => le_rfl
      read := False.elim
      none := fun _ _ => rfl
      η0 := le_rfl
      fit := ⟨fp, by simp [Std.ops, Use.std, NamedToy.U], by simp [NamedToy.U, NamedToy.M], by simp⟩ }
  have N1 : (1 : ℝ) ≤ Fintype.card Ky := by exact_mod_cast Fintype.card_pos
  refine ⟨_, _, Fintype.card Ky, rfl, o.inst, tq_ex, by nlinarith, o.F1.trans ?_, o.inst.advIn0 Function.injective_id
    Function.injective_id, fun _ => rfl, fun _ _ _ _ _ _ v => v.elim, ⟨grid0 (Eng.game_valid o.inst.engK (Eng.priorK_le
      (M := (NamedToy.U Y x S ε).inst.engK _) _ tq_ex (by norm_num) o.inst.wt one_pos)) Function.injective_id _, ?_⟩,
    fun u => ⟨fun h e => h.2 k0 ⟨rfl, e⟩, fun h => ⟨trivial, fun _ e => h e.2⟩⟩⟩
  · have : (0 : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by positivity
    simp only [Bg.Lam, Bg.res, NamedToy.β, div_eq_mul_inv]
    norm_num
    linarith
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim
      (fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2) fun c => c.1.2 c.1.1).le
end ClockToy

end QueryEngine
