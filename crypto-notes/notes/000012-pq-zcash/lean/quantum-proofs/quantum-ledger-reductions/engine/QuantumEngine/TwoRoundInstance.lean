import QuantumEngine.CompilerPoints
import QuantumRewinding.HonestInstance
/-! An instance: two rounds, one query, a true symbol. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
namespace Toy
variable {K : Type} [Fintype K] [Field K] [CharP K 2] [DecidableEq K] (Ω : Fin 1 → K)
/-- The prover asks the first point and adds ⟨a, Ω⟩ to its register. -/
def T : Two K Unit Unit (Option K) (Vl K 1 Unit) where
  q := 1
  v _ := pm fun w => w
  asks _ _ := {none}
  o _ g := pm fun w => w + (g none).1 ⬝ᵥ Ω
  loc _ g z y w w' h := by rw [Function.update_of_ne fun e => h (by rw [← e]; exact mem_singleton_self _)]
  nad _ _ := ()
  n _ _ := pm fun w => w
  uv _ := pm_uni Function.injective_id
  uo _ g := pm_uni (add_left_injective _)
  un _ D := qm_uni (fun _ => ()) (σ := fun _ w => w) (fun _ => Function.injective_id) (fun _ _ => rfl) D
  i w := if w = 0 then 1 else 0
  unit := by simp [apply_ite]
theorem real (H : Unit → Unit) (g : Option K → Vl K 1 Unit) :
    (T Ω).real H g = fun w => if w = (g none).1 ⬝ᵥ Ω then 1 else 0 := by
  have b := qm_pm (W := K) (fun _ => ()) (σ := fun (_ : Option Unit) w => w) (fun _ _ => rfl) fun x => some (H x)
  have s : ∀ (σ : K → K) w, (pm σ).mulVec (fun w' => if w' = w then 1 else 0)
      = fun w' => if w' = σ w then 1 else 0 := fun σ w => by convert pm_single σ w
  show (pm _).mulVec ((qm (fun _ => ()) _ _).mulVec ((pm _).mulVec ((pm _).mulVec fun w => if w = 0 then 1 else 0))) = _
  erw [b]
  simp only [s, zero_add]
/-- Points none and some y; messages 0 and y; injective hashes; one column; the only valid word is Ω. -/
def M : Data (sig2 K Unit Unit (Option K) K Unit 1) where
  Lab := Unit
  Msg := K
  Dg := K
  Pl := Unit
  Vv := Unit
  Col := Unit
  Wit := Unit
  rd _ := 2
  fst _ := none
  lvl z := z.elim 0 fun _ => 1
  below _ _ _ := none
  ok _ _ := univ
  eps _ _ := 0
  shows z a := z = none ∨ z = some a.1
  pt _ i a := if i = 0 then none else some a.1
  Sel z _ b := z = none ∧ b.1.1 = (b.2 none).1 ⬝ᵥ Ω
  lab _ _ := ()
  msg _ b i := if i = 0 then 0 else b.1.1
  opens _ _ := univ
  val _ _ _ := ()
  h := id
  hd := id
  hw := id
  dig z := z.getD 0
  up _ := 0
  ch _ _ := ⟨fun _ _ => 0, fun _ => 1, fun _ => 0, fun _ _ _ => 0⟩
  col _ := ()
  Dn _ _ m ρ := m 1 = (ρ 0).1 ⬝ᵥ Ω
  B _ _ _ _ _ := ∅
  dec _ _ _ _ := ()
  Rel _ _ _ := True
  sym _ m := m
  Om _ _ := Ω
  Oms _ _ := Ω
  y0 _ _ _ := 0
  valid _ := {Ω}
  Brk _ _ _ := (0, 0)
theorem hyp : (M Ω).Hyp 2 1 1 1 where
  rd_pos _ := two_pos
  rd_le _ := le_rfl
  lvl_fst _ := rfl
  lvl_below z v j hj := by cases z <;> simp [M] at hj ⊢; omega
  ok_ne _ _ := univ_nonempty
  lab_fst _ _ := rfl
  count b := card_le_one.2 fun x hx y hy => by
    have a : (M Ω).Sel x ((M Ω).lab x b) b := by simpa using hx
    have c : (M Ω).Sel y ((M Ω).lab y b) b := by simpa using hy
    exact a.1.trans c.1.symm
  pt0 z _ _ s := s.1.symm
  shown z _ b s i (hi : i < 2) := by interval_cases i <;> simp [M, s.1]
  only z _ b _ s := by rcases s with rfl | rfl <;> simp [M]
  zero _ _ _ _ _ _ := mem_univ _
  links _ _ _ _ i (hi : i < 2) j hj := by omega
  dg z _ b s i (hi : i < 2) := by interval_cases i <;> rfl
  chain z _ b s i (hi : i + 1 < 2) := by obtain rfl : i = 0 := by omega
                                         rfl
  opens_le _ _ _ _ := le_rfl
  len _ _ _ := le_rfl
  tree _ _ _ _ _ _ l _ := by cases l <;> rfl
  inj _ _ _ _ _ _ _ _ _ _ := rfl
  check _ _ _ _ s _ := s.2
  B_loc _ _ _ _ _ _ _ _ _ := rfl
  B_dens _ _ _ _ _ := by simp [M]
  CK _ _ _ _ _ := trivial
def β : Bg := ⟨1, 1, 0, 1, 1, 2, 1, 1, by norm_num, one_pos, by norm_num, one_pos.le⟩
def U (ψ : AddChar K ℂ) : Use (T Ω) (fun _ => ()) 0 β :=
  ⟨(T Ω).plainFl, M Ω, ⟨fun _ _ => .ret (), fun _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩, univ, ψ, fun _ _ => 1 / 400, True⟩
theorem works (hK : 16 ≤ Fintype.card K) : ∃ (ν : Num) (U : Unit → Use (T Ω) (fun _ => ()) ν.Γ ν.β), (U ()).o ∧ (U ()).M = M Ω ∧
    Full (𝒯 := fun _ => T Ω) (fun _ => 1) ν U (fun κ u => (U κ).M.valid u = ∅) (fun _ _ => False) ∧
    (U ()).inst.p (fun _ => True) = 1 ∧ ν.bound 1 ≤ 1 / 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨ψ, -, hψ⟩ := trace_char K
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 5) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pC, -, -, hm, hδ, -⟩ := ep_ex (ν := 5) (e1 := 1 / 2) (e2 := 3 / 5) (c0 := 1 / 10) (n := 1)
    (ω0 := 1 / 8) (C := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl
  have k : (16 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have c2 : ∀ Z i, (U Ω ψ).std.ops.c Z i ≤ 2 := fun Z i => by
    simp only [Std.ops, Use.std, U, M]; split_ifs <;> norm_num
  have o : (U Ω ψ).Ok (1 / 200) 2 (1 / 5) (fun _ => 2) ⟨5, 1 / 10, 1, 1, _, n, C⟩ 2 1 1 1 :=
    { hyp := hyp Ω
      lab := rfl
      pay := fun _ _ _ => mem_univ _
      bud := (T Ω).plain_bud univ (k := 1) fun _ _ => le_rfl
      shown := fun a => by
        refine le_trans (Nat.cast_le.2 ((card_le_card (t := {none, some a.1}) fun z hz => ?_).trans card_le_two))
          (by simp [β])
        simpa [U, M] using hz
      steps := le_rfl
      zero := ⟨univ, fun _ _ => Subset.rfl, by simp [β]⟩
      τ0 := fun _ _ => by simp [U]
      ε0 := fun _ _ => le_rfl
      e0 := by norm_num
      e := fun Z i => by
        have : dens ((U Ω ψ).M.ok Z) i = 1 := div_self (by exact_mod_cast Fintype.card_ne_zero)
        rw [this, show (U Ω ψ).τ Z i = 1 / 400 from rfl]; linarith [c2 Z i]
      cm0 := fun _ => two_pos
      cm1 := c2
      cb := fun _ => le_rfl
      read := fun _ => ⟨hψ, by omega, fun _ _ _ _ _ => mem_univ _, fun _ _ _ _ g => ⟨rfl, g.1.trans (add_zero _).symm⟩, by
        have : 2 / ((Fintype.card K : ℝ) - 2) ≤ 2 / 14 := div_le_div_of_nonneg_left two_pos.le (by norm_num) (by linarith)
        linarith⟩
      none := fun h => absurd trivial h
      η0 := by norm_num
      fit := ⟨fp, by simp [Std.ops, Use.std, U]; norm_num, by simp [U, M], by simp⟩ }
  have st := fun c => (o.inst.starts one_pos two_pos hP pν c).1
  refine ⟨⟨β, 0, 2, 1, 1, 1, 1 / 200, 2, 1 / 5, 1 / 8, 0, 0, 0, 0, 0, 0, fun _ => 2, ⟨5, 1 / 10, 1, 1, _, n, C⟩, P⟩,
    fun _ => U Ω ψ, trivial, rfl, ⟨⟨fun _ u _ _ b w _ _ v => absurd (mem_singleton_self Ω) v, by simp [Inst.p, pj_false],
      one_pos, two_pos, hP, pν, by simp only [p2]; norm_num, pC.ge, by norm_num, by simpa using hm,
      by simp only [p2]; exact hδ.le.trans_eq (by ring), ?_,
      o.inst.advIn0 Function.injective_id Function.injective_id, ⟨grid0 (o.inst.after st).1 Function.injective_id _, ?_⟩⟩,
      fun _ => o⟩, ?_, ?_⟩
  · rw [Fintype.sum_unique, one_mul]; exact (o.inst.ops.eT_zero _ fun _ h => h).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · refine Eq.trans (congrArg (‖· (T Ω).comp.φ‖ ^ 2) (congrArg DFunLike.coe (pj_congr fun b =>
      ⟨fun ⟨_, _, c⟩ => c.1.1.2, fun c => ⟨(none, (0 : K), ()), trivial, ⟨⟨rfl, c⟩, rfl⟩, rfl⟩⟩)))
      (((T Ω).comp_pr fun w g => w = (g none).1 ⬝ᵥ Ω).trans ?_)
    rw [Two.Pr, div_eq_one_iff_eq (by positivity), sum_congr rfl fun H _ => sum_congr rfl (g := fun _ => (1 : ℝ))
      fun g _ => by simp [real]]
    simp
  · have s : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have s0 := Real.sqrt_nonneg 2
    simp only [Num.bound, Num.from, Bg.Lam, Bg.res, β, p1]
    norm_num
    nlinarith
end Toy

end QueryEngine
