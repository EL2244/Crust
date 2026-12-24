import QuantumEngine.TwoRoundInstance
import QuantumEngine.KeyFinders
import QuantumEngine.LinearAmpTheorem
/-! The entry does not depend on the realisation; a second instance. -/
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
theorem cell_set {B Y : Type} [Fintype B] [Fintype Y] [DecidableEq Y] [Nonempty Y] (ℓ : Lens B (Option Y)) (S : Finset Y)
    {O : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (u : Uni O) (c : ∀ p : Option Y → Prop, Commute (pj fun b => p (ℓ.get b)) O) (x : Reg B ℂ)
    (hx : ‖x‖ ^ 2 = 1) (z : pj (fun b => ∃ y ∈ S, ℓ.get b = some y) x = 0) :
    ‖pj (fun b => ∃ y ∈ S, ℓ.get b = some y) ((ℓ.op sw * O * ℓ.op sw : Reg B ℂ →ₗ[ℂ] Reg B ℂ) x)‖ ^ 2
      ≤ 8 * (S.card / Fintype.card Y) := by
  have k := near_two (p := fun b => ∃ y ∈ S, ℓ.get b = some y) (((sw_uni ℓ).mul u).mul (sw_uni ℓ))
    (near_query (Γ := S.card) (fun b => Nat.cast_le.2 (card_le_card fun y h => by simpa [ℓ.get_set] using h))
      (Nat.cast_nonneg _) u fun l => c fun v => @decide (∃ y ∈ S, v = some y) (Classical.propDecidable _) = l) x hx
  rw [z, norm_zero, zero_add] at k
  refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]; ring
theorem cut_indep {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} {ι' : E →ₗ[ℂ] G} {Y' : G →ₗ[ℂ] G} (a : ι† ∘ₗ ι = 1) (b : Proj Y)
    (a' : ι'† ∘ₗ ι' = 1) (b' : Proj Y') (e : ι'† ∘ₗ Y' ∘ₗ ι' = ι† ∘ₗ Y ∘ₗ ι) (θ1 θ2 : ℝ) (N n : ℕ) :
    cut ι' Y' θ1 θ2 N n = cut ι Y θ1 θ2 N n :=
  ext_eig (X_pos (ι := ι) b).sym fun σ v hv =>
    (pe_fn a' b' _ n (Fl ((θ1 + θ2) / 2) n) σ v (e ▸ hv)).trans (pe_fn a b _ n (Fl ((θ1 + θ2) / 2) n) σ v hv).symm
theorem entry_indep {P : EP} (h : P.Hyp) {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (a : ι† ∘ₗ ι = 1) (b : Proj Y) {ψ : E} {rest : ℂ}
    (u : ‖ψ‖ ^ 2 + ‖rest‖ ^ 2 = 1) {s : G} {κ : E →ₗ[ℂ] G} (hs : ‖s‖ = 1) (hκ : PIso κ)
    (e : κ† s = cut ι Y P.θ1 P.θ2 P.N P.n ψ) (f : E → ℝ) (hf : ∀ (a : ℂ) x, f (a • x) = ‖a‖ ^ 2 * f x) (c : ℂ) :
    (ampP s κ P.m P.C).ex (fun _ x => f x) c = (P.entry ι Y ψ rest).ex (fun _ x => f x) c := by
  rw [ampP_ex hs hκ h.m0 f hf, EP.entry_ex h a b u f hf, e]

namespace NamedToy
variable {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
  (x : X) (S : Option X → Finset (Vl K k Rs)) (ε : ℝ)
/-- The point some y names the call under y. -/
def R : Reading (fun _ : X => ()) Y (Option Y) (Vl K k Rs) (Option X) 1 :=
  ⟨fun z _ => z.elim (.ret none) fun y => .ask () y fun c => .ret c, fun _ _ _ => rfl, fun z _ _ _ => by
    cases z <;> simp [Tr.count]⟩
variable (Y) in
/-- One round, no witness; the proof is accepted if the coin lies in S Z, Z the call that the point names. -/
def M : Data (sig2 (Option Y × Option (Vl K k Rs)) X Y (Option Y) K Rs k) where
  Lab := Option X
  Msg := Unit
  Dg := Unit
  Pl := Unit
  Vv := Unit
  Col := Unit
  Wit := Unit
  rd _ := 1
  fst z := z
  lvl _ := 0
  below z _ _ := z
  ok _ _ := univ
  eps _ _ := ε
  shows z a := z = a.1.1
  pt z _ _ := z
  Sel z Z b := z = b.1.1.1 ∧ b.2 z ∈ S Z
  lab := R.val
  msg _ _ _ := ()
  opens _ _ := univ
  val _ _ _ := ()
  h := id
  hd := id
  hw := id
  dig _ := ()
  up _ := ()
  ch _ _ := ⟨fun _ _ => (), fun _ => 1, fun _ => (), fun _ _ _ => ()⟩
  col _ := ()
  Dn Z _ _ ρ := ρ 0 ∈ S Z
  B Z _ _ _ _ := S Z
  dec _ _ _ _ := ()
  Rel _ _ _ := False
  sym _ _ := 0
  Om _ _ := 0
  Oms _ _ := 0
  y0 _ _ _ := 0
  valid _ := ∅
  Brk _ _ _ := ((), ())
def β : Bg := ⟨2, 2, 0, 2, 2, 1, 1, 1, by norm_num, one_pos, by norm_num, one_pos.le⟩
variable (Y) in
def U : Use (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) 1 β :=
  ⟨(toy x).plainFl, M Y S ε, R, univ, 1, fun _ _ => ε, False⟩
variable (Y) in
/-- The same run as a block proof: accepted if the coin lies in S0; the reader succeeds off the bad sets. -/
def Sl : Seal (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) 1 β :=
  ⟨(toy x).plainFl, Option X, R, univ, fun z w => z = w.1, fun _ => univ, fun _ => S,
    fun w x' => if x' = x then w.1 else none, fun w g => w.1 ≠ none ∧ w.2 = some (g w.1),
    fun b => b.2 b.1.1.1 ∉ S (R.val b.1.1.1 b)⟩
variable {S ε} (ε0 : 0 < ε) (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs))
include hS in
theorem hyp : (M Y S ε).Hyp 1 1 1 1 where
  rd_pos _ := one_pos
  rd_le _ := le_rfl
  lvl_fst _ := rfl
  lvl_below z v j hj := absurd hj (Nat.not_lt_zero j)
  ok_ne _ _ := univ_nonempty
  lab_fst _ _ := rfl
  count b := card_le_one.2 fun x hx y hy => by
    have a : (M Y S ε).Sel x ((M Y S ε).lab x b) b := by simpa using hx
    have c : (M Y S ε).Sel y ((M Y S ε).lab y b) b := by simpa using hy
    exact a.1.trans c.1.symm
  pt0 _ _ _ _ := rfl
  shown z _ b s i hi := ⟨s.1, rfl, (Nat.lt_one_iff.1 hi).symm⟩
  only _ _ _ _ _ := ⟨one_pos, rfl⟩
  zero _ _ _ _ _ _ := mem_univ _
  links _ _ _ _ _ _ _ _ := rfl
  dg _ _ _ _ _ _ := rfl
  chain _ _ _ _ _ _ := rfl
  opens_le _ _ _ _ := le_rfl
  len _ _ _ := le_rfl
  tree _ _ _ _ _ _ _ _ := rfl
  inj _ _ _ _ _ _ _ _ _ _ := rfl
  check _ _ _ _ s _ := s.2
  B_loc _ _ _ _ _ _ _ _ _ := rfl
  B_dens Z _ _ _ _ := by simpa [M] using hS Z
  CK _ _ _ _ g := g.2 0 one_pos g.1
theorem one (a : Option Y) : ((univ.filter fun z => z = a).card : ℝ) ≤ 1 := by simp [filter_eq']
theorem coin_pr (S0 : Finset (Vl K k Rs)) :
    (toy (Y := Y) x).Pr (fun w g => w.1 ≠ none ∧ g w.1 ∈ S0) = S0.card / Fintype.card (Vl K k Rs) := by
  have c : ∀ z : Option Y, (∑ g : Option Y → Vl K k Rs, if g z ∈ S0 then (1 : ℝ) else 0)
      = S0.card / Fintype.card (Vl K k Rs) * Fintype.card (Option Y → Vl K k Rs) := fun z => by
    rw [← (Equiv.funSplitAt z _).symm.sum_comp, Fintype.card_congr (Equiv.funSplitAt z _), Fintype.sum_prod_type,
      Fintype.card_prod (Vl K k Rs)]
    simp only [Equiv.funSplitAt_symm_apply, dif_pos, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_boole,
      filter_univ_mem]
    have : (Fintype.card (Vl K k Rs) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast; field_simp
  rw [Two.Pr, div_eq_iff (by positivity), sum_congr rfl fun H _ => (sum_congr rfl fun g _ => by
    rw [sum_eq_single (some (H x), some (g (some (H x)))) (fun w _ ne => by simp [toy_real, ne]) (by simp)]
    simp [toy_real]).trans (c (some (H x))), sum_const, card_univ, nsmul_eq_mul]
  ring
/-- The label is the call x, off the error of recording. -/
theorem named : (S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ (U Y x S ε).inst.p fun _ => True := by
  have r := (toy (Y := Y) (Val := Vl K k Rs) x).record' (fun _ => ()) (fun w x' => if x' = x then w.1 else none) (k := 1)
    (fun w => by
      exact_mod_cast (card_le_card (t := {x}) fun x' h => by
        by_contra c; simp [notMem_singleton.1 c] at h).trans (card_singleton x).le) (toy_works x).1
  rw [sub_le_iff_le_add, ← coin_pr (Y := Y) x, ← (toy x).comp_pr]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add le_rfl (r.trans (div_le_div_of_nonneg_right
    (by norm_num [toy]) (Nat.cast_nonneg _))))
  refine (Classical.em _).imp_left fun c => ⟨(b.1.1.1, (), some x), trivial, ⟨⟨rfl, h.2⟩, rfl⟩, ?_⟩
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h.1
  show R.val b.1.1.1 b = _
  rw [e]; exact c x y (by simp [e])
include ε0 hS
theorem sealed : (Sl Y x S).Ok ε :=
  ⟨ε0.le, le_rfl, (toy x).plain_bud univ (k := 1) fun _ _ => le_rfl, fun w => by convert one w.1 <;> rfl,
    fun _ => univ_nonempty, fun _ => by simp [Sl, β], fun _ _ => subset_univ _, fun _ => hS,
    fun w => (card_le_card (t := {x}) fun x' h => by
      by_contra c; simp [Sl, notMem_singleton.1 c] at h).trans (by simp [β]),
    (toy_works x).1, fun b _ _ h => h _ (mem_univ _) rfl⟩
theorem ok {J n C : ℕ} (fp : FillPar 2 (1 / 10) 1 1 J n C) :
    (U Y x S ε).Ok (2 * ε) 2 0 (fun _ => 2) ⟨2, 1 / 10, 1, 1, J, n, C⟩ 1 1 1 1 := by
  have c2 : ∀ Z i, (U Y x S ε).std.ops.c Z i = 2 := fun Z i => by
    simp only [Std.ops, Use.std, U, M, div_self ε0.ne', if_false, ite_self]; norm_num
  exact
    { hyp := hyp hS
      lab := rfl
      pay := fun _ _ _ => mem_univ _
      bud := (toy x).plain_bud univ (k := 1) fun _ _ => le_rfl
      shown := fun a => by convert one a.1.1 <;> rfl
      steps := le_rfl
      zero := ⟨univ, fun _ _ => Subset.rfl, by simp [β]⟩
      τ0 := fun _ _ => ε0
      ε0 := fun _ _ => ε0.le
      e0 := by positivity
      e := fun Z i => by
        have : dens ((U Y x S ε).M.ok Z) i = 1 := div_self (by exact_mod_cast Fintype.card_ne_zero)
        rw [this, c2, mul_one]; rfl
      cm0 := fun _ => two_pos
      cm1 := fun Z i => (c2 Z i).le
      cb := fun _ => le_rfl
      read := False.elim
      none := fun _ _ => rfl
      η0 := le_rfl
      fit := ⟨fp, by simp [Std.ops, Use.std, U], by simp [U, M], by simp⟩ }
theorem works : ∃ (ν : Num) (U : Unit → Use (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) ν.Γ ν.β), ν.Γ = 1 ∧
    Full (𝒯 := fun _ => toy x) (fun _ => 1) ν U (fun _ _ => True) (fun _ _ => False) ∧
    ((S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ (U ()).inst.p fun _ => True) ∧
    ν.bound (Fintype.card Y) ≤ 1 / 4 + 103 * ε + 528 / Fintype.card Y := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pC, -, -, hm, hδ, -⟩ := ep_ex (ν := 2) (e1 := 1 / 2) (e2 := 3 / 5) (c0 := 3 / 10) (n := 1)
    (ω0 := 1 / 8) (C := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl
  have o := ok (Y := Y) x ε0 hS fp
  have st := fun c => (o.inst.starts one_pos one_pos hP pν c).1
  refine ⟨⟨β, 1, 1, 1, 1, 1, 2 * ε, 2, 0, 1 / 8, 0, 0, 0, 0, 0, 0, fun _ => 2, ⟨2, 1 / 10, 1, 1, _, n, C⟩, P⟩,
    fun _ => U Y x S ε, rfl, ⟨⟨fun _ u _ _ b w _ v => v.elim, by simp [Inst.p, pj_false],
      one_pos, one_pos, hP, pν, by simp only [p2]; norm_num, pC.ge, by norm_num, by simpa using hm,
      by simp only [p2]; exact hδ.le.trans_eq (by ring), ?_,
      o.inst.advIn0 Function.injective_id Function.injective_id, ⟨grid0 (o.inst.after st).1 Function.injective_id _, ?_⟩⟩,
      fun _ => o⟩, named x, ?_⟩
  · rw [Fintype.sum_unique, one_mul]; exact (o.inst.ops.eT_zero _ fun _ _ => rfl).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · have : (0 : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by positivity
    simp only [Num.bound, Num.from, Bg.Lam, Bg.res, β, p1, div_eq_mul_inv]
    norm_num
    linarith
/-- The second use with the charge True, and a decider that always raises the flag. -/
theorem works' : ∃ (ν' : Num) (C : Charge (U Y x S ε)) (D : Decider ℂ (U Y x S ε).M Unit), C.Ok ν' ∧
    (ν'.r = 1 ∧ ν'.t = 1 ∧ ν'.lb = 1 ∧ 1.03 * (1 / 2) ≤ ν'.P.e1 ∧ ν'.second = 1 / 4 ∧ ∀ z Z b, C.N z Z b) ∧
    Second (fun _ : Unit => 1) ν' (fun _ => C.inst) (fun _ _ => False) ∧
    (U Y x S ε).inst.Ok ν'.cm ν'.Φ 1 4 1 1 0 ∧ (∀ u, D.sure u) ∧ (U Y x S ε).inst.WD D ∧
    AdvD (fun _ : Unit => 1) (fun _ => (U Y x S ε).inst) (fun _ => D) ν'.Φ 4 1 1 0 0 := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pC, -, -, hm, hδ, -⟩ := ep_ex (ν := 2) (e1 := 11 / 20) (e2 := 3 / 5) (c0 := 3 / 10) (n := 1)
    (ω0 := 1 / 8) (C := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl
  generalize ⌈Real.logb (5 / 4) (2 * 1 / (1 / 10))⌉₊ = J at fp
  have o := ok (Y := Y) x ε0 hS fp
  let Cg : Charge (U Y x S ε) := ⟨fun _ _ _ => True, _root_.id, fun _ _ _ => ((), ())⟩
  let ν : Num := ⟨β, 1, 1, 1, 1, 1, 0, 0, 0, 1 / 8, 0, 0, 0, 0, 0, 0, fun _ => 2, ⟨2, 1 / 10, 1, 1, J, n, C⟩, P⟩
  have c : Cg.Ok ν := ⟨fun b => by simpa [Cg] using o.hyp.count b, fun _ => two_pos,
    fun _ _ => by simp only [U, M, ν, div_self ε0.ne']; norm_num, le_rfl,
    ⟨fp, by simp [Charge.inst, Std.once, ν], o.fit.N, o.fit.N'⟩⟩
  have oc : Cg.inst.Ok ν.cm ν.Φ 1 1 1 1 0 := ⟨o.hyp.charge c.count, o.std.once_ok o.hyp c.cm0 c.cm1, c.fit,
    (toy x).comp.φ_norm, le_rfl, fun _ v => absurd rfl v⟩
  have st := fun c => (oc.starts one_pos one_pos hP pν c).1
  have o4 : (U Y x S ε).inst.Ok ν.cm ν.Φ 1 4 1 1 0 :=
    { o.inst with hyp := { o.hyp with count := fun b => (o.hyp.count b).trans (by norm_num) } }
  let D : Decider ℂ (U Y x S ε).M Unit := ⟨fun _ => uni, fun _ => uni_sq, fun _ => True, fun _ _ => Prog.stop,
    fun _ _ _ => by simp [Prog.wt], 1, norm_one⟩
  refine ⟨ν, Cg, D, c, ⟨rfl, rfl, rfl, by simp only [ν, p1]; norm_num, by simp only [Num.second, ν]; norm_num,
    fun _ _ _ => trivial⟩, ⟨fun _ u _ _ b w _ v => v.elim, by simp [Inst.p, pj_false, ν], one_pos, one_pos, hP, pν,
      by simp only [ν, p2]; norm_num, pC.ge, by norm_num [ν], by simpa [ν] using hm,
      by simp only [ν, p2]; exact hδ.le.trans_eq (by ring), ⟨grid0 (oc.after st).1 Function.injective_id _, ?_⟩⟩, o4, fun _ _ _ => trivial,
    fun _ _ _ _ v => v.elim, ⟨grid0 (Eng.game_valid o4.engK (Eng.priorD_le (M := (U Y x S ε).inst.engK ν.Φ) _ (by norm_num)
      o4.wt one_pos)) Function.injective_id _, ?_⟩⟩
  all_goals rw [Fintype.sum_unique, one_mul]
  · exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · exact (sum_eq_zero fun a _ => if_neg fun c => c.1 c.2).le
/-- The linear form: both uses on one run, y = 4, m = C = 1, any δ ≤ 1/2 and any Θ. -/
theorem worksL {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 2) : ∃ (ν ν' : Num)
    (U : Unit → Use (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) ν.Γ ν.β) (C : ∀ κ, Charge (U κ)),
    (∀ Θ, FullL (𝒯 := fun _ => toy x) (fun _ => 1) ν 4 U Θ fun _ _ => False) ∧ (∀ κ, (C κ).Ok ν') ∧
    (ν'.r = ν.r ∧ ν'.t = ν.t ∧ ν'.lb = ν.lb ∧ 1.03 * ν.P.e1 ≤ ν'.P.e1 ∧ ∀ z Z b, (C ()).N z Z b) ∧
    SecondL (fun _ => 1) ν' 4 (fun κ => (C κ).inst) (fun _ _ => False) ∧
    ((S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ (U ()).inst.p fun _ => True) ∧
    ν.Psi (Fintype.card Y) + ν.ph 4 / (1 - ν.P.δ) ^ 2 + ν'.ph 4 / (1 - ν'.P.δ) ^ 2
      ≤ 103 * ε + 528 / Fintype.card Y + 300 * δ ^ 2 := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pδ, pm, pC, -⟩ := ep_lin (ν := 2) (e1 := 1 / 2) (e2 := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num) δ0 (by linarith) one_pos 1
  obtain ⟨Q, hQ, qν, q1, q2, qδ, qm, qC, -⟩ := ep_lin (ν := 2) (e1 := 11 / 20) (e2 := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num) δ0 (by linarith) one_pos 1
  generalize ⌈Real.logb (5 / 4) (2 * 1 / (1 / 10))⌉₊ = J at fp
  have o := ok (Y := Y) x ε0 hS fp
  let Cg : Charge (U Y x S ε) := ⟨fun _ _ _ => True, _root_.id, fun _ _ _ => ((), ())⟩
  let ν : EP → Num := fun P => ⟨β, 1, 1, 1, 1, 1, 2 * ε, 2, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => 2, ⟨2, 1 / 10, 1, 1, J, n, C⟩, P⟩
  have c : Cg.Ok (ν Q) := ⟨fun b => by simpa [Cg] using o.hyp.count b, fun _ => two_pos,
    fun _ _ => by simp only [U, M, ν, div_self ε0.ne']; norm_num, le_rfl,
    ⟨fp, by simp [Charge.inst, Std.once, ν], o.fit.N, o.fit.N'⟩⟩
  have oc : Cg.inst.Ok (ν Q).cm (ν Q).Φ 1 1 1 1 0 := ⟨o.hyp.charge c.count, o.std.once_ok o.hyp c.cm0 c.cm1, c.fit,
    (toy x).comp.φ_norm, le_rfl, fun _ v => absurd rfl v⟩
  have st := fun c => (o.inst.starts one_pos one_pos hP pν c).1
  have st' := fun c => (oc.starts one_pos one_pos hQ qν c).1
  refine ⟨ν P, ν Q, fun _ => U Y x S ε, fun _ => Cg, fun Θ => ⟨⟨⟨fun _ u _ _ b w _ v => v.elim, by simp [Inst.b, ν], one_pos,
    one_pos, hP, by simp only [ν, pδ]; linarith, pν, by simp only [ν, p2]; norm_num, pC.ge, by norm_num [ν],
    by simp only [Num.a, ν, pm]; norm_num, ⟨grid0 (o.inst.after st).1 Function.injective_id _, ?_⟩⟩, ?_,
    o.inst.advIn0 Function.injective_id Function.injective_id⟩, fun _ => o⟩, fun _ => c,
    ⟨rfl, rfl, rfl, by simp only [ν, p1, q1]; norm_num, fun _ _ _ => trivial⟩,
    ⟨fun _ u _ _ b w _ v => v.elim, by simp [Inst.b, ν], one_pos, one_pos, hQ, by simp only [ν, qδ]; linarith, qν,
      by simp only [ν, q2]; norm_num, qC.ge, by norm_num [ν], by simp only [Num.a, ν, qm]; norm_num,
      ⟨grid0 (oc.after st').1 Function.injective_id _, ?_⟩⟩, named x, ?_⟩
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · rw [Fintype.sum_unique, one_mul]; exact (o.inst.ops.eT_zero _ fun _ _ => rfl).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · have : (0 : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by positivity
    have k : ((1 - δ) ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (pow_pos (by linarith) 2) (by norm_num)]; nlinarith
    have k' := mul_le_mul_of_nonneg_left k (sq_nonneg δ)
    simp only [Num.Psi, Num.main, Num.ph, Num.a, Bg.Lam, Bg.res, β, ν, p1, p2, pν, pδ, pm, pC, q2, qν, qδ, qm, qC,
      div_eq_mul_inv]
    norm_num
    nlinarith [sq_nonneg δ]
end NamedToy

end QueryEngine
