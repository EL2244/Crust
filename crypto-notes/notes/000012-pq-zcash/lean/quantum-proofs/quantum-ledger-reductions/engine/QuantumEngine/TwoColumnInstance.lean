import QuantumEngine.LinearChargedSum
/-! An instance for any hashes and any program: two columns, a decoder and a Brk that work. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
namespace AnyHashToy
variable {W X Y K Rs Msg Dg : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y]
  [DecidableEq Y] [Nonempty Y] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
  [Fintype Msg] [DecidableEq Msg] [Fintype Dg] [DecidableEq Dg]
/-- h and two cuts of it; a message holds two top nodes; a column has a tag; the coin has zero bits and names a column. -/
structure Sys (K Rs Msg Dg : Type) (k : ℕ) [Fintype K] [DecidableEq K] [DecidableEq Rs] where
  h : Msg → Dg
  (cd cw : Dg → Dg)
  y : Dg
  top : Msg → Bool → Dg
  tag : Msg → Bool
  ok : Finset (Vl K k Rs)
  ne : ok.Nonempty
  bit : Vl K k Rs → Bool
  half : ∀ p, 2 * (ok.filter fun v => bit v = p).card ≤ ok.card
variable (S : Sys K Rs Msg Dg k) (out : W → Msg × Msg)
def Sys.pass (p : Bool) (c : Option Msg) : Prop := ∃ m, c = some m ∧ S.tag m = p ∧ S.cw (S.h m) = S.y
/-- The output (m, c) is accepted: the coin at the cut digest of m has the zero bits, and c opens the column it names,
has its tag and the cut digest y. -/
def Sys.acc (w : W) (g : Dg → Vl K k Rs) : Prop := g (S.cd (S.h (out w).1)) ∈ S.ok ∧
  S.h (out w).2 = S.top (out w).1 (S.bit (g (S.cd (S.h (out w).1)))) ∧ S.pass (S.bit (g (S.cd (S.h (out w).1)))) (some (out w).2)
variable (X Y) in
def M : Data (sig2 W X Y Dg K Rs k) where
  Lab := Unit
  Msg := Msg
  Dg := Dg
  Pl := Bool
  Vv := Msg
  Col := Option Msg
  Wit := Bool → Option Msg
  rd _ := 1
  fst z := z
  lvl _ := 0
  below z _ _ := z
  ok _ _ := S.ok
  eps _ _ := 1 / 2
  shows z a := z = S.cd (S.h (out a.1).1)
  pt z _ _ := z
  Sel z _ b := z = S.cd (S.h (out b.1.1).1) ∧ S.acc out b.1.1 b.2
  lab _ _ := ()
  msg _ b _ := (out b.1.1).1
  opens z b := {S.bit (b.2 z)}
  val _ b _ := (out b.1.1).2
  h := S.h
  hd m := S.cd (S.h m)
  hw m := S.cw (S.h m)
  dig z := z
  up := S.h
  ch m _ := ⟨fun v _ => v, fun _ => 1, S.top m, fun _ _ => S.h⟩
  col c := c
  Dn _ f _ ρ := S.pass (S.bit (ρ 0)) (f (S.bit (ρ 0)))
  B _ _ f _ _ := univ.filter fun v => S.pass (S.bit v) (f (S.bit v)) ∧ ¬ S.pass (!S.bit v) (f (!S.bit v))
  dec _ f _ _ := f
  Rel _ _ f := ∀ p, S.pass p (f p)
  sym _ _ := 0
  Om _ _ := 0
  Oms _ _ := 0
  y0 _ _ _ := 0
  valid _ := ∅
  Brk u _ f := ((f false).getD u.2.1, (f true).getD u.2.1)
theorem hyp : (M X Y S out).Hyp 1 1 1 1 where
  rd_pos _ := one_pos
  rd_le _ := le_rfl
  lvl_fst _ := rfl
  lvl_below z v j hj := absurd hj (Nat.not_lt_zero j)
  ok_ne _ _ := S.ne
  lab_fst _ _ := rfl
  count b := card_le_one.2 fun x hx y hy => by
    have a : (M X Y S out).Sel x ((M X Y S out).lab x b) b := by simpa using hx
    have c : (M X Y S out).Sel y ((M X Y S out).lab y b) b := by simpa using hy
    exact a.1.trans c.1.symm
  pt0 _ _ _ _ := rfl
  shown z _ b s i hi := ⟨s.1, rfl, (Nat.lt_one_iff.1 hi).symm⟩
  only _ _ _ _ _ := ⟨one_pos, rfl⟩
  zero _ _ _ s _ _ := by obtain ⟨rfl, a⟩ := s; exact a.1
  links _ _ _ _ _ _ _ _ := rfl
  dg _ _ _ s _ _ := s.1.symm
  chain _ _ _ _ _ _ := rfl
  opens_le _ _ _ _ := le_rfl
  len _ _ _ := le_rfl
  tree _ _ _ s p hp l hl := by
    obtain rfl := Nat.lt_one_iff.1 hl
    obtain rfl := mem_singleton.1 hp
    obtain ⟨rfl, a⟩ := s; exact a.2.1
  inj _ _ _ _ _ _ _ _ _ e := e 0 one_pos
  check _ _ b f s e := by
    obtain ⟨rfl, a⟩ := s
    exact (congrArg (S.pass _) (e _ (mem_singleton_self _))).mpr a.2.2
  B_loc _ _ _ _ _ _ _ _ _ := rfl
  B_dens _ _ f _ _ := by
    have a : ((2 * (S.ok.filter fun v => S.bit v = decide (S.pass true (f true))).card : ℕ) : ℝ) ≤ S.ok.card :=
      Nat.cast_le.2 (S.half _)
    refine le_trans (Nat.cast_le.2 (card_le_card (t := S.ok.filter fun v => S.bit v = decide (S.pass true (f true)))
      fun v hv => ?_)) (by push_cast at a; show _ ≤ 1 / 2 * (S.ok.card : ℝ); linarith)
    obtain ⟨b, c⟩ := mem_inter.1 hv
    have c := (@mem_filter _ _ (_) _ _).1 c |>.2
    refine mem_filter.2 ⟨b, ?_⟩
    generalize S.bit v = p at c
    cases p <;> simp_all
  CK _ f _ ρ g p := by
    have a : S.pass (S.bit (ρ 0)) (f (S.bit (ρ 0))) := g.1
    have b : S.pass (!S.bit (ρ 0)) (f (!S.bit (ρ 0))) := by
      by_contra n; exact g.2 0 one_pos ((@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, a, n⟩)
    generalize S.bit (ρ 0) = q at a b
    cases p <;> cases q <;> assumption
theorem hW (u : (M X Y S out).U) : (M X Y S out).W u := fun b f _ r _ => by
  obtain ⟨m, e, t, c⟩ := r false
  obtain ⟨m', e', t', c'⟩ := r true
  simp only [M, Data.Coll, e, e', Option.getD_some]
  exact ⟨fun x => by simp [x, t'] at t, c.trans c'.symm⟩
variable {β : Bg} {𝒯 : Two W X Y Dg (Vl K k Rs)} (f : 𝒯.Fl β.d)
def U : Use 𝒯 (fun _ => ()) 0 β :=
  ⟨f, M X Y S out, ⟨fun _ _ => .ret (), fun _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩, univ, 1, fun _ _ => 1 / 2, False⟩
/-- For any keyed family of hashes and programs: acceptance is bounded by the density p of the zero bits, the gaps of
the entry and Fill games, and the chance of Find.  Φ and P meet the hypotheses of theorem programs. -/
theorem works {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) (S : Key → Sys K Rs Msg Dg k)
    {𝒯 : Key → Two W X Y Dg (Vl K k Rs)} (f : ∀ κ, (𝒯 κ).Fl β.d) (B : ∀ κ, (f κ).Bud univ β.q β.qc β.Q) (rb : 1 ≤ β.rb)
    (st : ∀ κ, (𝒯 κ).q ≤ β.Qn) (hp : ∀ κ, ((S κ).ok.card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)) {δ : ℝ} (δ0 : 0 < δ)
    (δ1 : δ ≤ 1 / 2) : ∃ (Φ : FPar) (P : EP), (Φ.J = ⌈Real.logb (5 / 4) 20⌉₊ ∧ P.Hyp ∧ P.ν = Φ.ν ∧
      ∀ κ, (U (S κ) out (f κ)).Ok β.p 2 0 (fun _ => 2) Φ 1 1 1 1) ∧ ∀ Cd Ch Cf Xc,
      AdvIn π (fun κ => (U (S κ) out (f κ)).inst) (fun _ => 2) 1 1 Cd Ch →
      AdvRun π (fun κ => (U (S κ) out (f κ)).inst) Φ 1 (fun κ => (U (S κ) out (f κ)).inst.amp Φ P (1 : ℕ)) Cf Xc →
      ∑ κ, π κ * (𝒯 κ).Pr ((S κ).acc out)
        ≤ 2.06 * β.Lam ^ 2 * β.p + 4 * Cd + (Φ.J / 2 * Cf + Xc + 2 * δ ^ 2) / 0.054375 / (1 - δ) ^ 2 := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 2) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num)
  obtain ⟨P, hP, pν, p1, p2, pδ, pm, pC, -⟩ := ep_lin (ν := 2) (e1 := 1 / 2) (e2 := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num) δ0 (by linarith) one_pos 1
  have hJ : ⌈Real.logb (5 / 4) (2 * 1 / (1 / 10))⌉₊ = ⌈Real.logb (5 / 4) 20⌉₊ := by norm_num
  generalize ⌈Real.logb (5 / 4) (2 * 1 / (1 / 10))⌉₊ = J at fp hJ
  have c2 : ∀ κ Z i, (U (S κ) out (f κ)).std.ops.c Z i = 2 := fun κ Z i => by
    simp only [Std.ops, Use.std, U, M, if_false, ite_self]; norm_num
  have cv : (0 : ℝ) < Fintype.card (Vl K k Rs) := by exact_mod_cast Fintype.card_pos
  have o : ∀ κ, (U (S κ) out (f κ)).Ok β.p 2 0 (fun _ => 2) ⟨2, 1 / 10, 2, 1, J, n, C⟩ 1 1 1 1 := fun κ =>
    { hyp := hyp _ _
      lab := rfl
      pay := fun _ _ _ => mem_univ _
      bud := B κ
      shown := fun a => le_trans (by simp [U, M, filter_eq']) rb
      steps := st κ
      zero := ⟨_, fun _ _ => Subset.rfl, hp κ⟩
      τ0 := fun _ _ => one_half_pos
      ε0 := fun _ _ => one_half_pos.le
      e0 := β.p0
      e := fun Z i => by
        have : dens ((U (S κ) out (f κ)).M.ok Z) i ≤ β.p := (div_le_iff₀ cv).2 (hp κ)
        rw [c2, show (U (S κ) out (f κ)).τ Z i = 1 / 2 from rfl]; linarith
      cm0 := fun _ => two_pos
      cm1 := fun Z i => (c2 κ Z i).le
      cb := fun _ => le_rfl
      read := False.elim
      none := fun _ _ => rfl
      η0 := le_rfl
      fit := ⟨fp, by simp [Std.ops, Use.std, U], by simp [U, M], by simp⟩ }
  refine ⟨⟨2, 1 / 10, 2, 1, J, n, C⟩, P, ⟨hJ, hP, pν, o⟩, fun Cd Ch Cf Xc a c => ?_⟩
  have k := FullL.bound π0 π1 (ν := ⟨β, 0, 1, 1, 1, 1, β.p, 2, 0, 0, Cd, Ch, Cf, Xc, 0, 0, fun _ => 2,
    ⟨2, 1 / 10, 2, 1, J, n, C⟩, P⟩) (y := 4) (U := fun κ => U (S κ) out (f κ)) (Θ := fun _ _ => True) (bad := fun _ _ => False)
    ⟨⟨⟨fun κ u _ _ => hW _ _ u, by simp [Inst.b], one_pos, one_pos, hP, by simp only [pδ]; linarith, pν,
      by simp only [p2]; norm_num, pC.ge, by norm_num, by simp only [Num.a, pm]; norm_num, c⟩,
      by simp [Ops.eT, Use.inst, Use.std, Std.ops, U], a⟩, o⟩
  refine (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ?_ (π0 κ)).trans (k.trans_eq ?_)
  · rw [← (𝒯 κ).comp_pr]
    exact (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b c => ⟨(_, (out b.1.1).1, ()), trivial, ⟨⟨rfl, c⟩, rfl⟩, rfl⟩) _
  · simp only [Num.Psi, Num.main, Num.ph, Num.a, Bg.res, p1, p2, pν, pδ, pm, pC]
    norm_num; ring
end AnyHashToy

end QueryEngine
