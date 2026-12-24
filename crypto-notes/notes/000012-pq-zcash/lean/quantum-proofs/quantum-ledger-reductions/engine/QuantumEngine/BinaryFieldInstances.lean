import QuantumEngine.ClockInstances
import QuantumEngine.OneEnergyCorollary
import QuantumEngine.ManySessionEntry
import QuantumEngine.LateReadSingleInstances
import Mathlib.FieldTheory.Finite.GaloisField
/-! The toy runs at fixed sizes: the field of 2^112 elements, names of 256 bits, three zero bits. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 300
noncomputable section
namespace QueryEngine.Fixed
open Classical

abbrev K := GaloisField 2 112
instance : Fintype K := Fintype.ofFinite _
abbrev Y := Fin 256 → ZMod 2
theorem card_K : Fintype.card K = 2 ^ 112 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 112 (by norm_num)
theorem card_Y : (Fintype.card Y : ℝ) = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
theorem card_row : (Fintype.card (Fin 1 → K) : ℝ) = 2 ^ 112 := by rw [Fintype.card_fun, card_K, Fintype.card_fin]; norm_num
theorem card_val : (Fintype.card (Vl K 1 (Fin 8)) : ℝ) = 2 ^ 115 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_row, Fintype.card_fin]; norm_num
/-- The space of the two-round run, and of the run with a named label. -/
abbrev roundSig : Sig := sig2 K Unit Unit (Option K) K Unit 1
abbrev namedSig : Sig := sig2 (Option Y × Option (Vl K 1 (Fin 8))) Bool Y (Option Y) K (Fin 8) 1
/-- One bad coin for the call true, none for the other labels. -/
def bad (Z : Option Bool) : Finset (Vl K 1 (Fin 8)) := if Z = some true then {(0, 0)} else ∅
theorem bad_card (Z : Option Bool) : ((bad Z).card : ℝ) ≤ 1 / 2 ^ 115 * Fintype.card (Vl K 1 (Fin 8)) := by
  rw [card_val, bad]; split_ifs <;> norm_num
/-- The run that asks the name of the call true and then the coin at that name. No label has a witness. -/
abbrev named : Use (toy (Y := Y) (Val := Vl K 1 (Fin 8)) true) (fun _ => ()) 1 NamedToy.β := NamedToy.U Y true bad (1 / 2 ^ 115)
theorem gap {p : ℝ} (h : (bad (some true)).card / Fintype.card (Vl K 1 (Fin 8)) - 31 / Fintype.card Y ≤ p) : 1 / 2 ^ 116 ≤ p := by
  rw [card_val, card_Y, bad, if_pos rfl, card_singleton] at h
  exact le_trans (by norm_num) h

/-- All hypotheses of the main bound on the named run: the event has weight at least 2^(-116), the bound is below 0.26. -/
theorem main_named : ∃ (ν : Num) (U : Unit → Use (toy (Y := Y) (Val := Vl K 1 (Fin 8)) true) (fun _ => ()) ν.Γ ν.β),
    ν.P.Hyp ∧ Full (𝒯 := fun _ => toy true) (fun _ => 1) ν U (fun _ _ => True) (fun _ _ => False) ∧
    (1 / 2 ^ 116 ≤ (U ()).inst.p fun _ => True) ∧ ν.bound (Fintype.card Y) ≤ 0.26 := by
  obtain ⟨ν, U, -, h, p, b⟩ := NamedToy.works (Y := Y) true (by norm_num) bad_card
  exact ⟨ν, U, h.par, h, gap p, b.trans (by rw [card_Y]; norm_num)⟩
/-- All hypotheses with reads on: two rounds, a form selected surely. Every label has a valid word, so the event is empty. -/
theorem main_rounds : ∃ (ν : Num) (U : Unit → Use (Toy.T (K := K) 1) (fun _ => ()) ν.Γ ν.β), (U ()).o ∧ (U ()).M = Toy.M 1 ∧
    ν.P.Hyp ∧ Full (𝒯 := fun _ => Toy.T 1) (fun _ => 1) ν U (fun κ u => (U κ).M.valid u = ∅) (fun _ _ => False) ∧
    (U ()).inst.p (fun _ => True) = 1 ∧ ν.bound 1 ≤ 1 / 2 :=
  let ⟨ν, U, a, b, h, c⟩ := Toy.works (K := K) 1 (by rw [card_K]; norm_num)
  ⟨ν, U, a, b, h.par, h, c⟩

/-- All hypotheses of the cover, with reads on, a valid word, a full table and a vector that is not zero;
and those of the games with two sessions. -/
theorem cover_rounds : ∃ (P : Ops (Toy.M (K := K) 1)) (cm : ℕ → ℝ), (Toy.M (K := K) 1).Hyp 2 1 1 1 ∧ P.Ok cm ∧ P.x = 1 ∧ P.η < 1 ∧
    (∃ u tb y, (Toy.M (K := K) 1).valid u ≠ ∅ ∧ (Toy.M (K := K) 1).SY ∧ (Toy.M (K := K) 1).W u ∧
      ((Toy.M (K := K) 1).supply u).ent tb ∧ (∀ p, tb p ≠ none) ∧ pj ((Toy.M (K := K) 1).has u) y = y ∧ y ≠ 0) ∧
    ∃ L : Sess (Toy.M (K := K) 1) 2, L.Pre ∧ L.leaf () 0 ≠ L.leaf () 1 := by
  obtain ⟨ν, U, o, e, h, -⟩ := Toy.works (K := K) 1 (by rw [card_K]; norm_num)
  have k := (h.ok ()).inst
  have x : (U ()).inst.P.x = 1 := if_pos o
  have η : (U ()).inst.P.η < 1 := by
    have := h.c0; have := h.par.e0; have := k.fit.par; have := k.η
    have a : ν.P.e1 ≤ ν.P.e2 := h.par.e1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi h.par.θ0 (by linarith [h.par.θ12, h.par.θ2, Real.pi_pos]))
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.par.θ0, Real.pi_pos]) h.par.θ2 h.par.θ12) 2) h.par.ν0).trans h.par.e2)
    linarith [k.fit.par.ζ0]
  obtain ⟨P, ok, x, η⟩ : ∃ P : Ops (Toy.M (K := K) 1), P.Ok ν.cm ∧ P.x = 1 ∧ P.η < 1 := e ▸ ⟨(U ()).inst.P, k.ops, x, η⟩
  let b : roundSig.Bs := ((0, fun _ => none), fun _ => (0, ()))
  have hb : (Toy.M (K := K) 1).has (none, (0 : K), ()) b := ⟨⟨rfl, (zero_dotProduct _).symm⟩, rfl⟩
  refine ⟨P, _, Toy.hyp 1, ok, x, η, ⟨(none, (0 : K), ()), fun _ => some (), WithLp.toLp 2 (Pi.single b 1), singleton_ne_empty _,
    fun _ _ _ _ g => ⟨rfl, g.1.trans (add_zero _).symm⟩, fun _ _ _ _ v => absurd (mem_singleton_self _) v,
    fun p m _ => ⟨b, mem_filter.2 ⟨mem_univ _, hb⟩, mem_univ _, rfl⟩, fun _ => nofun, ?_, fun z => ?_⟩,
    ⟨fun _ _ j => if j = 0 then (0 : K) else (1 : K), fun _ j => if j = 0 then (0 : K) else (1 : K), fun _ => {1}, fun _ _ _ => ((0 : K), (0 : K))⟩,
    fun _ _ _ _ _ _ => rfl, (zero_ne_one : (0 : K) ≠ 1)⟩
  · ext c
    by_cases d : c = b
    · subst d; simp [pj, hb]
    · simp [pj, d]
  · simpa using congrArg (· b) z

/-- All hypotheses of the main bound on the clock, with reads on and three zero bits. -/
theorem clock_named : ∃ (ν : Num) (U : Unit → UseC (toy (Y := Y) (Val := Vl K 1 (Fin 8)) true) (fun _ => ()) ν.Γ ν.β) (c : CNum),
    (U ()).S.o ∧ (∀ κ, (U κ).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) ∧
    Rest (fun _ => 1) ν (fun κ => (U κ).inst) (fun _ _ => True) (fun _ _ => False) ∧
    (1 / 2 ^ 115 ≤ (U ()).inst.p fun _ => True) ∧ ν.from (c.F1 ν.β ν.Γ (Fintype.card Y)) ≤ 0.26 := by
  obtain ⟨ν, U, c, -, o, k, h, p, b⟩ := ClockToy.works (Y := Y) (K := K) (k := 1) true (0 : Fin 8) (S := fun _ => {(0, 0)})
    (ε := 1 / 2 ^ 112) (by norm_num) (by norm_num) (by rw [card_K]; norm_num) (by simp) (by simp) (fun _ => by rw [card_row]; norm_num)
  refine ⟨ν, U, c, o, fun _ => k, h, le_trans ?_ (p {(0, 0)} fun _ => Subset.rfl), b.trans (by rw [card_Y]; norm_num)⟩
  have e := NamedToy.coin_pr (Y := Y) (K := K) (k := 1) (Rs := Fin 8) true {(0, 0)}
  rw [card_val, card_singleton, Nat.cast_one] at e
  rw [← e, ← Two.comp_pr, ← Two.comp_pr]
  exact (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b c => c.2) _

/-- The decider that raises the flag exactly when the point names a call. -/
def decider : Decider ℂ named.M Unit :=
  ⟨fun _ => uni, fun _ => uni_sq, fun x => x.1.2.2 ≠ none, fun _ _ => Prog.stop, fun _ _ _ => by simp [Prog.wt], 1, norm_one⟩
/-- Its form for the engine. -/
def deciderRun : Dc ℂ named.M.U (Bx named.M.Pl named.M.Vv × namedSig.Bs) Unit (named.M.Msg × named.M.Msg) := named.inst.dc decider
theorem decider_sure (u : named.M.U) : (decider.sure u ↔ u.2.2 ≠ none) ∧ (deciderRun.can u ↔ u.2.2 ≠ none) := by
  have n : (uni : Reg Unit ℂ) () ≠ 0 := fun z => by
    have := uni_sq (α := Unit)
    rw [show (uni : Reg Unit ℂ) = 0 from by ext; exact z] at this
    simp at this
  exact ⟨⟨fun h => h () n, fun h _ _ => h⟩, fun ⟨_, _, h⟩ => h, fun h => ⟨(), n, h⟩⟩
theorem decider_weight : 1 / 2 ^ 116 ≤ named.inst.p decider.sure := by
  have r := (toy (Y := Y) (Val := Vl K 1 (Fin 8)) true).record' (fun _ => ()) (fun w x' => if x' = true then w.1 else none) (k := 1)
    (fun w => by
      exact_mod_cast (card_le_card (t := {true}) fun x' h => by
        by_contra c; simp [notMem_singleton.1 c] at h).trans (card_singleton true).le) (toy_works true).1
  refine gap ?_
  rw [sub_le_iff_le_add, ← NamedToy.coin_pr (Y := Y) true, ← (toy true).comp_pr]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add le_rfl (r.trans (div_le_div_of_nonneg_right
    (by norm_num [toy]) (Nat.cast_nonneg _))))
  refine (Classical.em _).imp_left fun c => ⟨(b.1.1.1, (), some true), (decider_sure _).1.2 nofun, ⟨⟨rfl, h.2⟩, rfl⟩, ?_⟩
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h.1
  show NamedToy.R.val b.1.1.1 b = _
  rw [e]; exact c true y (by simp [e])
/-- All hypotheses of the decider bound, with n = 4, m = 1, α = 1/4 and all advantages 0; WD holds as there is no witness. -/
theorem decider_named : ∃ Φ : FPar, Φ.ζ = 1 / 10 ∧ named.inst.Ok (fun _ => 2) Φ 1 4 1 1 0 ∧
    named.inst.P.F1 named.inst.φ ≤ 1 / 2 ^ 109 ∧ AdvIn (fun _ : Unit => 1) (fun _ => named.inst) (fun _ => 2) 1 4 0 0 ∧
    (∀ u, named.inst.M.valid u = ∅) ∧ named.inst.WD decider ∧
    AdvD (fun _ : Unit => 1) (fun _ => named.inst) (fun _ => decider) Φ 4 1 1 0 0 ∧
    1 / 2 ^ 116 ≤ named.inst.p decider.sure := by
  obtain ⟨Φ, -, -, z, o, -, -, f, a, v, -⟩ := ClockToy.keyed (Y := Y) true () (by norm_num) bad_card
  refine ⟨Φ, z, o, f.trans (by rw [card_Y]; norm_num), a, v, fun _ _ _ _ v => v.elim,
    ⟨grid0 (Eng.game_valid o.engK (Eng.priorD_le (M := named.inst.engK Φ) _ (by norm_num) o.wt one_pos)) Function.injective_id _, ?_⟩,
    decider_weight⟩
  rw [Fintype.sum_unique, one_mul]
  exact (sum_eq_zero fun a _ => if_neg fun c => c.1 c.2).le

/-- Parameters of the one-energy entry: the cut at e = 1/2 with error 1/1000. -/
theorem entry_numbers : ∃ (P : UP) (Q : EU), P.Hyp ∧ Q.Hyp P ∧ Q.e = 1 / 2 ∧ Q.δ = 1 / 1000 :=
  let ⟨P, Q, a, b, _, _, _, c, _, d, _⟩ := num_toy (ν := 2) le_rfl
  ⟨P, Q, a, b, c, d⟩
/-- All hypotheses of the one-energy bound and of its start on the named run. -/
theorem nest_named : ∃ (I : One namedSig) (N : NumU), I.Ok N.r N.n N.t N.lb N.cm N.P ∧ N.Q.Hyp N.P ∧ I.lam = N.Q.lam ∧ 0 < N.n ∧
    (∀ u, I.M.valid u = ∅) ∧ (1 / 2 ^ 116 ≤ I.inst.p fun _ => True) ∧
    RestU (fun _ : Unit => 1) N (fun _ => I) (fun _ u => I.M.valid u = ∅) (fun _ _ => False)
      (fun _ => (I.eng N.r).priorV N.P N.Q N.n) ∧ 1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
    ∃ B, I.inst.P.F1 I.φ ≤ B ∧ N.main B + N.ph 4 / (1 - N.Q.δ) ≤ 0.03 := by
  obtain ⟨I, N, rfl, pay, v, p, h, a, b, c, d⟩ := toyU2 (Y := Y) true (by norm_num) (by norm_num) bad_card
  refine ⟨_, N, h.ok (), h.par, h.lam (), h.n0, v, gap p, h, a, b, c, _, pay.f1_pay_bound (h.ok ()), (d _).trans ?_⟩
  simp only [Bg.Lam, Bg.res, NamedToy.β, card_Y]
  norm_num
/-- The conditions of the flat late read, at the first round of the two-round run with one valid word. -/
theorem late_rounds : ∃ (I : One roundSig) (L : Late I.M) (N : NumU), I.M = Toy.M 1 ∧ (∀ u, L.valid u = {1}) ∧ (∀ Z, L.io Z = 0) ∧
    L.OkU N.r N.n N.t N.lb N.cm N.P ∧ N.Q.Hyp N.P ∧ 0 < N.n := by
  obtain ⟨U, I, N, e, o, m, -, h, -⟩ := toyU1 (K := K) 1 (by rw [card_K]; norm_num)
  have c : I.S.o := e ▸ o
  have m' : I.M = Toy.M 1 := e ▸ m
  have z : I.e0 = 1 / 2 ^ 10 := e ▸ rfl
  have k := h.ok ()
  obtain ⟨a, b, s, -⟩ := k.read c
  refine ⟨I, ⟨fun _ => 0, fun u b => I.M.sym u.2.2 (I.M.msg u.1 b 1), fun Z f _ _ => I.M.Oms Z f, fun Z f _ _ => I.M.y0 Z f, I.M.valid⟩,
    N, m', (m' ▸ fun _ => rfl : ∀ u, I.M.valid u = {1}), fun _ => rfl, ⟨k, fun Z i => by simpa only [c, and_true] using k.G Z i,
      ⟨k.hyp.rd_pos, b, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ g => s _ _ _ _ g⟩, a, ?_⟩, h.par, h.n0⟩
  rw [z]; show (4 : ℝ) / Fintype.card K ≤ _
  rw [card_K]; norm_num

end QueryEngine.Fixed
