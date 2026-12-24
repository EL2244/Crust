import SetW.SpendRun
import FlatScaffoldStatements
/-! The toy run at fixed sizes: the key games of Theorem A2, and the read in round 6 for both forms of the bound. -/
open Finset hiding dens
open Classical
set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 300
noncomputable section
namespace QueryEngine.Late
open QuantumRewinding
variable {σ : Sig} {M : Data σ} {L : Late M} {S : Std M} {e : ℝ} {cm : ℕ → ℝ} (s : S.Hyp e cm) (no : ¬ S.o)
include s no
theorem c_double (Z i) : (L.std S).ops.c Z i ≤ 2 * S.ops.c Z i := by
  have t := s.τ0 Z i
  have := div_nonneg (s.ε0 Z i) t.le
  show 1 + (M.eps Z i + if i = L.io Z then S.τ Z i else 0) / S.τ Z i + (if i = 0 then (L.std S).ops.x else 0)
    ≤ 2 * (1 + M.eps Z i / S.τ Z i + (if i = 0 then S.ops.x else 0))
  rw [show (L.std S).ops.x = 0 from if_neg not_false, show S.ops.x = 0 from if_neg no, ite_self, add_div]
  split_ifs
  exacts [by rw [div_self t.ne']; linarith, by rw [zero_div]; linarith]
/-- Filters with no read carry a late read at twice the weights. -/
theorem std_double : (L.std S).Hyp (2 * e) fun i => 2 * cm i :=
  ⟨s.diag, s.τ0, fun Z i => add_nonneg (s.ε0 Z i) (by split_ifs; exacts [(s.τ0 Z i).le, le_rfl]), by linarith [s.e0],
    fun Z i => (mul_le_mul_of_nonneg_right (c_double s no Z i) (mul_nonneg (s.τ0 Z i).le
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (s.e Z i) two_pos.le),
    fun i => by linarith [s.cm0 i], fun Z i => (c_double s no Z i).trans (by linarith [s.cm Z i]), False.elim, fun _ => s.none no⟩
theorem gam_double {r n t lb : ℕ} (h : M.Hyp r n t lb) (φ : σ.Hs) : (L.std S).ops.Gam φ ≤ 2 * S.ops.Gam φ := by
  rw [Ops.Gam, Ops.Gam, mul_sum]
  refine sum_le_sum fun u _ => (ev_sum _ _ _).trans_le (le_trans (sum_le_sum fun i _ => ?_)
    ((mul_sum _ _ _).symm.trans (congrArg (2 * ·) (ev_sum _ _ _).symm)).le)
  rw [ev_smul, ev_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (c_double s no _ _) (((s.ok h).F_pos u i).nonneg _)
omit s no in
/-- advRun_zero for an instance that meets Run. -/
theorem run_zero {I : Inst σ} {Φ : FPar} {r n t lb : ℕ} {η : ℝ} (o : I.Run Φ n lb η) (n0 : 0 < n) {P : EP} (hP : P.Hyp) (hν : P.ν = Φ.ν)
    (s : I.Sole) (no : ∀ u tb b, pj (I.M.occ u) I.φ ≠ 0 → ¬ I.M.CoB u tb b) :
    AdvRun (fun _ : Unit => 1) (fun _ => I) Φ lb (fun _ => I.amp Φ P n) 0 0 := by
  have e := o.eng
  have on : ∀ k, (I.amp Φ P n).K k 1 ≠ 0 → (I.amp Φ P n).K k 1 ∈ (I.P.eng Φ I.φ).𝒦 ((I.amp Φ P n).out k) ∧
      pj (I.M.occ ((I.amp Φ P n).out k)) I.φ ≠ 0 := fun k ne => by
    have x := Eng.X_eff (hν ▸ e) (hν ▸ o.ν0)
    obtain ⟨a, b, c⟩ := rlz_spec x.1 x.2
    have := EP.entry_inv hP a b (Eng.unit (by exact_mod_cast n0) o.wt) _ (by rw [c]; exact Eng.live_X (hν ▸ e))
      (Eng.live_Ψ e n) k.1 1 k.2
    exact ⟨this.1, fun z => ne (this.2 z)⟩
  refine ⟨by rw [sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (Eng.grid_zero e on s.single), abs_zero],
    (sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (sum_eq_zero fun k _ => (@ite_eq_right_iff _ _ (_) _ _).2 fun c => ?_)).le⟩
  by_contra z
  obtain ⟨a, b, d⟩ := Eng.find_supp (q := fun u => pj (I.M.occ u) I.φ ≠ 0) e on k fun x => z (by rw [x]; simp)
  exact c.elim (s.noT a b d).2 (no _ _ _ a)
end QueryEngine.Late

namespace SetW.Closed
open QuantumRewinding QueryEngine FlatLedger.Par FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout FlatLedger.PaymentProof LedgerJoin
  LedgerJoin.KeyRoute SetW.Spend
attribute [local instance 2000] bytes60
local instance strict : Mode := ⟨False⟩
local instance : Fact (¬ Mode.lax) := ⟨id⟩
local instance : Grind := ⟨bits, fun i => by unfold bits; split_ifs <;> omega⟩
local instance ord {n : ℕ} : LinearOrder (Fin n × Bv 256 × Option Bool) := linearOrderOfSTO WellOrderingRel
/-- Bit 0 of the history digest picks the spend. -/
def pick (_ : Unit) (y : Bv 256) : Bool := y 0 == 1
/-- The run of toy_closed. -/
abbrev A := attack (N := 0) (Lk := Bv 8) pick 0 (idle (0, 0, none))
/-- The use for Theorem D, with τ = 2^-110. -/
abbrev V (ψ : AddChar GB ℂ) := (sys (Lk := Bv 8) 0 pick 0).use A.f ψ (fun _ => 1 / 2 ^ 110) False
/-- The ledger's keys on the run. -/
def keys : KeyD (sys (Lk := Bv 8) 0 pick 0).data (Bv 256) :=
  ((Lg (Bv 8)).led (chain4 0 (Bv 256) _) (out 0 pick 0) (bd pick 0) ((circuits (Bv 8)).correct Unit)).keys
theorem V_ok (ψ) {Φ : FPar} (fp : FillPar Φ.ν Φ.ζ Φ.N Φ.N' Φ.J Φ.n Φ.C) (ν : 14 ≤ Φ.ν) (a : Φ.N = 63488) (b : Φ.N' = 62) :
    (V ψ).Ok (2 / 2 ^ 128) 2 0 (fun _ => 2) Φ 7 4 62 11 :=
  (sys 0 pick 0).use_ok ((S (Bv 8)).T.errors Unit) ((pn 0 (Bv 8) pick 0).bud _ _ _ fun _ _ => Nat.zero_le _) (γ := fun _ => 2)
    (fun _ _ => by norm_num) (fun i hi => by interval_cases i <;> norm_num [eps]) (fun i _ => by
      rw [show dens (Lg (Bv 8)).A.ok i = _ from (S (Bv 8)).T.density Unit i, show (S (Bv 8)).T.grind = bits from rfl, bits]
      split_ifs <;> norm_num) (fun _ _ => le_rfl) False.elim (fun _ _ => rfl) le_rfl fp (by norm_num; exact ν)
    (by rw [a]; norm_num) (by rw [b]; norm_num)
theorem sole (O) : Inst.Sole ⟨(sys (Lk := Bv 8) 0 pick 0).data, O, A.𝒯.comp.φ⟩ :=
  fun _ _ _ _ _ _ _ _ _ => congrFun ((pn 0 (Bv 8) pick 0).one_val (S := sys 0 pick 0) (fun _ _ => rfl) _ _ _) _
theorem noB {u tb b} {φ} (h : pj ((sys (Lk := Bv 8) 0 pick 0).data.occ u) φ ≠ 0) : ¬ (sys (Lk := Bv 8) 0 pick 0).data.CoB u tb b :=
  fun k => k.1 ((congrArg (fun y : Option (_ × _) => (y.getD (u.2.1, u.2.1)).1 = (y.getD (u.2.1, u.2.1)).2)
    (quiet (N := 0) pick 0 (pj_support h).choose_spec.2 _ _ _)).mpr rfl)
/-- The hypotheses of key_programs, and the games of win_bound_sys with gaps 0. -/
theorem key_games : ∃ (Φ : FPar) (j m' : ℕ), (V 1).inst.Ok (fun _ => 2) Φ 7 4 62 11 0 ∧ tq (Bv 256) j ^ 2 ≤ 1 ∧ 0 < m' ∧
    (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2 ∧ (V 1).inst.WK keys ∧
    AdvK (fun _ : Unit => 1) (fun _ => (V 1).inst) (fun _ => keys) Φ 4 11 j 1 m' 0 0 := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 14) (ζ := 1 / 10) (N := 63488) (N' := 62) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  have o := V_ok 1 (Φ := ⟨14, 1 / 10, 63488, 62, _, n, C⟩) fp le_rfl rfl rfl
  exact ⟨_, _, m', o.inst, tq_ex, Nat.pos_of_ne_zero fun z => (Nat.cast_pos.2 Fintype.card_pos).not_ge (hm.trans_eq (by simp [z])), hm, Led.WK (I := (V 1).inst) _, advK_zero _ _ (fun _ => o.inst) (by norm_num) m' tq_ex
    (fun _ => sole _) (fun _ _ _ _ h _ _ => noB h) fun _ _ _ _ _ a b => tg_inj (Eq.trans a.symm b)⟩
/-- win_bound_sys applied to the run: the attacker wins with a chance in (0, 2^-120]. -/
theorem nested_closed : 0 < A.wins 4 ∧ A.wins 4 ≤ 1 / 2 ^ 120 :=
  ⟨wins _ _ _ (y := 1) fun _ => rfl, (bound_nested _ _ _ rfl fun _ _ => Nat.zero_le _).trans (by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num [idle])⟩
/-- The read of the key in round 6. -/
abbrev read := (layout (Bv 8)).late A
theorem spend_sound (c) : (LB c false True).Sound (fm FlatLedger.SpendWidths.Z) :=
  lab_eq false True (pr' c false) ▸ KV.sound (K := ⟨V' c, fun _ => (prt false).2, fun _ _ => none⟩) (clean' c).1 (clean' c).2
    (List.mem_cons_of_mem _ List.mem_cons_self)
/-- The label of the second transaction occurs in accepted runs whose log agrees with the database.
It has a valid word iff the spend is the approved one. -/
theorem read_words (b) (e) (he : e = ent (Lk := Bv 8) 0 pick 0 b.1.1 1) (z)
    (hz : z = (Lg (Bv 8)).A.point Unit ((Lg (Bv 8)).record (out 0 pick 0 b.1.1) e) 0) :
    let u : (sys (Lk := Bv 8) 0 pick 0).data.U := (z, (bd pick 0 z b).msg 0, (Lg (Bv 8)).mine (out 0 pick 0 b.1.1) e)
    (Acc pick 0 b.1.1 b.2 → Cons (fun x => x.1.1) ((rp 0 pick 0).log b.1.1) b.1.2 → (sys 0 pick 0).data.occ u b) ∧
    (read.valid u = ∅ ↔ bitOf pick b.1.1 = true) := by
  subst he hz
  intro u
  have l : (Lg (Bv 8)).lbl u.2.2 u.2.1 = LB (bitOf pick b.1.1) false True := mine1 pick 0 b.1.1
  refine ⟨fun a c => Ledger.Native.occurs a.1 c a.2 (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
  have v := ((layout (Bv 8)).reads A).valid u
  rw [eq_empty_iff_forall_notMem]
  simp only [v]
  rw [l]
  cases bitOf pick b.1.1
  · refine iff_of_false (fun h => h _ (.inr ⟨FlatLedger.SpendWidths.kb false, rfl, by_contra fun n => ?_⟩)) nofun
    exact (nw (cw' false false True)).2 (W_col (spend_sound false) (wits false).1 (wits false).2 (key_clause_holds false false True) n)
  · exact iff_of_true (fun _ h => h.elim (· (spend_sound true)) fun ⟨y, _, k⟩ => no_key y k) rfl
/-- The hypotheses of late_programs. -/
theorem flat_read_ok : ∃ ψ P Q, read.io = (fun _ => 5) ∧ Q.Hyp P ∧ Late.OkU (I := A.energyR ψ (2 ^ 117) (0.8 / 2 ^ 130) P Q) read 7 4 62 11
    (fun i => gam (2 ^ 117) Q.lam (eps (min i 6))) P := by
  obtain ⟨ψ, -, hψ⟩ := trace_char GB
  obtain ⟨P, Q, c⟩ := chosenR two_pos
  exact ⟨ψ, P, Q, rfl, c.cut, Attack.okR hψ (c.energy (y := 20) (by norm_num)) (c.extra (by norm_num))⟩
/-- The hypotheses of late_bound_main on the read, with the bound 2^-60. -/
theorem main_read_ok : ∃ (ψ : AddChar GB ℂ) (ν : QueryEngine.Num) (Ψ T : ℝ), read.io = (fun _ => 5) ∧ (ν.r, ν.n, ν.t, ν.lb) = (7, 4, 62, 11) ∧
    read.Ok (V ψ).std A.𝒯.comp.φ ν.e ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η ∧ (read.std (V ψ).std).ops.Gam A.𝒯.comp.φ ≤ Ψ ∧
    SecondL (fun _ : Unit => 1) ν 20 (fun _ => read.inst (V ψ).std A.𝒯.comp.φ) (fun _ _ => False) ∧ ν.Tail Unit 20 T ∧
    Ψ / ν.P.e1 + T ≤ 1 / 2 ^ 60 := by
  obtain ⟨ψ, -, hψ⟩ := trace_char GB
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 29) (ζ := 1 / 10) (N := 63488) (N' := 62) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨P, hP, pν, p1, p2, pδ, pm, pC, -⟩ := ep_lin (ν := 29) (e1 := 1 / 2) (e2 := 3 / 5) (δ := 1 / 2 ^ 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) two_pos 1
  generalize ⌈Real.logb (5 / 4) (2 * 62 / (1 / 10))⌉₊ = J at fp
  have o := V_ok ψ (Φ := ⟨29, 1 / 10, 63488, 62, J, n, C⟩) fp (by norm_num) rfl rfl
  have k : Fintype.card GB = 2 ^ 16 := cdB
  have l : read.Ok (V ψ).std A.𝒯.comp.φ (2 * (2 / 2 ^ 128)) (fun _ => 2 * 2) ⟨29, 1 / 10, 63488, 62, J, n, C⟩ 7 4 62 11 (1 / 10) :=
    ⟨o.hyp, not_false, o.ε0, Late.std_double o.std not_false, Layout.sy _ _, hψ, by show 3 ≤ Fintype.card GB; rw [k]; norm_num,
      ⟨fp, by show 1 + _ ≤ _; norm_num, o.fit.N, o.fit.N'⟩, A.𝒯.comp.φ_norm, by
        show 0.03 + 2 / ((Fintype.card GB : ℝ) - 2) ≤ _; rw [k]; norm_num⟩
  have g := gam_mean (π := fun _ : Unit => 1) (fun _ => o.inst) (fun _ => zero_le_one) (by simp) (by norm_num) (fun _ => o.F1)
    ((pn 0 (Bv 8) pick 0).entry_zero _ (hd := hd) (S := sys 0 pick 0) (fun _ => rfl) (fun _ _ => rfl) (V ψ).std _ rfl o.std.diag _)
  rw [Fintype.sum_unique, one_mul] at g
  obtain ⟨a, r, -⟩ := terms 0 (Fintype.card (Bv 256)) Fintype.card_pos
  refine ⟨ψ, ⟨Script.β 6 0, 1, 7, 4, 62, 11, _, 4, 1 / 10, 0, 0, 0, 0, 0, 0, 0, _, _, P⟩, 1 / 2 ^ 100, _, rfl, rfl, l,
    (Late.gam_double o.std not_false o.hyp _).trans ((mul_le_mul_of_nonneg_left g two_pos.le).trans ?_),
    ⟨fun _ u ne _ b w a s nv => ?_, by simp [Inst.b], by norm_num, by norm_num, hP, by rw [pδ]; norm_num, pν,
      by simp only [p2]; norm_num, pC.ge, by norm_num, by simp only [Num.a, pm]; norm_num,
      Late.run_zero (r := 7) (t := 62) l.run (by norm_num) hP pν (sole (V ψ).std.ops) fun _ _ _ h => noB h⟩, .inl rfl, ?_⟩
  · change 2 * (1.03 * ((Script.β 6 0).Lam ^ 2 * _ + 2 * (Script.β 6 0).res 1 _) + _) ≤ _
    rw [r, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num at a ⊢
    linarith
  · replace nv := mt (((layout (Bv 8)).reads A).valid u _).2 nv
    rw [not_or, not_not] at nv
    exact Led.WK (I := (V ψ).inst) ((Lg (Bv 8)).led (chain4 0 (Bv 256) _) (out 0 pick 0) (bd pick 0) ((circuits (Bv 8)).correct Unit))
      u ne nv.1 b w a s fun v => nv.2 ⟨_, rfl, v⟩
  · simp only [Num.ph, Num.a, p1, p2, pν, pδ, pm, pC]
    norm_num
/-- The first bound of late_bound_main on the run: a label with no valid word occurs with chance at most 2^-60. -/
theorem main_read_bound : ‖pj (fun b => ∃ u, read.valid u = ∅ ∧ (sys 0 pick 0).data.occ u b) A.𝒯.comp.φ‖ ^ 2 ≤ 1 / 2 ^ 60 := by
  obtain ⟨ψ, ν, Ψ, T, -, -, o, g, s, t, b⟩ := main_read_ok
  have := (EngineResults.late_bound_main (π := fun _ : Unit => 1) (fun _ => zero_le_one) (by simp) (fun _ => read) (fun _ => (V ψ).std)
    (fun _ => A.𝒯.comp.φ) (Θ := fun _ u => read.valid u = ∅) (fun _ => o) (fun _ _ h => h)
    (Ψ := Ψ) (by rw [Fintype.sum_unique, one_mul]; exact g) s t).1
  rw [Fintype.sum_unique, one_mul] at this
  exact this.trans b
end SetW.Closed
