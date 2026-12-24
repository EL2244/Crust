import Sylvanite.Spec.Final.ThinOuter
import Sylvanite.Proof.Math.Quantum.PrfSpends
import Sylvanite.Proof.Math.Quantum.PrfPhase
import Sylvanite.Proof.Math.Quantum.PrfExt
import Sylvanite.Proof.Math.Final.DefinedRom
/-! The outer steps of POPRF for a simulator that answers strings and typed queries itself. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suites
open Quantum hiding hon
open Sylvanite.Comp hiding pure

section Str
variable {Q Q₁ G α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {RG : G → Type} [DecidableEq (Q ⊕ Q₁)]
  [∀ q, Nonempty (R₁ q)] {M : Reg Q}

theorem down_query (q : Query R M) (H) : ((strLocal R R₁).query q H).down = q := by
  cases q
  simp only [Query.down, Local.query, strLocal, Query.mk.injEq]
  exact ⟨funext fun w => by rw [Option.bind_assoc]; simp, rfl⟩

variable (R₁) in
/-- Each operation or hash call on the register over the sum. -/
def upOp : ∀ x : Op R M ⊕ (Q ⊕ Q₁), Quantum.Prog (SumR R R₁) ((strLocal R R₁).reg M) (Q ⊕ Q₁)
    (SumR R R₁) (SumR OpR (SumR R R₁) x)
  | .inl (.act I) => ask (R := SumR OpR (SumR R R₁)) (.inl (.act (M := (strLocal R R₁).reg M) I))
  | .inl (.query q) => ask (R := SumR OpR (SumR R R₁))
      (.inl (.query ((strLocal R R₁).query q fun _ => ())))
  | .inr q => ask (R := SumR OpR (SumR R R₁)) (.inr q)

variable (R₁) in
def upStr : ∀ x : (Op R M ⊕ (Q ⊕ Q₁)) ⊕ G,
    Comp ((Op (SumR R R₁) ((strLocal R R₁).reg M) ⊕ (Q ⊕ Q₁)) ⊕ G)
      (SumR (SumR OpR (SumR R R₁)) RG) (SumR (SumR OpR (SumR R R₁)) RG x)
  | .inl x => liftL (upOp R₁ x)
  | .inr g => liftR (ask g)

theorem sim_unit {X Y : Type} {RX : X → Type} {RY : Y → Type} (h : ∀ x, Comp Y RY (RX x))
    (c : Comp X RX α) : c.sim (fun x (t : Unit) => (·, t) <$> h x) () = (·, ()) <$> c.subst h := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query x k ih => simp only [sim_query, subst_query, map_def, bind_assoc', pure_bind'] at ih ⊢
                    exact congrArg _ (funext ih)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [∀ q, Fintype (SumR R R₁ q)] [∀ q, Nonempty (SumR R R₁ q)]
  (ι : ∀ q : Q ⊕ Q₁, Comp Q R (SumR R R₁ q)) {Leak Q' : Type} {R' : Q' → Type}

theorem liftT_str (A : ((qrom R M).via ι).Adv G RG α) :
    Prod.fst <$> Comp.sim (liftT (M := (qrom R M).via ι) (M₁ := qrom _ ((strLocal R R₁).reg M))
      fun x (t : Unit) => (·, t) <$> upOp R₁ x) A () = Comp.subst (upStr R₁) A := by
  have : liftT (M := (qrom R M).via ι) (M₁ := qrom _ ((strLocal R R₁).reg M)) (G := G) (RG := RG)
      (fun x (t : Unit) => (·, t) <$> upOp R₁ x) = fun x t => (·, t) <$> upStr R₁ x := by
    funext x t
    rcases x with ((_ | _) | _) | _ <;> rfl
  rw [this]
  exact (congrArg _ (sim_unit _ _)).trans ((Functor.map_map ..).trans (id_map _))

/-- A simulator on the sum, for adversaries on strings that also ask typed queries. -/
noncomputable def strSim {N : Model Q' R'} (Y : Simulator (qrom (SumR R R₁) ((strLocal R R₁).reg M)) N Leak) :
    Simulator ((qrom R M).via ι) N Leak :=
  Simulator.pre (M := (qrom R M).via ι) (fun x (t : Unit) => (·, t) <$> upOp R₁ x) () Y

theorem ideal_strSim (Z : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak) {N : Model Q' R'}
    (Y : Simulator (qrom (SumR R R₁) ((strLocal R R₁).reg M)) N Leak)
    (A : ((qrom R M).via ι).Adv Srv (Srv.Ans Leak) α) :
    Z.ideal (strSim ι Y) A = Z.ideal Y (Comp.subst (upStr R₁) A) :=
  (Scheme.ideal_pre (M := (qrom R M).via ι) _ Z () Y A).trans (congrArg _ (liftT_str ι A))

variable [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

theorem ideal_onStr (Z : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak)
    (X : QSim (SumR R R₁) R' ((strLocal R R₁).reg M) Leak) (A : (qrom R M).Adv Srv (Srv.Ans Leak) α) :
    (Z.lower ι).ideal X.onStr.simulator A =
      Z.ideal (strSim ι X.simulator) (upA ι (fun q => ask (R := SumR R R₁) (.inl q)) A) := by
  rw [← Scheme.ideal_up]
  refine ((Z.lower ι).ideal_iso (X' := (strSim ι X.simulator).up ι _) (X := X.onStr.simulator)
    (fun s => ((), s)) rfl ?_ A).symm
  rintro (((I | q) | q) | q) ⟨s, ψ⟩
  · exact congrArg (_ <$> ·) ((sim_map ..).trans (congrArg (_ <$> ·) (sim_ask ..))) |>.trans
      ((Functor.map_map ..).trans rfl)
  · exact congrArg (_ <$> ·) ((sim_map ..).trans (congrArg (_ <$> ·) (sim_ask ..))) |>.trans
      ((Functor.map_map ..).trans rfl)
  · refine (sim_ask ..).trans ?_
    exact congrArg (_ <$> ·) ((sim_map ..).trans (congrArg (_ <$> ·) (sim_ask ..))) |>.trans
      ((Functor.map_map ..).trans rfl)
  · rfl

theorem QSim.Spends.onStr {X : QSim (SumR R R₁) R' ((strLocal R R₁).reg M) Leak} {a c}
    (h : X.Spends a c) : X.onStr.Spends a c :=
  ⟨h.wake, fun _ => h.query _, fun _ => h.hash _, h.call⟩

theorem calls_upStr {A : ((qrom R M).via ι).Adv G RG α} {w n} (h : Calls A w n) :
    Calls (M := qrom _ ((strLocal R R₁).reg M)) (Comp.subst (upStr R₁) A) w n :=
  Cost.subst (by rintro (((_ | _) | _) | _) <;> exact Cost.ask _) h
end Str

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes}
  {α : Type}
namespace Setting

/-- The adversary on the register over strings and typed queries. -/
noncomputable abbrev str {G RG} (B : (T.qmodel M).Adv G RG α) : (qrom (TR C N) (regS C N M)).Adv G RG α :=
  Comp.subst (upStr _) B

theorem slim_str (u) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) :
    T.sch.slim T.lst T.sim (echo T.W T.Good) u (T.str B) =
      T.str (T.sch.slim T.lst T.sim (echo T.W T.Good) u B) := by
  have a := liftT_slim (M := T.qmodel M) (M₁ := qrom (TR C N) (regS C N M))
    (f := fun x (t : Unit) => (·, t) <$> upOp _ x) T.freePublic (fun c _ _ =>
      (sim_unit ..).trans (congrArg _ ((subst_subst ..).trans rfl))) u B ()
  rw [liftT_str, liftT_str] at a
  exact a.symm

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

/-- The ideal world of `X₀` on the slim form of `B`. -/
noncomputable abbrev thinIdeal (X₀ : QSim (TR C N) R' (regS C N M) ℕ) (u : ℕ)
    (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) : PMF α :=
  T.sch.ideal X₀.simulator (T.str (T.sch.slim T.lst T.sim (echo T.W T.Good) u B))

/-- The statement for slim adversaries. -/
abbrev ThinCore (X₀ : QSim (TR C N) R' (regS C N M) ℕ) (d ε : ℝ≥0∞) (u : ℕ)
    (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) : Prop :=
  Amp d ε (T.sch.fresh.real (T.slimHat u B)) (T.thinIdeal X₀ u B)

variable {T} {X₀ : QSim (TR C N) R' (regS C N M) ℕ} {d ε ε' : ℝ≥0∞} {u : ℕ}

theorem ideal_thin_via (hX : X₀.Steady) {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
    (hu : Calls B Srv.wKey u) : T.sch.ideal (strSim T.β.lower
      (T.sch.extend T.lst T.sim (echo T.W T.Good) u X₀).simulator) B = T.thinIdeal X₀ u B := by
  rw [ideal_strSim, ideal_extend _ _ _ _ hX (calls_upStr _ hu), slim_str]

theorem ideal_thin (hX : X₀.Steady) {A : (Qrom M).Adv Srv (Srv.Ans ℕ) α} (hu : Calls A Srv.wKey u) :
    (T.sch.lower T.β.lower).ideal (T.thinOuter u X₀).simulator A =
      T.thinIdeal X₀ u (upA T.β.lower askStr A) := by
  rw [thinOuter, ideal_onStr]
  exact ideal_thin_via hX hu.upA

theorem thin_via (hX : X₀.Steady) {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (hu : Calls B Srv.wKey u)
    (near : Close ε' (T.sch.real B) (T.sch.fresh.real (T.sch.slim T.lst T.sim (echo T.W T.Good) u B)))
    (core : T.ThinCore X₀ d ε u B) :
    Amp d (ε + ε') (T.sch.real B) (T.sch.ideal (strSim T.β.lower
      (T.sch.extend T.lst T.sim (echo T.W T.Good) u X₀).simulator) B) := fun F => by
  rw [ideal_thin_via hX hu, ← add_assoc]
  rw [real_slim_hat] at near
  exact (near F).1.trans (add_le_add (core F) le_rfl)

namespace Outer
variable {k : Numbers} (h : T.Outer k.b) (hX : X₀.Steady) {n : Count} {U : ℕ}
include h hX

omit hX in
theorem thin_spends {a} (hT : X₀.Thrifty a P.nMain) (ha : 1 ≤ a) (hn : P.nMain ≤ 2 ^ 39) (v) :
    (T.thinOuter v X₀).Spends a (2 ^ 39) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  exact (spends_extend hT ha hC ⟨h.last.reply, h.last.again, h.last.verdict⟩ hn (by norm_num)
    (by omega) v).onStr

end Outer
end Setting

theorem Scheme.keys_none {Q R Leak} {S : Scheme Q R Leak} {M : Model Q R} {ok} (hM : M.Pointwise ok)
    (u : ℕ) : Pr (M.run (hon (S.keys u))) (fun ks => ∃ k ∈ ks, k.2 = none) ≤
      u * Pr (M.run (hon S.make)) (·.2 = none) := by
  rw [← add_zero (_ * _)]
  refine hM.pr_le_mul fun H _ _ e t => ?_
  rw [at_run_hon, at_run_hon, add_zero]
  induction u with
  | zero => exact (pr_eq_zero fun x hx => by cases may_pure hx; simp).le.trans zero_le
  | succ n ih =>
    classical
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih le_rfl)
    rw [pr_eq_ex ((S.keys n).eval H), ← ex_const ((S.keys n).eval H) (Pr (S.make.eval H) _),
      ← ex_add]
    simp only [keys, eval_bind, pr_bind_ex]
    refine ex_mono _ fun ks _ => ?_
    split_ifs with h
    · exact (ex_le_of_le _ fun _ _ => Privacy.Pr_le_one ..).trans le_self_add
    rw [zero_add, pr_eq_ex]
    refine ex_mono _ fun k _ => ?_
    split_ifs with h'
    · exact Privacy.Pr_le_one ..
    · refine (pr_eq_zero fun x hx ⟨y, hy, e⟩ => ?_).le
      cases may_pure hx
      rcases List.mem_append.1 hy with hy | hy
      exacts [h ⟨y, hy, e⟩, h' (List.mem_singleton.1 hy ▸ e)]

/-- Some key is not made with probability at most `u ε`; the field `key` of `SuiteId.rates` gives `ε = 2^-230`. -/
theorem QPrf.fail_le (u : ℕ) {ε} (h : Pr (T.model.run (hon T.sch.fresh.make)) (·.2 = none) ≤ ε) :
    Pr (QPrf.phase T u) (fun o => QPrf.failed u o.1 ≠ []) ≤ u * ε := by
  refine le_trans ?_ ((Scheme.keys_none (S := QPrf.typ T) T.pointwise u).trans (mul_le_mul_right h _))
  rw [← QPrf.phase_fst]
  erw [Privacy.Pr_map]
  refine Privacy.Pr_mono _ fun o ho hf => ?_
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hf
  have hl : j.1 < o.1.length := (QPrf.phase_keys T ho).1.symm ▸ j.2
  refine ⟨o.1[j.1], List.getElem_mem _, ?_⟩
  have : o.1[j.1].2 = none := by
    simpa [QPrf.key?, List.getElem?_eq_getElem hl] using (List.mem_filter.1 hj).2
  exact this

end Sylvanite.Final
