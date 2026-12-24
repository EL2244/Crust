import Model.QL.OutB
import Model.LF.LinkA
import Model.Lighter.GaPlant
/-! The end of both games, and the sum of all steps. -/
namespace E2E.QM.Out
open Lean.Grind MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2
open Lighter (CallS AnsS StS Vq)
open Sig.Assemble (toq ofInts)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifNat draws prodF unif
variable {A : Mat} {sb : Lighter.Ball} {k : Lighter.Key}

theorem step_sim (s : StS × (Tb × Tb)) (s' : WO × (Tb × StS)) (q : CallS) (h : Rel A s s') (f : AnsS × (StS × (Tb × Tb)) → Rat)
    (f' : AnsS × (WO × (Tb × StS)) → Rat) (hf : ∀ a t t', Rel A t t' → f (a, t) ≤ f' (a, t')) (f0 : ∀ r, 0 ≤ f' r) :
    (wrap (implF sb A k) (stL A) s q).E f ≤ (wrap (wrapO A) (stR sb A k) s' q).E f' := by
  refine Rat.le_trans (E_mono _ (g := fun r => if 0 ≤ f r then f r else 0) fun r => ?_) (step_le s s' q h _ f' (fun a t t' c => ?_) fun r => ?_)
  · split
    · exact Rat.le_refl
    · rename_i c; exact Rat.le_of_lt (Rat.not_le.1 c)
  · split
    · exact hf a t t' c
    · exact f0 _
  · split
    · assumption
    · exact Rat.le_refl
theorem ofInts_zero {f : Nat → Int} (h : ∀ j, f j = 0) : ofInts f = 0 := by
  refine Sig.NP.ext_coeff fun j hj => ?_
  unfold ofInts
  rw [Sig.NP.coeff_ofCoeffs _ hj, h j]
  have a : (0 : Sig.Assemble.Rq).coeff j + (0 : Sig.Assemble.Rq).coeff j = (0 : Sig.Assemble.Rq).coeff j := congrArg (·.coeff j) (Semiring.add_zero (0 : Sig.Assemble.Rq))
  first | exact Ring.intCast_zero.trans rfl | (rw [Ring.intCast_zero]; grind) | (show (0 : Fq) = _; grind)
theorem zero_solves (t : Vq) (c : Sig.NP Int) (μ : Y) :
    KL.Solves 350209 A (fun i => t i + - t i) c ⟨μ, fun _ => 0, fun _ => 0, fun _ => 0, fun i => - t i⟩ := by
  refine ⟨fun n _ => ⟨show 0 < Lighter.level44.m by rw [LF.m65]; omega, show (-350209 : Int) ≤ 0 by omega, show (0 : Int) ≤ 350209 by omega⟩,
    fun n _ => ⟨show (-350209 : Int) ≤ 0 by omega, show (0 : Int) ≤ 350209 by omega⟩, fun i _ => ?_⟩
  have z : ∀ j, polysQ (fun _ => 0) j = 0 := fun j => ofInts_zero fun _ => rfl
  have m : KL.mul A (polysQ fun _ => 0) i = 0 := Sig.sumTo_eq_zero fun c _ => by rw [z]; exact Semiring.mul_zero _
  dsimp only
  rw [m, z, ofInts_zero fun _ => by simp]
  grind
theorem lazy_one (τ : Tb) (x : Bytes) : (lazy (univ Y) τ x).E (fun _ => (1 : Rat)) = 1 := by
  cases e : look τ x with
  | some y => exact E_lazy_some e _
  | none => rw [E_lazy_none e, E_const, Lighter.Layer.Pl.uY_mass, Rat.one_mul]
theorem look_key {τ : Tb} {x : Bytes} {y : Y} (h : look τ x = some y) : ∃ e ∈ τ, e.1 = x := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨a, b⟩ := e
    simp only [look] at h
    split at h
    · exact ⟨_, List.mem_cons_self, by assumption⟩
    · obtain ⟨e, m, c⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ m, c⟩
theorem fin0 (x : Lighter.Sol) (σ : Lighter.St) : 0 ≤ KL.finS sb A k 350209 x σ := by
  unfold Lighter.Layer.finS Lighter.Layer.fin
  split
  · exact Rat.le_refl
  · exact E_nonneg _ fun _ => ind_nonneg _
theorem end_le (x : Lighter.Sol) {s : StS × (Tb × Tb)} {s' : WO × (Tb × StS)} (h : Rel A s s') :
    ((payF sb A (KL.abar A k.s) x s.1.low.used).run (stL A) s.2).E (fun u => ind u.1) ≤
      ((finO sb A (KL.abar A k.s) x s'.1).run (stR sb A k) s'.2).E fun u => KL.finS sb A k 350209 u.1 u.2.2.low := by
  obtain ⟨σ, ov, τ⟩ := s
  obtain ⟨o, τ', σ'⟩ := s'
  obtain ⟨h1, h2, h3, -, -, -, h7⟩ := h
  dsimp only at h1 h2 h3 h7 ⊢
  subst h1 h2
  unfold payF
  by_cases c : x.μ ∈ σ.low.used
  · rw [if_pos c]; simp only [run, E_pure, ind_false]; exact E_nonneg _ fun _ => fin0 ..
  have n : look ov (bytesOf x.μ ++ KL.enc x.w1) = none := by
    cases e : look ov (bytesOf x.μ ++ KL.enc x.w1) with
    | none => rfl
    | some y =>
      obtain ⟨e, m, a⟩ := look_key e
      obtain ⟨μ, u, z, b⟩ := h7 e m
      have := PF.bytesOf_inj (List.append_inj_left (a.symm.trans b) (by rw [PF.bytesOf_length, PF.bytesOf_length]))
      exact absurd (this ▸ u) c
  rw [if_neg c]
  simp only [Lighter.Level.check, askH, Prog.map, Prog.bind, upR, run, E_bind, E_pure, stL_none n, finO, h3, n, Option.isSome_none,
    Bool.false_eq_true, if_false, askO, stR_own]
  refine E_mono _ fun r => ?_
  by_cases s : KL.Solves 350209 A (fun i => KL.abar A k.s i + x.sh i) (KL.chal sb r.1) x
  · rw [if_pos s]
    refine Rat.le_trans (ind_le_one _) (le_of_eq' (Eq.symm ?_))
    unfold Lighter.Layer.finS Lighter.Layer.fin
    rw [if_neg (show ¬ x.μ ∈ (setT σ ov).low.used from c)]
    simp only [Dist.Pr, Lighter.Level.check, E_run_map, PF.E_askH]
    refine Eq.trans (E_congr _ fun u => ?_) (lazy_one _ _)
    rw [decide_eq_true (zero_solves ..), ind_true]
  · rw [decide_eq_false s, ind_false]; exact fin0 ..
theorem sim (P : FS Lighter.Sol) :
    ((((P.via (implF sb A k) stS0).bind fun r => payF sb A (KL.abar A k.s) r.1 r.2.low.used).via ((reOf A).stop (univ Y)) []).run
      (lazy (univ Y)) []).E (fun r => ind r.1.1) ≤
    KL.winS0 sb A k 350209 ((((P.via (wrapO A) {}).bind fun r => finO sb A (KL.abar A k.s) r.1 r.2).via own []).map Prod.fst) := by
  unfold Lighter.Layer.winS0
  rw [E_run_map]
  refine Rat.le_trans (le_of_eq' (E_run_via _ (lazy (univ Y)) _ [] [] fun r => ind r.1)) (Rat.le_trans ?_
    (le_of_eq' (E_run_via own (KL.stepS sb A k) _ [] stS0 fun r => KL.finS sb A k 350209 r.1 r.2.2.low).symm))
  rw [E_run_bind, E_run_bind]
  refine Rat.le_trans (le_of_eq' (E_run_via (implF sb A k) (stL A) P stS0 ([], [])
    fun z => ((payF sb A (KL.abar A k.s) z.1 z.2.1.low.used).run (stL A) z.2.2).E fun u => ind u.1)) (Rat.le_trans ?_
    (le_of_eq' (E_run_via (wrapO A) (stR sb A k) P {} ([], stS0)
      fun z => ((finO sb A (KL.abar A k.s) z.1 z.2.1).run (stR sb A k) z.2.2).E fun u => KL.finS sb A k 350209 u.1 u.2.2.low).symm))
  exact run_sim (Rel A) (fun s s' q h => step_sim s s' q h) P _ _
    ⟨rfl, rfl, fun _ => rfl, rfl, rfl, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩ _ _ (fun x _ _ h => end_le x h)
    fun _ => E_nonneg _ fun _ => fin0 ..
end E2E.QM.Out
