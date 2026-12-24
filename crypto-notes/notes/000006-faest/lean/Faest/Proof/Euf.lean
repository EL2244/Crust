import Faest.Proof.AuxDefs
import Faest.Proof.EufAux
import Faest.Proof.AmbH0
import Faest.Proof.SimInv
import Faest.Proof.SimCount
import Faest.Proof.G2Sim
import Faest.Proof.Sound
import Faest.Proof.SimBad
import Faest.Proof.RealG1
/-! The bound on the simulated game, for an abstract context. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

abbrev Reop (C : Ctx) := C.Mu × BitVec 128 × List (List (C.Key × C.Com))

/-- The simulated game followed by `reopen`. -/
def simReopen (A : C.Forger) (pk : PK C.P) : Prog C.O (C.SimOut × C.Reop) :=
  (C.simGame A pk).bind fun r => (C.reopen pk r.1.1 r.1.2.1).bind fun o => .pure (r, o)

theorem wp_simReopen (A : C.Forger) (pk f) : wp (simReopen A pk) [] f =
    wp (C.simGame A pk) [] fun r => wp (C.reopen pk r.1.1.1 r.1.1.2.1) r.2 fun o => f ((r.1, o.1), o.2) := by
  simp only [simReopen, wp_bind, wp_pure]

theorem advOW_eq (A : C.Forger) : C.advOW (C.inverter A) =
    (C.keyGen (S := Sig.empty)).expect fun kp => wp (simReopen A kp.2) [] fun r =>
      ind (C.validKey kp.2 (C.invOut kp.2 r.1.1 r.1.2) = true) := by
  unfold advOW
  rw [prob_eq]
  simp only [bind_eq, pure_eq, expect_bind]
  congr 1; funext kp
  rw [wp_simReopen]
  unfold inverter
  simp only [bind_eq, pure_eq, expect_bind, simulate_bind, simulate_pure, wp]
  rfl

theorem advInj_eq (A : C.Forger) : C.advInj (C.injAdv A) =
    (C.keyGen (S := Sig.empty)).expect fun kp => wp (simReopen A kp.2) [] fun r =>
      wp (C.hash .H4 (C.zH4 r.1.1.1.2.1.ivpre r.1.2.1) 128) r.2 fun iv =>
        ind (C.InjWin iv.1 (if r.1.1.1.2.2 then C.injList r.1.1.1.2.1 r.1.2.2.2 else [])) := by
  unfold advInj injAdv
  rw [probROM_eq]
  simp only [bind_eq, pure_eq, bind_assoc', pure_bind', wp_bind, wp_keyGen, wp_simReopen, wp_pure,
    decide_eq_true_eq]
  rfl

/-- Facts about the state after `reopen`. -/
theorem all_reopen (pk msg σ) {c : Cache C.P.M} (hc : KeysNodup c) :
    All (fun o => evalIn o.2 (C.reopen pk msg σ) = some o.1 ∧ Ext c o.2 ∧
      ∀ e ∈ o.2, e.1.tag = .H5 → e ∈ c) (Faest.run (C.reopen pk msg σ) c) := by
  refine (((run_evalIn (noCoin_reopen pk msg σ) c).and (run_suffix _ c)).and
    ((run_keysNodup _ hc).and (run_lookup_of_atMost_zero (reopen_no_h5 pk msg σ) c))).mono ?_
  rintro o ⟨⟨h1, -, h2⟩, h3, h4⟩
  refine ⟨h1, h2, fun e he ht => mem_of_lookup ?_⟩
  rw [← h4 e.1 (by simpa using ht)]
  exact h3.lookup_of_mem he

theorem sim_split (hC : C.OK) (A : C.Forger) {k pk} (hk : C.validKey pk k = true) :
    wp (C.simGame A pk) [] (fun r => ind (C.simEvent k r.1 = true)) ≤
      wp (C.simGame A pk) [] (fun r => ind (r.1.2.bad = true ∨ C.Coll r.2 ∨ C.Chain r.1.2 r.2))
      + (wp (simReopen A pk) [] (fun r => ind (C.validKey pk (C.invOut pk r.1.1 r.1.2) = true))
      + wp (simReopen A pk) [] (fun r => ind (evalIn r.2 (C.reopen pk r.1.1.1.1 r.1.1.1.2.1) = some r.1.2 ∧
          C.Amb r.2 pk r.1.1.1.1 r.1.1.1.2.1 ∧ r.1.1.1.2.2 = true))
      + wp (simReopen A pk) [] (fun r => ind (C.Unsound pk r.2))) := by
  rw [← wp_add, ← wp_add, wp_simReopen, ← wp_add]
  refine wp_mono_on ((sim_inv hC A pk).and (run_keysNodup _ List.nodup_nil)) ?_
  rintro r ⟨⟨hlog, hver⟩, hn⟩
  by_cases hb : r.1.2.bad = true ∨ C.Coll r.2 ∨ C.Chain r.1.2 r.2
  · have h1 := ind_le_one (C.simEvent k r.1 = true)
    have h2 := wp_nonneg (C.reopen pk r.1.1.1 r.1.1.2.1) r.2 (f := fun o =>
      ind (C.validKey pk (C.invOut pk r.1 o.1) = true)
      + ind (evalIn o.2 (C.reopen pk r.1.1.1 r.1.1.2.1) = some o.1 ∧ C.Amb o.2 pk r.1.1.1 r.1.1.2.1 ∧
        r.1.1.2.2 = true)
      + ind (C.Unsound pk o.2)) fun o =>
        Rat.add_nonneg (Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
    rw [ind_true hb]; grind
  · rw [ind_false hb, Rat.zero_add,
      ← wp_const (C.reopen pk r.1.1.1 r.1.1.2.1) r.2 (ind (C.simEvent k r.1 = true))]
    refine wp_mono_on (all_reopen pk _ _ hn) ?_
    rintro o ⟨he, hx, h5⟩
    refine Rat.le_trans (ind_mono (q := (C.validKey pk (C.invOut pk r.1 o.1) = true ∨
      (evalIn o.2 (C.reopen pk r.1.1.1 r.1.1.2.1) = some o.1 ∧ C.Amb o.2 pk r.1.1.1 r.1.1.2.1 ∧
        r.1.1.2.2 = true)) ∨
      C.Unsound pk o.2) ?_) ?_
    · intro hs
      simp only [simEvent, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq] at hs
      rcases hs with (⟨hok, hns⟩ | hs) | hs
      · have hv := (evalIn_ext hx (hver hok hns (fun h => hb (.inr (.inl h)))
          (fun h => hb (.inr (.inr h))))).1
        by_cases ha : C.Amb o.2 pk r.1.1.1 r.1.1.2.1
        · exact .inl (.inr ⟨he, ha, hok⟩)
        by_cases hx' : C.Extracts o.2 pk r.1.1.1 r.1.1.2.1
        · exact .inl (.inl (invOut_of_extracts hC.params he (fun e h ht => hlog e (h5 e h ht)) hx'))
        · exact .inr ⟨_, _, hv, ha, hx'⟩
      · exact absurd (.inl hs) hb
      · exact .inl (.inl (invOut_of_cand hk hs))
    · have h1 := ind_or_le (C.validKey pk (C.invOut pk r.1 o.1) = true ∨
        (evalIn o.2 (C.reopen pk r.1.1.1 r.1.1.2.1) = some o.1 ∧ C.Amb o.2 pk r.1.1.1 r.1.1.2.1 ∧
        r.1.1.2.2 = true))
        (C.Unsound pk o.2)
      have h2 := ind_or_le (C.validKey pk (C.invOut pk r.1 o.1) = true)
        (evalIn o.2 (C.reopen pk r.1.1.1 r.1.1.2.1) = some o.1 ∧ C.Amb o.2 pk r.1.1.1 r.1.1.2.1 ∧
        r.1.1.2.2 = true)
      dsimp only; grind

theorem amb_le (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    (C.keyGen (S := Sig.empty)).expect (fun kp => wp (simReopen A kp.2) [] fun r =>
      ind (evalIn r.2 (C.reopen kp.2 r.1.1.1.1 r.1.1.1.2.1) = some r.1.2 ∧
        C.Amb r.2 kp.2 r.1.1.1.1 r.1.1.1.2.1 ∧ r.1.1.1.2.2 = true)) ≤ C.epsAmb A (C.qhat q qs) := by
  unfold epsAmb
  cases hem : C.P.em
  · rw [ite_eq_right (by simp)]
    refine expect_le _ fun kp => Rat.le_trans (wp_mono _ _ fun r => ind_mono fun h => ambH0_of_amb hem h.2.1) ?_
    exact ambH0_bound hC hem (sim_count hA kp.2)
  · rw [ite_eq_left rfl, advInj_eq]
    refine expect_mono _ fun kp => wp_mono _ _ fun r => ind_le_of
      (wp_nonneg _ _ fun _ => ind_nonneg _) fun h => ?_
    obtain ⟨uh, -, h2, -⟩ := evalIn_reopen h.1
    rw [wp_of_evalIn h2, ite_eq_left h.2.2, ind_true (injWin_of_amb hC.params hem h.1 h.2.1)]
    exact Rat.le_refl

theorem ideal_le (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    probROM ((C.treeAdv A).lift C.treeIdeal) ≤
      C.advOW (C.inverter A) + C.epsAmb A (C.qhat q qs) + C.epsSnd (C.qhat q qs)
        + C.epsSim (C.qhat q qs) qs := by
  have h1 := amb_le hC hA
  have h2 := expect_le (C.keyGen (S := Sig.empty)) fun kp => sim_bad hC hA kp.2
  have h3 := expect_le (C.keyGen (S := Sig.empty)) fun kp =>
    soundness hC kp.2 (p := simReopen A kp.2) (sim_count hA kp.2)
  have h4 := expect_mono_on (keyGen_valid (C := C) (S := Sig.empty)) fun kp hk => sim_split hC A hk
  rw [expect_add, expect_add, expect_add, ← advOW_eq] at h4
  refine Rat.le_trans (by rw [treeIdeal_eq_sim hC A]; exact h4) ?_
  grind

end Ctx
end Faest
