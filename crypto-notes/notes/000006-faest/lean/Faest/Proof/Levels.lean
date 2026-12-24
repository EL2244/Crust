import Faest.Proof.LevelsBase
/-! The theorem `Concrete` of `Faest/Spec/Levels.lean`. -/
namespace Faest.Levels
open Prog hiding pure bind
open Ctx

def sufStat (C : Ctx) (Q n : Nat) : Rat :=
  let h := C.qhatS (fun _ => Q) n
  C.epsMult n + (if C.P.em then (0 : Rat) else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / (2 : Rat) ^ (C.P.lam + 1))
    + C.epsSnd h + C.epsSim (C.qhat (fun _ => Q) n) n + C.epsCol h

theorem check_euf (s T b) : check s (faest s T b) (num (faest s T b) false (faest s T b).statPart) := by
  show check s (faest s (T0 _) false) (num (faest s (T0 _) false) false (faest s (T0 _) false).statPart)
  clear T; cases s <;> decide +kernel

theorem check_suf (s T b) : check s (faest s T b) (num (faest s T b) true (sufStat (faest s T b))) := by
  show check s (faest s (T0 _) false) (num (faest s (T0 _) false) true (sufStat (faest s (T0 _) false)))
  clear T; cases s <;> decide +kernel

theorem eta_nn (m : Hiding) : 0 ≤ m.eta := by cases m <;> decide +kernel

theorem euf_gen {C : Ctx} (hC : C.OK) {A Q n} (hA : C.Bounded A (fun _ => Q) n) (hs : C.P.tau * n * C.muBlocks ^ 2 < 2 ^ 128) (m) :
    C.advEUF A ≤ gen C (C.treeAdv A) n (C.advOW (C.inverterCapped A) + (if C.P.em then C.advInj (C.injAdv A) else 0)
      + (if false = true then C.advSPR (C.sprAdv A) else 0) + C.statPart Q n) m := by
  have e : C.advOW (C.inverterCapped A) + (if C.P.em then C.advInj (C.injAdv A) else 0)
      + (if false = true then C.advSPR (C.sprAdv A) else 0) + C.statPart Q n =
      C.advOW (C.inverterCapped A) + C.restBound A (fun _ => Q) n := by
    simp only [restBound, statPart, epsAmb]; split <;> grind
  rw [e]
  cases m
  · exact euf_capped hC hA (eta_nn _)
  · exact euf_from_mu_capped hC hA (eta_nn _)
  · exact euf_from_prp_capped hC hA (eta_nn _) hs

theorem suf_gen {C : Ctx} (hC : C.OK) {A Q n} (hA : C.Bounded A (fun _ => Q) n) {m} (hm : m ≠ .prp) :
    C.advSUF A ≤ gen C (C.sufTreeAdv A) n (C.advOW (C.sufInverterCapped A) + (if C.P.em then C.advInj (C.sufInjAdv A) else 0)
      + (if true = true then C.advSPR (C.sprAdv A) else 0) + sufStat C Q n) m := by
  have e : C.advOW (C.sufInverterCapped A) + (if C.P.em then C.advInj (C.sufInjAdv A) else 0)
      + (if true = true then C.advSPR (C.sprAdv A) else 0) + sufStat C Q n =
      let h := C.qhatS (fun _ => Q) n
      C.advOW (C.sufInverterCapped A) + C.epsMult n + C.advSPR (C.sprAdv A)
      + (if C.P.em then C.advInj (C.sufInjAdv A) else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1))
      + C.epsSnd h + C.epsSim (C.qhat (fun _ => Q) n) n + C.epsCol h := by
    simp only [sufStat]; split <;> grind
  rw [e]
  cases m
  · exact suf_capped hC hA (eta_nn _)
  · exact suf_from_mu_capped hC hA (eta_nn _)
  · exact absurd rfl hm

end Levels
open Levels

theorem concrete : Concrete := by
  intro s T b det hT A q qs hA _ _ Q hq
  have hC := faest_OK s T b hT
  have big {Q' n'} (hQ : Q ≤ Q') (hn : qs ≤ n') : (faest s T b).Bounded ((faest s T b).adapt det A) (fun _ => Q') n' := fun pk =>
    ⟨fun t => ((Ctx.adapt_bounded det hA pk).1 t).mono (Nat.le_trans (hq t) hQ), (Ctx.adapt_bounded det hA pk).2.mono hn⟩
  refine ⟨levels (check_euf s T b) fun m Q' n' hQ hn h64 hs g => ?_, levels (check_suf s T b) fun m Q' n' hQ hn h64 hs g => ?_⟩
  all_goals have r := resources s T b hT _ _ _ (big hQ hn) 0 Rat.le_refl
  · have t := r.1 _ (.head _)
    exact Rat.le_trans (Ctx.advEUFWire_le det A) (Rat.le_trans (euf_gen hC (big hQ hn) hs.1 m)
      (gen_le g.1 h64 t.1 t.2.1 (fun l => (t.2.2.2 l).1) hs.1 (hid_le hQ)
        (add (rest_le hQ hn h64 hs g.2.1 g.2.2 (fun pk => (r.2.1 pk).2.1) r.2.2.2.1) Rat.le_refl)))
  · have t := r.1 _ (.tail _ (.head _))
    exact Rat.le_trans (Ctx.advSUFWire_le det A) (Rat.le_trans (suf_gen hC (big hQ hn) g.1)
      (gen_le g.2.1 h64 t.1 t.2.1 (fun l => (t.2.2.2 l).1) hs.1 (hid_le hQ)
        (add (rest_le hQ hn h64 hs g.2.2.1 g.2.2.2 (fun pk => (r.2.1 pk).2.2.2) r.2.2.2.1) Rat.le_refl)))

end Faest
