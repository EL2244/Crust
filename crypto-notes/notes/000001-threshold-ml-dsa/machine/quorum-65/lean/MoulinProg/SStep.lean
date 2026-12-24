import MoulinProg.SStepCore
import MoulinProg.SJudgeA1
import MoulinProg.SJudgeA
import MoulinProg.SJudgeB
/-! The entry step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

theorem Step.refuses (pub sec inp msg priv coins : Vec) {Q : Events → Prop} (h : rd pub 0 ≠ 2 ∧ rd pub 0 ≠ 3)
    (k : Q [.commit (pub.toList, sec.toList), .reply [] []]) : j_stepe.Gives O [pub, sec, inp, msg, priv, coins] Q := by
  vc_start
  vc_step 1
  · obtain rfl := Array.eq_empty_of_size_eq_zero hc
    vc
    exact k
  vc_step 3
  · vc
    exact k
  · exact absurd (by omega) hc
theorem Step.waits {o : Ops} {U : Setup} {P : SP} {inp msg : Bytes} (h : stepPlan U P = none) : call o U P .step inp msg = still P := by
  unfold call
  dsimp only
  rw [h]
  split <;> rfl
theorem j_stepe.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_stepe.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .step (pub.toList, sec.toList) (call o U P .step inp.toList msg.toList) tr := by
  have no : rd pub 0 ≠ 2 ∧ rd pub 0 ≠ 3 → call o U P .step inp.toList msg.toList = still P → j_stepe.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .step (pub.toList, sec.toList) (call o U P .step inp.toList msg.toList) tr := fun a b =>
    Step.refuses O pub sec inp msg priv coins a (by rw [b]; exact acts_still h)
  have th : ∀ {rid}, Keyed U P rid pub sec → (slice pub 7104 64).toList = bytesOf P.th := fun k => by
    have := k.th.slice
    rwa [Step.length_bytesOf] at this
  rcases h.1 with ⟨-, a, b⟩ | ⟨hp, ⟨a, -, -, b⟩ | ⟨a, hl, hu, rid, J, hk, b⟩ | ⟨a, hl, hu, rid, cs, hk, b⟩ | ⟨a, kb, -, ⟨-, rid, hk, b⟩ | ⟨b, -⟩⟩⟩
  · exact no (by omega) (b ..)
  · exact no (by omega) (Step.waits (by unfold stepPlan; rw [b.fresh.1]))
  · have := (stop_facts (U.par P.hd) P.i).1
    have := b.round
    refine Step.step_core O T inp msg priv coins ⟨.inl rfl, a, hp, hl, hk, hu, h.2, fun _ => ⟨b.rk, b.seeds, b.sv⟩, by omega, nofun⟩ ?_ ?_ h bi
    · intro x pl nm fl hd e0 e1 e2 e3 e4
      rw [e0, e4]
      exact await_run O W U P rid pub sec pl nm fl hp hl hk b e1 ⟨e2, e3⟩
    · intro p y x hd kt res to ks t nm fl ix pl a0 a1 a2 a3 e1 e2 a4 e3 e4
      rw [a0, a1, a2, a3, a4]
      exact judge_run O T W U P rid p y pub sec res to _ nm fl inp ix pl hp hl hk b e1 e2 (th hk) ⟨e3, e4⟩
  · have l := b.post.len
    have r := b.round
    have k : (U.par P.hd).k ≤ 15 := by rw [Pl.k_num]; (repeat' split) <;> decide
    have n : cs.length ≤ 26 := by
      cases c : P.hd.kind <;> simp only [c] at l
      · omega
      · omega
      · have := r.2.1 c; omega
    refine Step.step_core O T inp msg priv coins ⟨.inr rfl, a, hp, hl, hk, hu, h.2, nofun, by omega, fun _ cs' e => ?_⟩ ?_ ?_ h bi
    · obtain rfl : cs' = cs := Option.some.inj (e.symm.trans b.post.cs_eq)
      refine ⟨r.1, fun c => ⟨by simpa only [c] using l, Classical.byContradiction fun d => ?_, r.2.2⟩⟩
      have m := hp.adm.me
      by_cases q : (U.par P.hd).pk
      · exact b.keeps.1.2 ⟨q, d⟩
      · rw [Par.places, hp.adm.ok.N_nil (fun x => by rw [show (U.par P.hd).kind = P.hd.kind from rfl, c] at x; cases x) q, List.append_nil] at m
        exact d m
    · intro x pl nm fl hd e0 e1 e2 e3 e4
      rw [e0, e4]
      exact await_post O W U P rid pub sec pl nm fl hp hl hk b e1 ⟨e2, e3⟩
    · intro p y x hd kt res to ks t nm fl ix pl a0 a1 a2 a3 e1 e2 a4 e3 e4
      rw [a0, a1, a2, a3, a4]
      exact judge_post O T W U P rid p y pub sec res to _ nm fl inp ix pl hp hl hk b e1 e2 (th hk) ⟨e3, e4⟩
  · obtain ⟨-, cs, k, c1, c2, -⟩ := b.batch
    refine no (by omega) (Step.waits ?_)
    unfold stepPlan
    rw [hk.rid_eq.1, c1]
    simp only [kb]
    rw [if_neg (by omega), if_neg (by omega)]
  · exact no (by omega) (over_dead b ..)
theorem j_stepe.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec) (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_stepe.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have e : rd pub 0 = 0 := by
    rw [← getD_toList]
    cases c : pub.toList <;> rw [c] at h <;> exact h
  exact Step.refuses O pub sec inp msg priv coins (by omega) (idle_of hr.1 hr)
end Threshold.JPf
