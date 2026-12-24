import Gyre.Async.Witness.Control.BaseStage

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def ownLackB (τ : St) : Bool :=
  τ.procs.any fun x => (x.mem.any fun y => match y with
    | .used _ st .. => decide (st.needs = some .msg)
    | _ => false) && x.mem.all fun y => match y with
    | .ok (.msg ..) => false
    | _ => true

theorem unechoed_keygen : keygenRun (Faults.only .holdUnechoed) = true := by decide +kernel

theorem unechoed_reshare : reshareRun (Faults.only .holdUnechoed) false = true := by decide +kernel

theorem unechoed_sign : signRun (Faults.only .holdUnechoed) false (some 99) [4]
    [fun _ => ([7, 8].map fun a => .approve a (.msg (keyOf false) 5)) ++ echoes s4 (.msg 1) (.msg s4 1 5) [7, 8] ++
        [.read 6 0 (.msg s4 1 5), sendAs s4 3 4 6 (.echo (.msg s4 1 5))],
      fun _ => holds s4 (.msg 1) [6] ++ [ar 6 (.showPts s4 (.w 0))]] ownLackB = true := by
  decide +kernel

theorem ownApproval_needs_ownEcho : one3.Fails (Faults.only .holdUnechoed) State.OwnApproval :=
  fails_of_sign unechoed_keygen unechoed_reshare unechoed_sign fun σ τ _ h hI hO => by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at h
    obtain ⟨y, hy, h1⟩ := List.any_eq_true.1 h.1
    split at h1
    · obtain ⟨hne, hm⟩ := (hO x (mem_graft hI hx hy) _ _ _ _ hy).2 (of_decide_eq_true h1)
      obtain ⟨m, hmem⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨key, -, hok⟩ := hm m hmem
      simpa using List.all_eq_true.1 h.2 _ hok
    · cases h1

def signBlankSid : Sd := ⟨⟨0, .sign, Committee.empty, 7, 1, [some 3, some 4, some 5]⟩, blank2.chain⟩

theorem blank_keygen : keygenRun (Faults.only .signBlank) = true := by decide +kernel

theorem blank_joins : playOn one3 (Faults.only .signBlank) 3 (showsOf blank2 0) NoMsg
    [fun _ => restart 3 blank2 ++ joins signBlankSid [3]] (joinedB · signBlankSid) = true := by
  decide +kernel

theorem joinedOk_needs_key : one3.Fails (Faults.only .signBlank) one3.JoinedOk :=
  fails_of_stage (par_good _) (par_preFree _) (keygenStage blank_keygen) blank_joins fun σ τ _ h hI hJ => by
    obtain ⟨j, sh, hj⟩ := joinedB_sound h
    exact absurd ((hJ signBlankSid ⟨j, sh, had_graft_right hI hj⟩).2.2.2.2 rfl) (by decide +kernel)

instance (s : Sd) (i : ℕ) (prev : List Shape) (x : Val → Z) : Decidable (one3.Claims s i prev x) := by
  unfold Ctx.Claims
  infer_instance

def falseClaimB (τ : St) : Bool :=
  anyB τ fun y => match y with
    | .echoed (.deal s b sts) => (Ctx.counted Faults.none s b sts).any fun d =>
        !decide (one3.Claims s d.1 d.2.prev (one3.truePt s 0 d.1 d.2))
    | _ => false

theorem anySid_keygen : keygenRun (Faults.only .stmtAnySid) = true := by decide +kernel

theorem anySid_echoes : playOn one3 (Faults.only .stmtAnySid) 3 (showsOf blank2 0) NoMsg
    ([fun _ => restart 3 blank2 ++ joins (reshare 1) [3, 4, 5] ++ joins (reshare 2) [3]] ++
      stated (fun _ => reshare 1) [3, 4, 5] ++
      [fun τ => echoes (reshare 2) (.deal 1) (.deal (reshare 2) 1 (saidBy τ (reshare 1) [3, 4, 5])) [3]]) falseClaimB = true := by
  decide +kernel

theorem oneFamily_needs_sid : one3.Fails (Faults.only .stmtAnySid) (one3.OneFamily Faults.none) :=
  fails_of_stage (par_good _) (par_preFree _) (keygenStage anySid_keygen) anySid_echoes fun σ τ _ h hI hO => by
    obtain ⟨y, hy, h⟩ := anyB_sound h
    split at h
    · obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
      simp [(hO _ _ _ (had_graft_right hI hy) d hd).1] at h
    · cases h

end ControlBase

end Gyre.Async
