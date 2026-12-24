import Model.PH.PtWalkA
/-! The commands that make no such call. -/
namespace E2E.SK.Hc
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K}

theorem nt_hear {p name x} : NT (rhear U s p name x) := by
  unfold rhear rhearBy
  split
  · refine nt_ite ?_ trivial
    have pr : ∀ k st, NT (printed (K := K) k st) := fun _ _ => (nt_runHash ..).map _
    unfold hearOn
    dsimp only
    split
    · exact (nt_each (fun _ => (nt_runHash ..).map _) _).bind fun _ => (nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_notes ..).map _
    · exact nt_ite trivial ((nt_ticketed ..).bind fun _ => nt_ite trivial ((nt_agrees ..).bind fun _ => nt_ite trivial ((pr ..).bind fun _ =>
        nt_ite trivial ((nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_notes ..).map _))))
    · exact nt_ite trivial ((nt_hashP _).bind fun _ => (nt_getBit rfl).bind fun _ => nt_ite trivial ((nt_notes ..).map _))
    · exact nt_ite trivial ((nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_vouched ..).bind fun _ => nt_ite trivial
        ((pr ..).bind fun _ => nt_ite trivial ((nt_agrees ..).bind fun _ => nt_ite trivial ⟨rfl, fun a => by cases a <;> trivial⟩)))
    · exact nt_ite trivial ((nt_hashP _).bind fun _ => (nt_vouched ..).map _)
  · trivial
def hashes : RCmd K → Bool | .hash _ => true | .request .. => true | .phase .. => true | .free .. => true | _ => false
theorem nt_step (np : Nat) (named : Bool) (q : RCmd K) (hq : hashes q = false) : NT (rstep U cap E np named s q) := by
  cases q with
  | ro x => exact (nt_getBig rfl).map _
  | ek p => exact (nt_getEk _).map _
  | setEk p e => trivial
  | okRun p a => trivial
  | approve p a => exact nt_ite trivial trivial
  | withdraw p a => trivial
  | task p hd name per seed =>
    refine nt_ite trivial (nt_ite nt_fail (nt_ite nt_hello ?_))
    split
    · exact nt_hello
    · trivial
  | drop n => simp only [rstep]; split <;> trivial
  | copy n =>
    simp only [rstep]; split
    · exact nt_ite nt_fail trivial
    · trivial
  | first n ns cts rc =>
    simp only [rstep]; split
    · exact nt_ite trivial nt_first
    · trivial
  | fin n =>
    simp only [rstep]; split
    · split
      · exact nt_ite trivial ((nt_hashes ..).bind fun _ => (nt_wrap ..).map _)
      · trivial
    · trivial
  | handed n tags =>
    simp only [rstep]; split
    · exact nt_ite trivial (nt_ite trivial ((nt_each (fun _ => nt_getBit rfl) _).bind fun _ => trivial))
    · trivial
  | reply n x sum rc =>
    simp only [rstep]; split
    · split
      · exact nt_run
      · split
        · exact nt_keygen
        · exact nt_batch
        · exact nt_last
      · trivial
    · trivial
  | check n t j ys => exact nt_inPhase fun _ _ _ _ _ => nt_check
  | hear p name x => exact nt_hear.map _
  | hash x => cases hq
  | request n ms I M => cases hq
  | phase n t x sum lk => cases hq
  | free n t g bit x => cases hq
  | _ => exact nt_inPhase fun _ _ _ _ _ => nt_opening

end E2E.SK.Hc
