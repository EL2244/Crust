import Model.AR.EnD
namespace E2E.AR
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG
attribute [local irreducible] unifT
namespace En
variable {K : Kem1}

theorem step_bud (a b : Nat) (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (σ : Sh K) (q : RCmd K)
    (hs : Ok σ) : Gd a b (sstep0 cd U cap E np nk cm named σ q) (a * q.isHash + (a * 512 + b * 2 ^ 18) * q.isMsg) := by
  have easy : ∀ (q : RCmd K) (n : Nat), BI hcL (fun r => WIL r.2.procs) (rstep U cap E np named σ.w q) n →
      Gd a b (asIs cd nk cm σ (rstep U cap E np named σ.w q)) (a * n) := fun _ _ h => (mb_loc h).last fun _ hr => .ret ⟨hr, hs.2⟩
  have h1 := hs.1
  cases q with
  | hash x =>
    refine MBL.mono (easy (.hash x) 1 ⟨Nat.le_refl _, fun r => ?_⟩) (by simp [RCmd.isHash])
    cases r <;> first | exact h1 | exact fun e => e.elim
  | ro c => exact MBL.mono (easy (.ro c) 0 (NHL.map (nhL_getBig rfl) fun _ => h1)) (Nat.zero_le _)
  | ek p => exact MBL.mono (easy (.ek p) 0 (NHL.map (nhL_getEk _) fun _ => h1)) (Nat.zero_le _)
  | setEk p e =>
    refine MBL.mono (easy (.setEk p e) 0 ?_) (Nat.zero_le _)
    show WIL (RWorld.procs (if _ then _ else _)); split <;> exact h1
  | okRun p x => exact MBL.mono (easy (.okRun p x) 0 h1) (Nat.zero_le _)
  | approve p x => exact MBL.mono (easy (.approve p x) 0 (bi_ite (fun _ => h1) fun _ => h1)) (Nat.zero_le _)
  | withdraw p x => exact MBL.mono (easy (.withdraw p x) 0 h1) (Nat.zero_le _)
  | task p hd name per seed => exact MBL.mono (easy (.task p hd name per seed) 0 (nhL_task U cap E np named h1 ..)) (Nat.zero_le _)
  | drop h =>
    refine MBL.mono (easy (.drop h) 0 ?_) (Nat.zero_le _)
    simp only [rstep]; split
    · have hP := h1.get ‹_›
      exact h1.set h hP
    · exact h1
  | copy h =>
    refine MBL.mono (easy (.copy h) 0 ?_) (Nat.zero_le _)
    simp only [rstep]; split
    · exact bi_ite (fun _ => bi_fail _) fun _ => h1.snoc (h1.get ‹_›)
    · exact h1
  | handed h tags =>
    refine MBL.mono (easy (.handed h tags) 0 ?_) (Nat.zero_le _)
    simp only [rstep]; split
    · have hP := h1.get ‹_›
      exact bi_ite (fun _ => h1) fun _ => bi_ite (fun _ => h1) fun _ =>
        NHL.bind' (nhL_each (fun _ => nhL_getBit rfl) _) fun _ => h1.set h hP
    · exact h1
  | first h ns cts rc =>
    simp only [sstep0]; split
    · exact .ite (fun _ => .ret hs) fun _ => (g_first hs (h1.get ‹_›)).mono (by simp [RCmd.isMsg]; omega)
    · exact .ret hs
  | fin h =>
    simp only [sstep0]; split
    · have hP := h1.get ‹_›
      split
      · exact (g_fin hs hP).mono (by simp [RCmd.isMsg]; omega)
      · exact .ret hs
    · exact .ret hs
  | reply h x sum rc =>
    have le : b * 1029 ≤ a * (RCmd.reply (K := K) h x sum rc).isHash + (a * 512 + b * 2 ^ 18) * (RCmd.reply (K := K) h x sum rc).isMsg := by
      simp [RCmd.isMsg]; omega
    simp only [sstep0]; split
    · have hP := h1.get ‹_›
      split
      · exact (g_run hs hP).mono le
      · split
        · exact (g_keygen hs hP).mono le
        · exact (g_batch hs hP).mono le
        · exact (g_last hs hP).mono le
      · exact .ret hs
    · exact .ret hs
  | request h ms I m =>
    simp only [sstep0]; split
    · have hP := h1.get ‹_›
      split
      · exact (g_begin hs hP).mono (by simp [RCmd.isMsg]; omega)
      · exact .ret hs
    · exact .ret hs
  | «unseal» h t tags => exact g_phase hs fun _ _ _ _ _ hP _ => (g_unseal hs hP).mono (by simp [RCmd.isMsg]; omega)
  | phase h t x sum lk =>
    exact g_phase hs fun _ _ _ _ _ hP hφ => .ite (fun _ => (g_one hs hP hφ).mono (by simp [RCmd.isMsg]; omega)) fun _ =>
      .ite (fun _ => (g_two hs hP hφ).mono (by simp [RCmd.isMsg]; omega)) fun _ => .ret hs
  | check h t j ys => exact g_phase hs fun _ _ _ _ _ _ _ => (g_check hs).mono (by simp [RCmd.isMsg]; omega)
  | free h t g bit x => exact g_phase hs fun _ _ _ _ _ hP hφ => (g_free hs hP hφ).mono (by simp [RCmd.isMsg]; omega)
  | hear p name y =>
    have : Gd a b (sHear cd U nk cm σ p name y) 0 := by
      unfold sHear
      exact ⟨fun x => (MBL.then (P' := fun r : RAns K × Sh K => Ok r.2) (mb_loc0 (nhL_hear x.2.L U σ.w p name y)) fun _ => MBL.ret hs).out x⟩
    exact this.mono (Nat.zero_le _)

theorem implS_bud (a b : Nat) (g : Table (GK K) Big × List (GK K)) (q : SQ K) : BI (ccL a b) (fun _ => True) (implS g q) (cq a b q) := by
  cases q with
  | gam k => exact fun _ _ => trivial
  | free k => trivial
  | learn k v => trivial
  | idl pl c => exact fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩

end En
end E2E.AR
