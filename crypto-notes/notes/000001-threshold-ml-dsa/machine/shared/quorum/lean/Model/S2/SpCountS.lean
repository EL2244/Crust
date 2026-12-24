import Model.S2.SpCountS2
namespace E2E.S2.Sp.Sz
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG E2E.TS
open E2E.TR (GK SB Sh Rec PRec Sl toG)
open E2E.TR.En (places_le)
attribute [local irreducible] unifT
variable {K : Kem1} {cd : Codec} {U : Setup} {cap : Caps} {E : Env} {np nk cm : Nat}

section
variable {σ : Sh K} (hs : Ok σ) {h : Nat} {P : RProc K} (hP : PI P)
include hs hP
theorem g_keygen {rid cs x sum rc} : Gd (sKeygen cd U cap E nk cm σ h P rid cs x sum rc) (6 + (512 + (172 + 2 ^ 33))) :=
  have em : ∀ {ρ : Rec K} {ph} {n : Nat}, PI ρ.P → ρ.tl.length ≤ 256 → 2 ^ 33 ≤ n → Gd (sEmit cd U cap nk cm σ h ρ ph []) n :=
    fun q t e => (g_emit hs q t (Nat.zero_le _)).mono e
  .ite (fun _ => (g_last hs hP).mono (by omega)) fun _ => g_receive hs hP fun _ _ _ =>
    .ite (fun _ => .ite (fun _ => g_no hs hP ..) fun _ => em hP (toG_le U hP _) (by omega)) fun _ =>
    .ite (fun _ => g_echo hs hP fun _ _ => MB.seq (2 ^ 33) (mb_loc (c_eachLe (n := 1) (b := 86)
        (fun _ => c_getBig (n := 1) (by exact le1)) (by rw [List.length_range]; exact Nat.le_refl _))) (by omega) fun _ _ =>
        em hP (toG_le U hP _) (Nat.le_refl _)) fun _ =>
      .ite (fun _ => g_spread hs hP fun _ _ => em hP (toG_le U hP _) (by omega)) fun _ =>
        g_echo hs hP fun _ _ => .ite (fun _ => g_no hs hP ..) fun _ => (g_write hs (by exact hP)).mono (by omega)
theorem g_batch {rid cs x sum rc} : Gd (sBatch cd U cap nk cm σ h P rid cs x sum rc) (6 + (512 + 2 ^ 33)) :=
  .ite (fun _ => .ret hs) fun _ => g_receive hs hP fun _ _ _ =>
    .ite (fun _ => g_spread hs hP fun _ _ => g_emit hs (by exact hP) (toG_le U hP _) (Nat.zero_le _)) fun _ => g_echo hs hP fun _ _ =>
      MB.seq 0 (mb_once hs) (by omega) fun _ hr => .ret ⟨hr.1.set h hP, hr.2⟩
theorem g_run {rid x sum rc} : Gd (sRun cd U cap nk cm σ h P rid x sum rc) (6 + (516 + 2 ^ 33)) :=
  .ite (fun _ => .ret hs) fun _ => g_receive hs hP fun _ _ _ => .ite (fun _ => g_no hs hP ..) fun _ =>
    MB.seq (514 + 2 ^ 33) (mb_loc (c_newSeed ..)) (by omega) fun _ _ => MB.seq (512 + 2 ^ 33) (mb_loc (c_innerWord ..)) (by omega) fun _ _ =>
      (mb_loc (c_runChecks _ (places_le U hP.1) ..)).bind fun _ _ => by
      dsimp only; split
      · exact .ret ⟨hs.1.set h hP, hs.2⟩
      · exact .ret ⟨hs.1.set h hP, hs.2⟩
      · refine .ite (fun _ => .get fun _ => g_emit (by exact hs) (by exact hP) ?_ (audited_le U hP _ _)) fun _ => ?_
        · show (List.map _ _).length ≤ _
          rw [List.length_map]
          exact Nat.le_trans (SK.F.newTags_spec _ _ _ _ _).1 (places_le U hP.1)
        split
        · exact .ite (fun _ => .fail) fun _ => g_emit (by exact hs) (by exact hP) (Nat.zero_le _) (Nat.zero_le _)
        · exact .ite (fun _ => .fail) fun _ => g_emit (by exact hs) (by exact hP) (toG_le U hP _) (Nat.zero_le _)
        · exact g_write hs (by exact hP)
        · exact .fail
theorem g_first {ns cts rc} : Gd (sFirst cd U cap nk cm σ h P ns cts rc) (2 ^ 16) := by
  unfold sFirst
  refine MB.seq (768 + 2 ^ 15) (mb_loc (c_keysUp U cap σ.w hP ns cts rc)) (by omega) fun u hu => ?_
  split
  · exact g_no hs hP ..
  · next rid th pk rk =>
    have a : rk.length ≤ 256 := hu _ rfl
    refine (mb_loc (c_binds U hP rid th a)).bind fun bd hb => .get fun _ => ?_
    have q : PI { P with pk := pk, rk := rk, seeds := bd.1, rid := some rid, rc := rc, th := th, round := 2 } :=
      ⟨hP.1, hP.2.1, hP.2.2.1, a, hb⟩
    exact (mb_fetchK _ q _).last fun _ _ => mb_idlMsg.then fun _ =>
      .ret ⟨hs.1.set h q, hs.2.1, fun Q hQ => (List.mem_cons.1 hQ).elim (fun e => e ▸ q) (hs.2.2.1 Q), hs.2.2.2⟩
omit hs hP in
theorem mb_ptags (P : RProc K) (y : Y) (o : Bool) (l : List Id) (σ : Sh K) (hs : Ok σ) :
    MB (fun r => Ok r.2) (pVtags cd U cap nk cm P y o l σ) (2 ^ 24 * l.length) := by
  induction l generalizing σ with
  | nil => exact .ret hs
  | cons j l ih =>
    refine .get fun s => MB.seq (P := Ok) (n := 2 ^ 23) (2 + 2 ^ 24 * l.length) ?_ (by rw [List.length_cons]; omega) fun σ' h' =>
      (mb_loc (c_getBig (n := 1) (by exact le1))).bind fun _ _ => (ih σ' h').last fun _ hr => .ret hr
    split
    · exact .ret hs
    · exact mb_before hs ..
    · exact .fail
omit hP in
theorem g_seal {ρ : PRec K} (hρ : PI ρ.P) {th G Q} (g : G.length ≤ 256) (hQ : ∀ sk, PI (Q sk)) :
    Gd (sSeal cd U cap nk cm σ h ρ th G Q) (2 ^ 32 + 1000) := by
  have hl := mates_le U hρ.1 ρ.P.i
  unfold sSeal
  refine MB.seq 1000 (mb_ptags ρ.P _ true _ _ hs) (by omega) fun r hr =>
    MB.seq 300 (mb_loc (c_getH (n := 257) (by simp only [BQ.isCall, List.length_map]; omega))) (by omega) fun sk _ => .get fun s => ?_
  have hw : ∀ n : KN K, Ok (TR.pregSh r.2 n ρ) := fun n => by
    unfold TR.pregSh; split
    · exact hr
    · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun e he => (List.mem_cons.1 he).elim (fun q => q ▸ hρ) (hr.2.2.2.2 e)⟩
  refine MB.seq (P := fun u : Inner × Sh K => Ok u.2) (n := 256) 4 ?_ (by omega) fun u hu =>
    (mb_loc (c_getBytes (n := 2) (by simp only [BQ.isCall, List.length_nil]; omega))).last fun _ _ => .ret ⟨hu.1.set h (hQ sk), hu.2⟩
  exact .ite (fun _ => .ret (hw _)) fun _ => mb_padvance (hw _) _ hρ
theorem g_begin {rid cs k ms I m} : Gd (sBegin cd U cap nk cm σ h P rid cs k ms I m) (2 ^ 33) :=
  .ite (fun _ => .ret hs) fun _ => (mb_loc (c_liftB _)).then fun _ => MB.seq (2 ^ 32 + 1002) (mb_loc (c_hashP _)) (by omega) fun _ _ =>
    MB.seq (2 ^ 32 + 1000) (mb_loc (c_hashP _)) (by omega) fun _ _ => g_seal (by exact hs) hP (bound_le U hP.1 ..) fun _ => hP
theorem g_unseal {φ tags} : Gd (sUnseal cd U cap nk cm σ P φ tags) (2 ^ 33) :=
  have := bound_le U hP.1 P.i φ.ms
  .ite (fun _ => .ret hs) fun _ => MB.seq (2 ^ 32) (mb_loc (c_eachLe (n := 1) (fun _ => c_getBit (n := 1) (by exact le1)) (mates_le U hP.1 _)))
    (by omega) fun _ _ => .ite (fun _ => .ret hs) fun _ => MB.seq 0 (mb_ptags P _ false _ _ hs) (by omega) fun _ hr => .ret hr
omit hs hP in
theorem mb_seeds (κ) : ∀ (l) (σ : Sh K), Ok σ → MB Ok (seedsOf κ l σ) 0
  | [], _, h => .ret h
  | _ :: l, _, h => (mb_speak h).last fun _ hu => mb_seeds κ l _ hu
omit hs hP in
theorem mb_shut {rid i I} (y) : MB tt (sShut σ rid i I y) 0 := mb_idlMsg.then fun _ => .ret trivial
theorem g_one {rid cs k t x sum} {φ : RPhase} : Gd (sOne cd U E nk cm σ h P rid cs k t φ x sum) (2 + (512 + (2 + 256))) := by
  unfold sOne
  refine (mb_loc (c_getBit (n := 1) (by exact le1))).bind fun _ _ => .ite (fun _ => .ret hs) fun _ =>
    (mb_loc (c_checks _ _ _ _ _ _ (S_le U hP.1))).bind fun _ _ => MB.seq (2 + 256) (mb_speak hs) (by omega) fun _ hu =>
    .ite (fun _ => .ret hu) fun _ => MB.seq (2 + 256) (mb_seeds _ _ _ hu) (by omega) fun τ hτ => (mb_loc (c_liftB _)).then fun o => ?_
  cases o with
  | none => exact .ret hτ
  | some L =>
    exact (mb_loc (c_hashP _)).bind fun _ _ => MB.seq 256 (mb_speak hτ) (by omega) fun _ hv =>
      (mb_sTags _ _ _ (toG_le U hP _)).last fun _ _ => .ret ⟨hv.1.set h hP, hv.2⟩
theorem g_two {rid cs t x lk} {φ : RPhase} : Gd (sTwo cd U nk cm σ h P rid cs t φ x lk) 512 := by
  unfold sTwo
  refine MB.seq 0 (mb_loc (c_checks _ _ _ _ _ _ (S_le U hP.1))) (by omega) fun _ _ => .ite (fun _ => .ret hs) fun _ => ?_
  refine MB.last (mb_speak hs) fun _ hv => ?_
  refine MB.then (mb_each0 (fun y => ?_) _) fun _ => .ret ⟨hv.1.set h hP, hv.2⟩
  exact MB.then (mb_shut y) fun _ => .ret trivial
theorem g_check {rid j ys} {φ : RPhase} : Gd (sCheck U σ P rid φ j ys) 256 :=
  .ite (fun _ => .ret hs) fun _ => MB.seq 256 (mb_speak hs) (by omega) fun _ hv => .get fun _ =>
    (mb_each1 (fun _ => .ite (fun _ => .ret trivial) fun _ => (mb_gam _).last fun _ _ => .ret trivial)
      (by rw [List.length_zipIdx]; exact mates_le U hP.1 _)).last fun _ _ => .ret hv
theorem g_free {rid t g bit x} {φ : RPhase} : Gd (sFree σ h P rid t φ g bit x) 0 :=
  .ite (fun _ => .ret ⟨hs.1.set h hP, hs.2⟩) fun _ => .ite (fun _ => .ret hs) fun _ => (mb_speak hs).last fun _ hv =>
    .ite (fun _ => g_no hv hP ..) fun _ => (mb_each0 mb_shut _).then fun _ => .ret ⟨hv.1.set h hP, hv.2⟩
omit hP in
theorem g_phase {t f n} (hf : ∀ P rid cs k φ, PI P → Gd (f P rid cs k φ) n) : Gd (sPhase σ h t f) n := by
  unfold sPhase; split
  · have hP := hs.1.get ‹_›
    split
    · exact .ite (fun _ => .ret hs) fun _ => hf _ _ _ _ _ hP
    · exact .ret hs
  · exact .ret hs
end

theorem le_msg {q : RCmd K} {n : Nat} (e : q.isMsg = 1) (h : n ≤ 2 ^ 34) : n ≤ 2 * q.isRo + 2 ^ 34 * q.isMsg := by
  rw [e]; omega
theorem step_size (named : Bool) (σ : Sh K) (q : RCmd K) (hs : Ok σ) :
    Gd (sstep0 cd U cap E np nk cm named σ q) (2 * q.isRo + 2 ^ 34 * q.isMsg) := by
  have easy : ∀ (q : RCmd K) (n : Nat), C (fun r => WI r.2.procs) (rstep U cap E np named σ.w q) n →
      Gd (asIs cd nk cm σ (rstep U cap E np named σ.w q)) (2 * n) := fun _ _ h => (mb_loc h).last fun _ hr => .ret ⟨hr, hs.2⟩
  have h1 := hs.1
  cases q with
  | hash x =>
    refine MB.mono (easy (.hash x) 0 ⟨Nat.le_refl _, fun r => ?_⟩) (Nat.zero_le _)
    cases r <;> first | exact h1 | exact fun e => e.elim
  | ro c => exact MB.mono (easy (.ro c) 1 (cmap (c_getBig (n := 1) (by exact le1)) fun _ _ => h1)) (Nat.le_add_right _ _)
  | ek p => exact MB.mono (easy (.ek p) 1 (cmap (c_getEk _) fun _ _ => h1)) (le_msg rfl (by omega))
  | setEk p e =>
    refine MB.mono (easy (.setEk p e) 0 ?_) (Nat.zero_le _)
    show WI (RWorld.procs (if _ then _ else _)); split <;> exact h1
  | okRun p x => exact MB.mono (easy (.okRun p x) 0 h1) (Nat.zero_le _)
  | approve p x => exact MB.mono (easy (.approve p x) 0 (bi_ite (fun _ => h1) fun _ => h1)) (Nat.zero_le _)
  | withdraw p x => exact MB.mono (easy (.withdraw p x) 0 h1) (Nat.zero_le _)
  | task p hd name per seed =>
    exact MB.mono (easy (.task p hd name per seed) 261 (c_task U cap E np named h1 ..)) (le_msg rfl (by omega))
  | drop h =>
    refine MB.mono (easy (.drop h) 0 ?_) (Nat.zero_le _)
    simp only [rstep]; split
    · have hP := h1.get ‹_›
      exact h1.set h hP
    · exact h1
  | copy h =>
    refine MB.mono (easy (.copy h) 0 ?_) (Nat.zero_le _)
    simp only [rstep]; split
    · exact bi_ite (fun _ => bi_fail _) fun _ => h1.snoc (h1.get ‹_›)
    · exact h1
  | handed h tags =>
    refine MB.mono (easy (.handed h tags) 256 ?_) (le_msg rfl (by omega))
    simp only [rstep]; split
    · have hP := h1.get ‹_›
      exact bi_ite (fun _ => h1) fun _ => bi_ite (fun _ => h1) fun _ =>
        seq 0 (c_eachLe (n := 1) (fun _ => c_getBit (n := 1) (by exact le1)) (peers_le U hP.1 _ _)) (by omega) fun _ _ => h1.set h hP
    · exact h1
  | first h ns cts rc =>
    simp only [sstep0]; split
    · exact .ite (fun _ => .ret hs) fun _ => (g_first hs (h1.get ‹_›)).mono (le_msg rfl (by omega))
    · exact .ret hs
  | fin h =>
    simp only [sstep0]; split
    · have hP := h1.get ‹_›
      split
      · exact (g_fin hs hP).mono (le_msg rfl (by omega))
      · exact .ret hs
    · exact .ret hs
  | reply h x sum rc =>
    simp only [sstep0]; split
    · have hP := h1.get ‹_›
      split
      · exact (g_run hs hP).mono (le_msg rfl (by omega))
      · split
        · exact (g_keygen hs hP).mono (le_msg rfl (by omega))
        · exact (g_batch hs hP).mono (le_msg rfl (by omega))
        · exact (g_last hs hP).mono (le_msg rfl (by omega))
      · exact .ret hs
    · exact .ret hs
  | request h ms I m =>
    simp only [sstep0]; split
    · have hP := h1.get ‹_›
      split
      · exact (g_begin hs hP).mono (le_msg rfl (by omega))
      · exact .ret hs
    · exact .ret hs
  | «unseal» h t tags => exact g_phase hs fun _ _ _ _ _ hP => (g_unseal hs hP).mono (le_msg rfl (by omega))
  | phase h t x sum lk =>
    exact g_phase hs fun _ _ _ _ _ hP => .ite (fun _ => (g_one hs hP).mono (le_msg rfl (by omega))) fun _ =>
      .ite (fun _ => (g_two hs hP).mono (le_msg rfl (by omega))) fun _ => .ret hs
  | check h t j ys => exact g_phase hs fun _ _ _ _ _ hP => (g_check hs hP).mono (le_msg rfl (by omega))
  | free h t g bit x => exact g_phase hs fun _ _ _ _ _ hP => (g_free hs hP).mono (Nat.zero_le _)
  | hear p name x =>
    refine MB.mono (n := 800) ?_ (le_msg rfl (by omega))
    simp only [sstep0, sHear]
    refine MB.get fun b => MB.seq 0 (mb_loc (c_hear b U σ.w p name x)) (by omega) fun _ _ => ?_
    exact .ret hs
end E2E.S2.Sp.Sz

namespace E2E.S2.Sp
open E2E.RO
theorem size (K : Kem1) : StmtSize K (2 ^ 34) :=
  ⟨Sz.Ok, ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => nomatch h⟩,
    fun _ _ _ _ _ _ _ named _ q x hs => (Sz.step_size named _ q (by cases q <;> exact hs)).out x⟩

end E2E.S2.Sp
