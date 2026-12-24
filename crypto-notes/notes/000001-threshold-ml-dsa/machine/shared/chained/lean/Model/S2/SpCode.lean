import Model.S2.SpCodeA
namespace E2E.S2.Sp
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MM Fields Classical Skel E2E.RO
open E2E.TR (GK SB Sh hid isVal kst AllQ)
variable {K : Kem1} [Tb K] {cd : Codec} {nk cm : Nat} {U : Setup} {cap : Caps} {E : Env} {np : Nat}

syntax "rlx" : tactic
macro_rules | `(tactic| rlx) => `(tactic| fail)
macro "oks" : tactic => `(tactic| first
  | with_reducible exact ok_keysUp .. | with_reducible exact ok_binds .. | with_reducible exact ok_radmits ..
  | with_reducible exact ok_checks .. | with_reducible exact ok_hashes .. | with_reducible exact ok_newSeed ..
  | with_reducible exact ok_innerWord .. | with_reducible exact ok_runChecks .. | (okq; done))
macro "rl" : tactic => `(tactic| repeat' (first
  | with_reducible exact Rel.ret rfl | with_reducible exact Rel.fail | with_reducible assumption
  | with_reducible refine Rel.bind ?_ fun _ => ?_
  | ((with_reducible refine Rel.get fun _ _ hp => ?_)
     try simp only [w_name, w_bytes, w_pend, w_readS, w_fetchK, w_kix, w_planS, w_planD, w_planB, w_withAlt, w_lastEnt, w_early,
       w_dueAt hp, w_newAlts hp])
  | with_reducible refine Rel.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  | ((with_reducible refine Rel.loc _ ?_); oks)
  | with_reducible exact Rel.gam _ | with_reducible exact Rel.learn _ _ | with_reducible exact Rel.look' _
  | with_reducible exact Rel.idl _ | with_reducible exact Rel.idlMsg _ _ | with_reducible exact Rel.patch _ _
  | with_reducible refine Rel.eachM (fun _ => ?_) _
  | rlx | dsimp only | (split <;> first | (rename_i hh; rw [hh]; try simp only [*]) | simp only [*] | skip)))

theorem r_readS (b : ISt K) (rid l) : Rel cd nk cm (TR.readS b rid l) (TS.readS b rid l) := by unfold TR.readS TS.readS; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_readS ..)
theorem r_fetchK (b : ISt K) (P rid) : Rel cd nk cm (TR.fetchK U b P rid) (TS.fetchK U b P rid) := r_readS ..
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_fetchK ..)
theorem r_asIs (σ : Sh K) {T : RP K} (h : AllQ OkQ T) : Rel cd nk cm (TR.asIs cd nk cm σ T) (TS.asIs cd nk cm σ T) :=
  (Rel.loc σ h).bind fun _ => .ret rfl
theorem r_sTags (P : RProc K) (th tl v) : Rel cd nk cm (TR.sTags U P th tl v) (TS.sTags U P th tl v) := by unfold TR.sTags TS.sTags; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_sTags ..)
theorem r_join (σ : Sh K) (P rid) : Rel cd nk cm (TR.join U cap σ P rid) (TS.join U cap σ P rid) := by unfold TR.join TS.join; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_join ..)
theorem r_teach (σ : Sh K) (v l) : Rel cd nk cm (TR.teach σ v l) (TS.teach σ v l) := by unfold TR.teach TS.teach; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_teach ..)
theorem r_burn1 (rid) (σ : Sh K) (j) : Rel cd nk cm (TR.burn1 U cap rid σ j) (TS.burn1 U cap rid σ j) := by unfold TR.burn1 TS.burn1; rl
theorem r_burnAll (rid) : ∀ (l) (σ : Sh K), Rel cd nk cm (TR.burnAll U cap rid l σ) (TS.burnAll U cap rid l σ)
  | [], _ => .ret rfl
  | j :: l, σ => (r_burn1 rid σ j).bind (r_burnAll rid l)
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_burnAll ..)
theorem r_burn (σ : Sh K) (rid hd) : Rel cd nk cm (TR.burn U cap σ rid hd) (TS.burn U cap σ rid hd) := by unfold TR.burn TS.burn; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_burn ..)
theorem r_byHand (P : RProc K) (rid) : Rel cd nk cm (TR.byHand U P rid) (TS.byHand U P rid) := by unfold TR.byHand TS.byHand; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_byHand ..)
theorem r_audit (σ : Sh K) (P rid m) : Rel cd nk cm (TR.audit U σ P rid m) (TS.audit U σ P rid m) :=
  .ite Iff.rfl (fun _ => .ret rfl) fun _ => r_teach ..
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_audit ..)
theorem r_pass (σ : Sh K) (ρ x) : Rel cd nk cm (TR.pass U cap σ ρ x) (TS.pass U cap σ ρ x) := by unfold TR.pass TS.pass; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_pass ..)
theorem r_advance (σ : Sh K) (n ρ) : Rel cd nk cm (TR.advance U cap σ n ρ) (TS.advance U cap σ n ρ) := by unfold TR.advance TS.advance; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_advance ..)
theorem r_grant (σ : Sh K) (hd k nm rid j m) : Rel cd nk cm (TR.grant cap σ hd k nm rid j m) (TS.grant cap σ hd k nm rid j m) := by
  unfold TR.grant TS.grant; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_grant ..)
theorem r_launch (σ : Sh K) (hd k nm κ) : Rel cd nk cm (TR.launch U cap σ hd k nm κ) (TS.launch U cap σ hd k nm κ) := by
  unfold TR.launch TS.launch; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_launch ..)
theorem r_phaseMsg (σ : Sh K) (i κ r x) : Rel cd nk cm (TR.phaseMsg σ i κ r x) (TS.phaseMsg σ i κ r x) := by
  unfold TR.phaseMsg TS.phaseMsg; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_phaseMsg ..)
theorem r_padvance (σ : Sh K) (n ρ) : Rel cd nk cm (TR.padvance U cap σ n ρ) (TS.padvance U cap σ n ρ) :=
  (r_launch ..).bind fun _ => (r_phaseMsg ..).bind fun _ => (r_sTags ..).bind fun _ => (Rel.patch ..).bind fun _ => Rel.ret (K := K) rfl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_padvance ..)
theorem r_before (σ : Sh K) (w n) : Rel cd nk cm (TR.before U cap σ w n) (TS.before U cap σ w n) := by
  rcases w with _ | _ | _ <;> simp only [TR.before, TS.before] <;> rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_before ..)
theorem r_sVtags (P : RProc K) (y w l) (σ : Sh K) :
    Rel cd nk cm (TR.sVtags cd U cap nk cm P y w l σ) (TS.sVtags cd U cap nk cm P y w l σ) := by
  induction l generalizing σ with
  | nil => exact .ret rfl
  | cons j l ih =>
    unfold TR.sVtags TS.sVtags
    refine Rel.get fun b p hp => ?_
    simp only [w_name, w_dueAt hp]
    refine Rel.bind ?_ fun σ => (Rel.loc _ (by okq)).bind fun _ => (ih σ).bind fun _ => .ret rfl
    generalize TR.dueAt b _ = d
    rcases d with _ | ⟨n, _ | _⟩
    · exact .ret rfl
    · exact r_before ..
    · exact .fail
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_sVtags ..)
theorem r_msg (σ : Sh K) (n ρ) :
    Rel cd nk cm (match look σ.msgs n with | some m => TR.M.ret (m, σ) | none => TR.advance U cap σ n ρ)
      (match look σ.msgs n with | some m => TS.M.ret (m, σ) | none => TS.advance U cap σ n ρ) := by
  cases look σ.msgs n
  · exact r_advance ..
  · exact Rel.ret (K := K) rfl
theorem r_sEmit (σ : Sh K) (h ρ ph hs) : Rel cd nk cm (TR.sEmit cd U cap nk cm σ h ρ ph hs) (TS.sEmit cd U cap nk cm σ h ρ ph hs) := by
  unfold TR.sEmit TS.sEmit
  refine (Rel.loc _ (ok_hashes ..)).bind fun _ => (r_sVtags ..).bind fun _ => (Rel.loc _ (by okq)).bind fun _ => .get fun b p _ => ?_
  refine Rel.bind (Rel.ite (by rw [w_bytes]; exact Iff.rfl) (fun _ => Rel.ret (K := K) rfl) fun _ => r_msg _ _ _) fun _ => ?_
  exact (Rel.loc _ (by okq)).bind fun _ => Rel.ret (K := K) rfl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_sEmit ..)
theorem r_sFin (σ : Sh K) (h P rid) : Rel cd nk cm (TR.sFin cd U cap nk cm σ h P rid) (TS.sFin cd U cap nk cm σ h P rid) := by
  unfold TR.sFin TS.sFin; rl
theorem r_sNo (σ : Sh K) (h P j) : Rel cd nk cm (TR.sNo σ h P j) (TS.sNo σ h P j) := by cases j <;> exact Rel.ret (K := K) rfl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_sNo ..)
theorem r_sOk (σ : Sh K) (h P v) {k k'} (hk : ∀ e, Rel cd nk cm (k e) (k' e)) : Rel cd nk cm (TR.sOk σ h P v k) (TS.sOk σ h P v k') := by
  cases v
  · exact r_sNo σ h P none
  · exact r_sNo σ h P (some _)
  · exact hk _
theorem r_sReceive (σ : Sh K) (h P x sum rc) {k k'} (hk : ∀ c t v, Rel cd nk cm (k c t v) (k' c t v)) :
    Rel cd nk cm (TR.sReceive cd U nk cm σ h P x sum rc k) (TS.sReceive cd U nk cm σ h P x sum rc k') := by
  unfold TR.sReceive TS.sReceive
  exact (Rel.loc _ (by okq)).bind fun _ => (Rel.loc _ (by okq)).bind fun _ => .ite Iff.rfl (fun _ => r_sNo ..) fun _ =>
    (Rel.loc _ (by okq)).bind fun _ => .get fun _ _ _ => hk ..
macro_rules | `(tactic| rlx) => `(tactic| with_reducible refine r_sReceive _ _ _ _ _ _ fun _ _ _ => ?_)
theorem r_sEcho (σ : Sh K) (h P th nm sent len x) {k k'} (hk : ∀ e p, Rel cd nk cm (k e p) (k' e p)) :
    Rel cd nk cm (TR.sEcho cd U nk cm σ h P th nm sent len x k) (TS.sEcho cd U nk cm σ h P th nm sent len x k') :=
  (Rel.loc _ (ok_checks ..)).bind fun _ => .ite Iff.rfl (fun _ => r_sNo ..) fun _ => r_sOk _ _ _ _ fun _ => hk ..
macro_rules | `(tactic| rlx) => `(tactic| with_reducible refine r_sEcho _ _ _ _ _ _ _ _ fun _ _ => ?_)
theorem r_sSpread (σ : Sh K) (h P th nm sent x) {k k'} (hk : ∀ e p, Rel cd nk cm (k e p) (k' e p)) :
    Rel cd nk cm (TR.sSpread cd U nk cm σ h P th nm sent x k) (TS.sSpread cd U nk cm σ h P th nm sent x k') :=
  (Rel.loc _ (ok_checks ..)).bind fun _ => .ite Iff.rfl (fun _ => r_sNo ..) fun _ => r_sOk _ _ _ _ fun _ => hk ..
macro_rules | `(tactic| rlx) => `(tactic| with_reducible refine r_sSpread _ _ _ _ _ _ _ fun _ _ => ?_)
theorem r_once (σ : Sh K) (rid i x) : Rel cd nk cm (TR.once σ rid i x) (TS.once σ rid i x) := by unfold TR.once TS.once; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_once ..)
theorem r_sWrite (σ : Sh K) (h P rid cs k x) :
    Rel cd nk cm (TR.sWrite cd U cap nk cm σ h P rid cs k x) (TS.sWrite cd U cap nk cm σ h P rid cs k x) :=
  (r_once ..).bind fun _ => r_sEmit ..
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_sWrite ..)
theorem r_sLast (σ : Sh K) (h P rid x sum rc) :
    Rel cd nk cm (TR.sLast cd U nk cm σ h P rid x sum rc) (TS.sLast cd U nk cm σ h P rid x sum rc) := by unfold TR.sLast TS.sLast; rl
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_sLast ..)
theorem r_sKeygen (σ : Sh K) (h P rid cs x sum rc) :
    Rel cd nk cm (TR.sKeygen cd U cap E nk cm σ h P rid cs x sum rc) (TS.sKeygen cd U cap E nk cm σ h P rid cs x sum rc) := by
  unfold TR.sKeygen TS.sKeygen; rl
theorem r_sBatch (σ : Sh K) (h P rid cs x sum rc) :
    Rel cd nk cm (TR.sBatch cd U cap nk cm σ h P rid cs x sum rc) (TS.sBatch cd U cap nk cm σ h P rid cs x sum rc) := by
  unfold TR.sBatch TS.sBatch; rl
theorem r_sRun (σ : Sh K) (h P rid x sum rc) :
    Rel cd nk cm (TR.sRun cd U cap nk cm σ h P rid x sum rc) (TS.sRun cd U cap nk cm σ h P rid x sum rc) := by
  unfold TR.sRun TS.sRun; rl
theorem r_sFirst (σ : Sh K) (h P ns cts rc) :
    Rel cd nk cm (TR.sFirst cd U cap nk cm σ h P ns cts rc) (TS.sFirst cd U cap nk cm σ h P ns cts rc) := by
  unfold TR.sFirst TS.sFirst; rl
theorem r_sBegin (σ : Sh K) (h P rid cs k nm I m) :
    Rel cd nk cm (TR.sBegin cd U cap nk cm σ h P rid cs k nm I m) (TS.sBegin cd U cap nk cm σ h P rid cs k nm I m) := by
  unfold TR.sBegin TS.sBegin
  refine (Rel.loc _ (ok_radmits ..)).bind fun _ => .ite Iff.rfl (fun _ => Rel.ret (K := K) rfl) fun _ => (Rel.loc _ (by okq)).bind fun _ =>
    (Rel.loc _ (by okq)).bind fun _ => (Rel.loc _ (by okq)).bind fun _ => (r_sVtags ..).bind fun _ =>
    (Rel.loc _ (by okq)).bind fun _ => .get fun b p _ => ?_
  refine Rel.bind (Rel.ite (by rw [w_bytes]; exact Iff.rfl) (fun _ => Rel.ret (K := K) rfl) fun _ => r_padvance _ _ _) fun _ => ?_
  exact (Rel.loc _ (by okq)).bind fun _ => Rel.ret (K := K) rfl
theorem r_seedsOf (P : RProc K) (κ th l) (σ : Sh K) : Rel cd nk cm (TR.seedsOf P κ th l σ) (TS.seedsOf P κ th l σ) := by
  induction l generalizing σ with
  | nil => exact Rel.ret (K := K) rfl
  | cons j l ih => exact (r_phaseMsg ..).bind fun _ => .get fun _ _ _ => ih _
macro_rules | `(tactic| rlx) => `(tactic| with_reducible exact r_seedsOf ..)
theorem r_sOnline (σ : Sh K) (h P cs k nm t φ x sum) :
    Rel cd nk cm (TR.sOnline cd U cap E nk cm σ h P cs k nm t φ x sum) (TS.sOnline cd U cap E nk cm σ h P cs k nm t φ x sum) := by
  unfold TR.sOnline TS.sOnline; rl
theorem r_sFree (σ : Sh K) (h P t φ j x) : Rel cd nk cm (TR.sFree σ h P t φ j x) (TS.sFree σ h P t φ j x) := by
  unfold TR.sFree TS.sFree
  refine .ite Iff.rfl (fun _ => Rel.ret (K := K) rfl) fun _ => .ite Iff.rfl (fun _ => Rel.ret (K := K) rfl) fun _ => (Rel.idl _).bind fun a => ?_
  cases a with
  | out o => cases o <;> first | exact Rel.ret (K := K) rfl | exact r_sNo ..
  | _ => exact r_sNo ..
macro_rules | `(tactic| rlx) => `(tactic| with_reducible first | exact r_sFin .. | exact r_sKeygen .. | exact r_sBatch .. | exact r_sRun .. | exact r_sFirst .. | exact r_sBegin .. | exact r_sOnline .. | exact r_sFree ..)

theorem r_step (named) (σ : Sh K) (q : RCmd K) :
    Rel cd nk cm (TR.sstep0 cd U cap E np nk cm named σ q) (TS.sstep0 cd U cap E np nk cm named σ q) := by
  cases q with
  | first h ns cts rc => simp only [TR.sstep0, TS.sstep0]; rl
  | fin h => simp only [TR.sstep0, TS.sstep0]; rl
  | reply h x sum rc => simp only [TR.sstep0, TS.sstep0]; rl
  | request h I m => simp only [TR.sstep0, TS.sstep0]; rl
  | phase h t x sum => simp only [TR.sstep0, TS.sstep0]; rl
  | free h t j x =>
    simp only [TR.sstep0, TS.sstep0]
    cases (σ.w.procs[h]?).bind fun P => (P.phases[t]?).map (P, ·) with
    | none => exact Rel.ret (K := K) rfl
    | some y => exact .ite Iff.rfl (fun _ => Rel.ret (K := K) rfl) fun _ => r_sFree ..
  | task p hd name per seed =>
    refine r_asIs σ ?_
    simp only [rstep]
    repeat' (first | exact ok_rhello .. | exact trivial | exact AllQ.fail | split)
  | handed h tags =>
    refine r_asIs σ ?_
    simp only [rstep]
    repeat' (first | exact ok_rhanded .. | exact trivial | split)
  | _ => refine r_asIs σ ?_; simp only [rstep]; okq

theorem code (K : Kem1) : StmtCode K := fun _ _ _ _ _ _ _ named _ q A B x y w => (r_step named _ q).out A B x y w

end E2E.S2.Sp
