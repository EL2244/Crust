import Model.TR.EnC
namespace E2E.TR.En
set_option linter.unusedSectionVars false
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG
attribute [local irreducible] unifT
variable {K : Kem1} [Tb K] {a b : Nat} {cd : Codec} {U : Setup} {cap : Caps} {E : Env} {np nk cm : Nat}

def Ok (σ : Sh K) : Prop :=
  WIL σ.w.procs ∧ (∀ e ∈ σ.frecs, e.2.2.S.length ≤ 128) ∧ ∀ e ∈ σ.precs, e.2.P.hd.S.length ≤ 128
abbrev Gd (a b : Nat) (T : SP K) (n : Nat) : Prop := MBL a b (fun r => Ok r.2) T n
theorem mb_sTags (P : RProc K) (th tl v) : MBL a b ttL (sTags U P th tl v) 0 :=
  .get fun _ => (mb_each0 mb_gam _).then fun _ => .ret trivial
theorem mb_readS (s : ISt K) (rid calls) : MBL a b ttL (readS s rid calls) 0 := by
  unfold readS
  refine MBL.then (mb_each0 (fun e => mb_look _) _) fun _ => MBL.then (mb_each0 (fun e => mb_look _) _) fun _ => .ret trivial
theorem mb_fetchK (s : ISt K) (P rid) : MBL a b ttL (fetchK U s P rid) 0 := mb_readS ..
theorem mb_teach (σ : Sh K) (v l) : MBL a b ttL (teach σ v l) 0 :=
  (mb_each0 (fun e => by split; exact mb_learn ..; exact .fail) _).then fun _ => .ret trivial
variable {σ : Sh K} (hs : Ok σ) {h : Nat} {P : RProc K} (hP : PIL P)
include hs
theorem mb_join (P : RProc K) (rid : Y) : MBL a b Ok (join U cap σ P rid) (b * 3) :=
  .ite (fun _ => .ret hs) fun _ => .get fun _ => MBL.seq (P := ttL) (n := b) (b + b) (.ite (fun _ => .ret trivial) fun _ => mb_idl rfl)
    (by omega) fun _ _ => (mb_idl (n := b) rfl).bind fun _ _ => by
      split
      · exact (mb_fetchK ..).then fun _ => (mb_idl rfl).last fun _ _ => .ret hs
      · exact .fail
theorem mb_burn1 (rid : Y) (j : Id) : MBL a b Ok (burn1 U cap rid σ j) (b * 4) := by
  unfold burn1; split
  · exact .fail
  · refine MBL.seq b (mb_join hs ..) (by omega) fun τ hτ => (mb_idl rfl).last fun _ _ => ?_
    split
    · exact .get fun _ => (mb_teach ..).then fun _ => .ret hτ
    · exact .fail
omit hs in
theorem mb_burnAll (rid : Y) : ∀ (l : List Id) (σ : Sh K), Ok σ → MBL a b Ok (burnAll U cap rid l σ) (b * 4 * l.length)
  | [], _, hs => .ret hs
  | j :: l, _, hs => MBL.seq (b * 4 * l.length) (mb_burn1 hs rid j) (by rw [List.length_cons, Nat.mul_succ (b * 4)]; omega) (mb_burnAll rid l)
theorem mb_burn (rid : Y) {hd : Head} (hl : hd.S.length ≤ 128) : MBL a b Ok (burn U cap σ rid hd) (b * 1024) :=
  .ite (fun _ => .ret hs) fun _ => .ite (fun _ => .fail) fun _ => MBL.seq 0 (mb_burnAll rid _ σ hs) (by
    have e : ((U.par hd).hon (U.par hd).places).length ≤ 256 := Nat.le_trans (List.length_filter_le ..) (places_le U hl)
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_trans (Nat.mul_le_mul_left (b * 4) e) (Nat.le_of_eq (Nat.mul_assoc b 4 256)))) fun _ hr => .ret hr
theorem mb_advance (n : KN K) (ρ : Rec K) : MBL a b (fun r => Ok r.2) (advance U cap σ n ρ) (b * 4) := by
  unfold advance
  refine MBL.last (P := fun u : Msg × Sh K => Ok u.2) ?_ fun _ hu => (mb_sTags ..).then fun _ => MBL.then ⟨fun _ => trivial⟩ fun _ => .ret hu
  split
  · exact .ret hs
  · refine .ite (fun _ => .fail) fun _ => .ite (fun _ => .ite (fun _ => .fail) fun _ => MBL.then ?_ fun _ => .ret hs) fun _ => ?_
    · exact .get fun _ => (mb_readS ..).then fun _ => (mb_each0 (fun _ => mb_look _) _).then fun _ => .ret trivial
    · exact MBL.seq b (mb_join (by exact hs) ..) (by omega) fun τ hτ => .get fun _ => (mb_idlMsg rfl).last fun _ _ =>
        MBL.then (.ite (fun _ => .ret trivial) fun _ => mb_teach ..) fun _ => .ret hτ
theorem mb_launch {hd : Head} (hl : hd.S.length ≤ 128) {k nm κ} : MBL a b Ok (launch U cap σ hd k nm κ) (b * 256) :=
  .ite (fun _ => .ret hs) fun _ => .ite (fun _ => .fail) fun _ => MBL.last (MBL.mono (mb_eachM (n := b + b) (fun j =>
    MBL.bind (P := ttL) (by unfold grant; dsimp only; split <;> exact mb_idl rfl) fun _ _ => mb_idl rfl) _)
      (by have := Nat.mul_le_mul_left (b + b) (hon_le U hl); omega)) fun _ _ => .ret hs
theorem mb_phaseMsg {i κ r x} : MBL a b (fun u => Ok u.2) (phaseMsg σ i κ r x) b := by
  unfold phaseMsg; split
  · exact .ret hs
  · exact (mb_idlMsg rfl).last fun _ _ => .ret hs
theorem mb_padvance (n : KN K) {ρ : PRec K} (hl : ρ.P.hd.S.length ≤ 128) : MBL a b (fun r => Ok r.2) (padvance U cap σ n ρ) (b * 257) :=
  MBL.seq b (mb_launch hs hl) (by omega) fun _ hτ => (mb_phaseMsg hτ).last fun _ hu => (mb_sTags ..).then fun _ =>
    MBL.then ⟨fun _ => trivial⟩ fun _ => .ret hu
omit hs in
theorem look_memL {γ : Type} {n : KN K} {e : γ} : ∀ l : List (KN K × γ), look l n = some e → (n, e) ∈ l := fun l q => by
  induction l with
  | nil => cases q
  | cons u l ih =>
    obtain ⟨u1, u2⟩ := u; simp only [look] at q; split at q
    · rename_i g; cases q; rw [g]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q)
def cost : Wt → Nat | some true => 1024 | some false => 4 | none => 257
theorem mb_before (w : Wt) (n : KN K) : MBL a b Ok (before U cap σ w n) (b * cost w) := by
  unfold before
  match w with
  | some false =>
    dsimp only; split
    · exact (mb_advance hs ..).last fun _ hr => .ret hr
    · exact .fail
  | some true =>
    dsimp only; split
    · rename_i e he; exact mb_burn hs _ (hs.2.1 _ (look_memL _ he))
    · exact .fail
  | none =>
    dsimp only; split
    · rename_i e he; exact (mb_padvance hs _ (hs.2.2 _ (look_memL _ he))).last fun _ hr => .ret hr
    · exact .fail
omit hs in
theorem mb_vtags (P : RProc K) (y : Y) (w : Wt) (l : List Id) (σ : Sh K) (hs : Ok σ) :
    MBL a b (fun r => Ok r.2) (sVtags cd U cap nk cm P y w l σ) (b * cost w * l.length) := by
  induction l generalizing σ with
  | nil => exact .ret hs
  | cons j l ih =>
    refine .get fun s => MBL.seq (P := Ok) (n := b * cost w) (b * cost w * l.length) ?_
      (by rw [List.length_cons, Nat.mul_succ]; omega) fun σ' h' =>
      (mb_loc0 (nhL_getBig rfl)).then fun _ => (ih σ' h').last fun _ hr => .ret hr
    split
    · exact .ret hs
    · exact mb_before hs ..
    · exact .fail
theorem g_emit {ρ : Rec K} {ph : Msg} {l} (hρ : PIL ρ.P) : Gd a b (sEmit cd U cap nk cm σ h ρ ph l) (b * 1028) := by
  have hl : (peers U ρ.P.hd ρ.P.i (ρ.P.round + 1)).length ≤ 256 := by
    have := places_le U hρ.1
    refine Nat.le_trans (List.length_filter_le ..) ?_
    have sp : (U.par ρ.P.hd).places.length = (U.par ρ.P.hd).S.length + (U.par ρ.P.hd).N.length := List.length_append
    unfold listed
    repeat' split
    all_goals omega
  unfold sEmit
  refine (mb_loc0 (nhL_hashes ..)).then fun _ => MBL.seq (b * 4) (mb_vtags ρ.P _ false _ σ hs)
    (by have := Nat.mul_le_mul_left (b * 4) hl; show b * 4 * _ + _ ≤ _; omega) fun r hr =>
    (mb_loc0 (nhL_getH rfl)).then fun sk => .get fun s => ?_
  have hw : ∀ (p : Prop) [Decidable p] (l), Ok (if p then r.2 else { r.2 with recs := l }) := fun p _ l => by split <;> exact hr
  refine MBL.last (P := fun u : Inner × Sh K => Ok u.2) ?_ fun u hu =>
    (mb_loc0 (nhL_getBytes rfl)).then fun _ => .ret ⟨hu.1.set h hρ, hu.2⟩
  refine .ite (fun _ => .ret (hw _ _)) fun _ => ?_
  split
  · exact .ret (hw _ _)
  · exact mb_advance (hw _ _) ..
theorem mb_once {rid i x} : MBL a b Ok (once σ rid i x) b := .ite (fun _ => .ret hs) fun _ => (mb_idl rfl).last fun _ _ => .ret hs
include hP
theorem g_fin {rid} : Gd a b (sFin cd U cap nk cm σ h P rid) (b * 2 ^ 18) := by
  unfold sFin
  refine .ite (fun _ => .ret hs) fun c => ?_
  have hl : ((U.par P.hd).places.filter (· ≠ P.i)).length ≤ 128 := by
    refine Nat.le_trans (List.length_filter_le ..) ?_
    rw [places_batch U (Classical.not_not.1 c).1]; exact hP.1
  refine (mb_loc0 (nhL_hashes ..)).then fun _ => MBL.seq (b * 1024) (mb_vtags P _ true _ σ hs)
    (by have := Nat.mul_le_mul_left (b * 1024) hl; show b * 1024 * _ + _ ≤ _; omega) fun r hr =>
    (mb_loc0 (nhL_getH rfl)).then fun sk => .get fun s => ?_
  have hw : Ok { r.2 with frecs := (s.name sk, rid, P.hd) :: r.2.frecs } :=
    ⟨hr.1, fun e he => (List.mem_cons.1 he).elim (fun q => q ▸ hP.1) (hr.2.1 e), hr.2.2⟩
  exact MBL.last (P := Ok) (.ite (fun _ => .ret hw) fun _ => mb_burn hw _ hP.1) fun u hu =>
    (mb_loc0 (nhL_getBytes rfl)).then fun _ => .ret ⟨hu.1.set h hP, hu.2⟩
theorem g_no (j : Option Id) (n : Nat) : Gd a b (sNo σ h P j) n := .ret ⟨hs.1.set h hP, hs.2⟩
theorem g_ok {v} {k : (Id → Vec) → SP K} {n : Nat} (hk : ∀ e, Gd a b (k e) n) : Gd a b (sOk σ h P v k) n := by
  cases v
  · exact g_no hs hP none n
  · exact g_no hs hP (some _) n
  · exact hk _
theorem g_receive {x sum rc} {k : Common → Y → Vec → SP K} {n : Nat} (hk : ∀ c t v, Gd a b (k c t v) n) :
    Gd a b (sReceive cd U nk cm σ h P x sum rc k) n := by
  unfold sReceive
  refine MBL.then (mb_loc0 (nhL_getBig rfl)) fun _ => MBL.then (mb_loc0 (bi_ite (fun _ => trivial) fun _ => nhL_getBit rfl)) fun _ =>
    .ite (fun _ => g_no hs hP ..) fun _ => ?_
  exact MBL.then (mb_loc0 (nhL_hashP _)) fun _ => .get fun _ => hk ..
theorem g_echo {th nm sent len x} {k : (Id → Vec) → Priv → SP K} {n : Nat} (hk : ∀ v p, Gd a b (k v p) n) :
    Gd a b (sEcho cd U nk cm σ h P th nm sent len x k) n :=
  (mb_loc0 (nhL_checks ..)).then fun _ => .ite (fun _ => g_no hs hP ..) fun _ => g_ok hs hP fun _ => hk ..
theorem g_spread {th nm sent x} {k : (Id → Vec) → Priv → SP K} {n : Nat} (hk : ∀ v p, Gd a b (k v p) n) :
    Gd a b (sSpread cd U nk cm σ h P th nm sent x k) n :=
  (mb_loc0 (nhL_checks ..)).then fun _ => .ite (fun _ => g_no hs hP ..) fun _ => g_ok hs hP fun _ => hk ..
theorem g_write {rid cs k x} : Gd a b (sWrite cd U cap nk cm σ h P rid cs k x) (b * 1029) :=
  MBL.seq (b * 1028) (mb_once hs) (by omega) fun _ hr => g_emit (by exact hr) (by exact hP)
theorem g_last {rid x sum rc} : Gd a b (sLast cd U nk cm σ h P rid x sum rc) (b * 1029) :=
  g_receive hs hP fun _ _ _ => g_echo hs hP fun _ _ => by
    split
    · exact MBL.seq (P := Ok) (n := b) 0 (.ite (fun _ => .ret hs) fun _ => (mb_idl rfl).last fun _ _ => .ret hs) (by omega)
        fun _ hr => .ret ⟨hr.1.set h hP, hr.2⟩
    · exact .fail
theorem g_keygen {rid cs x sum rc} : Gd a b (sKeygen cd U cap E nk cm σ h P rid cs x sum rc) (b * 1029) :=
  have em : ∀ {ρ : Rec K} {ph l}, PIL ρ.P → Gd a b (sEmit cd U cap nk cm σ h ρ ph l) (b * 1029) := fun q => (g_emit hs q).mono (by omega)
  .ite (fun _ => g_last hs hP) fun _ => g_receive hs hP fun _ _ _ => .ite (fun _ => .ite (fun _ => g_no hs hP ..) fun _ => em hP) fun _ =>
    .ite (fun _ => g_echo hs hP fun _ _ => (mb_loc0 (nhL_each (fun _ => nhL_getBig rfl) _)).then fun _ => em hP) fun _ =>
      .ite (fun _ => g_spread hs hP fun _ _ => em hP) fun _ =>
        g_echo hs hP fun _ _ => .ite (fun _ => g_no hs hP ..) fun _ => g_write hs (by exact hP)
theorem g_batch {rid cs x sum rc} : Gd a b (sBatch cd U cap nk cm σ h P rid cs x sum rc) (b * 1029) :=
  .ite (fun _ => .ret hs) fun _ => g_receive hs hP fun _ _ _ =>
    .ite (fun _ => g_spread hs hP fun _ _ => (g_emit hs (by exact hP)).mono (by omega)) fun _ => g_echo hs hP fun _ _ =>
      MBL.seq 0 (mb_once hs) (by omega) fun _ hr => .ret ⟨hr.1.set h ⟨hP.1, fun _ q => nomatch q⟩, hr.2⟩
theorem g_run {rid x sum rc} : Gd a b (sRun cd U cap nk cm σ h P rid x sum rc) (b * 1029) :=
  .ite (fun _ => .ret hs) fun _ => g_receive hs hP fun _ _ _ => .ite (fun _ => g_no hs hP ..) fun _ =>
    (mb_loc0 (nhL_newSeed ..)).then fun _ => (mb_loc0 (nhL_innerWord ..)).then fun _ => (mb_loc0 (nhL_runChecks ..)).then fun _ => by
      dsimp only; split
      · exact .ret ⟨hs.1.set h hP, hs.2⟩
      · exact .ret ⟨hs.1.set h hP, hs.2⟩
      · refine .ite (fun _ => .get fun _ => (g_emit (by exact hs) (by exact hP)).mono (by omega)) fun _ => ?_
        split
        · exact .ite (fun _ => .fail) fun _ => (g_emit (by exact hs) (by exact hP)).mono (by omega)
        · exact .ite (fun _ => .fail) fun _ => (g_emit (by exact hs) (by exact hP)).mono (by omega)
        · exact g_write hs (by exact hP)
        · exact .fail
theorem g_first {ns cts rc} : Gd a b (sFirst cd U cap nk cm σ h P ns cts rc) b := by
  unfold sFirst
  refine MBL.then (mb_loc0 (nhL_keysUp ..)) fun u => ?_
  split
  · exact g_no hs hP ..
  · exact (mb_loc0 (nhL_binds ..)).then fun _ => .get fun _ => (mb_fetchK ..).then fun _ => (mb_idlMsg rfl).last fun _ _ =>
      .ret ⟨hs.1.set h hP, hs.2⟩
theorem g_begin {rid cs k nm I m} : Gd a b (sBegin cd U cap nk cm σ h P rid cs k nm I m) (a * 2 + b * 2 ^ 17) := by
  have hl : ((P.at U).G.filter (· ≠ P.i)).length ≤ 256 := by
    have := places_le U hP.1
    have sp : (U.par P.hd).places.length = (U.par P.hd).S.length + (U.par P.hd).N.length := List.length_append
    refine Nat.le_trans (List.length_filter_le ..) ?_
    unfold RProc.at; dsimp only; split <;> omega
  unfold sBegin
  refine (mb_loc0 (nhL_radmits ..)).then fun _ => .ite (fun _ => .ret hs) fun c => (mb_loc (liftB_budL (muProg_bud ..))).bind fun o _ =>
    (mb_loc0 (nhL_hashP _)).then fun _ => (mb_loc0 (nhL_hashP _)).then fun _ => MBL.seq (b * 257)
      (mb_vtags P _ none _ _ ⟨hs.1.set h (by exact hP), hs.2⟩)
      (by have := Nat.mul_le_mul_left (b * 257) hl; show b * 257 * _ + _ ≤ _; omega) fun r hr =>
    (mb_loc0 (nhL_getH rfl)).then fun sk => .get fun s => ?_
  have hw : ∀ (p : Prop) [Decidable p] (n κ th), Ok (if p then r.2 else { r.2 with precs := (n, ⟨P, κ, k, nm, th⟩) :: r.2.precs }) :=
    fun p _ n κ th => by
      split
      · exact hr
      · exact ⟨hr.1, hr.2.1, fun e he => (List.mem_cons.1 he).elim (fun q => q ▸ hP.1) (hr.2.2 e)⟩
  refine MBL.last (P := fun u : Inner × Sh K => Ok u.2) (.ite (fun _ => .ret (hw ..)) fun _ => mb_padvance (hw ..) _ hP.1) fun u hu =>
    (mb_loc0 (nhL_getBytes rfl)).then fun _ => .ret ⟨hu.1.set h ⟨hP.1, fun φ hφ => ?_⟩, hu.2⟩
  rcases List.mem_append.1 hφ with e | e
  · exact hP.2 φ e
  · rw [List.mem_singleton.1 e]; exact Nat.le_succ_of_le (Classical.not_not.1 c).2.2.2.1.2.2.1
omit hs hP in
theorem mb_seeds {κ th} : ∀ (l : List Id) (σ : Sh K), Ok σ → MBL a b Ok (seedsOf P κ th l σ) (b * l.length)
  | [], _, hs => .ret hs
  | _ :: l, _, hs => MBL.seq (b * l.length) (mb_phaseMsg hs) (by rw [List.length_cons, Nat.mul_succ]; omega) fun _ hu =>
      .get fun _ => mb_seeds l _ (by exact hu)
theorem g_online {cs k nm t x sum} {φ : RPhase} (hφ : φ.I.length ≤ 5) :
    Gd a b (sOnline cd U cap E nk cm σ h P cs k nm t φ x sum) (a * 132 + b * 385) := by
  have put : ∀ (τ : Sh K) (ψ : RPhase), Ok τ → ψ.I.length ≤ 5 → WIL (τ.w.procs.set h { P with phases := P.phases.set t ψ }) :=
    fun τ ψ hτ e => hτ.1.set h (hP.set t e)
  unfold sOnline
  refine .ite (fun _ => .ret hs) fun _ => (mb_loc0 (nhL_radmits ..)).then fun o => ?_
  refine .ite (fun _ => .ret ⟨put σ _ hs (by exact hφ), hs.2⟩) fun _ => .ite (fun _ => ?_) fun _ => g_echo hs hP fun _ _ => ?_
  · refine (mb_loc0 (nhL_getBit rfl)).then fun _ => .ite (fun _ => g_no hs hP ..) fun _ =>
      MBL.seq (a * 132 + b * 129) (mb_launch hs hP.1) (by omega) fun τ₀ h₀ => MBL.seq (a * 132 + b) (mb_seeds _ τ₀ h₀)
        (by have := Nat.mul_le_mul_left b (hon_le U hP.1); omega) fun τ hτ => g_echo hτ hP fun _ _ =>
        (mb_loc (liftB_budL (picksL_bud _ _ _ _ _ _ _ hφ))).bind fun L _ => ?_
    split
    · exact .ret ⟨put τ _ hτ (by exact hφ), hτ.2⟩
    · exact (mb_phaseMsg hτ).last fun u hu => (mb_loc0 (nhL_hashP _)).then fun _ => (mb_sTags ..).then fun _ =>
        .ret ⟨put u.2 _ hu (by exact hφ), hu.2⟩
  · exact MBL.seq 0 (mb_phaseMsg hs) (by omega) fun u hu => .ret ⟨put u.2 _ hu (by exact hφ), hu.2⟩
theorem g_free {t j x} {φ : RPhase} (hφ : φ.I.length ≤ 5) : Gd a b (sFree σ h P t φ j x) b := by
  have pp := hP.set t (ψ := { φ with over := true }) hφ
  unfold sFree
  refine .ite (fun _ => .ret ⟨hs.1.set h pp, hs.2⟩) fun _ => .ite (fun _ => .ret hs) fun _ => (mb_idl rfl).last fun _ _ => ?_
  split
  · exact .ret ⟨hs.1.set h (by exact pp), hs.2⟩
  · exact g_no hs hP ..

end E2E.TR.En
