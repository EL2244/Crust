import Model.SK.Fair4
namespace E2E.SK.F
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {U : Setup} {h : BH K} {s : RWorld K} {cap : Caps} {E : Env}

def on (md : Bool) (n : Nat) : Nat := if md then n else 0
def isFirst : RCmd K → Nat | .first .. => 1 | _ => 0
theorem fb_ro' (c : Call K) : FB cd U m md (fun _ _ => True) (getBig (.ro c)) h 0 0 (on md 1) :=
  ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, by cases md <;> exact Nat.le_refl _⟩,
   fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem at_phase {n t : Nat} {P : RProc K} {φ : RPhase}
    (e : ((s.procs[n]?).bind fun P => (P.phases[t]?).map (P, ·)) = some (P, φ)) : s.procs[n]? = some P ∧ P.phases[t]? = some φ := by
  obtain ⟨Q, a, b⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨ψ, c, d⟩ := Option.map_eq_some_iff.1 b
  cases d; exact ⟨a, c⟩
theorem phase_ne {t : Nat} {l : List RPhase} {φ} (h : l[t]? = some φ) : l.length ≠ 0 := by
  have := (List.getElem?_eq_some_iff.1 h).1; omega
theorem ok_step (np : Nat) (named : Bool) (w : WInv m U h s) (q : RCmd K) :
    OK cd U m md (rstep U cap E np named s q) h (255 * isFirst q) (256 * q.isMsg) (on md q.isRo + 32768 * q.isMsg) := by
  have gp : ∀ {n P}, s.procs[n]? = some P → PInv m U h P := fun e => w.procs _ (List.mem_of_getElem? e)
  have lv : ∀ {n P rid}, s.procs[n]? = some P → P.rid = some rid → Live m U h s P := fun e r => ⟨w, gp e, by rw [r]; rfl⟩
  have up : ∀ {T : RP K} {e c g x}, OK cd U m md T h e c g → e ≤ x ∧ c ≤ 256 ∧ g ≤ 32768 →
      OK cd U m md T h x (256 * 1) (on md 0 + 32768 * 1) := fun a z => a.mono fun _ => by omega
  cases q with
  | hash x => exact FB.mono (e := 0) (c := 0) (g := 0) ((fb_getY (q := .hash x) fun _ => trivial).map fun _ _ e _ => w.ext e) fun _ => by omega
  | ro x =>
    exact FB.mono ((fb_ro' x).map fun _ _ e _ => w.ext e) fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_add_right _ _⟩
  | ek p => exact up ((fb_getEk p).map fun _ _ e _ => w.ext e) (by omega)
  | setEk p e =>
    show WInv m U h (ite _ _ _)
    split
    · next c =>
      refine ⟨w.procs, w.disk, fun p' e' x => ?_⟩
      by_cases z : p' = p
      · exact Option.some.inj ((if_pos z).symm.trans x) ▸ c.1
      · exact w.eks p' e' ((if_neg z).symm.trans x)
    · exact w
  | okRun p a => exact w.keep rfl rfl rfl
  | approve p a => exact fb_ite (fun _ => w) fun _ => w.keep rfl rfl rfl
  | withdraw p a => exact w.keep rfl rfl rfl
  | task p hd name per seed =>
    refine fb_ite (fun _ => w) fun c => fb_ite (fun _ => FB.fail) fun _ => ?_
    have c := Classical.not_not.1 c
    refine fb_ite (fun _ => up (ok_hello w c.1 c.2.2.1) (by omega)) fun _ => ?_
    split
    · exact up (ok_hello (by exact w.keep rfl rfl rfl) c.1 (by exact c.2.2.1)) (by omega)
    · exact w
  | drop n =>
    simp only [rstep]; split
    · next P e => refine w.put ?_ rfl rfl rfl; exact (gp e).same same (.inl rfl)
    · exact w
  | copy n =>
    simp only [rstep]; split
    · next P e =>
      refine fb_ite (fun _ => FB.fail) fun _ => ⟨fun X x => ?_, w.disk, w.eks⟩
      rcases List.mem_append.1 x with y | y
      · exact w.procs X y
      · exact List.mem_singleton.1 y ▸ gp e
    · exact w
  | first n ns cts rc =>
    simp only [rstep]; split
    · next P e => exact fb_ite (fun _ => w) fun _ => up (ok_first w (gp e) (gp e).cts.1 (Nat.le_refl _)) ⟨Nat.le_refl _, by omega⟩
    · exact w
  | fin n =>
    simp only [rstep]; split
    · next P e =>
      split
      · next r _ => exact up (ok_fin (lv e r)) (by omega)
      · exact w
    · exact w
  | handed n tags =>
    simp only [rstep]; split
    · next P e => exact fb_ite (fun _ => w) fun _ => up (ok_handed w (gp e)) (by omega)
    · exact w
  | reply n x sum rc =>
    simp only [rstep]; split
    · next P e =>
      split
      · next r _ => exact up (ok_run (lv e r)) (by omega)
      · next r _ =>
        split
        · next k => exact up (ok_keygen (lv e r) k) (by omega)
        · exact up (ok_batch (lv e r)) (by omega)
        · exact up (ok_last (lv e r)) (by omega)
      · exact w
    · exact w
  | request n I M =>
    simp only [rstep]; split
    · next P e =>
      split
      · next r _ _ _ => exact up (ok_begin (lv e r)) (by omega)
      · exact w
    · exact w
  | phase n t x sum =>
    simp only [rstep]; split
    · next P e =>
      split
      · next r _ _ hφ => exact fb_ite (fun _ => w) fun _ => up (ok_online ⟨w, gp e, (gp e).cs (by rw [r]; rfl)⟩ hφ) (by omega)
      · exact w
    · exact w
  | free n t j x =>
    simp only [rstep]; split
    · next P φ e =>
      obtain ⟨e, hφ⟩ := at_phase e
      exact fb_ite (fun _ => w) fun _ => ok_free ⟨w, gp e, (gp e).psk.2.2 (phase_ne hφ)⟩
    · exact w
theorem WInv.wake (w : WInv m U h s) (q : RCmd K) : WInv m U h (s.wake q) := by
  cases q <;> exact w.keep rfl rfl rfl
theorem ok_ctrl (np : Nat) (named : Bool) (w : WInv m U h s) (q : RCmd K) :
    OK cd U m md (rctrl U cap E np named s q) h (255 * isFirst q) (256 * q.isMsg) (on md q.isRo + 32768 * q.isMsg) :=
  ok_step np named (w.wake q) q

attribute [local irreducible] rctrl in
theorem fb_via (np : Nat) (named : Bool) {α : Type} (T : Prog (RCmd K) (RAns K) α) {qR qM qF : Nat}
    (hb : ¬ m → Budget RCmd.isRo T qR ∧ Budget RCmd.isMsg T qM ∧ Budget isFirst T qF) (w : WInv m U h s) :
    FB cd U m md (fun _ _ => True) (T.via (rctrl U cap E np named) s) h (255 * qF) (256 * qM) (on md qR + 32768 * qM) := by
  induction T generalizing h s qR qM qF with
  | ret x => trivial
  | ask q k ih =>
    refine (ok_ctrl np named w q).bind (fun h' r _ w' => (ih r.1 (qR := qR - q.isRo) (qM := qM - q.isMsg) (qF := qF - isFirst q)
      (fun n => ⟨(hb n).1.2 _, (hb n).2.1.2 _, (hb n).2.2.2 _⟩) w').mono fun n => ?_) fun n => ?_
    all_goals (have := (hb n).1.1; have := (hb n).2.1.1; have := (hb n).2.2.1
               cases md <;> simp only [on, if_true, if_false, Bool.false_eq_true] <;> omega)
  | coin d k ih => exact fun b x => ih b (fun n => ⟨(hb n).1 b x, (hb n).2.1 b x, (hb n).2.2 b x⟩) w
theorem fb_onlyH {α : Type} {T : BP K α} (H : Budget BQ.isCall T 0) : FB cd U m md (fun _ _ => True) T h 0 0 0 := by
  induction T generalizing h with
  | ret x => trivial
  | ask q k ih =>
    have a := H.1
    cases q <;> first | (exact (Nat.not_succ_le_zero _ a).elim) | skip
    exact ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun x _ =>
      FB.mono (ih x (H.2 x)) fun _ => by omega⟩
  | coin d k ih => exact fun b x => ih b (H b x)
theorem fb_plain {np named} {α : Type} {T : Prog (RCmd K) (RAns K) α} {fin : α → RWorld K → BP K Bool}
    (hf : ∀ o s, Budget BQ.isCall (fin o s) 0) {qR qM qF : Nat}
    (hb : ¬ m → Budget RCmd.isRo T qR ∧ Budget RCmd.isMsg T qM ∧ Budget isFirst T qF) :
    FB cd U m md (fun _ _ => True) ((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2) [] (255 * qF) (256 * qM)
      (on md qR + 32768 * qM) :=
  (fb_via np named T hb ⟨fun _ x => (by cases x), fun _ _ x => (by cases x), fun _ _ x => (by cases x)⟩).bind
    fun _ _ _ _ => (fb_onlyH (hf _ _)).mono fun _ => by omega

theorem fair_plain (cd : Codec) (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (E : Env) {α : Type} (T : Prog (RCmd K) (RAns K) α)
    (fin : α → RWorld K → BP K Bool) (hf : ∀ o s, Budget BQ.isCall (fin o s) 0) :
    (∀ nk cm, (((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2).out (boxSys K cd nk cm)).Pr id ≤
      (((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2).out (fair cd (boxSys K cd nk cm))).Pr id) ∧
    ∀ qR qM qF, Budget RCmd.isRo T qR → Budget RCmd.isMsg T qM → Budget isFirst T qF →
      Budget BQ.isCheck ((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2) (256 * qM) ∧
      Budget BQ.isOwn ((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2) (2 ^ 15 * qM) ∧
      Budget BQ.isCall ((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2) (qR + 2 ^ 15 * qM) ∧
      Budget BQ.isDec ((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2) (255 * qF) :=
  ⟨fun _ cm => (fb_plain (m := True) (md := true) (qR := 0) (qM := 0) (qF := 0) hf fun n => absurd trivial n).out cm _,
   fun qR qM qF h1 h2 h3 =>
    have b := fun md => (fb_plain (cd := cd) (U := U) (cap := cap) (E := E) (np := np) (named := named) (m := False) (md := md) hf
      fun _ => ⟨h1, h2, h3⟩).budgets
    ⟨(b true).2.1, Budget.mono (b false).2.2 (by show 0 + _ ≤ _; omega), Budget.mono (b true).2.2 (by show qR + _ ≤ _; omega), (b true).1⟩⟩

end E2E.SK.F
