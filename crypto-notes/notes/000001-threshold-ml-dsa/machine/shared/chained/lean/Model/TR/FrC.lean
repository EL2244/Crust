import Model.TR.FrB
namespace E2E.TR.Fr
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist Prog
attribute [local irreducible] unifT

def isAct : VQ → Nat | .join .. => 1 | .reply .. => 1 | .fin .. => 1 | .peek .. => 1 | _ => 0
abbrev VS := VSt × Table Bytes Y × List LSt
abbrev LS := Table Bytes Y × List LSt
noncomputable def lst (cap : Caps) (d : Dist Om) : Step LS LQ LA := (low (engC d) cap.run).step
theorem liftL_ind (cap : Caps) (d d' : Dist Om) {α : Type} (T : Prog Bytes Y α) (s : LS) (g : α × LS → Rat) :
    ((liftL T).run (lst cap d) s).E g = ((liftL T).run (lst cap d') s).E g := by
  induction T generalizing s with
  | ret x => rfl
  | ask x k ih =>
    simp only [liftL, run, E_bind]
    show (lst cap d s (.inl x)).E _ = (lst cap d s (.inl x)).E _
    refine E_congr _ fun r => ?_
    obtain ⟨a, t⟩ := r
    cases a with
    | inl y => exact ih y t
    | inr o => simp
  | coin e k ih => simp only [liftL, run, E_bind]; exact E_congr _ fun b => ih b s
theorem vst_E (E : Env) (cap : Caps) (d : Dist Om) (s : VS) (q : VQ) (g : VA × VS → Rat) :
    (vst E cap d s q).E g = ((vault E s.1 q).run (lst cap d) s.2).E fun r => g (r.1.1, (r.1.2, r.2)) := by
  show (Prog.wrap (vault E) (lst cap d) s q).E g = _
  unfold Prog.wrap; rw [E_map]
noncomputable def est (d : Dist Om) : Step LSt EngQ RunOut := (engC d).step
theorem lst_eng (cap : Caps) (d : Dist Om) (s : LS) (n : Nat) (q : EngQ) (g : LA × LS → Rat) :
    (lst cap d s (.inr (n, q))).E g = match s.2[n]? with
      | none => 0
      | some u => (est d u q).E fun r => g (.inr r.1, (s.1, s.2.set n r.2)) := by
  have e : (lst cap d s (.inr (n, q))).E g = (vecStep (est d) s.2 (n, q)).E fun r => g (.inr r.1, (s.1, r.2)) :=
    (E_map _ _ _).trans (E_map (fun r : RunOut × List LSt => ((.inr r.1 : LA), r.2)) (vecStep (est d) s.2 (n, q)) _)
  rw [e]; unfold vecStep
  cases s.2[n]? with
  | none => simp
  | some u => simp only [E_map]
theorem eng_init (d d' : Dist Om) (u : LSt) (R : Par) : est d u (.init R) = est d' u (.init R) := by
  match u with | none => rfl | some (_, _, _, _) => rfl
theorem eng_act (d : Dist Om) (u : LSt) (x : RunIn) (g : RunOut × LSt → Rat) :
    (est d u (.act x)).E g = d.E fun c => (est (.pure c) u (.act x)).E g := by
  match u with
  | none => show (Dist.zero).E g = d.E fun _ => (Dist.zero).E g; simp [E_zero]
  | some (R, ω, p, t) =>
    have e : ∀ d : Dist Om, est d (some (R, ω, p, t)) (.act x) = d.map fun c =>
      ((R.step (p.merge ω c) t x).1, some (R, p.merge ω c, p.need R t x, (R.step (p.merge ω c) t x).2)) := fun _ => rfl
    simp only [e, E_map, E_pure]
theorem callRun_init (cap : Caps) (d d' : Dist Om) (v : VSt) (n : Nat) (i : Id) (R : Par) (s : LS) (g) :
    ((callRun v n i (.init R)).run (lst cap d) s).E g = ((callRun v n i (.init R)).run (lst cap d') s).E g := by
  simp only [callRun, run, E_bind, lst_eng]
  cases s.2[n]? with
  | none => rfl
  | some u =>
    simp only [eng_init d d']
    refine E_congr _ fun r => ?_
    cases r.1 <;> simp [run]
theorem callRun_act (cap : Caps) (d : Dist Om) (v : VSt) (n : Nat) (i : Id) (x : RunIn) (s : LS) (g) :
    ((callRun v n i (.act x)).run (lst cap d) s).E g = d.E fun c => ((callRun v n i (.act x)).run (lst cap (.pure c)) s).E g := by
  simp only [callRun, run, E_bind, lst_eng]
  cases s.2[n]? with
  | none => simp [E_zero]
  | some u =>
    simp only []
    rw [eng_act]
    refine E_congr _ fun c => E_congr _ fun r => ?_
    cases r.1 <;> simp [run]
variable (E : Env) (cap : Caps)
theorem vst_zero (d d' : Dist Om) (s : VS) {q : VQ} (h : isAct q = 0) (g) : (vst E cap d s q).E g = (vst E cap d' s q).E g := by
  rw [vst_E, vst_E]
  cases q with
  | hash x => simp only [vault, E_run_map]; exact liftL_ind ..
  | new R => exact callRun_init ..
  | join => cases h
  | reply => cases h
  | fin => cases h
  | peek => cases h
  | form => rfl
  | encResp => simp only [vault, E_run_map]; exact liftL_ind ..
  | store => rfl
  | forge => simp only [vault, E_run_map]; exact liftL_ind ..
  | guess => rfl
theorem vst_one (d : Dist Om) (s : VS) {q : VQ} (h : isAct q ≠ 0) (g) :
    (vst E cap d s q).E g = d.E fun c => (vst E cap (.pure c) s q).E g := by
  simp only [vst_E]
  cases q with
  | join => exact callRun_act ..
  | reply => exact callRun_act ..
  | fin => exact callRun_act ..
  | peek => exact callRun_act ..
  | _ => exact absurd rfl h
theorem run_zero (d d' : Dist Om) {α : Type} (T : Prog VQ VA α) (h : Budget isAct T 0) (s : VS) (g) :
    (T.run (vst E cap d) s).E g = (T.run (vst E cap d') s).E g := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih =>
    simp only [run, E_bind]
    rw [vst_zero E cap d d' s (Nat.le_zero.1 h.1)]
    exact E_congr _ fun r => ih r.1 ((h.2 r.1).mono (by omega)) r.2
  | coin e k ih => simp only [run, E_bind]; exact E_congr_supp fun b hb => ih b (h b hb) s
theorem run_one (d : Dist Om) (hd : d.mass = 1) {α : Type} (T : Prog VQ VA α) (h : Budget isAct T 1) (s : VS) (g) :
    (T.run (vst E cap d) s).E g = d.E fun c => (T.run (vst E cap (.pure c)) s).E g := by
  induction T generalizing s with
  | ret x => simp only [run]; rw [PF.E_one hd]
  | ask q k ih =>
    simp only [run, E_bind]
    by_cases c : isAct q = 0
    · rw [E_congr _ fun r : VA × VS => ih r.1 ((h.2 r.1).mono (by omega)) r.2, E_comm]
      exact E_congr _ fun a => vst_zero E cap _ _ s c _
    · rw [vst_one E cap d s c]
      exact E_congr _ fun a => E_congr _ fun r => run_zero E cap _ _ _ ((h.2 r.1).mono (by omega)) _ _
  | coin e k ih =>
    simp only [run, E_bind]
    rw [E_congr_supp fun b hb => ih b (h b hb) s, E_comm]

abbrev A0 {α : Type} (T : Prog VQ VA α) : Prop := Budget isAct T 0
theorem a_fail {α : Type} (n : Nat) : Budget isAct (Prog.fail : Prog VQ VA α) n := fun b _ => b.elim
theorem a_ite {α : Type} {p : Prop} [Decidable p] {a b : Prog VQ VA α} {n : Nat} (ha : Budget isAct a n) (hb : Budget isAct b n) :
    Budget isAct (if p then a else b) n := by split <;> assumption
theorem a_bind {α β : Type} {T : Prog VQ VA α} {f : α → Prog VQ VA β} (h : A0 T) (hf : ∀ a, A0 (f a)) : A0 (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => (ih a ((h.2 a).mono (by omega))).mono (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem a_lift {α : Type} (T : Prog Bytes Y α) : A0 (liftV T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => simp only [liftV]; exact ⟨Nat.le_refl 0, fun a => by cases a <;> first | exact ih _ | exact a_fail _⟩
  | coin d k ih => exact fun b _ => ih b
theorem a_form {α : Type} {n : Nat} {i : Id} {w : What} {k : Vec → Prog VQ VA α} (h : ∀ v, A0 (k v)) : A0 (askVec (.form n i w) k) :=
  ⟨Nat.le_refl 0, fun a => by cases a <;> first | exact h _ | exact a_fail _⟩
theorem a_out {α : Type} {q : VQ} (hq : isAct q = 1) {k : RunOut → Prog VQ VA α} (h : ∀ v, A0 (k v)) : Budget isAct (askOut q k) 1 :=
  ⟨Nat.le_of_eq hq, fun a => by rw [hq]; cases a <;> first | exact h _ | exact a_fail _⟩
variable (U : Setup) (s : World) (h : Nat) (P : Proc) (n : Nat) (ns : Id → Nat) (cs : List Common)
theorem a_onOk {v : Verdict} {k : (Id → Vec) → CP} (hk : ∀ e, A0 (k e)) : A0 (onOk s h P v k) := by
  cases v <;> first | trivial | exact hk _
theorem a_write (k : Key) (d : Vec) : A0 (write U s h P n ns cs k d) := a_ite trivial ⟨Nat.le_refl 0, fun _ => trivial⟩
theorem a_coordinator (o : RunOut) : A0 (coordinator U cap s h P n ns o) := by
  cases o with
  | pass o cs first =>
    show A0 (passed U cap s h P n ns cs first)
    unfold passed; split
    · exact a_ite (a_fail _) trivial
    · exact a_ite (a_fail _) (a_form fun _ => trivial)
    · split
      · exact a_write ..
      · exact a_fail _
  | _ => trivial
theorem a_last (x : Reply) : A0 (lastEcho U s h P n cs x) := a_onOk s h P fun _ => by split <;> first | trivial | exact a_fail _
theorem a_keygen (x : Reply) : A0 (keygenPost U E s h P n ns cs x) :=
  a_ite (a_ite trivial (a_form fun _ => trivial)) (a_ite (a_onOk s h P fun _ => a_form fun _ => trivial)
    (a_ite (a_onOk s h P fun _ => a_form fun _ => trivial) (a_ite (a_onOk s h P fun _ => a_ite trivial (a_write ..)) (a_last ..))))
theorem a_batch (x : Reply) : A0 (batchPost U s h P n cs x) :=
  a_ite (a_onOk s h P fun _ => trivial) (a_ite (a_onOk s h P fun _ => trivial) trivial)
theorem a_begin (k : Key) (I : List Nat) (M : Bytes) : A0 (begin U s h P n cs k I M) :=
  a_ite trivial (a_bind (a_lift _) fun _ => trivial)
theorem a_encResps (i : Id) (I : List Nat) (l : List (Sig.NP Int × Nat)) : A0 (askEncResps n i I l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨Nat.le_refl 0, fun b => by cases b <;> first | exact a_fail _ | exact a_bind ih fun _ => trivial⟩
theorem a_online (k : Key) (t : Nat) (φ : Phase) (x : Reply) : A0 (online U E s h P n cs k t φ x) :=
  a_ite trivial (a_ite trivial (a_ite (a_onOk s h P fun _ => a_form fun _ => trivial)
    (a_ite (a_onOk s h P fun _ => a_bind (a_lift _) fun o => by cases o <;> first | trivial | exact a_form fun _ => trivial)
      (a_onOk s h P fun _ => a_form fun _ => a_bind (a_encResps ..) fun _ => trivial))))
theorem a_keyed (t j : Nat) (x : List FP) : A0 (keyed s h t j x) := by
  unfold keyed; split
  · split
    · exact a_ite trivial (a_form fun _ => a_ite trivial trivial)
    · trivial
  · trivial
theorem a_ctrl (named : Bool) (q : Cmd) : Budget isAct (ctrl U cap E named s q) 1 := by
  have up : ∀ {T : CP}, A0 T → Budget isAct T 1 := fun h => h.mono (by omega)
  cases q with
  | hash x => exact up (a_bind (a_lift _) fun _ => trivial)
  | okRun => trivial
  | free h t j x => exact up (a_keyed ..)
  | approve => exact a_ite trivial trivial
  | withdraw => trivial
  | holds => trivial
  | task => exact a_ite trivial (a_ite trivial (by split <;> trivial))
  | drop => simp only [ctrl]; split <;> trivial
  | peek hd name ns i link known =>
    simp only [ctrl, preview]
    refine a_ite trivial ?_
    split
    · exact a_out rfl fun _ => trivial
    · exact a_ite (a_fail _) ⟨Nat.zero_le _, fun _ => a_out rfl fun _ => trivial⟩
  | first h ns intact known =>
    simp only [ctrl]; split
    · refine a_ite trivial (a_ite trivial ?_)
      split
      · exact a_out rfl fun _ => trivial
      · exact a_ite (a_fail _) ⟨Nat.zero_le _, fun _ => a_out rfl fun _ => trivial⟩
    · trivial
  | fin h =>
    simp only [ctrl]; split
    · split
      · exact a_out rfl fun _ => a_coordinator ..
      · trivial
    · trivial
  | reply h x =>
    simp only [ctrl]; split
    · split
      · exact a_out rfl fun _ => a_coordinator ..
      · split
        · exact up (a_keygen ..)
        · exact up (a_batch ..)
        · exact up (a_last ..)
      · trivial
    · trivial
  | request =>
    simp only [ctrl]; split
    · split
      · exact up (a_begin ..)
      · trivial
    · trivial
  | phase =>
    simp only [ctrl]; split
    · split
      · exact a_ite trivial (up (a_online ..))
      · trivial
    · trivial
theorem ist_one (w : IW) (q : Cmd) (g) : (ist U cap E (unifT Om) w q).E g = (unifT Om).E fun c => (ist U cap E (.pure c) w q).E g := by
  unfold ist Prog.wrap
  simp only [E_map]
  exact run_one E cap _ mass_om _ (a_ctrl E cap (wide U cap) w.1 false q) _ _

end E2E.TR.Fr
