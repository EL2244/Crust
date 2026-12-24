import Model.AS.Defs
import Model.AR.Link
import Model.SKC.End
/-! The value of the simulated game, with labels, and the adversary that sets them. -/
namespace E2E.AS.Fo
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AR E2E.AX E2E.AL
open E2E.SKC (TP isR ext Lb label Fixed Tied1)
attribute [local irreducible] unifT
variable {K : Kem1} {α β : Type}

abbrev AT (K : Kem1) := Prog (RCmdA K) (RAnsA K) Unit
abbrev GS (K : Kem1) := GT K × List (GK K)
/-- The run that a reply to round 1 has opened. -/
def ann : RCmdA K → Sh K → Sh K → Option (Nat × Y)
  | .c (.first ..), σ, σ' => (σ'.w.rids[σ.w.rids.length]?).map fun y => (σ.w.rids.length, y)
  | _, _, _ => none
def lab (e : Option (Nat × Y)) (lb : Lb) : Lb := match e with | some e => label lb e.1 e.2 | none => lb
def Pre (n : Nat) (W : Setup) (w : World) : Prop := Level W w ∧ ∀ P ∈ w.procs, ∀ m ns, P.run = some (m, ns) → m < n
noncomputable def lkX (x : SB K) (p : TP) : Option Big := look x.1.ro (.pub (.tie p.1 p.2.1 p.2.2))
noncomputable def pay (E : Env) (W : Setup) (w : IW) (lb : Lb) (lk : TP → Option Big) : Rat :=
  ind (decide (Tied1 W (standing W w.1) lb lk ∧ ¬ Consistent W E w.1 w.2.1))
noncomputable def sc (c : Cx) (z : ZS K) (q : RCmdA K) : PX K (RAnsA K × ZS K) := sstepA c.cd c.cap c.E c.np c.nk c.cm c.named z q
noncomputable def istG (cap : Caps) (E : Env) : Step (Setup × IW) CmdA AnsA := fun z q =>
  if isCor q ∧ ¬ Level z.1 z.2.1 then .zero else istA cap E z q
abbrev MS (K : Kem1) := GS K × Setup × IW
noncomputable def stS (cap : Caps) (E : Env) : Step (MS K) (SQA K) (SAA K) := Prog.wrap (implSA cap) (istA cap E)
noncomputable def stG (cap : Caps) (E : Env) : Step (MS K) (SQA K) (SAA K) := Prog.wrap (implSA cap) (istG cap E)
noncomputable def mid (c : Cx) : AT K → ZS K → MS K → Lb → Rat
  | .ret _, z, t, lb => pay c.E t.2.1 t.2.2 lb (lkX z.x)
  | .coin d k, z, t, lb => d.E fun b => mid c (k b) z t lb
  | .ask q k, z, t, lb => if Pre z.σ.w.rids.length t.2.1 t.2.2.1 then
      ((sc c z q).run (stS c.cap c.E) t).E fun r => mid c (k r.1.1) r.1.2 r.2 (lab (ann q z.σ r.1.2.σ) lb) else 0
theorem mid_nonneg (c : Cx) (T : AT K) (z t lb) : 0 ≤ mid c T z t lb := by
  induction T generalizing z t lb with
  | ret a => exact ind_nonneg _
  | coin d k ih => exact E_nonneg _ fun b => ih b _ _ _
  | ask q k ih => unfold mid; split; exact E_nonneg _ fun r => ih _ _ _ _; exact Rat.le_refl

variable {cap : Caps} {E : Env}
theorem liftC_guard (T : Prog Cmd Ans α) (w : Setup × IW) (f : α × Setup × IW → Rat) :
    ((AR.liftC T).run (istA cap E) w).E f = ((AR.liftC T).run (istG cap E) w).E f := by
  induction T generalizing w with
  | ret a => rfl
  | coin d k ih => simp only [AR.liftC, run, E_bind]; exact E_congr _ fun b => ih b w
  | ask q k ih =>
    simp only [AR.liftC, run, E_bind]
    rw [show istG cap E w (.c q) = istA cap E w (.c q) from if_neg fun a => a.1]
    refine E_congr _ fun r => ?_
    cases r.1 with
    | a y => exact ih y _
    | opened => simp only [E_run_fail]
theorem liftS_guard (T : Prog (SQ K) (SA K) α) (t : MS K) (f : α × MS K → Rat) :
    ((liftS T).run (stS cap E) t).E f = ((liftS T).run (stG cap E) t).E f := by
  induction T generalizing t with
  | ret a => rfl
  | coin d k ih => simp only [liftS, run, E_bind]; exact E_congr _ fun b => ih b t
  | ask q k ih =>
    simp only [liftS, run, E_bind, stS, stG, Prog.wrap, implSA, E_map, E_run_map, liftC_guard]
    exact E_congr _ fun r => ih _ _
attribute [local irreducible] sctrl sAdv sCorruption sCut liftS in
theorem sc_guard (c : Cx) (z : ZS K) (q : RCmdA K) (t : MS K) (h : Level t.2.1 t.2.2.1) (f) :
    ((sc c z q).run (stS cap E) t).E f = ((sc c z q).run (stG cap E) t).E f := by
  unfold sc sstepA
  cases q with
  | c y =>
    dsimp only
    repeat' split
    all_goals first | rfl | simp only [E_run_map, liftS_guard]
  | corrupt p =>
    dsimp only
    split
    · rfl
    have e : ∀ F, (stS cap E t (.cor p)).E F = (stG cap E t (.cor p)).E F := fun F => by
      simp only [stS, stG, Prog.wrap, implSA, E_map, run, E_bind]
      rw [show istG cap E t.2 _ = istA cap E t.2 _ from if_neg fun a => a.2 h]
      refine E_congr _ fun r => ?_
      cases r.1 <;> first | rfl | simp only [E_run_fail]
    simp only [run, E_bind, e]
    refine E_congr _ fun r => ?_
    split
    · split
      · rw [E_run_bind, E_run_bind, liftS_guard]
        refine E_congr _ fun u => ?_
        split <;> first | rfl | simp only [E_run_fail]
      · simp only [E_run_map, liftS_guard]
    · simp only [E_run_fail]

/-- Calls that leave the ideal processes alone. -/
def loud : SQ K → Nat | .idl _ (.hash _) => 0 | .idl _ (.peek ..) => 0 | .idl .. => 1 | _ => 0
def Calm (T : M K α) : Prop := ∀ x, Budget loud (T x) 0
theorem Calm.bind {T : M K α} {k : α → M K β} (h : Calm T) (hk : ∀ a, Calm (k a)) : Calm (T.bind k) := fun x =>
  Budget.bind (n := 0) (m := 0) (h x) fun r => hk r.1 r.2
theorem calm_ret (a : α) : Calm (K := K) (.ret a) := fun _ => trivial
theorem calm_fail : Calm (K := K) (α := α) .fail := fun _ b _ => b.elim
theorem calm_gam (k : GK K) : Calm (gam k) := fun _ => ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact fun b _ => b.elim⟩
theorem calm_look (k : GK K) : Calm (look' k) := by
  unfold look'; split
  · exact calm_gam k
  · exact Calm.bind (fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩) fun _ => calm_gam k
theorem calm_idlP {pl q} (h : loud (K := K) (.idl pl q) = 0) : Calm (idlP pl q) := fun _ =>
  ⟨Nat.le_of_eq h, fun a => by cases a <;> first | trivial | exact fun b _ => b.elim⟩
theorem calm_each {f : α → M K β} (h : ∀ a, Calm (f a)) : ∀ l, Calm (eachM f l)
  | [] => calm_ret _
  | a :: l => (h a).bind fun _ => (calm_each h l).bind fun _ => calm_ret _
theorem calm_loc {cd nk cm} (σ : Sh K) (T : BP K α) : Calm (loc cd nk cm σ T) := by
  induction T with
  | ret a => exact fun _ => trivial
  | coin d k ih => exact fun x b _ => ih b x
  | ask q k ih =>
    refine fun x => Budget.bind (n := 0) (m := 0) ?_ fun r => ih r.1 r.2
    have same : Budget loud (.coin (kst K cd nk cm x q) .ret : Prog (SQ K) (SA K) _) 0 := fun _ _ => trivial
    unfold locImpl
    dsimp only
    repeat' split
    all_goals first
      | exact same
      | exact (calm_look _).bind (fun _ => calm_ret _) x
      | exact (calm_gam _).bind (fun _ => calm_ret _) x
      | exact Calm.bind ((calm_idlP rfl).bind fun _ => calm_ret _) (fun a => by split; exact calm_ret _; exact calm_fail) x
theorem calm_get {k : ISt K → M K α} (h : ∀ b, Calm (k b)) : Calm (.get k) := fun x => h x.1 x
theorem calm_read (b : ISt K) (rid l) : Calm (readS b rid l) :=
  (calm_each (fun _ => calm_look _) _).bind fun _ => (calm_each (fun _ => calm_look _) _).bind fun _ => calm_ret _
theorem calm_peek (pl a b d e f g) : Calm (K := K) (idlMsg pl (.peek a b d e f g)) := by
  unfold idlMsg
  refine (calm_idlP rfl).bind fun a => ?_
  split
  · exact calm_ret _
  · exact calm_fail
theorem calm_first {cd U nk cm} (σ : Sh K) (h P ns cts rc) : Calm (sFirst cd U cap nk cm σ h P ns cts rc) := by
  unfold sFirst
  refine (calm_loc σ _).bind fun u => ?_
  split
  · exact calm_ret _
  · exact (calm_loc σ _).bind fun _ => calm_get fun b => Calm.bind (calm_read _ _ _) fun _ => Calm.bind (calm_peek _ _ _ _ _ _ _) fun _ => calm_ret _
theorem calm_cmd {cd U np nk cm named} (σ : Sh K) (h ns cts rc) : Calm (sstep0 cd U cap E np nk cm named σ (.first h ns cts rc)) := by
  simp only [sstep0]
  split
  · split
    · exact calm_ret _
    · exact calm_first _ _ _ _ _ _
  · exact calm_ret _
theorem calm_ctrl (W : Setup) (s : World) {pl q} (h : loud (K := K) (.idl pl q) = 0) :
    SK.All (fun r => r.2.procs = s.procs) (ctrl1 W cap E false s q) := by
  cases q <;> first | cases h | skip
  · unfold ctrl1
    split
    · exact rfl
    · simp only [ctrl, Prog.map]; refine SK.All.bind' _ fun _ => ?_; exact rfl
  · have go : ∀ (u : World) q, u.procs = s.procs → SK.All (fun r => r.2.procs = s.procs) (askOut q fun o => (.ret (.out o, u) : CP)) :=
      fun u q e a => by cases a <;> first | exact e | exact fun b => b.elim
    simp only [ctrl1, Barred, if_false, ctrl, preview]
    repeat' split
    all_goals first | exact rfl | exact go _ _ rfl | exact fun b => b.elim | exact fun _ => go _ _ rfl
theorem calm_step {q : SQ K} (h : loud q = 0) (t : MS K) {f g : SAA K × MS K → Rat}
    (H : ∀ a u, u.2.2.1.procs = t.2.2.1.procs → f (.a a, u) ≤ g (.a a, u)) : (stS cap E t (.q q)).E f ≤ (stS cap E t (.q q)).E g := by
  cases q <;> simp only [stS, Prog.wrap, implSA, implS, AR.liftC, E_map, E_run_map, run, E_bind, E_pure, istA]
  case idl pl y => exact E_mono _ fun zs => (calm_ctrl _ _ h).E_le _ _ fun r v e => H _ _ e
  case gam k => exact E_mono _ fun r => H _ _ rfl
  all_goals exact H _ _ rfl
theorem calm_le {T : Prog (SQ K) (SA K) α} (h : Budget loud T 0) (t : MS K) {f g : α × MS K → Rat}
    (H : ∀ r, r.2.2.2.1.procs = t.2.2.1.procs → f r ≤ g r) : ((liftS T).run (stS cap E) t).E f ≤ ((liftS T).run (stS cap E) t).E g := by
  induction T generalizing t with
  | ret a => simp only [liftS, run, E_pure]; exact H _ rfl
  | coin d k ih => simp only [liftS, run, E_bind]; exact E_mono_supp fun b hb => ih b (h b hb) t H
  | ask q k ih =>
    rw [liftS, run, E_bind, E_bind]
    exact calm_step (Nat.le_zero.1 h.1) t fun a u e => ih a ((h.2 a).mono (Nat.sub_le ..)) u fun r x => H r (x.trans e)
noncomputable def after (e : Option (Nat × Y)) (w : World) (v : Rat) : Rat := if ∃ x, e = some x ∧ Fixed w x.1 then 0 else v
/-- The new run has no process yet. -/
theorem sc_after (c : Cx) (z : ZS K) (q : RCmdA K) (t : MS K) (h : Pre z.σ.w.rids.length t.2.1 t.2.2.1) (f : (RAnsA K × ZS K) × MS K → Rat) :
    ((sc c z q).run (stS cap E) t).E f ≤ ((sc c z q).run (stG cap E) t).E fun r => after (ann q z.σ r.1.2.σ) r.2.2.2.1 (f r) := by
  rw [← sc_guard c z q t h.1]
  by_cases a : ∃ n ns cts rc, q = .c (.first n ns cts rc)
  · obtain ⟨n, ns, cts, rc, rfl⟩ := a
    have k : ∀ r : (RAnsA K × ZS K) × MS K, r.2.2.2.1.procs = t.2.2.1.procs →
        f r ≤ after (ann (.c (.first n ns cts rc)) z.σ r.1.2.σ) r.2.2.2.1 (f r) := fun r e =>
      le_of_eq' (if_neg fun ⟨x, u, P, m, _, _, v, _⟩ => by
        obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 u
        exact Nat.lt_irrefl _ (h.2 P (e ▸ m) _ _ v)).symm
    unfold sc sstepA
    dsimp only
    split
    · simp only [run, E_pure]; exact k _ rfl
    · rw [E_run_map, E_run_map]
      exact calm_le (calm_cmd _ _ _ _ _ _) t fun r e => k _ e
  · refine E_mono _ fun r => le_of_eq' (if_neg fun ⟨x, u, _⟩ => ?_).symm
    unfold ann at u
    split at u
    · exact a ⟨_, _, _, _, rfl⟩
    · cases u
end E2E.AS.Fo
