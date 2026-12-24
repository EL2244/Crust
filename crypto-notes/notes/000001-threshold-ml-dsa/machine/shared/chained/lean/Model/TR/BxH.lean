import Model.TR.BxG
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {α β : Type} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT

theorem ask_E (q : BQ K) (F : BA K × SB K → Rat) : ((Prog.ask q .ret).run (c.st K) x).E F = (c.st K x q).E F := by
  simp only [Prog.run, E_bind, E_pure]
theorem addH_names (n : KN K) (u : KCall K) (v : Big) : (addH x n u v).1.names = x.1.names := by cases n <;> rfl
theorem addH_val (n : KN K) (u : KCall K) (v : Big) : valAt (addH x n u v).1 n u = some v := by cases n <;> exact bx_self
noncomputable def hidE (x : SB K) (n : KN K) (u : KCall K) (F : Big → SB K → Rat) : Rat :=
  match valAt x.1 n u with | some v => F v x | none => (lawG (n, u)).E fun v => F v (addH x n u v)
theorem addH_sec {n : KN K} (hv : isVal n = false) (u : KCall K) (v : Big) :
    addH x n u v = ({ x.1 with priv := ((n, u), v) :: x.1.priv }, x.2) := by cases n <;> first | rfl | cases hv
theorem law_under {n : KN K} (hv : isVal n = false) (u : KCall K) (φ : Big → BA K) (F : BA K × SB K → Rat) :
    ((x.1.under n u fun s v => .ret (φ v, s)).run (kstep K c.nk c.cm) x.2).E (fun r => F (r.1.1, (r.1.2, r.2))) =
      hidE x n u fun v y => F (φ v, y) := by
  have e4 : lawG (n, u) = unifT Big := by cases n <;> first | rfl | cases hv
  unfold hidE ISt.under; rw [valAt_sec _ hv, e4]; simp only [Prog.run, E_bind, E_pure, addH_sec hv]
  cases e : look x.1.priv (n, u) with
  | some v => rw [E_lazy_some e]
  | none => rw [E_lazy_none e]; unfold unifT; rfl
theorem law_val {u : KCall K} (hu : hid u = true) (b : Bytes) (φ : Big → BA K) (F : BA K × SB K → Rat) :
    ((x.1.callG (.key b u) fun s v => .ret (φ v, s)).run (kstep K c.nk c.cm) x.2).E (fun r => F (r.1.1, (r.1.2, r.2))) =
      hidE x (gkey x.1 (.val b) u).1 u fun v y => F (φ v, y) := by
  have ap : apart (.key b u) = false := by cases u <;> first | rfl | cases hu
  cases o : x.1.owner b u with
  | some n => rw [call_own o]; simp only [gkey, o, Option.getD_some]; exact law_under (owner_kind o).1 u φ F
  | none =>
    simp only [gkey, o, Option.getD_none]
    unfold hidE
    cases e : valAt x.1 (.val b) u with
    | some v => rw [call_some (c := .key b u) o e]; simp only [Prog.run, E_pure]
    | none => rw [call_key (c := .key b u) o e ap]; simp only [Prog.run, E_bind, E_pure, addH, lawG]
theorem ro_law {b : Bytes} {u : KCall K} (hu : hid u = true) {n : KN K} (ho : x.1.owner b u = some n) (F : BA K × SB K → Rat) :
    (c.st K x (.ro (.key b u))).E F = hidE x (gkey x.1 (.val b) u).1 u fun v y => F (.big v, y) := by
  rw [st_E]; simp only [boxG]
  rw [if_neg fun q => by have := q.2; simp only [S2.own, ho, Option.map_some] at this; cases this]
  exact law_val hu b .big F
theorem ro_peek {b : Bytes} {u : KCall K} (hu : hid u = true) (ho : x.1.owner b u = none) (F : BA K × SB K → Rat) :
    (c.st K x (.ro (.key b u))).E F = F (.big (Tb.g (.key b u)), x) := by
  rw [st_E]; simp only [boxG]
  rw [if_pos ⟨(by cases u <;> first | exact id | cases hu), own_none (c := .key b u) ho⟩]
  unfold ISt.peek
  rw [if_neg (by cases u <;> first | exact id | cases hu)]
  simp only [Prog.run, E_pure]
theorem hid_nv {u : KCall K} (hu : hid u = true) : ∀ i j th w, u ≠ .vtag i j th w := fun _ _ _ _ e => by subst e; cases hu
theorem hid_nn {u : KCall K} (hu : hid u = true) : ∀ e l, u ≠ .nonce e l := fun _ _ e => by subst e; cases hu
theorem eval_law {h : Nat} {u : KCall K} (hu : hid u = true) (F : BA K × SB K → Rat) :
    (c.st K x (.eval h u)).E F = hidE x (gkey x.1 (x.1.name h) u).1 u fun v y => F (.big v, y) := by
  rw [st_E]
  rcases val_or (x.1.name h) with ⟨b, e⟩ | hv
  · simp only [boxG, e]; exact law_val hu b .big F
  · rw [eval_sec _ _ hv (hid_nv hu) (hid_nn hu), gkey_sec _ hv]; exact law_under hv u .big F
theorem check_law {h n : Nat} {u : KCall K} {tag b : Bytes} (hu : hid u = true) (e : x.1.name h = .val b) (F : BA K × SB K → Rat) :
    (c.st K x (.check h u n tag)).E F = hidE x (gkey x.1 (.val b) u).1 u fun v y => F (.bit (decide (tag = v.take n)), y) := by
  rw [st_E]; simp only [boxG, e]; exact law_val hu b (fun v => .bit (decide (tag = v.take n))) F
theorem check_law' {h n : Nat} {u : KCall K} {tag : Bytes} (hv : isVal (x.1.name h) = false)
    (F : BA K × SB K → Rat) : (c.st K x (.check h u n tag)).E F =
      F (.bit (match look x.1.priv (x.1.name h, u) with | some v => decide (tag = v.take n) | none => false), x) := by
  rw [st_E, check_sec _ _ hv]; simp only [Prog.run, E_pure]; rfl
def Place (x : SB K) (n : KN K) (u : KCall K) : Prop := ∀ b, n = .val b → x.1.owner b u = none
theorem place_gkey (n : KN K) (u : KCall K) : Place x (gkey x.1 n u).1 u := fun b e => by
  rcases val_or n with ⟨v, rfl⟩ | hv
  · cases o : x.1.owner v u with
    | none => simp only [gkey, o, Option.getD_none] at e; cases e; exact o
    | some m => simp only [gkey, o, Option.getD_some] at e; have := (owner_kind o).1; rw [e] at this; cases this
  · rw [gkey_sec _ hv] at e; rw [show n = _ from e] at hv; cases hv
theorem both_addH (hs : Same x z) (so : Sound x) {n : KN K} {u : KCall K} (hu : hid u = true) (pl : Place x n u)
    (hn : valAt x.1 n u = none) (v : Big) : Both x z (addH x n u v) { z with Γ := ((n, u), v) :: z.Γ } := by
  have ev : Ev x (addH x n u v) := by
    cases n with
    | val b => exact (ro_key (x := x) v hn (by cases u <;> first | rfl | cases hu) (pl b rfl)).ev
    | _ => exact ev_priv v hn (hid_nv hu) (hid_nn hu)
  refine ⟨hs.addH hu v, ev.1, ev.2 so, rfl, ?_, ⟨?_, rfl⟩, ?_, ?_, fun _ _ _ _ _ h => addH_names n u v ▸ h, fun _ h => h, fun _ h => .inl h⟩
  · rw [show (addH x n u v).1.τ = x.1.τ by cases n <;> rfl, hs.tau]
  all_goals cases n <;> rfl
theorem hid_le (hs : Same x z) (so : Sound x) {n : KN K} {u : KCall K} (hu : hid u = true) (pl : Place x n u) (F : Big → SB K → Rat)
    (G : Big × GT K → Rat)
    (H : ∀ v y Γ, Both x z y { z with Γ := Γ } → valAt y.1 n u = some v → (y = x ∨ y = addH x n u v) → F v y ≤ G (v, Γ)) :
    hidE x n u F ≤ (lzG z.Γ (n, u)).E G := by
  rw [lz_law, hs.gam n u hu]; unfold hidE
  cases e : valAt x.1 n u with
  | some v => exact H v x z.Γ (.refl hs so) e (.inl rfl)
  | none => exact E_mono _ fun v => H v _ _ (both_addH hs so hu pl e v) (addH_val n u v) (.inr rfl)

theorem Both.of {y : SB K} {z' : RW K} {q : BQ K} {a : BA K} (o : Out x q a y) (hq : Easy q) (so : Sound x) (same : Same y z')
    (h1 : z'.used = z.used) (h2 : z'.w = (z.w.1, z.w.2.1, y.1.τ, z.w.2.2.2)) (h3 : z'.x.1.pend = z.x.1.pend) (h4 : z'.known = z.known) :
    Both x z y z' :=
  let p := o.easy hq so
  ⟨same, o.1.1, o.1.2 so, h1, h2, ⟨p.1, h3⟩, p.2.1, p.2.2.1, fun _ _ _ _ _ h => p.2.2.2.1 _ h rfl, fun _ h => h4 ▸ h, fun _ h => .inl (h4 ▸ h)⟩
theorem same_step {y y' : SB K} (hs : Same x z) (et : y.1.τ = x.1.τ) (ep : y.1.pend = x.1.pend)
    (e1 : y'.1 = re y.1 z.x.1.τ z.x.1.pend) (e2 : y'.2 = y.2) (hh : HidEq x.1 y.1) :
    Same y { z with x := y' } ∧ y'.1.pend = z.x.1.pend := by
  obtain ⟨b, k⟩ := y'
  dsimp only at e1 e2
  subst e1 e2
  exact ⟨⟨et.trans hs.tau, rfl, ep ▸ hs.pend, ep ▸ hs.fail, fun n u hu => (hs.gam n u hu).trans (hh n u hu).symm⟩, rfl⟩
theorem pc_same (hs : Same x z) {q : BQ K} (hq : Plain q) (h1 : ∀ b, q ≠ .hash b) :
    PC (SRel x.1 z.x.1.τ z.x.1.pend) (boxG c.cd true x.1 q) (boxG c.cd true z.x.1 q) := by
  have ex : z.x.1 = re x.1 z.x.1.τ z.x.1.pend := congrArg Prod.fst hs.eq
  generalize z.x.1.τ = t at ex ⊢
  generalize z.x.1.pend = pd at ex ⊢
  rw [ex]; exact pc_boxG c.cd x.1 t pd q hq h1
theorem tri_same {D} {q : BQ K} {T' : M K (BA K)} (hq : Plain q) (h1 : ∀ b, q ≠ .hash b)
    (e : T' z.x = .coin (c.st K z.x q) .ret) (hs : Same x z) (so : Sound x) :
    Tri c D (.ask q .ret) T' x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known := by
  intro f g H _ g0 _
  rw [ask_E, runR_coin e]
  have e0 : z.x.2 = x.2 := (congrArg Prod.snd hs.eq :)
  refine PC.kst e0 (pc_same hs hq h1) f (fun r => g (r.1, { z with x := r.2 })) (fun r r' hr R e2 => ?_) fun r => g0 _
  have o := kst_out hq.easy hr
  have p := o.easy hq.easy so
  have et := p.2.2.2.2 h1
  obtain ⟨R1, R2, R3⟩ := R
  obtain ⟨a, b⟩ := same_step hs et p.1 R2 e2 R3
  have hw : z.w = (z.w.1, z.w.2.1, r.2.1.τ, z.w.2.2.2) := by rw [et, hs.tau]
  exact H r (r'.1, { z with x := r'.2 }) ⟨R1, Both.of o hq.easy so a rfl hw b rfl, rfl⟩
theorem tri_one {D} {q : BQ K} (hq : Plain q) (sh : List (GK K)) (hs : Same x z) (so : Sound x) :
    Tri c D (.ask q .ret) (fun x => locImpl c.cd c.nk c.cm sh x q) x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known := by
  cases q with
  | hash b =>
    intro f g H _ g0 _
    rw [ask_E, runR_hash, ← hs.tau]
    rw [E_congr_supp (g := fun r => if (c.st K x (.hash b)).Supp r then f r else 0) fun r hr => by simp only [hr, if_true], st_E]
    simp only [boxG, Prog.run, E_bind, E_pure]
    refine E_mono _ fun r => ?_
    split
    · rename_i hr
      exact H _ (_, _) ⟨rfl, Both.of (kst_out (q := .hash b) trivial hr) trivial so ⟨rfl, hs.rest, hs.pend, hs.fail, hs.gam⟩ rfl rfl rfl rfl, rfl⟩
    · exact g0 _
  | ro u =>
    cases u with
    | pub p => exact tri_same hq (fun _ e => by cases e) rfl hs so
    | key b u => exact tri_same hq (fun _ e => by cases e) (by
        simp only [locImpl]; rw [if_neg fun q => by rw [show hid u = false from hq] at q; cases q.1]; rfl) hs so
  | eval h u =>
    have hu : hid u = false := by cases u <;> first | exact hq | exact hq.elim
    exact tri_same hq (fun _ e => by cases e) (by simp only [locImpl, hu]; rfl) hs so
  | check h u n tag => exact tri_same hq (fun _ e => by cases e) (by simp only [locImpl, show hid u = false from hq]; rfl) hs so
  | vkey => exact hq.elim
  | «seal» => exact hq.elim
  | _ => exact tri_same hq (fun _ e => by cases e) rfl hs so
theorem Tri.coin {D : α → SB K → Prop} {γ : Type} {d : Dist γ} {k : γ → BP K α} {T' : M K β} {k' : γ → M K β} {Q}
    (e : T' z.x = .coin d fun b => k' b z.x) (h : ∀ b, Tri c D (k b) (k' b) x z Q) : Tri c D (.coin d k) T' x z Q :=
  fun f g H1 H2 H3 H4 => by
    have : (runR c T' z).E g = d.E fun b => (runR c (k' b) z).E g := by simp only [runR, e, Prog.via, Prog.run, E_map, E_bind]
    rw [this]; simp only [Prog.run, E_bind]; exact E_mono _ fun b => h b f g H1 H2 H3 H4
theorem Tri.no {D : α → SB K → Prop} {T : BP K α} {T' : M K β} {Q} (h : Tri c No T T' x z Q) : Tri c D T T' x z Q :=
  h.mono (fun _ _ _ _ q => q) fun _ _ q => q.elim
theorem tri_loc {D} {T : BP K α} (hT : AllQ Plain T) (hs : Same x z) (so : Sound x) :
    Tri c D T (loc c.cd c.nk c.cm σ T) x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known := by
  induction T generalizing x z with
  | ret a => exact Tri.ret ⟨rfl, .refl hs so, rfl⟩
  | ask q k ih =>
    refine Tri.bind (T := .ask q .ret) (k := k) (k' := fun a => loc c.cd c.nk c.cm σ (k a)) (tri_one hT.1 σ.shown hs so) fun a y b v p => ?_
    obtain ⟨rfl, B, e⟩ := p
    exact (ih b (hT.2 b) B.same B.sound).mono (fun _ _ _ _ q => ⟨q.1, B.trans q.2.1, q.2.2.trans e⟩) fun _ _ q => q
  | coin d k ih => exact Tri.coin (k' := fun b => loc c.cd c.nk c.cm σ (k b)) rfl fun b => ih b (hT b) hs so
theorem tri_ghost {D} {T : BP K α} (hT : AllQ (fun q => ∃ h k, q = .eval h k ∧ hid k = true) T) (hs : Same x z) (so : Sound x) :
    Tri c D T (.ret ()) x z fun _ y _ z' => Both x z y z' ∧ z'.x = z.x ∧ z'.known = z.known ∧ y.1.names = x.1.names := by
  induction T generalizing x z with
  | ret a => exact Tri.ret ⟨.refl hs so, rfl, rfl, rfl⟩
  | ask q k ih =>
    obtain ⟨⟨h, u, rfl, hu⟩, hk⟩ := hT
    intro f g H1 H2 H3 H4
    simp only [Prog.run, E_bind]
    rw [eval_law hu, runR_ret]
    refine Rat.le_trans (hid_le hs so hu (place_gkey _ _) _ (fun r => g ((), { z with Γ := r.2 })) fun v y Γ B _ hy => ?_)
      (by rw [← (H4 () z).2 z.Γ (_, u)]; exact Rat.le_refl)
    have ny : y.1.names = x.1.names := by rcases hy with rfl | rfl; rfl; exact addH_names _ _ _
    have := ih (.big v) (hk _) B.same B.sound f g
      (fun r r' q => H1 r r' ⟨B.trans q.1, q.2.1, q.2.2.1, q.2.2.2.trans ny⟩) H2 H3 H4
    rwa [runR_ret] at this
  | coin d k ih =>
    intro f g H1 H2 H3 H4
    simp only [Prog.run, E_bind]
    exact E_le_const d (E_nonneg _ H3) fun b _ => ih b (hT b) hs so f g H1 H2 H3 H4

end E2E.TR
