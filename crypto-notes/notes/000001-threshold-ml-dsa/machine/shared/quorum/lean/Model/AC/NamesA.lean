import Model.AC.Plea
import Model.AR.CmdHear
import Model.AR.EnV
import Model.AX.Cuts
import Model.PH.Names
/-! While each session is borne, the last calls bare no key. -/
namespace E2E.AC
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AX E2E.AR
attribute [local irreducible] unifT
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : AR.SB K} {σ : Sh K} {z : RW K} {p : Party} {D : RDisk} {α : Type} {a : ZA K}

theorem go_le0 {T T' : BP K α} {P : α → AR.SB K → Prop} (h : Go c s σ T T' x z P) {f : α × AR.SB K → Rat}
    (H : ∀ a y v, RInv c s y σ v → Grow x y → P a y → f (a, y) ≤ 0) : (T.run (c.st K) x).E f ≤ 0 :=
  Rat.le_trans (h f (fun _ => 0) (fun _ _ q => H _ _ _ q.2.1 q.2.2.1 q.2.2.2) (fun _ d => d.elim) (fun _ => Rat.le_refl)
    fun _ _ => En.stable_const 0) (le_of_eq' (E_zero _))
theorem hear_le (e : c.U = a.U) (R : RInv c a.s x σ z) {name : Y} {q : Hear} {P : RAns K → AR.SB K → Prop} (h0 : P .quiet x)
    (h : ∀ D ∈ a.s.disk p, D.name = name → p.2.val < (c.U.com p.1).N ∧ (c.U.com p.1).cor p.2 = false →
      ∃ T', Go c a.s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) T' x z P) {fin : α → Setup → RWorld K → BP K Bool} {k}
    (H : ∀ u y v, RInv c a.s y σ v → Grow x y → P u y → En.valL c fin (upC (k u)) a y ≤ 0) :
    En.valL c fin (upC (.ask (.hear p name q) k)) a x ≤ 0 := by
  rw [upC, En.valL_ask]
  rcases hear_cases c.cap c.E c.np c.named a p name q with t | t <;> rw [t]
  · rw [run, E_pure]; exact H _ _ _ R (.refl x) h0
  rw [E_run_bind, Cx.sa, En.up_run, ← e]
  simp only [run, E_pure]
  unfold rhear rhearBy
  cases f : (a.s.disk p).find? (·.name = name) with
  | none => exact go_le0 (Go.ret R h0) H
  | some D =>
    have e := List.find?_some f
    obtain rfl : D.name = name := of_decide_eq_true e
    dsimp only
    split
    · next g => obtain ⟨_, G⟩ := h D (List.mem_of_find?_eq_some f) rfl g; exact go_le0 G H
    · exact go_le0 (Go.ret R h0) H
theorem go_shut (R : RInv c s x σ z) (nf : ¬ Corrupted c.U p) (hD : D ∈ s.disk p) (q : Hear) :
    Go c s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) (hearOn (agreesS x.2.L) (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) x z
      fun a _ => ¬ Opened (c.U.com p.1) q a := by
  cases q with
  | «show» st sl =>
    by_cases hon : ∀ w, st.i = oldId w → (c.U.com p.1).bad w = false
    case neg => exact (go_hear R nf hD rfl _).mono fun _ _ _ _ _ _ o => hon o.2
    have no : ¬ Opened (K := K) (c.U.com p.1) (.show st sl) .quiet := fun o => o.1 rfl
    refine .ite (fun _ => .ret R no) fun t => ?_
    obtain ⟨_, t2, t3, _⟩ := Classical.not_not.1 t
    obtain ⟨w, ew, a1, a2⟩ := fellow t3
    have l := (R.inv.toInv0.base.keys p nf D hD w a1 a2).1
    refine (Go.hash R _).bind fun dg _ _ R1 g1 h1 => (Go.hash R1 _).bind fun cx _ _ R2 g2 h2 =>
      (go_vouched R2 nf hD cx st.i sl).bind fun a _ _ R3 g3 p1 => .ite (fun _ => .ret R3 no) fun e =>
      (go_printed R3 _ _).bind fun _ y _ R4 g4 _ => .ite (fun _ => .ret R4 no) fun _ => ?_
    have r := (p1 (Classical.not_not.1 e) w ew (hon w ew)).grow g4
    have hv := (R4.inv.toInv0.base.cold p nf D hD w a1 a2 (hon w ew)).sec
    rw [ew] at r
    have df := r.differs R4 nf hD (((g2.trans g3).trans g4).hs h1) ((g3.trans g4).hs h2) t2 a2 a1 (hon w ew)
    rw [← ew] at df hv l
    exact (go_agrees R4 (shut_grow (((g1.trans g2).trans g3).trans g4) l).symm (.inr hv.2) fun _ _ _ _ _ => .inr df).bind fun a _ _ R5 _ p2 =>
      .ite (fun _ => .ret R5 no) fun e => by rw [p2.2 df hv.1] at e; exact absurd nofun e
  | _ => exact (go_hear R nf hD rfl _).mono fun _ _ _ _ _ _ o => o
/-- u is the fingerprint of the key n of a and b. -/
def FpAt (y : AR.SB K) (n : KN K) (name : Y) (a b : Id) (u : Bytes) : Prop := u.length = 64 ∧ (isVal n = false →
  ∃ v, look y.1.priv (.der n (.run name (lo a b) (hi a b)), .rkHash name (lo a b) (hi a b)) = some v ∧ u = v.take 64)
theorem FpAt.grow {n name a b u} (h : FpAt x n name a b u) (g : Grow x y) : FpAt y n name a b u :=
  ⟨h.1, fun o => let ⟨v, a, b⟩ := h.2 o; ⟨v, g.priv _ _ a, b⟩⟩
theorem post_fp (so : Sound x) (k : Nat) (name : Y) (a b : Id) :
    Post c ((runHash k name a b).map (·.take 64)) x fun u y => FpAt y (x.1.name k) name a b u :=
  Post.map (P := fun v y => isVal (x.1.name k) = false →
      look y.1.priv (.der (x.1.name k) (.run name (lo a b) (hi a b)), .rkHash name (lo a b) (hi a b)) = some v)
    (Post.bindG so (.getH trivial) (post_derive rfl nofun) fun _ _ ⟨_, e, _⟩ _ _ => (post_eval (u := .rkHash ..) trivial).mono fun _ _ ⟨p1, _⟩ hv => by
      rw [e.sec hv] at p1; exact (ans_sec _ rfl _).symm.trans p1)
    fun v _ h => ⟨by simp [Big.take, tab], fun hv => ⟨v, h hv, rfl⟩⟩
theorem go_row (R : RInv c s x σ z) (nf : ¬ Corrupted c.U p) (hD : D ∈ s.disk p) :
    Go c s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk .row) (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk .row) x z
      fun a y => ∀ l : Fin 128, l.val < (c.U.com p.1).N → l ≠ p.2 →
        FpAt y (x.1.name (D.pk (oldId l))) D.name (oldId p.2) (oldId l) (fpIn (c.U.com p.1) p.2 l a) := by
  refine (Go.plain R (AllQ.each fun _ _ => (tame_runHash ..).map _)
    (Post.each (I := fun l u y => FpAt y (x.1.name (D.pk l)) D.name (oldId p.2) l u)
      (fun _ => ((AllQ.getH trivial).bind fun _ => .getBig trivial).map _) (fun _ _ _ _ h g => h.grow g) (Grow x) (fun _ _ => Grow.trans) _
      R.inv.sound (.refl x) fun l hl y so g => ?_)).bind fun fps _ _ R1 _ q => (Go.hash R1 _).bind fun dg _ _ R2 g2 h1 =>
    (Go.hash R2 _).bind fun cx y _ R3 g3 h2 => ((go_notes R3 _ _ _ ⟨_, _, _, h2, fun _ _ _ => .inr ⟨_, _, _, g3.hs h1⟩⟩).mono
      (Q := fun _ v => Grow y v) fun _ _ _ _ g _ => g).map fun _ _ g l lt ne =>
        (q.2 _ (SR.cut_zip (SR.mem_fellows lt ne) q.1 fun e he => (q.2 e he).1)).grow ((g2.trans g3).trans g)
  obtain ⟨w, rfl, a, b⟩ := fellow hl
  rw [← g.name (R.inv.toInv0.base.keys p nf D hD w a b).1]
  exact post_fp so _ _ _ _
/-- The answer is quiet, or a row of an honest party on a stored share of this name. -/
def Rowed (c : Cx) (s : RWorld K) (x : AR.SB K) (p : Party) (name : Y) (a : RAns K) (y : AR.SB K) : Prop := a = .quiet ∨ ∃ D ∈ s.disk p,
  D.name = name ∧ (p.2.val < (c.U.com p.1).N ∧ (c.U.com p.1).cor p.2 = false) ∧ ∀ l : Fin 128, l.val < (c.U.com p.1).N → l ≠ p.2 →
    FpAt y (x.1.name (D.pk (oldId l))) name (oldId p.2) (oldId l) (fpIn (c.U.com p.1) p.2 l a)
theorem plead_le (e : c.U = a.U) (R : RInv c a.s x σ z) (m o) : En.valL c (bared c.E) (upC (pleadA m o)) a x ≤ 0 := by
  obtain ⟨p, name, q, l⟩ := o
  have nf : ∀ {p : Party}, (c.U.com p.1).cor p.2 = false → ¬ Corrupted c.U p := fun h k => Bool.false_ne_true (h.symm.trans k)
  have fin : ∀ (v : Heard3 K) y, ¬ Bared (c.U.com v.1.1.1) v → En.valL c (bared c.E) (upC (.ret v)) a y ≤ 0 := fun v y n => by
    simp only [En.valL, upC, via, run, E_pure, bared, ← e, decide_eq_false n, ite_self]; exact Rat.le_refl
  have row : ∀ {x z p k}, RInv c a.s x σ z → (∀ u y v, RInv c a.s y σ v → Grow x y → Rowed c a.s x p name u y → En.valL c (bared c.E) (upC (k u)) a y ≤ 0) →
      En.valL c (bared c.E) (upC (.ask (.hear p name .row) k)) a x ≤ 0 := fun R => hear_le e R (.inl rfl) fun D hD e g =>
    ⟨_, (go_row R (nf g.2) hD).mono fun _ _ _ _ _ h => .inr ⟨D, hD, e, g, e ▸ h⟩⟩
  refine hear_le e R (P := fun a _ => ¬ Opened (c.U.com p.1) q a) (by cases q <;> first | exact id | exact fun o => o.1 rfl)
    (fun D hD _ g => ⟨_, go_shut R (nf g.2) hD q⟩) fun u x z R _ no => ?_
  dsimp only
  split
  · exact fin _ _ fun b => b.elim no fun b => b.2.1 rfl
  refine row R fun r y v R1 g1 h1 => row R1 fun r' y' _ _ g2 h2 => fin _ _ fun b => b.elim no ?_
  rintro ⟨ne, n1, n2, df⟩
  obtain ⟨D, hD, e, a, f⟩ := h1.resolve_left n1
  obtain ⟨D', hD', e', a', f'⟩ := h2.resolve_left n2
  have hv := (R.inv.toInv0.base.cold p (nf a.2) D hD l a'.1 ne (by rw [Cmt.bad, a'.2, Bool.and_false])).sec.1
  have u := f' p.2 a.1 (Ne.symm ne)
  rw [← R1.inv.toInv0.base.pair p (p.1, l) (nf a.2) (nf a'.2) D hD D' hD' (e.trans e'.symm) rfl (Ne.symm ne),
    g1.name (R.inv.toInv0.base.keys p (nf a.2) D hD l a'.1 ne).1] at u
  obtain ⟨v1, b1, c1⟩ := ((f l a'.1 ne).grow g2).2 hv
  obtain ⟨v2, b2, c2⟩ := u.2 hv
  rw [(SR.lo_hi _ _).1, (SR.lo_hi _ _).2] at b2
  cases b1.symm.trans b2
  exact df (c1.trans c2.symm)
theorem tail_le (St : AllSteps K) {β : Type} {fin : β → Setup → RWorld K → BP K Bool} {last : α → Prog (RCmdA K) (RAnsA K) β}
    (h : ∀ o a x σ z, RInv (c.at a.U) a.s x σ z → En.valL c fin (last o) a x ≤ 0) (T : Prog (RCmdA K) (RAnsA K) α) :
    ∀ a x b U z, En.Joint c a x b U z → En.valL c fin (T.bind last) a x ≤ 0 := by
  induction T with
  | ret o => exact fun _ _ _ _ _ J => h o _ _ _ _ J.inv
  | coin d k ih =>
    intro a x b U z J
    simp only [En.valL, Prog.bind, via, run, E_bind]
    exact E_le_const _ Rat.le_refl fun v _ => ih v a x b U z J
  | ask q k ih =>
    intro a x b U z J
    rw [Prog.bind, En.valL_ask]
    exact Rat.le_trans (En.step_le St J q _ (fun _ => 0) (fun _ _ _ _ j => ih _ _ _ _ _ _ j) (fun _ d => En.lost _ _ _ _ _ d)
      (fun _ => Rat.le_refl) fun _ _ _ => En.stable_const 0) (le_of_eq' (E_zero _))
theorem heardA_of (St : AllSteps K) : StmtHeardA K := fun cd U cap np nk cm A sm => by
  rw [En.rplayA_eq cd U cap np nk cm false sm]
  exact E_le_const _ Rat.le_refl fun E _ => tail_le (c := ⟨cd, U, cap, E, np, nk, cm, false, sm⟩) St
    (fin := bared E) (last := fun o : Cmt × Pl => upC (pleadA o.1 o.2)) (fun o a _ _ _ R => by
      have := plead_le (a := a) rfl R o.1 o.2
      unfold En.valL at this ⊢
      exact this) (A E) _ _ _ _ _ (En.joint0 _ U)

end E2E.AC
