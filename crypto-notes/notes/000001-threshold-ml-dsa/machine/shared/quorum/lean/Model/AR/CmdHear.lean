import Model.AR.FaceX
import Model.AR.HrC
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {p : Party} {D : RDisk}

theorem go_hear (R : RInv c s x σ z) (nf : ¬ Corrupted c.U p) (hD : D ∈ s.disk p) {b : AK.LSt K} (eb : b = x.2.L) (q : Hear) :
    Go c s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) (hearOn (agreesS b) (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) x z
      fun a _ => a.isCut = false := by
  have lt : ∀ l ∈ fellows (c.U.com p.1) (oldId p.2), D.pk l < x.1.names.length := fun l hl => by
    obtain ⟨w, rfl, a, b⟩ := fellow hl; exact (R.inv.toInv0.base.keys p nf D hD w a b).1
  have sp : ∀ l ∈ fellows (c.U.com p.1) (oldId p.2), ∀ y, Grow x y → isVal (y.1.name (D.pk l)) = true ∨ isPair (y.1.name (D.pk l)) = true :=
    fun l hl y g => by
      rw [g.name (lt l hl)]
      obtain ⟨w, rfl, a, b⟩ := fellow hl
      exact (R.inv.toInv0.base.keys p nf D hD w a b).2.2.imp_right fun ⟨_, _, _, _, _, _, _, q⟩ => by rw [q]; rfl
  subst eb
  cases q with
  | row =>
    refine (Go.plain R (AllQ.each fun _ _ => (tame_runHash ..).map _) (.triv _)).bind fun fps _ _ R _ _ =>
      (Go.hash R _).bind fun dg _ _ R _ h1 => (Go.hash R _).bind fun cx _ _ R g h2 => (go_notes R _ _ _ ?_).map fun _ _ _ => rfl
    exact ⟨_, _, _, h2, fun _ _ _ => .inr ⟨_, _, _, g.hs h1⟩⟩
  | accuse st tk =>
    refine .ite (fun _ => .ret R rfl) fun t => ?_
    obtain ⟨_, _, t3, t4⟩ := Classical.not_not.1 t
    have l := lt _ t3
    refine (go_ticketed R _ t4 tk).bind fun a _ _ R1 g1 p1 => .ite (fun _ => .ret R1 rfl) fun e => ?_
    refine (go_agrees R1 (shut_grow g1 l).symm (sp _ t3 _ g1) fun _ _ _ _ u => by
      rw [g1.name l]; exact (p1 (Classical.not_not.1 e) _ _ _ _ u).imp (·.grow g1) (·.grow g1)).bind fun a _ _ R2 g2 p2 => .ite (fun _ => .ret R2 rfl) fun e => ?_
    refine (go_printed R2 _ _).bind fun _ _ _ R3 g3 _ => .ite (fun _ => .ret R3 rfl) fun _ =>
      (Go.hash R3 _).bind fun dg _ _ R4 g4 h1 => (Go.hash R4 _).bind fun cx _ _ R5 g5 h2 => (go_notes R5 _ _ _ ?_).map fun _ _ _ => rfl
    have g := (g3.trans g4).trans g5
    refine ⟨_, _, _, h2, fun w ew _ => .inl ⟨D, by rw [old_one ew]; exact hD, st, rfl, g5.hs h1, (g2.trans g).lt (g1.lt l), ?_⟩⟩
    rw [(g2.trans g).name (g1.lt l)]; exact (p2.1 (Bool.eq_false_iff.2 e)).grow g
  | witness i j dg t =>
    refine .ite (fun _ => .ret R rfl) fun u => (Go.hash R _).bind fun cx _ _ R1 _ h1 => ?_
    have m := (Classical.not_not.1 u).1
    refine (go_note R1 nf hD m cx i t).bind fun a _ _ R2 g p1 => .ite (fun _ => .ret R2 rfl) fun e => (go_notes R2 _ _ _ ?_).map fun _ _ _ => rfl
    obtain ⟨w, rfl, _⟩ := fellow m
    cases hw : (c.U.com p.1).bad w with
    | false => exact p1 (Classical.not_not.1 e) w rfl hw
    | true => exact ⟨_, _, _, g.hs h1, fun w' ew b => by rw [old_one ew, hw] at b; cases b⟩
  | «show» st sl =>
    refine .ite (fun _ => .ret R rfl) fun t => ?_
    obtain ⟨_, t2, t3, _⟩ := Classical.not_not.1 t
    have l := lt _ t3
    refine (Go.hash R _).bind fun dg _ _ R1 g1 h1 => (Go.hash R1 _).bind fun cx _ _ R2 g2 h2 =>
      (go_vouched R2 nf hD cx st.i sl).bind fun a _ _ R3 g3 p1 => .ite (fun _ => .ret R3 rfl) fun e =>
      (go_printed R3 _ _).bind fun _ y _ R4 g4 _ => .ite (fun _ => .ret R4 rfl) fun _ => ?_
    have g := ((g1.trans g2).trans g3).trans g4
    have df : Hot y (y.1.name (D.pk st.i)) ∨ Differs y (y.1.name (D.pk st.i)) st := Classical.or_iff_not_imp_left.2 fun nh hv => by
      obtain ⟨w, ew, a1, a2⟩ := fellow t3
      have hw : (c.U.com p.1).bad w = false := Bool.eq_false_iff.2 fun q => nh (ew ▸ R4.inv.toInv0.base.bad p nf D hD w a1 a2 q)
      have r := (p1 (Classical.not_not.1 e) w ew hw).grow g4
      rw [ew] at r
      have := r.differs R4 nf hD (((g2.trans g3).trans g4).hs h1) ((g3.trans g4).hs h2) t2 a2 a1 hw
      rw [← ew] at this; exact this hv
    refine (go_agrees R4 (shut_grow g l).symm (sp _ t3 _ g) fun _ _ _ _ _ => df).bind fun a y' _ R5 g5 p2 => .ite (fun _ => .ret R5 rfl) fun e => ?_
    by_cases ht : Hot y (y.1.name (D.pk st.i))
    · exact (Tri.tell ⟨by rw [g5.name (g.lt l)]; exact ht.grow g5, sp _ t3 _ (g.trans g5)⟩ R5.inv.same R5.inv.sound).mono
        (fun _ _ _ _ q => ⟨q.1, R5.both q.2.1 (.of_eq (by rw [q.2.2.2.1]) _), q.2.1.grow, by obtain ⟨_, r⟩ := q.2.2.2.2; rw [r]; rfl⟩) fun _ _ d => d
    · rw [p2.2 (df.resolve_left ht) (Bool.eq_false_iff.2 fun q => ht (.ofVal q))] at e; exact absurd nofun e
  | held i dg sl =>
    exact .ite (fun _ => .ret R rfl) fun _ => (Go.hash R _).bind fun cx _ _ R1 _ _ => (go_vouched R1 nf hD cx i sl).map fun _ _ _ => rfl
attribute [local irreducible] hearOn in
theorem go_rhear (R : RInv c s x σ z) (nf : ¬ Corrupted c.U p) (name : Y) (q : Hear) :
    Go c s σ (rhear c.U s p name q) (rhearBy (agreesS z.x.2.L) c.U σ.w p name q) x z fun a _ => a.isCut = false := by
  have e : (σ.w.disk p).find? (·.name = name) = ((s.disk p).find? (·.name = name)).map eraseD := by
    rw [R.shadow]; exact List.find?_map ..
  unfold rhear rhearBy
  rw [e]
  cases f : (s.disk p).find? (·.name = name) with
  | none => exact .ret R rfl
  | some D =>
    obtain rfl : D.name = name := by simpa using List.find?_some f
    simp only [Option.map_some, eraseD]
    exact .ite (fun _ => go_hear R nf (List.mem_of_find?_eq_some f) (by rw [R.inv.same.rest]) q) fun _ => .ret R rfl
theorem hr_at {α β : Type} {F : α → SB K → Prop} {T : BP K α} {T' V : M K β} {Q} (e : V z.x = T' z.x) (h : Tri c F T T' x z Q) :
    Tri c F T V x z Q := by
  unfold Tri runR at h ⊢; rw [e]; exact h
attribute [local irreducible] rhear rhearBy loc in
theorem uncut_hear (c : Cx) (p : Party) (name : Y) (q : Hear) : Uncut (K := K) c (.hear p name q) := fun s x σ z R _ nf => by
  simp only [rstep, sstep0, Prog.map]
  refine hr_at (T' := (loc c.cd c.nk c.cm σ (rhearBy (agreesS z.x.2.L) c.U σ.w p name q)).bind fun a => .ret (a, σ)) rfl ?_
  exact Tri.bind (Tri.no (go_rhear R (nf p rfl) name q)) fun a y b v u => Tri.ret ⟨⟨u.1, u.2.1⟩, u.2.2.2⟩
theorem keeps_hear (c : Cx) (p : Party) (name : Y) (q : Hear) : Keeps (K := K) c (.hear p name q) := fun s x σ z R cl nf =>
  (uncut_hear c p name q s x σ z R cl nf).mono (fun _ _ _ _ h => h.1) fun _ _ d => d

end E2E.AR
