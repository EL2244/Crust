import Model.TR.HrN
import Model.TR.HrC
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {p : Party} {D : RDisk}

theorem go_hear (R : RInv c s x σ z) (hD : D ∈ s.disk p) {b : ISt K} (eb : ∀ k, b.name k = x.1.name k) (q : Hear) :
    Go c s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) (hearOn (agreesS b) (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) x z
      fun a _ => a.isCut = false := by
  have lt : ∀ l ∈ fellows (c.U.com p.1) (oldId p.2), D.pk l < x.1.names.length := fun l hl => by
    obtain ⟨w, rfl, a, b⟩ := fellow hl; exact (R.inv.toInv0.base.keys p D hD w a b).1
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
    refine (go_agrees R1 ((eb _).trans (g1.name l).symm) fun _ _ _ _ u => by
      rw [g1.name l]; exact (p1 (Classical.not_not.1 e) _ _ _ _ u).grow g1).bind fun a _ _ R2 g2 p2 => .ite (fun _ => .ret R2 rfl) fun e => ?_
    refine (go_printed R2 _ _).bind fun _ _ _ R3 g3 _ => .ite (fun _ => .ret R3 rfl) fun _ =>
      (Go.hash R3 _).bind fun dg _ _ R4 g4 h1 => (Go.hash R4 _).bind fun cx _ _ R5 g5 h2 => (go_notes R5 _ _ _ ?_).map fun _ _ _ => rfl
    have g := (g3.trans g4).trans g5
    refine ⟨_, _, _, h2, fun w ew _ => .inl ⟨D, by rw [old_one ew]; exact hD, st, rfl, g5.hs h1, (g2.trans g).lt (g1.lt l), ?_⟩⟩
    rw [(g2.trans g).name (g1.lt l)]; exact (p2.1 (Bool.eq_false_iff.2 e)).grow g
  | witness i j dg t =>
    refine .ite (fun _ => .ret R rfl) fun u => (Go.hash R _).bind fun cx _ _ R1 _ h1 => ?_
    have m := (Classical.not_not.1 u).1
    refine (go_note R1 hD m cx i t).bind fun a _ _ R2 g p1 => .ite (fun _ => .ret R2 rfl) fun e => (go_notes R2 _ _ _ ?_).map fun _ _ _ => rfl
    obtain ⟨w, rfl, _⟩ := fellow m
    cases hw : (c.U.com p.1).bad w with
    | false => exact p1 (Classical.not_not.1 e) w rfl hw
    | true => exact ⟨_, _, _, g.hs h1, fun w' ew b => by rw [old_one ew, hw] at b; cases b⟩
  | «show» st sl =>
    refine .ite (fun _ => .ret R rfl) fun t => ?_
    obtain ⟨_, t2, t3, _⟩ := Classical.not_not.1 t
    have l := lt _ t3
    refine (Go.hash R _).bind fun dg _ _ R1 g1 h1 => (Go.hash R1 _).bind fun cx _ _ R2 g2 h2 =>
      (go_vouched R2 hD cx st.i sl).bind fun a _ _ R3 g3 p1 => .ite (fun _ => .ret R3 rfl) fun e =>
      (go_printed R3 _ _).bind fun _ y _ R4 g4 _ => .ite (fun _ => .ret R4 rfl) fun _ => ?_
    have g := ((g1.trans g2).trans g3).trans g4
    have df : Differs y (y.1.name (D.pk st.i)) st := fun hv => by
      obtain ⟨w, ew, a1, a2⟩ := fellow t3
      have hw : (c.U.com p.1).bad w = false := Bool.eq_false_iff.2 fun q => by
        rw [ew, R4.inv.toInv0.base.bad p D hD w a1 a2 q] at hv; cases hv
      have r := (p1 (Classical.not_not.1 e) w ew hw).grow g4
      rw [ew] at r
      have := r.differs R4 hD (((g2.trans g3).trans g4).hs h1) ((g3.trans g4).hs h2) t2 a2 hw
      rw [← ew] at this; exact this hv
    refine (go_agrees R4 ((eb _).trans (g.name l).symm) fun _ _ _ _ _ => df).bind fun a y' _ R5 g5 p2 => .ite (fun _ => .ret R5 rfl) fun e => ?_
    rcases val_or (y.1.name (D.pk st.i)) with ⟨v, hv⟩ | hv
    · exact (Tri.tell ((g5.name (g.lt l)).trans hv) R5.inv.same R5.inv.sound).mono
        (fun _ _ _ _ q => ⟨q.1, R5.both q.2.1 (.of_eq (by rw [q.2.2.2.1]) _), q.2.1.grow, by rw [q.2.2.2.2]; rfl⟩) fun _ _ d => d
    · rw [p2.2 df hv] at e; exact absurd nofun e
  | held i dg sl =>
    exact .ite (fun _ => .ret R rfl) fun _ => (Go.hash R _).bind fun cx _ _ R1 _ _ => (go_vouched R1 hD cx i sl).map fun _ _ _ => rfl
attribute [local irreducible] hearOn in
theorem go_rhear (R : RInv c s x σ z) (name : Y) (q : Hear) :
    Go c s σ (rhear c.U s p name q) (rhearBy (agreesS z.x.1) c.U σ.w p name q) x z fun a _ => a.isCut = false := by
  have e : (σ.w.disk p).find? (·.name = name) = ((s.disk p).find? (·.name = name)).map eraseD := by
    rw [R.shadow]; exact List.find?_map ..
  unfold rhear rhearBy
  rw [e]
  cases f : (s.disk p).find? (·.name = name) with
  | none => exact .ret R rfl
  | some D =>
    obtain rfl : D.name = name := by simpa using List.find?_some f
    simp only [Option.map_some, eraseD]
    exact .ite (fun _ => go_hear R (List.mem_of_find?_eq_some f) R.inv.same.name q) fun _ => .ret R rfl
attribute [local irreducible] rhear rhearBy loc in
theorem uncut_hear (c : Cx) (p : Party) (name : Y) (q : Hear) : Uncut (K := K) c (.hear p name q) := fun s x σ z R => by
  simp only [rstep, sstep0, sHear, Prog.map]
  exact Tri.get (Tri.bind (Tri.no (go_rhear R name q)) fun a y b v u => Tri.ret ⟨⟨u.1, u.2.1⟩, u.2.2.2⟩)
theorem keeps_hear (c : Cx) (p : Party) (name : Y) (q : Hear) : Keeps (K := K) c (.hear p name q) := fun s x σ z R =>
  (uncut_hear c p name q s x σ z R).mono (fun _ _ _ _ h => h.1) fun _ _ d => d
theorem nocut_of_keeps (K : Kem1) [Tb K] (h : ∀ (c : Cx) (q : RCmd K), Keeps c q) : StmtNoCut K (boxFSys K) :=
  fun cd U cap np nk cm named _ A A' fin sm st => nocut_of K (fun c q => by
    cases q <;> first | exact uncut_hear c _ _ _ | exact (h c _).uncut rfl) cd U cap np nk cm named A A' fin sm st

end E2E.TR
