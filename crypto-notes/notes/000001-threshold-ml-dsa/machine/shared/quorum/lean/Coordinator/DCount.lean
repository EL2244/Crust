import Coordinator.DWalk
/-! Eight waves at which the good holders have answered give the outcome. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {Z : List Place} {t t' : Pit} {m : Move} {x : Option SP} {c : Bytes}
variable {b : Bool}

/-- Waves at which the good holders had answered, or waves after a deadline. -/
def cnt (b : Bool) (t : Pit) : Nat := if b then t.full else t.lates
def Open (X Z : List Place) (t : Pit) : Prop :=
  t.kept = true ∧ ∀ u ∈ Z, (t.D.partySlot u).named = false ∧ (t.D.partySlot u).late = false ∧ ∀ i ∈ X, (t.D.partySlot i).said 0 u = false
def Goal (s : Sheet) (X Z : List Place) (b : Bool) (t : Pit) : Prop :=
  (t.D.over = true → Won s X t.D) ∧ (t.D.over = false → Bar X Z t.D (min (cnt b t) 8)) ∧ (s.S ⊆ X → 8 ≤ cnt b t → t.D.over = true)
theorem Open.back (g : Grow t.D t'.D) (k : t'.kept = true → t.kept = true) (p : Open X Z t') : Open X Z t :=
  have z : ∀ {x y : Bool}, (x = true → y = true) → y = false → x = false := fun a c => Bool.eq_false_iff.2 fun v => by rw [a v] at c; cases c
  ⟨k p.1, fun u hu => ⟨z (g.partySlot u).flags.1 (p.2 u hu).1, z (g.partySlot u).flags.2.1 (p.2 u hu).2.1,
    fun i hi => z ((g.partySlot i).marks 0 u).2.1 ((p.2 u hu).2.2 i hi)⟩⟩
section
variable (F : Face o U s hon P V) (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i)
  (hZ : Z.Nodup ∧ Z ⊆ s.S ∧ WideS s Z ∧ X ⊆ Z ∧ (b = true → Z ⊆ X))
include F hX hZ
theorem goal_move (f : Form o s t) (l : Bond o U s hon P V X t) (mv : Moved o U s hon X t t') (cm : CalmV o s V t'.D) (op : Open X Z t')
    (G : Goal s X Z b t) : Goal s X Z b t' := by
  obtain ⟨f', g, kp⟩ := form_move F.sheet f mv
  have xs : X ⊆ s.S := fun u hu => (hX.2.2 u hu).1
  rcases mv with rfl | ⟨i, a, e, -⟩ | ⟨late, N, lk, e⟩
  · exact G
  · obtain ⟨h', y, z, -⟩ := take_eq (o := o) (s := s) (D := t.D) (i := i) (a := a)
    simp only [Prod.mk.injEq] at z
    have ov : t'.D.over = t.D.over := by rw [e.D, y]; rfl
    have ct : cnt b t' = cnt b t := by unfold cnt; rw [e.rest.2.1, e.rest.2.2.1]
    unfold Goal
    rw [ov, ct]
    refine ⟨fun v => (G.1 v).mono f.wf g xs, fun v => (G.2.1 v).mono f.wf f'.wf g xs fun u _ => ?_, G.2.2⟩
    rw [e.D, y]
    by_cases c : u = i
    · rw [c, put_self]; exact ⟨z.2.1, z.2.2.2.1, z.2.2.2.2.2.1⟩
    · rw [put_ne c]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨wN, -, -, g', -⟩ := e.mid F.sheet f
  have gl : t'.D.over = N.over := by rw [e.D.1]; rfl
  rcases e.how with ⟨v, -⟩ | ⟨ov, ac⟩
  · have v' := g.flags.2.1 v
    exact ⟨fun _ => (G.1 v).mono f.wf g xs, fun y => absurd (v'.symm.trans y) nofun, fun _ _ => v'⟩
  obtain ⟨wE, gT, gD, qE, oE, -, lE, aE⟩ := mid_facts (late := late) f.wf f.quiet
  replace oE := oE.trans ov
  have gE := (ac.wf F.sheet wE oE).2.trans g'
  have cT := cm.mono (gT.trans gE)
  have lm := link_mid F f l e ov cT
  have om := Open.back (t := { t with D := mark s (think o s t.D) late, kept := t'.kept }) gE id op
  have cl : Closed (mark s (think o s t.D) late) X := mark_closed (think_closed F f.wf l.1 cT hX)
  generalize mark s (think o s t.D) late = E at *
  have C : Crew s hon V X Z E := ⟨hX, ⟨hZ.1, hZ.2.1, hZ.2.2.1, fun i hi u hu => (om.2 u hu).2.2 i hi⟩, fun i hi =>
    let z := (lm.2 i (hX.2.2 i hi).1 (hX.2.2 i hi).2).crew op.1 hi; ⟨z.1, z.2.1⟩⟩
  have hz : X ⊆ Z ∧ ∀ u ∈ Z, (E.partySlot u).named = false ∧ (E.partySlot u).late = false := ⟨hZ.2.2.2.1, fun u hu => ⟨(om.2 u hu).1, (om.2 u hu).2.1⟩⟩
  have B := (G.2.1 ov).mono f.wf wE gD xs fun u _ => ⟨(aE u).2.1, (aE u).1.2.2.2.2.2.1, (aE u).1.2.2.2.1⟩
  have rs : late = true → ¬ Stop s E → ∀ u ∈ Z, ¬ waits E (E.partySlot u) := fun x y u hu => (aE u).2.2.2 (hZ.2.1 hu) y x (hz.2 u hu).2
  have l1 := f.lates.1 ov
  have l2 := f.lates.2 (kp op.1)
  have B' : N.over = false → Bar X Z N (min (cnt b t') 8) := fun v => by
    have ns : ¬ Stop s E := fun y => by rw [ac.ends (.inl y)] at v; cases v
    have ct : cnt b t' = cnt b t ∨ cnt b t' = cnt b t + 1 ∧ ∀ u ∈ Z, ¬ waits E (E.partySlot u) := by
      unfold cnt
      cases b
      · cases late
        · exact .inl e.count.2.1
        · exact .inr ⟨e.count.2.1, rs rfl ns⟩
      by_cases all : ∀ i ∈ X, t.queue i = []
      · refine .inr ⟨e.count.1.trans (by rw [if_pos all]; rfl), fun u hu y => y.1 ((aE u).1.1.trans (Classical.byContradiction fun c => ?_))⟩
        have m := hZ.2.2.2.2 rfl hu
        have := ((l.2 u (hX.2.2 u m).1 (hX.2.2 u m).2).line ov).1 c
        rw [all u m] at this; cases this
      · exact .inl (e.count.1.trans (by rw [if_neg all]; rfl))
    by_cases c : min (cnt b t') 8 = min (cnt b t) 8
    · rw [c]; exact bar_keep F wE lm.1 C oE ac cl B
    · obtain ⟨c1, c2⟩ := ct.resolve_left fun y => c (by rw [y])
      rw [show min (cnt b t') 8 = min (cnt b t) 8 + 1 by omega]
      exact bar_step F wE lm.1 C oE ac cl hz v c2 (by omega) B
  unfold Goal
  rw [gl]
  refine ⟨fun v => (bar_end F wE lm.1 C oE ac cl hz v rs fun y => ?_).mono wN g' xs, fun v => (B' v).mono wN f'.wf g' xs fun u _ => ?_,
    fun x y => Classical.byContradiction fun v => v ?_⟩
  · have : 8 ≤ cnt b t := by unfold cnt; split at lE <;> split <;> omega
    rwa [show min (cnt b t) 8 = 8 by omega] at B
  · obtain ⟨_, _, y, -⟩ := act_dialed (s := s) (D := N) lk u
    rw [e.D.1, y]; exact ⟨rfl, rfl, rfl⟩
  · have z := B' (Bool.eq_false_iff.2 v)
    rw [show min (cnt b t') 8 = 8 by omega] at z
    have z := z.won (by have := hX.2.1; omega)
    exact all_over F.sheet wE oE qE ac z.1 fun i hi => z.2 i (x hi)
/-- **The end, or eight waves, give the outcome and the keys.** -/
theorem won_run (l : List Move) : let t := l.foldl (Pit.move o U s hon X) (.start s P); CalmV o s V t.D → Open X Z t →
    t.D.over = true ∨ 8 ≤ cnt b t → Won s X t.D ∧ (s.S ⊆ X → t.D.over = true) := by
  intro t c op z
  have st : cnt b (.start s P) = 0 := by unfold cnt; split <;> rfl
  have G := (ride F (Goal s X Z b) (Open X Z) (fun _ _ => Open.back) (fun _ _ => goal_move F hX hZ) l form_start (link_start F)
    ⟨nofun, fun _ i _ => .inr (by rw [st]; trivial), fun _ y => by omega⟩ c op).2
  by_cases v : t.D.over = true
  · exact ⟨G.1 v, fun _ => v⟩
  have y := z.resolve_left v
  have B : Bar X Z t.D (min (cnt b t) 8) := G.2.1 (Bool.eq_false_iff.2 v)
  rw [show min (cnt b t) 8 = 8 by omega] at B
  exact ⟨(B.won (by have := hX.2.1; omega)).imp_right .inr, fun x => G.2.2 x y⟩
end
theorem link_run (F : Face o U s hon P V) (l : List Move) : let t := l.foldl (Pit.move o U s hon X) (.start s P)
    Form o s t ∧ (CalmV o s V t.D → Bond o U s hon P V X t) :=
  ⟨(form_run F.sheet l form_start).1, fun c => (ride F (fun _ => True) (fun _ => True) (fun _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id) l form_start
    (link_start F) trivial c trivial).1⟩
end Threshold.Moulin.Out
