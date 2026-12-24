import Coordinator.FMeek
import Coordinator.FClaim
import Coordinator.DMain
/-! The finding at the end of a phase. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' : PhaseCoord} {i u : Place} {X Z : List Place}
  {j k n : Nat} {a : Bytes} {late : Bool} {b : Bat}
variable {t t' : Pit}

def GoalI (s : Sheet) (X Z : List Place) (i : Place) (t : Pit) : Prop := Owes X Z (t.D.partySlot i) ∨
  (t.D.over = true → back s.I t.D.chalIx = [] ∨ (t.D.partySlot i).sent = true) ∧ (t.D.over = false → BarI X Z t.D i (min t.lates 6))
section
variable (F : Face o U s hon P V) (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i)
  (hZ : Z.Nodup ∧ Z ⊆ s.S ∧ WideS s Z ∧ X ⊆ Z ∧ (false = true → Z ⊆ X)) (hi : i ∈ Z ∧ i ∉ X)
include F hX hZ hi
theorem goali_move (f : Form o s t) (l : Bond o U s hon P V X t) (mv : Moved o U s hon X t t') (cm : CalmV o s V t'.D) (op : Open X Z t')
    (G : Goal s X Z false t) (H : GoalI s X Z i t) : GoalI s X Z i t' := by
  obtain ⟨f', g, kp⟩ := form_move F.sheet f mv
  have m := hZ.2.1 hi.1
  have xs : X ⊆ s.S := fun u hu => (hX.2.2 u hu).1
  rcases mv with rfl | ⟨u, a, e, -⟩ | ⟨late, N, lk, e⟩
  · exact H
  · refine H.imp (fun c => e.D ▸ c.take f.wf m) fun c => ?_
    obtain ⟨h', y, z, -⟩ := take_eq (o := o) (s := s) (D := t.D) (i := u) (a := a)
    simp only [Prod.mk.injEq] at z
    have ov : t'.D.over = t.D.over := by rw [e.D, y]; rfl
    rw [ov, e.rest.2.2.1]
    refine ⟨fun v => by rw [e.D, take_off (.inl v)]; exact c.1 v, fun v => (c.2 v).mono f.wf f'.wf g m ?_⟩
    rw [e.D, y]
    by_cases c : i = u
    · rw [c, put_self]; exact ⟨z.2.1, z.2.2.2.1, z.2.2.2.2.2.1⟩
    · rw [put_ne c]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨wN, -, -, g', -⟩ := e.mid F.sheet f
  have gl : t'.D.over = N.over ∧ t'.D.chalIx = N.chalIx := by rw [e.D.1]; exact ⟨rfl, rfl⟩
  obtain ⟨_, _, si, -⟩ := act_dialed (s := s) (D := N) lk i
  rw [← e.D.1] at si
  suffices k : Owes X Z (N.partySlot i) ∨ (N.over = true → back s.I N.chalIx = [] ∨ (N.partySlot i).sent = true) ∧
      (N.over = false → BarI X Z N i (min t'.lates 6)) from k.imp (fun c => e.D.1 ▸ c.dialed lk) fun c =>
    ⟨fun v => by rw [gl.2, si]; exact c.1 (gl.1 ▸ v), fun v => (c.2 (gl.1 ▸ v)).mono wN f'.wf g' m (by rw [si]; exact ⟨rfl, rfl, rfl⟩)⟩
  rcases e.how with ⟨v, rfl⟩ | ⟨ov, ac⟩
  · exact H.imp_right fun c => ⟨c.1, fun y => absurd (v.symm.trans y) nofun⟩
  obtain ⟨wE, gT, gD, qE, oE, -, lE, aE⟩ := mid_facts (late := late) f.wf f.quiet
  replace oE := oE.trans ov
  have gE := (ac.wf F.sheet wE oE).2.trans g'
  have cT := cm.mono (gT.trans gE)
  have lm := link_mid F f l e ov cT
  have om := Open.back (t := { t with D := mark s (think o s t.D) late, kept := t'.kept }) gE id op
  have cl : Closed (mark s (think o s t.D) late) X := mark_closed (think_closed F f.wf l.1 cT hX)
  have rw' : RowShut X (mark s (think o s t.D) late) i := think_row F f.wf l.1 cT hX m
  have ow : Owes X Z (t.D.partySlot i) → Owes X Z ((mark s (think o s t.D) late).partySlot i) := fun c => c.think f.wf
  generalize mark s (think o s t.D) late = E at *
  have hz : X ⊆ Z ∧ ∀ u ∈ Z, (E.partySlot u).named = false ∧ (E.partySlot u).late = false := ⟨hZ.2.2.2.1, fun u hu => ⟨(om.2 u hu).1, (om.2 u hu).2.1⟩⟩
  by_cases no : Owes X Z (E.partySlot i)
  · exact .inl (no.act wE m (fun u hu => (hz.2 u (hz.1 hu)).1) ac)
  have C : Crew s hon V X Z E := ⟨hX, ⟨hZ.1, hZ.2.1, hZ.2.2.1, fun i hi u hu => (om.2 u hu).2.2 i hi⟩, fun i hi =>
    let z := (lm.2 i (hX.2.2 i hi).1 (hX.2.2 i hi).2).crew op.1 hi; ⟨z.1, z.2.1⟩⟩
  have B : Bar X Z E (min t.lates 8) := (G.2.1 ov).mono f.wf wE gD xs fun u _ => ⟨(aE u).2.1, (aE u).1.2.2.2.2.2.1, (aE u).1.2.2.2.1⟩
  have BI := ((H.resolve_left fun c => no (ow c)).2 ov).mono f.wf wE gD m ⟨(aE i).2.1, (aE i).1.2.2.2.2.2.1, (aE i).1.2.2.2.1⟩
  have rs : late = true → ¬ Stop s E → ∀ u ∈ Z, ¬ waits E (E.partySlot u) := fun x y u hu => (aE u).2.2.2 (hZ.2.1 hu) y x (hz.2 u hu).2
  have l1 := f.lates.1 ov
  have ct := e.count.2.1
  refine .inr ⟨fun v => ?_, fun v => ?_⟩
  · by_cases ns : Stop s E
    · exact .inl (ac.done.2.1 ▸ (ns.resolve_left (by rw [lm.1.chalIx.1]; nofun)).2)
    refine .inr (bari_end F wE lm.1 C oE ac hz hi no cl rw' v ns (rs · ns) fun y => ?_)
    split at lE
    · next z => exact ⟨z.2, by rwa [show min t.lates 6 = 6 by omega] at BI⟩
    · omega
  · have ns : ¬ Stop s E := fun y => by rw [ac.ends (.inl y)] at v; cases v
    by_cases c : min t'.lates 6 = min t.lates 6
    · rw [c]; exact bari_keep F wE lm.1 C oE ac hz hi no (by omega) BI
    cases late
    · exact absurd (by rw [ct]; rfl) c
    simp only [Bool.toNat_true] at ct
    rw [show min t'.lates 6 = min t.lates 6 + 1 by omega]
    rw [show min t.lates 8 = min t.lates 6 by omega] at B
    exact bari_step F wE lm.1 C oE ac hz hi no cl rw' v (rs rfl ns) (by omega) B BI
theorem goali_run (l : List Move) : let t := l.foldl (Pit.move o U s hon X) (.start s P); CalmV o s V t.D → Open X Z t → GoalI s X Z i t :=
  fun c op => (ride F (fun t => Goal s X Z false t ∧ GoalI s X Z i t) (Open X Z) (fun _ _ => Open.back)
    (fun _ _ f l mv cm op G => ⟨goal_move F hX hZ f l mv cm op G.1, goali_move F hX hZ hi f l mv cm op G.1 G.2⟩) l form_start (link_start F)
    ⟨⟨nofun, fun _ _ _ => .inr trivial, fun _ y => absurd y (by decide : ¬ 8 ≤ 0)⟩, .inr ⟨nofun, fun _ => .inr trivial⟩⟩ c op).2.2
end
theorem idx_at (hi : i ∈ s.S) : s.S.idxOf i < s.S.length ∧ s.at (s.S.idxOf i) = i := by
  have l := List.idxOf_lt_length_of_mem hi
  exact ⟨l, by rw [Sheet.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, List.getElem_idxOf]; rfl⟩
/-- At the end the report shows the marks of the coordinator. -/
theorem clear_iff (hs : SOk s) (f : Form o s t) (ne : t.told ≠ []) (ov : t.D.over = true) :
    i ∈ clear s t.told ↔ i ∈ s.S ∧ (t.D.partySlot i).named = false ∧ (t.D.partySlot i).late = false := by
  obtain ⟨N, e, -, -, -, k⟩ := f.told.resolve_left fun c => ne c.1
  rw [clear, List.mem_filter, decide_eq_true_iff]
  refine and_congr_right fun hi => ?_
  obtain ⟨a, b⟩ := idx_at hi
  obtain ⟨r1, r2, -⟩ := report_at (s := s) (D := N) (Nat.lt_of_lt_of_le a hs.f.2.2.2)
  rw [e, r1, r2, if_pos a, if_pos a, b, ((k i).2 ov).1, ((k i).2 ov).2]
  cases (t.D.partySlot i).named <;> cases (t.D.partySlot i).late <;> simp
theorem found : Found := by
  intro o U s hon X P b l B ex t Z cm hh
  have F := face B
  have c := calm_of B cm
  obtain ⟨f, L⟩ := link_run (X := X) F l
  replace L := L c
  refine ⟨claims_sound B F ex f.wf L.1 hh (own_run F.sheet l), fun nd kp hX => ⟨fun i hi k Q nm fp q hf =>
    claims_few B F ex f.wf L.1 hh (own_run F.sheet l) (hX i hi) ((L.2 i (hX i hi).1 (hX i hi).2).crew kp hi).2.1 nm q hf, fun big ov wd no => ?_⟩⟩
  have W := fun hZ => won_run (X := X) (Z := Z) (b := false) F ⟨nd, big, hX⟩ hZ l c
  have I := fun hZ i hi => goali_run (X := X) (Z := Z) (i := i) F ⟨nd, big, hX⟩ hZ hi l c
  have ne : t.told ≠ [] := fun e => ov (by rw [e]; rfl)
  obtain ⟨a0, a1, a2, -, a4⟩ := (told_facts F.sheet f).2.2.2.resolve_left fun e => ne e.1
  have cz : ∀ {i}, i ∈ Z ↔ _ := clear_iff F.sheet f ne (a2.1 ov)
  have zn : Z.Nodup := F.sheet.nodup.sublist List.filter_sublist
  clear_value Z
  unfold t at *
  clear cm c hh
  generalize tru o U s hon P b = V at *
  generalize l.foldl (Pit.move o U s hon X) (.start s P) = r at *
  have hZ : Z.Nodup ∧ Z ⊆ s.S ∧ WideS s Z ∧ X ⊆ Z ∧ (false = true → Z ⊆ X) := ⟨zn, fun _ m => (cz.1 m).1, wd,
    fun i m => cz.2 ⟨(hX i m).1, pg_named L.1 (hX i m).1 (hX i m).2, ((L.2 i (hX i m).1 (hX i m).2).crew kp m).1⟩, nofun⟩
  have op : Open X Z r := ⟨kp, fun u hu => ⟨(cz.1 hu).2.1, (cz.1 hu).2.2, fun i hi => Bool.eq_false_iff.2 fun y =>
    no i hi u hu ⟨(hX i hi).1, (((f.wf.partySlot i (hX i hi).1).said u).1 y).1, by decide, y, .inl rfl⟩⟩⟩
  obtain ⟨⟨w1, w2⟩, -⟩ := W hZ op (.inl (a2.1 ov))
  refine ⟨a1.2 w1, fun i hi bk ky => ?_⟩
  have m := (cz.1 hi).1
  have q := f.wf.partySlot i m
  rw [List.headD_eq_head?_getD, a0] at bk
  have pk := picks_ne f.wf F.sheet (Nat.lt_of_not_le fun y => bk (F.sheet.n.2.2 _ y))
  have ns : (r.D.partySlot i).sent ≠ true := fun y => (a4 _ (idx_at m).1).2 (by rw [(idx_at m).2]; exact y) ky
  rcases I hZ i ⟨hi, fun x => ns (w2.resolve_left bk i x)⟩ op with (⟨u, hu, y | ⟨j, y⟩⟩ | ⟨k, hk, y⟩) | y
  · exact .inl ⟨0, by simp, u, hu, m, ((q.said u).1 y).1, by decide, y, .inl rfl⟩
  · have z := q.marks j u (.inr y)
    have := (f.wf.up.2 j z.2.2.2.2).1
    have := F.sheet.n.2.1
    exact .inl ⟨3 + j, by simp only [List.mem_cons]; omega, u, hu, m, z.1, by omega, y, .inr pk⟩
  · exact .inr ⟨1 + k, by simp only [List.mem_cons]; omega, fun u hu => ⟨m, ((q.said u).2 k hk (y u hu).1).1, by omega, (y u hu).1, .inr pk⟩⟩
  · exact ((y.1 (a2.1 ov)).elim bk ns).elim
end Threshold.Moulin.Out.F
