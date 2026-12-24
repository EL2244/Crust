import Coordinator.DCount
import Coordinator.DFaceA
import Coordinator.DFaceB
import Coordinator.DStands
/-! The claims on the specification. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {Z : List Place} {n : Nat} {t t' : Pit} {m : Move} {Q : SP} {x : Option SP} {c : Bytes}

theorem face {b : Bat} (B : Base o U s hon P b) : Face o U s hon P (tru o U s hon P b) := ⟨fc_ok B, B.few, faceA B, faceB B, faceC B⟩
theorem mn_nat {x : Bool} : x.toNat ≠ 0 ↔ x = true := by cases x <;> simp
/-- What the last report tells of the state of the coordinator. -/
theorem told_facts (hs : SOk s) (f : Form o s t) :
    (∀ k, k < 128 → t.told.getD (4 + k) 0 ≠ 0 → k < s.S.length ∧ (t.D.partySlot (s.at k)).named = true) ∧ (t.told.getD 3 0 ≠ 0 → t.D.void = true) ∧
    (∀ k, k < s.S.length → t.told.getD (132 + k) 0 ≠ 0 → (t.D.partySlot (s.at k)).late = true) ∧
    (t.told = [] ∧ t.full = 0 ∧ t.lates = 0 ∨ t.told.head? = some t.D.chalIx ∧ (t.told.getD 1 0 ≠ 0 ↔ t.D.done = true) ∧
      (t.told.getD 2 0 ≠ 0 ↔ t.D.over = true) ∧ (t.D.done = true → t.told.drop 516 = t.D.sig) ∧
      ∀ k, k < s.S.length → (t.told.getD (388 + k) 0 ≠ 0 ↔ (t.D.partySlot (s.at k)).sent = true)) := by
  rcases f.told with e | ⟨N, e, -, g, ⟨e1, e2, e3⟩, e4⟩
  · rw [e.1]; exact ⟨fun _ _ c => absurd rfl c, fun c => absurd rfl c, fun _ _ c => absurd rfl c, .inl ⟨rfl, e.2⟩⟩
  obtain ⟨r0, r1, r2, r3, r4⟩ := report_head (s := s) (D := N)
  have lo : ∀ {k}, k < s.S.length → k < 128 := fun c => Nat.lt_of_lt_of_le c hs.f.2.2.2
  rw [e, r0, r1, r2, r3, r4, ← e1, ← e2, ← e3]
  refine ⟨fun k hk c => ?_, fun c => g.flags.2.2 (mn_nat.1 c), fun k hk c => ?_, .inr ⟨rfl, mn_nat, mn_nat, fun c => (g.flags.1 c).2.symm, fun k hk => ?_⟩⟩
  · rw [(report_at hk).1] at c
    split at c
    · next y => exact ⟨y, (g.partySlot _).flags.1 (mn_nat.1 c)⟩
    · exact absurd rfl c
  · rw [(report_at (lo hk)).2.1, if_pos hk] at c
    exact (g.partySlot _).flags.2.1 (mn_nat.1 c)
  · rw [(report_at (lo hk)).2.2, if_pos hk, (e4 _).1]
    exact mn_nat
theorem holds : Holds := by
  intro o U s hon X P b l B t later cm
  have F := face B
  have c := calm_of B cm
  obtain ⟨f, L⟩ := link_run (X := X) F l
  replace L := L c
  have W := fun hX hZ => won_run (X := X) (Z := X) (b := true) F hX hZ l c
  obtain ⟨t1, t2, t3, t4⟩ := told_facts F.sheet f
  have st := stands B f.wf L.1
  unfold later t
  clear cm c later t
  generalize tru o U s hon P b = V at *
  generalize l.foldl (Pit.move o U s hon X) (.start s P) = r at *
  have ne : ∀ {n}, r.told.getD n 0 ≠ 0 ∨ 0 < r.full ∨ 0 < r.lates → _ := fun y => t4.resolve_left fun z => by
    rw [z.1, z.2.1, z.2.2] at y; simp at y
  refine ⟨fun k hk y => ⟨(t1 k hk y).1, fun hh => ?_⟩, Classical.byContradiction fun y => ?_, fun y => ?_, fun y => ?_, fun i hi Q hh a u => ?_,
    fun nd kp hX => ⟨fun k hk m => Classical.byContradiction fun y => ?_, fun em => ?_⟩⟩
  · have := pg_named L.1 ((at_mem F.sheet).2 (t1 k hk y).1) hh
    rw [(t1 k hk y).2] at this; cases this
  · have := L.1.chalIx.1
    rw [t2 y] at this; cases this
  · obtain ⟨a0, a1, -, a3, -⟩ := ne (.inl y)
    have z := st (a1.1 y)
    unfold StandsS at z ⊢
    rw [report_head.1, report_head.2.2.2.2] at z
    rw [a0, a3 (a1.1 y)]
    exact z
  · refine (ne (n := 0) (.inr (.inr (by omega)))).2.2.1.2 (Classical.byContradiction fun v => ?_)
    have := f.lates.1 (Bool.eq_false_iff.2 v)
    omega
  · obtain ⟨Q', a1, a2, -, a3⟩ := ((L.2 i hi hh).fine Q a u).alive
    exact ⟨Q', a1, a2, a3⟩
  · have := ((L.2 _ (hX _ m).1 (hX _ m).2).crew kp m).1
    rw [t3 k hk y] at this; cases this
  have cr := fun i m => (L.2 i (hX i m).1 (hX i m).2).crew kp m
  have ac : ∀ i ∈ X, V.act i := fun i m => (cr i m).2.2.resolve_right fun y => by rw [em i m] at y; cases y.1
  refine ⟨fun i m => ⟨_, (F.a.act i (ac i m)).2.2⟩, fun k Q Q' hk m y a1 a2 => ?_, fun wd y => ?_⟩
  · obtain ⟨a0, -, -, -, a4⟩ := ne (.inl y)
    have sn := (a4 k hk).1 y
    have z := (L.2 _ (hX _ m).1 (hX _ m).2).back m sn
    obtain rfl := Option.some.inj ((F.a.act _ (ac _ m)).2.2.1.symm.trans a1)
    rw [em _ m, ← (L.1.key F (ac _ m) ((f.wf.partySlot _ (hX _ m).1).ended.1 sn).1).1] at z
    rw [List.headD_eq_head?_getD, a0]
    exact z Q' a2
  · obtain ⟨a0, a1, a2, -, a4⟩ := ne (y.imp_right fun v => .inl (by omega))
    obtain ⟨⟨w1, w2⟩, w3⟩ := W ⟨nd, Nat.lt_of_lt_of_le F.sheet.f.2.2.1 wd.1, hX⟩ ⟨nd, fun i m => (hX i m).1, wd, fun _ m => m, fun _ _ m => m⟩
      ⟨kp, fun u m => ⟨pg_named L.1 (hX u m).1 (hX u m).2, (cr u m).1, fun i hi => pg_deny F f.wf L.1 (ac i hi) (hX u m)⟩⟩ (y.imp_left a2.1)
    rw [List.headD_eq_head?_getD, a0]
    exact ⟨a1.2 w1, w2.imp_right fun z k hk m => (a4 k hk).2 (z _ m), fun z => a2.2 (w3 z)⟩
theorem signs : Signs := by
  intro o U s hon X P l ⟨_, _, _, _, rd⟩ t
  rcases (form_run (o := o) (U := U) (hon := hon) (X := X) (sok_of rd) l (form_start (P := P))).1.told with e | ⟨N, e, w, -⟩
  · exact .inl (by rw [show t.told = [] from e.1]; rfl)
  rw [show t.told = report s N from e, report_head.2.2.2.2]
  refine w.sig.imp_right fun ⟨_, g, z, y⟩ => ?_
  have k := w.known g
  have p := (w.picks (.inl k.2.1)).2
  split at p
  · next L v => exact ⟨N, z, L, y, p.1, by have := k.2.2.2; omega, v⟩
  · omega
end Threshold.Moulin.Out
