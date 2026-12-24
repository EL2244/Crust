import DigestLedgerStamps.PathExistence
import DigestLedgerStamps.ExactPoolEquality
/-! Evidence exists: every transaction the unpruned set accepts is accepted by the pruned validator, with raw paths only (no cap on path bytes is modelled). -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
variable {C : CEnv} {c : Nat}
/-- at height t, a pair is held for every live anchor -/
def Held (t : Nat) (x : Shd) : Prop := ∀ h, h % 8 = 0 → h < t → t ≤ h + 64 → ∃ rt F, (rt, F, h) ∈ x.kept
theorem Held.close {t x} (a : Held t x) : Held (t + 1) (x.close t) := fun h g u v => by
  by_cases z : h = t
  · subst z; exact ⟨x.root, x.F, List.mem_filter.2 ⟨by rw [if_pos g]; exact .head _, by simp⟩⟩
  · obtain ⟨rt, F, m⟩ := a h g (by omega) (by omega)
    refine ⟨rt, F, List.mem_filter.2 ⟨?_, by simpa using v⟩⟩
    split
    · exact .tail _ m
    · exact m
theorem kept_all {s q l B} (r : QReach C c s q l B) : ∀ a, Held s.ctx.length (q a) := by
  induction r with
  | init => intro _ _ _ h; cases h
  | tx _ _ _ _ _ ih => exact ih
  | openOnly _ _ _ _ ih => exact ih
  | item it _ _ ih => intro a; dsimp only; split <;> exact ih a
  | close _ _ _ _ _ _ _ ih => intro a; simp only [capply, List.length_append, List.length_singleton]; exact (ih a).close
theorem qcells_congr {q t k E E'} : ∀ l i, (∀ j, i ≤ j → E j = E' j) → QCells C c q t k E i l → QCells C c q t k E' i l
  | [], _, _, _ => trivial
  | _ :: l, i, h, ⟨a, b, x, y, z⟩ => by
    have := qcells_congr l _ (fun j hj => h j (by omega)) z
    rw [h i (Nat.le_refl _)] at a x y; exact ⟨a, b, x, y, this⟩
/-- evidence with two raw paths and no Cleared leaf -/
def CE.Raw (e : CE) : Prop := e.main = none ∧ (∃ u, e.h0 = .raw u) ∧ ∃ u, e.h1 = .raw u
theorem cells_ev {q : CQ} {t : CTx} {k} : ∀ l i, t.Cells C k i l →
    (∀ x ∈ l.flatMap fun c => [c.nf0, c.nf1], ∃ rt F u, (rt, F, t.h) ∈ (q (shd c x)).kept ∧ ClearedLeafRows.X C.G c (85 - c) rt x u) →
    ∃ E, QCells C c q t k E i l ∧ ∀ j, (E j).Raw
  | [], _, _, _ => ⟨fun _ => ⟨none, Z, Z, 0, 0, .raw u00, .raw u00⟩, trivial, fun _ => ⟨rfl, ⟨_, rfl⟩, _, rfl⟩⟩
  | x :: l, i, ⟨⟨a1, a2, a3⟩, b, r⟩, w => by
    simp only [List.flatMap_cons, List.forall_mem_append, List.forall_mem_cons] at w
    obtain ⟨⟨⟨r0, F0, u0, p0⟩, ⟨r1, F1, u1, p1⟩, -⟩, w⟩ := w
    obtain ⟨E, e, g⟩ := cells_ev l _ r w
    refine ⟨fun j => if j = i then ⟨none, r0, r1, F0, F1, .raw u0, .raw u1⟩ else E j, ?_,
      fun j => by dsimp only; split; exacts [⟨rfl, ⟨_, rfl⟩, _, rfl⟩, g j]⟩
    simp only [QCells, if_true]
    exact ⟨⟨a1, a2, a3.trans (congrFun (Hstmt_par C _ _) _)⟩, b, p0, p1, qcells_congr l _ (fun j hj => (if_neg (by omega)).symm) e⟩
variable (C c) in
/-- the tests of the rule QReach.tx, in state (s, q) -/
def Passes (s : CLed) (q : CQ) (t : CTx) (E : Nat → CE) : Prop :=
  (t.cells ≠ [] ∧ t.h % 8 = 0 ∧ s.ctx.length ≤ t.h + 64 ∧ t.h + 11 ≤ s.ctx.length ∧
    (t.cells.length ≤ 2048 ∧ t.h < 2 ^ 64 ∧ t.phi C (s.c t.h).2 < 2 ^ 51 ∧ t.pub.natAbs < 2 ^ 51) ∧ QCells C c q t (s.c t.h) E 0 t.cells) ∧
  t.nfs.Nodup ∧ ∀ x ∈ t.nfs, x ≠ Z ∧ x ∉ (q (shd c x)).win.map (·.1)
theorem Passes.step {s q l B t E} (r : QReach C c s q l B) (p : Passes C c s q t E) :
    ∃ q', QReach C c (capply C s (.tx t)) q' (l ++ evQ C s (.tx t)) (B ∨ QEsc C c s.filed t (s.c t.h) E 0 t.cells) := ⟨_, .tx t E r p.1 p.2⟩
theorem evidence_of (hc : c ≤ 68) {s : CLed} {q : CQ} (n : s.filed.Nodup) (I : ∀ a, SI C c (q a) (logOf c a s.filed)) (K : ∀ a, Held s.ctx.length (q a))
    {t} (a : CCore C s (.tx t)) (f : CFresh s (.tx t)) : ∃ E, Passes C c s q t E ∧ ∀ j, (E j).Raw := by
  have T := paths_of hc n I
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨E, e, g⟩ := cells_ev (c := c) (q := q) _ _ a6 fun x m => by
    obtain ⟨rt, F, k⟩ := K (shd c x) t.h a2 (by omega) a3
    obtain ⟨u, p⟩ := (T x (f.2 x m).1 (f.2 x m).2).2.1 _ k
    exact ⟨rt, F, u, k, p⟩
  exact ⟨E, ⟨⟨a1, a2, a3, a4, a5, e⟩, f.1, fun x m => ⟨(f.2 x m).1, (T x (f.2 x m).1 (f.2 x m).2).2.2⟩⟩, g⟩
theorem evidence (ok : C.ok) (hc : c ≤ 68) {s q l B} (r : QReach C c s q l B) (n : ¬ B) {t} (a : CCore C s (.tx t)) (f : CFresh s (.tx t)) :
    ∃ E, Passes C c s q t E ∧ ∀ j, (E j).Raw :=
  have ⟨R, _, I⟩ := qrefine ok hc r n; evidence_of hc (filed_nodup R) I (kept_all r) a f
theorem exact_qt (ok : C.ok) (hc : c ≤ 68) {s q l B} (r : QReach C c s q l B) (x : List Qy) (wx : ∀ q ∈ x, q.2.length ≤ 40) :
    B ∨ CR C.G (l ++ x) ∨ (∃ u, tdQ u ∈ l ++ x ∧ ev C.G (tdQ u) = Z) ∨ Exact C s (l ++ x) :=
  or_iff_not_imp_left.2 fun n => exact_cr ok (qrefine ok hc r n).1 x wx
theorem spent_once (ok : C.ok) (hc : c ≤ 68) {s q l B} (r : QReach C c s q l B) : B ∨ CR C.G l ∨ (∃ u, tdQ u ∈ l ∧ ev C.G (tdQ u) = Z) ∨
    ((s.acts.map (lamO C)).Nodup ∧ ∀ o ∈ s.acts, o.2.val = 0 ∨ lamO C o ∈ s.leaves) :=
  or_iff_not_imp_left.2 fun n => spent_once_cr ok (qrefine ok hc r n).1
end Link
#print axioms Link.spent_once
#print axioms Link.evidence
#print axioms Link.exact_qt
