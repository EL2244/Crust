import Graupel.Adaptive.Whole.Proof.GatesSteps
import Graupel.Resets.Proof.HopTools
import Graupel.Resets.Proof.MemoryGood
/-! # Graupel under copies: openers from a table and openers from the box on commitments, and their relation -/
noncomputable section
namespace Graupel.Resets.Wide.Entry
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law handle_eq leaves_elim)
open Graupel.Falls.Wide.Entry (S WL WR HR HG vL vR RR reads_of readR box_ora readTop readSeal readG law_HG Opening seed seed_update
  law_opens law_lot law_each)
open Common hiding put put_self put_ne
open Classical Finset Function Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open scoped ENNReal
variable {E : Evaluator} {Q : Type} {R : Q → Type}

/-- The host on the left: the gate with late keys, beside the tables of the layer. -/
def HL : (y : Shifted.Call ⊕ Table') → WL → PMF (Two Shifted.Call.Reply Table'.Ans y × WL) :=
  joint Table'.law (fun _ => unif Opener) (Shifted.lateHost call)
theorem readL (z : Table') (n : ∀ c, z ≠ .gate c) : Reads Table'.law HL vL (·.2.1) z (table z) := by
  have e (w : WL) : vL w z = w.1 z := by cases z <;> first | rfl | exact absurd rfl (n _)
  refine reads_of Table'.law z id (·.1) (fun w T => (T, w.2)) (fun w => lawWith_call ..) (PMF.map_id _) (fun _ => rfl) id (fun _ => rfl)
    (fun w => (e w).trans Option.map_id'.symm) fun w v => ⟨put_of ((e _).trans (put_self ..)) fun y c => ?_, rfl⟩
  cases y <;> first | exact put_ne c | rfl

variable (P : Setting E) (m : Memory E)
/-- The opener of the handle h is read at the point p. -/
def Owner (p : Place) (h : Handle) : Prop :=
  (∃ x y, m.slot x = some y ∧ handle none y.no = some h ∧ p = ⟨x.party, x.string, .coinOpener, ⟨P.tid x.task, 0, 0⟩⟩) ∨
  ∃ j B a u, m.at' j B a = some u ∧ u.2.1 = h ∧ p = ⟨j, u.1.s, .wOpener, ⟨B.rid P, a, 0⟩⟩
/-- The cell is no point of an opener. -/
def Open (z : Table') : Prop := ∀ p, z = .place p → ¬ Opening p
/-- The tables agree off the points of openers, and the box holds the opener that the left table shows for each handle. -/
structure Core (A A' : Tab Table'.Ans) (k : Handle → Commit.Kept) : Prop where
  cells : ∀ z, Open z → A z = A' z
  held : ∀ p h, Owner P m p h → ∃ r, seed A p = some r ∧ (k h = .sealed r ∧ m.opener h = none ∨ k h = .opened ∧ m.opener h = some r)
  fresh : ∀ h, k h ≠ .new → m.Owns h
  unread : ∀ p, Opening p → (∀ h, ¬ Owner P m p h) → A (.place p) = none
def Link (s : Gate.State) (w : WL × WR) : Prop := Good P m ∧ w.1.2.1 = s ∧ Core P m (vL w.1) (vR w.2) w.2.2.1
variable {P m} {m' : Memory E} {A A' : Tab Table'.Ans} {k : Handle → Commit.Kept}
theorem Owner.opening {p h} (o : Owner P m p h) : Opening p := by
  rcases o with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩; exacts [.inl rfl, .inr rfl]
theorem Owner.owns {p h} (o : Owner P m p h) : m.Owns h :=
  o.imp (fun ⟨x, y, a, b, _⟩ => ⟨x, y, a, b⟩) fun ⟨j, B, a, u, b, c, _⟩ => ⟨j, B, a, u, b, c⟩
theorem Owner.grows {p h} (o : Owner P m p h) (w : Grows m m') : Owner P m' p h :=
  o.imp (fun ⟨x, y, a, b⟩ => ⟨x, y, w.slot _ _ a, b⟩) fun ⟨j, B, a, u, b, c⟩ => ⟨j, B, a, u, w.at' b, c⟩
/-- A step that makes no commitment makes no owner. -/
theorem Owner.back {p h} (o : Owner P m' p h) (G : Good P m) (w : Grows m m') (e : m'.slot = m.slot) (e' : m'.fixed = m.fixed) :
    Owner P m p h :=
  o.imp (fun ⟨x, y, a, b⟩ => ⟨x, y, e ▸ a, b⟩) fun ⟨j, B, a, u, b, c⟩ =>
    ⟨j, B, a, u, at'_back G w (let ⟨_, q⟩ := (at'_data b).2.2.2.2; e' ▸ Option.isSome_of_mem q) b, c⟩
theorem Core.read (g : Core P m A A' k) {z} (o : Open z) (v) : Core P m (put A z v) (put A' z v) k := by
  refine ⟨fun y n => ?_, fun p h w => ?_, g.fresh, fun p a c => ?_⟩
  · by_cases e : y = z
    · subst e; rw [put_self, put_self]
    · rw [put_ne e, put_ne e, g.cells y n]
  · rw [seed_update fun e => o p e w.opening]; exact g.held p h w
  · rw [put_ne fun e => o p e.symm a]; exact g.unread p a c
/-- A step that makes no commitment and leaves the openers. -/
theorem Core.keep (g : Core P m A A' k) (w : Grows m m') (back : ∀ p h, Owner P m' p h → Owner P m p h) (e : m'.opener = m.opener) :
    Core P m' A A' k :=
  ⟨g.cells, fun p h o => e ▸ g.held p h (back p h o), fun h n => w.owns (g.fresh h n), fun p a c => g.unread p a fun h o => c h (o.grows w)⟩
/-- The box shows the opener r of h. -/
theorem Core.opens (g : Core P m A A' k) {h r} (e : k h = .sealed r) :
    Core P { m with opener := update m.opener h (some r) } A A' (update k h .opened) := by
  refine ⟨g.cells, fun p h' o => ?_, fun h' n => ?_, g.unread⟩
  · obtain ⟨r', a, b⟩ := g.held p h' o
    by_cases c : h' = h
    · subst c
      rcases b with b | b
      · cases e.symm.trans b.1; exact ⟨r, a, .inr ⟨update_self .., update_self ..⟩⟩
      · exact nomatch e.symm.trans b.1
    · exact ⟨r', a, by simpa only [update_of_ne c] using b⟩
  · by_cases c : h' = h
    · exact c ▸ g.fresh h (e ▸ nofun)
    · exact g.fresh h' (by rwa [update_of_ne c] at n)
/-- A new commitment under h, whose opener v is read at the unread point p. -/
theorem Core.lot (g : Core P m A A' k) (w : Grows m m') {p : Place} {h} {v : p.Ans} {r} (new : Owner P m' p h)
    (back : ∀ p' h', Owner P m' p' h' → Owner P m p' h' ∨ p' = p ∧ h' = h) (e : m'.opener = m.opener) (n : A (.place p) = none)
    (kn : k h = .new) (no : m.opener h = none) (sv : seed (put A (.place p) v) p = some r) :
    Core P m' (put A (.place p) v) A' (update k h (.sealed r)) := by
  have gone : seed A p = none := by obtain ⟨j, s, u, x⟩ := p; cases u <;> first | exact n | rfl
  refine ⟨fun z c => ?_, fun p' h' o => ?_, fun h' c => ?_, fun p' a c => ?_⟩
  · rw [put_ne fun q => c p q new.opening]; exact g.cells z c
  · rcases back p' h' o with o | ⟨rfl, rfl⟩
    · obtain ⟨r', a, b⟩ := g.held p' h' o
      have c : h' ≠ h := by rintro rfl; rcases b with b | b <;> exact nomatch kn.symm.trans b.1
      refine ⟨r', (seed_update fun q => ?_).trans a, by rwa [update_of_ne c, e]⟩
      cases q; exact nomatch gone.symm.trans a
    · exact ⟨r, sv, .inl ⟨update_self .., e ▸ no⟩⟩
  · by_cases q : h' = h; exacts [q ▸ new.owns, w.owns (g.fresh h' (by rwa [update_of_ne q] at c))]
  · rw [put_ne fun q => by cases q; exact c h new]
    exact g.unread p' a fun h o => c h (o.grows w)
/-- Both sides read the same cell, for a family of memories. -/
theorem still_family {ι : Type} (i₀ : ι) {P : ι → Setting E} {m : ι → Memory E} {H : (x : Q) → WL → PMF (R x × WL)} {z p p'}
    (a : Reads Table'.law H vL (·.2.1) z p) (b : Reads Table'.law HR vR (·.2.1) z p') (o : Open z) (s) :
    (simJudge H HR).Still (fun _ w => ∀ i, Link (P i) (m i) s w) 0 p p' := by
  rintro _ ⟨w, w'⟩ l
  obtain ⟨f, f1, f2⟩ := a w; obtain ⟨f', f1', f2'⟩ := b w'
  have same := (l i₀).2.2.cells z o
  refine Sim.congr (Rel := fun a b => a.1 = b.1 ∧ ∀ i, Link (P i) (m i) s (a.2, b.2)) ?_ f2 f2'
  dsimp only at same; rw [← same]
  cases vL w z with
  | some v => exact .pure ⟨rfl, l⟩
  | none =>
    refine (Sim.same _ fun v _ => ⟨rfl, fun i => ⟨(l i).1, (f1 v).2.trans (l i).2.1, ?_⟩⟩).map
    have k : (f' v).2.1 = w'.2.1 := (f1' v).2
    dsimp only; rw [(f1 v).1, (f1' v).1, k]; exact (l i).2.2.read o _
theorem still_read {H : (x : Q) → WL → PMF (R x × WL)} {z p p'} (a : Reads Table'.law H vL (·.2.1) z p)
    (b : Reads Table'.law HR vR (·.2.1) z p') (o : Open z) (s) : (simJudge H HR).Still (fun _ => Link P m s) 0 p p' :=
  fun k w l => (simJudge H HR).mono (still_family () (P := fun _ => P) (m := fun _ => m) a b o s k w fun _ => l) fun _ _ _ r => ⟨r.1, r.2 ()⟩
variable {s : Gate.State} {w : WL × WR}
theorem Link.keep (l : Link P m s w) (e1 : m'.slot = m.slot) (e2 : m'.fixed = m.fixed) (e3 : m'.opener = m.opener) (st : Step P m m') :
    Link P m' s w := ⟨l.1.step st, l.2.1, l.2.2.keep (l.1.grows st) (fun _ _ o => o.back l.1 (l.1.grows st) e1 e2) e3⟩
/-- The relation after the opener of h was set to r. -/
def Shown (P : Setting E) (m : Memory E) (h : Handle) (r : Opener) (s : Gate.State) (w : WL × WR) : Prop :=
  w.1.2.1 = s ∧ Core P { m with opener := update m.opener h (some r) } (vL w.1) (vR w.2) w.2.2.1
theorem Shown.link {h r} (c : Shown P m h r s w) (g : Good P m) (e1 : m'.slot = m.slot) (e2 : m'.fixed = m.fixed)
    (e3 : m'.opener = update m.opener h (some r)) (st : Step P m m') : Link P m' s w :=
  ⟨g.step st, c.1, c.2.keep { g.grows st with opener := fun _ _ q => e3 ▸ q } (fun _ _ o => o.back (m := m) g (g.grows st) e1 e2) e3⟩
end Graupel.Resets.Wide.Entry
