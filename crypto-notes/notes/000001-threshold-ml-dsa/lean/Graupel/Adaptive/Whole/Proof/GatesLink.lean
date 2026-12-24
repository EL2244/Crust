import Graupel.Adaptive.Whole.Proof.GatesBase
import Graupel.Adaptive.Whole.Proof.MemoryGood
import Graupel.Adaptive.Whole.Proof.Sim
/-! # Openers from a table and openers from the box on commitments: the relation -/
noncomputable section
namespace Graupel.Falls.Wide.Entry
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open scoped ENNReal
variable {E : Evaluator} {Q : Type} {R : Q → Type}

/-! ## The two worlds -/
abbrev S := seals caps engine
abbrev WL := Tab Table'.Ans × Gate.State × Tab fun _ : Gate.Cell => Opener
abbrev WR := Tab Table'.Ans × (Handle → Commit.Kept) × Tab (Commit.Ora.Ans S)
def HL : (y : Gate.Call ⊕ Table') → WL → PMF (Two Gate.Call.Reply Table'.Ans y × WL) :=
  joint Table'.law (fun _ => unif Opener) (Gate.lateHost call)
def HR : (y : Commit.Call S ⊕ Table') → WR → PMF (Two Sealed Table'.Ans y × WR) :=
  joint Table'.law (laws S.νO fun _ => unif (Commit.Value S)) (Commit.realHost S)
def HG (c : Gate.Cell) (w : WL) : PMF (Opener × WL) := (lz (fun _ => unif Opener) c w.2.2).map fun r => (r.1, w.1, w.2.1, r.2)
def vL (w : WL) : Tab Table'.Ans | .gate c => w.2.2 c | z => w.1 z
def vR (w : WR) : Tab Table'.Ans | .top z => w.2.2 (.inl z) | .seal c => w.2.2 (.inr c) | z => w.1 z
theorem reads_of {W β Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {H : (x : Q) → W → PMF (R x × W)} {view : W → Tab V}
    {box : W → β} {z p} (ν' : (z : Z') → PMF (V' z)) (z' : Z') (e : V' z' → V z) (T : W → Tab V') (f : W → Tab V' → W)
    (run : ∀ w, lawWith H p w = (lz ν' z' (T w)).map fun r => (e r.1, f w r.2)) (law : (ν' z').map e = ν z) (back : ∀ w, f w (T w) = w)
    (i : V z → V' z') (ie : ∀ v, i (e v) = v) (see : ∀ w, view w z = (T w z').map e)
    (upd : ∀ w v, view (f w (put (T w) z' (i v))) = put (view w) z v ∧ box (f w (put (T w) z' (i v))) = box w) : Reads ν H view box z p := fun w => by
  refine ⟨fun v => f w (put (T w) z' (i v)), upd w, ?_⟩
  rw [run, lz_eq, see, ← law]
  cases T w z' <;> simp only [Option.elim, Option.map, PMF.map_comp, PMF.pure_map, back, comp_def, ie]
theorem readL (z : Table') (n : ∀ c, z ≠ .gate c) : Reads Table'.law HL vL (·.2.1) z (table z) := by
  have e (w : WL) : vL w z = w.1 z := by cases z <;> first | rfl | exact absurd rfl (n _)
  refine reads_of Table'.law z id (·.1) (fun w T => (T, w.2)) (fun w => lawWith_call ..) (PMF.map_id _) (fun _ => rfl) id (fun _ => rfl)
    (fun w => (e w).trans Option.map_id'.symm) fun w v => ⟨put_of ((e _).trans (put_self ..)) fun y c => ?_, rfl⟩
  cases y <;> first | exact put_ne c | rfl
theorem readR (z : Table') (n : ∀ c, z ≠ .top c) (n' : ∀ c, z ≠ .seal c) : Reads Table'.law HR vR (·.2.1) z (table z) := by
  have e (w : WR) : vR w z = w.1 z := by cases z <;> first | rfl | exact absurd rfl (n _) | exact absurd rfl (n' _)
  refine reads_of Table'.law z id (·.1) (fun w T => (T, w.2)) (fun w => lawWith_call ..) (PMF.map_id _) (fun _ => rfl) id (fun _ => rfl)
    (fun w => (e w).trans Option.map_id'.symm) fun w v => ⟨put_of ((e _).trans (put_self ..)) fun y c => ?_, rfl⟩
  cases y <;> first | exact put_ne c | rfl
theorem box_ora (z : Commit.Ora S) (w : WR) : lawWith HR (box (.ora z)) w =
    (lz (laws S.νO fun _ => unif (Commit.Value S)) z w.2.2).map fun r => (r.1, w.1, w.2.1, r.2) := by
  rw [box, lawWith_call, HR, joint, Commit.realHost, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem readTop (z : Top) : Reads Table'.law HR vR (·.2.1) (.top z) (box (.ora (.inl z))) := by
  refine reads_of (V' := Commit.Ora.Ans S) (laws S.νO fun _ => unif (Commit.Value S)) (.inl z) id (·.2.2) (fun w T => (w.1, w.2.1, T)) (box_ora _) (PMF.map_id _) (fun _ => rfl) id (fun _ => rfl)
    (fun w => Option.map_id'.symm) fun w v => ⟨put_of (put_self ..) fun y c => ?_, rfl⟩
  cases y <;> first | rfl | exact put_ne (by rintro ⟨⟩; exact c rfl) | exact put_ne nofun
theorem readSeal (z : Stem × Opener) : Reads Table'.law HR vR (·.2.1) (.seal z) (box (.ora (.inr z))) := by
  refine reads_of (V' := Commit.Ora.Ans S) (laws S.νO fun _ => unif (Commit.Value S)) (.inr z) id (·.2.2) (fun w T => (w.1, w.2.1, T)) (box_ora _) ((PMF.map_id _).trans (unif_same ..)) (fun _ => rfl) id
    (fun _ => rfl) (fun w => Option.map_id'.symm) fun w v => ⟨put_of (put_self ..) fun y c => ?_, rfl⟩
  cases y <;> first | rfl | exact put_ne (by rintro ⟨⟩; exact c rfl) | exact put_ne nofun
theorem readG (c : Gate.Cell) : Reads Table'.law HG vL (·.2.1) (.gate c) (call c) := by
  refine reads_of (fun _ => unif Opener) c id (·.2.2) (fun w T => (w.1, w.2.1, T)) (fun w => lawWith_call ..)
    ((PMF.map_id _).trans (unif_same ..)) (fun _ => rfl) id (fun _ => rfl) (fun w => Option.map_id'.symm)
    fun w v => ⟨put_of (put_self ..) fun y e => ?_, rfl⟩
  cases y <;> first | rfl | exact put_ne (by rintro rfl; exact e rfl)
theorem law_HG {α : Type} (p : Prog Gate.Cell (fun _ => Opener) α) (w : WL) :
    lawWith HG p w = (lawWith (lz fun _ => unif Opener) p w.2.2).map fun r => (r.1, w.1, w.2.1, r.2) := by
  induction p generalizing w with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw d k ih => simp only [lawWith, ih, PMF.map_bind]
  | ask c k ih => simp only [lawWith, HG, ih, PMF.map_bind, PMF.bind_map]; rfl

/-! ## The relation -/
variable (P : Setting E) (m : Memory E)
/-- The opener of the handle h is read at the point p. -/
def Owner (p : Place) (h : Handle) : Prop :=
  (∃ j s y, m.slot j s = some y ∧ handle none y.no = some h ∧ p = ⟨j, s, .coinOpener, ⟨P.tid y.t, 0, 0⟩⟩) ∨
  ∃ j B a u, m.at' j B a = some u ∧ u.2.1 = h ∧ p = ⟨j, u.1.s, .wOpener, ⟨B.rid P, a, 0⟩⟩
def Opening (p : Place) : Prop := p.u = .coinOpener ∨ p.u = .wOpener
def seed (A : Tab Table'.Ans) : Place → Option Opener
  | ⟨j, s, .coinOpener, x⟩ => A (.place ⟨j, s, .coinOpener, x⟩) | ⟨j, s, .wOpener, x⟩ => A (.place ⟨j, s, .wOpener, x⟩) | _ => none
theorem seed_update {A : Tab Table'.Ans} {z o p} (h : z ≠ .place p) : seed (put A z o) p = seed A p := by
  obtain ⟨j, s, u, x⟩ := p; cases u <;> first | rfl | exact put_ne h.symm
structure Core (A A' : Tab Table'.Ans) (k : Handle → Commit.Kept) : Prop where
  cells : ∀ z, (∀ p h, Owner P m p h → z ≠ .place p) → A z = A' z
  held : ∀ p h, Owner P m p h → ∃ r, seed A p = some r ∧ (k h = .sealed r ∧ m.opener h = none ∨ k h = .opened ∧ m.opener h = some r)
  fresh : ∀ h, k h ≠ .new → m.Owns h
  unread : ∀ p, Opening p → p.j ∉ m.book.marked → (∀ h, ¬ Owner P m p h) → A (.place p) = none
/-- The cell z may be read on both sides. -/
def Open (z : Table') : Prop := ∀ p, z = .place p → (∀ h, ¬ Owner P m p h) ∧ (Opening p → p.j ∈ m.book.marked)
def Link (s : Gate.State) (w : WL × WR) : Prop := Good P m ∧ w.1.2.1 = s ∧ Core P m (vL w.1) (vR w.2) w.2.2.1
variable {P m} {m' : Memory E} {A A' : Tab Table'.Ans} {k : Handle → Commit.Kept}
theorem Owner.opening {p h} (o : Owner P m p h) : Opening p := by
  rcases o with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩; exacts [.inl rfl, .inr rfl]
theorem Owner.owns {p h} (o : Owner P m p h) : m.Owns h :=
  o.imp (fun ⟨j, s, y, a, b, _⟩ => ⟨j, s, y, a, b⟩) fun ⟨j, B, a, u, b, c, _⟩ => ⟨j, B, a, u, b, c⟩
theorem Owner.grows {p h} (o : Owner P m p h) (w : Grows m m') : Owner P m' p h := o.imp
  (fun ⟨j, s, y, a, b, c⟩ => let ⟨y', d, t, n, _⟩ := w.slot j s y a; ⟨j, s, y', d, n ▸ b, t ▸ c⟩)
  fun ⟨j, B, a, u, b, c⟩ => ⟨j, B, a, u, w.at' b, c⟩
theorem open_plain {z : Table'} (h : ∀ p, z = .place p → ¬ Opening p) : Open P m z :=
  fun p e => ⟨fun _ o => h p e o.opening, fun o => absurd o (h p e)⟩
theorem Core.read (g : Core P m A A' k) {z} (o : Open P m z) (v) : Core P m (put A z v) (put A' z v) k := by
  refine ⟨fun y n => ?_, fun p h w => ?_, g.fresh, fun p a b c => ?_⟩
  · by_cases e : y = z
    · subst e; rw [put_self, put_self]
    · rw [put_ne e, put_ne e, g.cells y n]
  · rw [seed_update fun e => (o p e).1 h w]; exact g.held p h w
  · rw [put_ne fun e => b ((o p e.symm).2 a)]; exact g.unread p a b c
/-- A step that makes no commitment and leaves the openers. -/
theorem Core.keep (g : Core P m A A' k) (w : Grows m m') (back : ∀ p h, Owner P m' p h → Owner P m p h) (e : m'.opener = m.opener) :
    Core P m' A A' k :=
  ⟨fun z n => g.cells z fun p h o => n p h (o.grows w), fun p h o => e ▸ g.held p h (back p h o), fun h n => w.owns (g.fresh h n),
    fun p a b c => g.unread p a (fun l => b (w.book.marked l)) fun h o => c h (o.grows w)⟩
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
  refine ⟨fun z c => ?_, fun p' h' o => ?_, fun h' c => ?_, fun p' a b c => ?_⟩
  · rw [put_ne (c p h new)]; exact g.cells z fun p h o => c p h (o.grows w)
  · rcases back p' h' o with o | ⟨rfl, rfl⟩
    · obtain ⟨r', a, b⟩ := g.held p' h' o
      have c : h' ≠ h := by rintro rfl; rcases b with b | b <;> exact nomatch kn.symm.trans b.1
      refine ⟨r', (seed_update fun q => ?_).trans a, by rwa [update_of_ne c, e]⟩
      cases q; exact nomatch gone.symm.trans a
    · exact ⟨r, sv, .inl ⟨update_self .., e ▸ no⟩⟩
  · by_cases q : h' = h; exacts [q ▸ new.owns, w.owns (g.fresh h' (by rwa [update_of_ne q] at c))]
  · rw [put_ne fun q => by cases q; exact c h new]
    exact g.unread p' a (fun l => b (w.book.marked l)) fun h o => c h (o.grows w)
/-- Both sides read the same cell, for a family of memories. -/
theorem still_family {ι : Type} (i₀ : ι) {P : ι → Setting E} {m : ι → Memory E} {H : (x : Q) → WL → PMF (R x × WL)} {z p p'}
    (a : Reads Table'.law H vL (·.2.1) z p) (b : Reads Table'.law HR vR (·.2.1) z p') (o : ∀ i, Open (P i) (m i) z) (s) :
    (simJudge H HR).Still (fun _ w => ∀ i, Link (P i) (m i) s w) 0 p p' := by
  rintro _ ⟨w, w'⟩ l
  obtain ⟨f, f1, f2⟩ := a w; obtain ⟨f', f1', f2'⟩ := b w'
  have same := (l i₀).2.2.cells z fun p h w q => (o i₀ p q).1 h w
  refine Sim.congr (Rel := fun a b => a.1 = b.1 ∧ ∀ i, Link (P i) (m i) s (a.2, b.2)) ?_ f2 f2'
  dsimp only at same; rw [← same]
  cases vL w z with
  | some v => exact .pure ⟨rfl, l⟩
  | none =>
    refine (Sim.same _ fun v _ => ⟨rfl, fun i => ⟨(l i).1, (f1 v).2.trans (l i).2.1, ?_⟩⟩).map
    have k : (f' v).2.1 = w'.2.1 := (f1' v).2
    dsimp only; rw [(f1 v).1, (f1' v).1, k]; exact (l i).2.2.read (o i) _
theorem still_read {H : (x : Q) → WL → PMF (R x × WL)} {z p p'} (a : Reads Table'.law H vL (·.2.1) z p)
    (b : Reads Table'.law HR vR (·.2.1) z p') (o : Open P m z) (s) : (simJudge H HR).Still (fun _ => Link P m s) 0 p p' :=
  fun k w l => (simJudge H HR).mono (still_family () (P := fun _ => P) (m := fun _ => m) a b (fun _ => o) s k w fun _ => l) fun _ _ _ r => ⟨r.1, r.2 ()⟩
end Graupel.Falls.Wide.Entry
