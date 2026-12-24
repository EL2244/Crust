import Refine.SeedEngineFirm.Proof.Builder.Mode
import Refine.SeedEngineFirm.Proof.Plans.Reads
/-! # What the copy of a line adds to an audit -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open Build (word vec snoc word_val vec_val snoc_val addShown)
open Full (get_left get_right mem_get)
variable {P : Plan} {S : List ℕ}

/-- The given copy of a wire. -/
def copyOf (x : Node) : Node := ⟨x.ring, x.count, 0#usize, 0#u32, false, x.slot, false, .Given⟩
/-- From s to r, copies of at most k wires among S have been added, each with its entry in the list. -/
structure Adding (P : Plan) (S : List ℕ) (s r : Program × Taken) (k : ℕ) : Prop where
  same : r.1 = { s.1 with plan.nodes := r.1.plan.nodes } ∧ r.2.publics = s.2.publics
  nodes : ∃ N, r.1.plan.nodes.val = s.1.plan.nodes.val ++ N ∧ N.length ≤ k ∧ ∀ x ∈ N, ∃ w ∈ S, x = copyOf (node P w)
  wires : ∃ l, r.2.wires.val = s.2.wires.val ++ l ∧ l.length ≤ k ∧ ∀ a ∈ l, a.1.val ∈ S ∧ s.1.plan.nodes.val.length ≤ a.2.val ∧
    a.2.val < r.1.plan.nodes.val.length ∧ node r.1.plan a.2.val = copyOf (node P a.1.val)
theorem Adding.refl (s) : Adding P S s s 0 := ⟨⟨rfl, rfl⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩
theorem Adding.trans {s r u k l} (a : Adding P S s r k) (b : Adding P S r u l) : Adding P S s u (k + l) := by
  obtain ⟨N, a1, a2, a3⟩ := a.nodes
  obtain ⟨N', b1, b2, b3⟩ := b.nodes
  obtain ⟨x, a4, a5, a6⟩ := a.wires
  obtain ⟨y, b4, b5, b6⟩ := b.wires
  refine ⟨⟨by rw [b.same.1, a.same.1], b.same.2.trans a.same.2⟩, ⟨N ++ N', by rw [b1, a1, List.append_assoc], by simp; omega,
    fun z hz => (List.mem_append.1 hz).elim (a3 z) (b3 z)⟩, x ++ y, by rw [b4, a4, List.append_assoc], by simp; omega, fun z hz => ?_⟩
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨z1, z2, z3, z4⟩ := a6 z hz
    exact ⟨z1, z2, by rw [b1]; simp; omega, by rw [node, b1, get_left _ z3]; exact z4⟩
  · obtain ⟨z1, z2, z3⟩ := b6 z hz
    exact ⟨z1, by rw [a1] at z2; simp at z2; omega, z3⟩
theorem Adding.sub {s r k} (a : Adding P S s r k) : s.2.wires.val ⊆ r.2.wires.val :=
  let ⟨_, e, _⟩ := a.wires; e ▸ List.subset_append_left ..
/-- The lists have room for k more copies. -/
def Roomy (s : Program × Taken) (k : ℕ) : Prop := s.1.plan.nodes.val.length + k < 2 ^ 32 ∧ s.2.wires.val.length + k < 2 ^ 32
theorem Adding.roomy {s r k l} (a : Adding P S s r k) (h : Roomy s (k + l)) : Roomy r l := by
  obtain ⟨N, a1, a2, -⟩ := a.nodes
  obtain ⟨x, a4, a5, -⟩ := a.wires
  unfold Roomy at *
  simp only [a1, a4, List.length_append]; omega
theorem copy_adds {s} (h : Roomy s 1) {w : Wire} (hw : w.val ∈ S) :
    Adding P S s (copyWire P w s).2 1 ∧ (w, (copyWire P w s).1) ∈ (copyWire P w s).2.2.wires.val := by
  obtain ⟨c, t⟩ := s
  unfold copyWire
  dsimp only
  split <;> rename_i e
  · refine ⟨⟨⟨rfl, rfl⟩, ⟨[], by simp⟩, ⟨[], by simp⟩⟩, ?_⟩
    have := List.find?_some e
    rw [← of_decide_eq_true this]
    exact List.mem_of_find?_eq_some e
  · have e1 (x) : (snoc c.plan.nodes x).val = c.plan.nodes.val ++ [x] := snoc_val _ h.1
    have e2 (x) : (snoc t.wires x).val = t.wires.val ++ [x] := snoc_val _ h.2
    have e3 : (word c.plan.nodes.val.length).val = _ := word_val (by have := h.1; simp only at this; omega)
    refine ⟨⟨⟨rfl, rfl⟩, ⟨_, e1 _, le_rfl, by simpa using ⟨_, hw, rfl⟩⟩, _, e2 _, le_rfl, fun a ha => ?_⟩, by simp [e2]⟩
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨hw, e3.ge, by simp [e1, e3], by simp only [node, e1, e3, Build.getElem!_snoc]; rfl⟩
/-- A loop of copies, where R relates an item to its copy and lasts. -/
theorem copies_add {α : Type} (g : α → Copies α) (k : ℕ) (R : Taken → α → α → Prop)
    (hR : ∀ t t' a b, t.wires.val ⊆ t'.wires.val → R t a b → R t' a b) : ∀ (l : List α) (s), Roomy s (k * l.length) →
    (∀ x ∈ l, ∀ s, Roomy s k → Adding P S s (g x s).2 k ∧ R (g x s).2.2 x (g x s).1) →
    Adding P S s (l.mapM g s).2 (k * l.length) ∧ List.Forall₂ (R (l.mapM g s).2.2) l (l.mapM g s).1
  | [], s, _, _ => ⟨.refl s, .nil⟩
  | x :: l, s, h, hg => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm] at h ⊢
    obtain ⟨a1, a2⟩ := hg x List.mem_cons_self s ⟨by have := h.1; omega, by have := h.2; omega⟩
    obtain ⟨b1, b2⟩ := copies_add g k R hR l _ (a1.roomy h) fun y hy => hg y (List.mem_cons_of_mem _ hy)
    rw [List.mapM_cons]
    exact ⟨a1.trans b1, .cons (hR _ _ _ _ b1.sub a2) b2⟩
theorem option_add {α : Type} (g : α → Copies α) (k : ℕ) (R : Taken → α → α → Prop) (o : Option α) (s) (h : Roomy s (k * o.toList.length))
    (hg : ∀ x ∈ o, ∀ s, Roomy s k → Adding P S s (g x s).2 k ∧ R (g x s).2.2 x (g x s).1) :
    Adding P S s (o.mapM g s).2 (k * o.toList.length) ∧ List.Forall₂ (R (o.mapM g s).2.2) o.toList (o.mapM g s).1.toList := by
  cases o with
  | none => exact ⟨.refl s, .nil⟩
  | some x =>
    have := hg x rfl s (by simpa using h)
    exact ⟨(Nat.mul_one k).symm ▸ this.1, .cons this.2 .nil⟩
/-- b is the copy of a. -/
def Img (t : Taken) (a b : Wire) : Prop := (a, b) ∈ t.wires.val
def Imgs (t : Taken) (a b : Wire × Wire) : Prop := Img t a.1 b.1 ∧ Img t a.2 b.2
def ImgDot (t : Taken) (a b : Dot) : Prop := ∃ x y, b = { a with left.wire := x, right.wire := y } ∧ Img t a.left.wire x ∧ Img t a.right.wire y
/-- The line K reads the copies of what the line L reads. -/
structure Mirrors (t : Taken) (L K : Line) : Prop where
  same : K.ring = L.ring ∧ K.count = L.count ∧ K.slot = L.slot ∧ K.form.star = L.form.star
  products : List.Forall₂ (Imgs t) L.form.products.val K.form.products.val
  linear : List.Forall₂ (Img t) L.form.linear.toList K.form.linear.toList
  wire : List.Forall₂ (Img t) L.wire.toList K.wire.toList
  dot : List.Forall₂ (ImgDot t) L.dot.toList K.dot.toList
  parts : List.Forall₂ (Img t) L.parts.val K.parts.val
theorem two_copies {s} (h : Roomy s 2) {a b : Wire} (ha : a.val ∈ S) (hb : b.val ∈ S) : let x := copyWire P a s; let y := copyWire P b x.2
    Adding P S s y.2 2 ∧ Img y.2.2 a x.1 ∧ Img y.2.2 b y.1 := by
  obtain ⟨a1, a2⟩ := copy_adds (P := P) (s := s) ⟨by have := h.1; omega, by have := h.2; omega⟩ ha
  obtain ⟨b1, b2⟩ := copy_adds (P := P) (a1.roomy (l := 1) h) hb
  exact ⟨a1.trans b1, b1.sub a2, b2⟩
/-- The stages of importLine: the copies of the wires, the copy of the reply, and the line. -/
theorem import_parts (i : ℕ) (c : Program) (t : Taken) (h : Roomy (c, t) (readBy (line P i)).length) :
    ∃ s K, Adding P (readBy (line P i)) (c, t) s (readBy (line P i)).length ∧ Mirrors s.2 (line P i) K ∧
      (importLine P i (c, t)).2 = match (line P i).public with
        | none => (Full.addRow { K with «public» := none } s.1, s.2)
        | some u => let a := addShown (line P i).ring (line P i).count 0#usize true s.1
          (Full.addRow { K with «public» := some a.1 } a.2, { s.2 with publics := snoc s.2.publics (u, a.1) }) := by
  unfold importLine
  generalize line P i = L at *
  have len : (readBy L).length = 2 * L.form.products.val.length + (1 * L.form.linear.toList.length + (1 * L.wire.toList.length +
      (2 * L.dot.toList.length + 1 * L.parts.val.length))) := by
    simp only [readBy, nats, List.length_map, List.length_append, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    omega
  have mem {w : Wire} (hw : w ∈ (L.form.products.val.flatMap fun p => [p.1, p.2]) ++ (L.dot.toList.flatMap fun d => [d.left.wire, d.right.wire]) ++
    L.form.linear.toList ++ L.wire.toList ++ L.parts.val) : w.val ∈ readBy L := List.mem_map_of_mem hw
  have one (x : Wire) (hx : x.val ∈ readBy L) (s) (r : Roomy s 1) := copy_adds (P := P) r hx
  have up {a b s} (r : Roomy s (a + b)) : Roomy s a := ⟨by have := r.1; omega, by have := r.2; omega⟩
  rw [len] at h ⊢
  obtain ⟨a1, a2⟩ := copies_add (P := P) (S := readBy L) (fun p : Wire × Wire => do return (← copyWire P p.1, ← copyWire P p.2)) 2 Imgs
    (fun _ _ _ _ e x => ⟨e x.1, e x.2⟩) L.form.products.val (c, t) (up h) fun x hx s r =>
      two_copies r (mem (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl ⟨x, hx, by simp⟩)))))
        (mem (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl ⟨x, hx, by simp⟩)))))
  replace h := a1.roomy h
  obtain ⟨b1, b2⟩ := option_add (copyWire P) 1 Img L.form.linear _ (up h) fun x hx => one x (mem (by simp [show L.form.linear = some x from hx]))
  replace h := b1.roomy h
  obtain ⟨c1, c2⟩ := option_add (copyWire P) 1 Img L.wire _ (up h) fun x hx => one x (mem (by simp [show L.wire = some x from hx]))
  replace h := c1.roomy h
  obtain ⟨d1, d2⟩ := option_add (P := P) (S := readBy L) (fun d : Dot => do
      let a ← copyWire P d.left.wire
      let b ← copyWire P d.right.wire
      return { d with left.wire := a, right.wire := b }) 2 ImgDot L.dot _ (up h) fun x hx s r =>
    let y := two_copies (P := P) r (mem (w := x.left.wire) (by simp [show L.dot = some x from hx]))
      (mem (w := x.right.wire) (by simp [show L.dot = some x from hx])); ⟨y.1, _, _, rfl, y.2⟩
  replace h := d1.roomy h
  obtain ⟨e1, e2⟩ := copies_add (copyWire P) 1 Img (fun _ _ _ _ e x => e x) L.parts.val _ h fun x hx => one x (mem (by simp [hx]))
  have f1 := e1.sub; have f2 := List.Subset.trans d1.sub f1; have f3 := List.Subset.trans c1.sub f2; have f4 := List.Subset.trans b1.sub f3
  have l1 := a2.length_eq; have l2 := e2.length_eq
  have p1 := L.form.products.property; have p2 := L.parts.property
  generalize q1 : List.mapM (m := Copies) _ L.form.products.val (c, t) = r1 at a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 f3 f4 l1 l2
  generalize q2 : Option.mapM (copyWire P) L.form.linear r1.2 = r2 at b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 f3 f4 l2
  generalize q3 : Option.mapM (copyWire P) L.wire r2.2 = r3 at c1 c2 d1 d2 e1 e2 f1 f2 f3 f4 l2
  generalize q4 : Option.mapM (m := Copies) _ L.dot r3.2 = r4 at d1 d2 e1 e2 f1 f2 f3 f4 l2
  generalize q5 : List.mapM (copyWire P) L.parts.val r4.2 = r5 at e1 e2 f1 f2 f3 f4 l2
  refine ⟨_, { L with form := { L.form with products := vec r1.1, linear := r2.1 }, wire := r3.1, dot := r4.1, parts := vec r5.1 },
    a1.trans (b1.trans (c1.trans (d1.trans e1))), ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, b2.imp fun _ _ x => f3 x, c2.imp fun _ _ x => f2 x,
      d2.imp fun _ _ ⟨x, y, z1, z2, z3⟩ => ⟨x, y, z1, f1 z2, f1 z3⟩, ?_⟩, ?_⟩
  · rw [Plans.vec_max (l1 ▸ p1)]; exact a2.imp fun _ _ x => ⟨f4 x.1, f4 x.2⟩
  · rw [Plans.vec_max (l2 ▸ p2)]; exact e2
  · subst q5 q4 q3 q2 q1
    cases L.public <;> rfl

end Refine.SeedEngineFirm.Builder
