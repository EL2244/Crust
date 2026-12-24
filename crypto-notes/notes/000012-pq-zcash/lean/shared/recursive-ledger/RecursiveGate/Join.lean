import RecursiveGate.Interface
/-! The join: on a good log, an accepted header unfolds to the tree that the end theorems take. No chance is stated here. -/
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep List
open ChildLayoutSteps (Cell)
open CompiledCircuits.FrameRows (ten)
/-- how tables are read: rows, the table as the texts see it, messages it holds, what other logs hold of it, frame ports, own header, children -/
structure Rd where
  Rows : ℕ → Asg → Prop
  nar : ℕ → Asg → Asg
  Ms : ℕ → Asg → Log Wi Cell
  Ex : ℕ → Asg → Prop
  F : ℕ → List ℕ
  hd : ℕ → Asg → List K
  kd : ℕ → Asg → List Nm
/-- each slot is shown by an object further down -/
def Rd.Lk (T : Rd) : List (ℕ × Asg) → Prop
  | [] => True
  | x :: l => (∀ s ∈ ten (((T.F x.1).map x.2).drop 4), ∃ y ∈ l, s = (Leaf.d4 y.2 169).l ++ [y.2 173, y.2 174]) ∧ T.Lk l
theorem Rd.Lk.app {T : Rd} {b} (h : T.Lk b) : ∀ {a}, T.Lk a → T.Lk (a ++ b)
  | [], _ => h
  | _ :: _, u => ⟨fun s m => (u.1 s m).imp fun _ y => ⟨mem_append_left _ y.1, y.2⟩, h.app u.2⟩
namespace Rg
variable (R : Rg) (T : Rd) (B : Log Wi Cell) (X : Nm → Asg)
def Shows (n : Nm) (w : Asg) : Prop := ∀ j < 8, w (168 + j) = n.x.getD j 0
/-- the ends: what a node's rows give, and the opening -/
def Reads : Prop := ∀ i ∈ R.ids, (∀ w, T.Rows i w → R.Node (T.Ms i w) i (T.kd i w) (T.F i) w (T.hd i w)) ∧ ∀ (n : Nm) v, RowsW (R.s i) (R.kl i) (ProductDecider.Gm (R.C i)) n.x v → T.Rows i (T.nar i v) ∧ Shows n (T.nar i v)
/-- the extractor X names a table of an accepted run -/
def Finds : Prop := ∀ n, R.Acc B n → R.Named B n (X n)
/-- B holds the messages of the table w of id i, and so on below: it ends -/
inductive Unf : ℕ → Asg → Prop
  | mk {i w} : (∀ e, T.Ms i w e → B e) ∧ T.Ex i w → (∀ y ∈ T.kd i w, Unf y.id (T.nar y.id (X y))) → Unf i w
/-- the same with the good events at the visited nodes only -/
inductive Gd : ℕ → Asg → Prop
  | mk {i w} : (∀ e, T.Ms i w e → B e) ∧ T.Ex i w → (Forall₂ (R.Kid B) (R.kids i) (T.kd i w) → R.Fold B i (T.kd i w) (T.hd i w) → R.Dec i (T.hd i w) → ∀ y ∈ T.kd i w, R.Dec y.id y.m ∧ R.Tru y) →
      (∀ y ∈ T.kd i w, R.Acc B y → R.Named B y (X y)) → (∀ y ∈ T.kd i w, R.Acc B y → Gd y.id (T.nar y.id (X y))) → Gd i w
variable {R T B X} {B' : Log Wi Cell} {i : ℕ} {n : Nm} {w : Asg}
theorem Shows.d (e : Shows n w) : cD (Leaf.d4 w 169) = n.d := show Rows.D.mk (w (168 + 1)) (w (168 + 2)) (w (168 + 3)) (w (168 + 4)) = _ by rw [e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]; rfl
theorem Kid.mono (s : ∀ e, B' e → B e) {p} (h : R.Kid B' p n) : R.Kid B p n := ⟨h.1, h.2.1.mono s, h.2.2.1.imp fun _ y => ⟨y.1.mono s, y.2⟩, h.2.2.2⟩
theorem Fold.mono (s : ∀ e, B' e → B e) {ks m} : R.Fold B' i ks m → R.Fold B i ks m := fun ⟨p, t, o, G, a, u, v, y, z⟩ => ⟨p, t, o, G, a, by
  unfold Pads at *; split_ifs at *; exacts [⟨u.1, u.2.imp fun _ y => ⟨y.1.mono s, y.2.mono s⟩⟩, u], v, y.mono s, z⟩
theorem Acc.mono (s : ∀ e, B' e → B e) (h : R.Acc B' n) : R.Acc B n := have ⟨a, b, c, d, e, o, f⟩ := h; ⟨a, b, c.mono s, d, e, o, f.mono s⟩
/-- the good event of the step gives an extractor -/
theorem finds {D} (s : R.Step D) : ∃ X, R.Finds (· ∈ D) X := by
  suffices h : ∀ n, R.Acc (· ∈ D) n → ∃ v, R.Named (· ∈ D) n v by choose! X x using h; exact ⟨X, x⟩
  rintro n ⟨a, -, -, -, e, o, f⟩
  obtain ⟨y, f, g⟩ := Lay.Ex.unbind (·.1) (show R.lay.Ex _ _ ((R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [VN, if_pos a, Sx.VN_eq]; exact f)
  obtain ⟨tr, u, v, t⟩ := Lay.Good.acc s ⟨o, f⟩; exact ⟨v, tr, y, u, congrArg (·.1) g, t⟩
theorem Unf.gd (l : R.Last B) (f : R.Finds B X) (u : Unf T B X i w) (a : i ∈ R.ids) : R.Gd T B X i w := by
  induction u with | mk h _ ih => exact .mk h (l.2 _ a _ _) (fun y _ => f y) fun y m c => ih y m c.1
theorem Gd.ex (u : R.Gd T B X i w) : T.Ex i w := by cases u with | mk h => exact h.2
variable (o : R.Ok) (r : R.Reads T) (l : ¬ sig.Col B)
include r in
theorem opens (a : n.id ∈ R.ids) {v} (f : R.Named B n v) : T.Rows n.id (T.nar n.id v) ∧ Shows n (T.nar n.id v) := have ⟨_, _, _, e, t⟩ := f; (r _ a).2 n _ (e ▸ t.1)
include o r l
/-- The link, from a table: rows, its messages in B, a header with its digest, the key and a true accumulator give accepted children, or the fold made a false claim true -/
theorem link {m} (a : i ∈ R.ids) (t : T.Rows i w) (h : ∀ e, T.Ms i w e → B e) (d : Pa B [] m (cD (Leaf.d4 w 169))) (k : w4 m 2 = R.key) (c : R.Dec i m)
    (z : Forall₂ (R.Kid B) (R.kids i) (T.kd i w) → R.Fold B i (T.kd i w) (T.hd i w) → R.Dec i (T.hd i w) → ∀ y ∈ T.kd i w, R.Dec y.id y.m ∧ R.Tru y) : ∀ y ∈ T.kd i w, R.Acc B y := fun y u => by
  obtain ⟨p, -, q⟩ := (r i a).1 w t; cases d.uniq l (p.mono h) rfl; obtain ⟨q1, q2, q3⟩ := q k
  have z := z (q1.imp fun _ _ => Kid.mono h) ((q3 (ne_nil_of_mem u)).mono h) c y u
  obtain ⟨j, v, rfl⟩ := getElem_of_mem u; have g := q1.get (i := j) (q1.length_eq ▸ v) v
  exact ⟨((o.2.2 i a).2.2.2.2 _ (get_mem ..) _ g.1).1, (q2 _ u).1, g.2.1.mono h, z.1, have ⟨e, s, f⟩ := (q2 _ u).2 z.2; ⟨e, s, f.mono h⟩⟩
variable (R T B X) in
/-- x is NAMED: it lies below a by children and X's tables of accepted runs; a listed id, rows, the id shown, messages in B -/
def In (a x : ℕ × Asg) : Prop := Relation.ReflTransGen (fun a b => ∃ y ∈ T.kd a.1 a.2, b = (y.id, T.nar y.id (X y)) ∧ R.Acc B y ∧ R.Named B y (X y)) a x ∧ x.1 ∈ R.ids ∧ T.Rows x.1 x.2 ∧ (x.2 173).toNat = x.1 ∧ R.Gd T B X x.1 x.2
/-- the join from a table -/
theorem tree (u : R.Gd T B X i w) : ∀ {m}, i ∈ R.ids → T.Rows i w → Pa B [] m (cD (Leaf.d4 w 169)) → w4 m 2 = R.key → R.Dec i m → ∃ L, T.Lk ((i, w) :: L) ∧ ∀ x ∈ L, R.In T B X (i, w) x := by
  induction u with | @mk i w h z f g ih =>
  intro m a t d k c; have A := link o r l a t h.1 d k c z; have E := fun y z => opens r (A y z).1 (f y z (A y z))
  suffices ∀ ks ⊆ T.kd i w, ∃ L, (T.Lk L ∧ ∀ x ∈ L, R.In T B X (i, w) x) ∧ ∀ y ∈ ks, (y.id, T.nar y.id (X y)) ∈ L by
    obtain ⟨L, p, q⟩ := this _ (Subset.refl _); refine ⟨L, ⟨fun s v => ?_, p.1⟩, p.2⟩
    obtain ⟨y, z, rfl⟩ := mem_map.1 (((r i a).1 w t).2.1 ▸ v); have e := (E y z).2
    exact ⟨_, q y z, by rw [← e.d]; exact congrArg₂ (_ ++ [·, ·]) (e 5 (by omega)).symm (e 6 (by omega)).symm⟩
  intro ks; induction ks with
  | nil => exact fun _ => ⟨[], ⟨trivial, nofun⟩, nofun⟩
  | cons y ks jh =>
    intro s; obtain ⟨L, p, q⟩ := jh (subset_of_cons_subset s); have z := s (.head _); have b := A y z; have e := E y z; have c := Exists.intro (p := fun y' => y' ∈ T.kd i w ∧ (y.id, T.nar y.id (X y)) = (y'.id, T.nar y'.id (X y')) ∧ R.Acc B y' ∧ R.Named B y' (X y')) y ⟨z, rfl, b, f y z b⟩
    obtain ⟨M, p', q'⟩ := ih y z b b.1 e.1 (e.2.d ▸ b.2.2.1) b.2.1 b.2.2.2.1
    exact ⟨_, ⟨p.1.app p', forall_mem_append.2 ⟨forall_mem_cons.2 ⟨⟨.single c, b.1, e.1, congrArg BitVec.toNat (e.2 5 (by omega)), g y z b⟩, fun x m => ⟨.head c (q' x m).1, (q' x m).2⟩⟩, p.2⟩⟩, forall_mem_cons.2 ⟨.head _, fun y v => mem_append_right _ (q y v)⟩⟩
/-- the join: the head is the named table of n's run and shows n's statement -/
theorem joinL (a : R.Acc B n) {v} (f : R.Named B n v) (u : R.Gd T B X n.id (T.nar n.id v)) : let x := (n.id, T.nar n.id v); Shows n x.2 ∧ ∃ L, T.Lk (x :: L) ∧ ∀ y ∈ x :: L, R.In T B X x y := have e := opens r a.1 f
  ⟨e.2, (tree o r l u a.1 e.1 (e.2.d ▸ a.2.2.1) a.2.1 a.2.2.2.1).imp fun _ y => ⟨y.1, forall_mem_cons.2 ⟨⟨.refl, a.1, e.1, congrArg BitVec.toNat (e.2 5 (by omega)), u⟩, y.2⟩⟩⟩
omit l in
theorem join (l : R.Last B) (f : R.Finds B X) (a : R.Acc B n) (u : Unf T B X n.id (T.nar n.id (X n))) : let x := (n.id, T.nar n.id (X n)); Shows n x.2 ∧ ∃ L, T.Lk (x :: L) ∧ ∀ y ∈ x :: L, R.In T B X x y := joinL o r l.1 a (f n a) (u.gd l f a.1)
#print axioms finds
#print axioms join
end Rg
end RecursiveGate
