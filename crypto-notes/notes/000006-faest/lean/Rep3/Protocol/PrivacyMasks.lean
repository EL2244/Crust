import Rep3.Protocol.PrivacySame
import Rep3.Protocol.PrivacyOrder
import Rep3.Protocol.Paths
import Rep3.Protocol.Lengths
/-! Where masks are drawn and used. -/
namespace Faest.Rep3.Three.Priv
open Paths
variable {F : Full} {C : Choice} {P : Program} {B r s : Nat}

theorem place' (g : F.Good C P B) {op} (e : F.op r = op) (n : op ≠ .load []) : Place C.settings P.inputs (follow C.listing F.out.1) r op :=
  g.place e (lt_of_opAt e n)

theorem random_kind (g : F.Good C P B) {w A} (e : F.op r = .random w A) : (∃ j, w = .coin j ∧ A = .F2) ∨ ∃ n, w = .mask n := by
  obtain ⟨_, _, _, _, _, ⟨j, _, h⟩ | ⟨n, _, h⟩⟩ := place' g e nofun
  · exact .inl ⟨j, h⟩
  · exact .inr ⟨n, h⟩

theorem mask_place (g : F.Good C P B) {n A} (e : F.op r = .random (.mask n) A) :
    ∃ a b, follow C.listing F.out.1 = a ++ .mask n A :: b ∧ r = pos C.settings P.inputs a ∧ ∀ A, .mask n A ∉ a := by
  obtain ⟨a, i, b, eb, er, ⟨j, _, h, _⟩ | ⟨m, rfl, h⟩⟩ := place' g e nofun <;> cases h
  exact ⟨a, b, eb, er, fun A h => g.wellFormed.allowed a _ b eb ⟨A, h⟩⟩

theorem mask_unique (g : F.Good C P B) {n A A'} (e : F.op r = .random (.mask n) A) (e' : F.op s = .random (.mask n) A') : r = s := by
  obtain ⟨a, b, eb, rfl, h⟩ := mask_place g e
  obtain ⟨a', b', eb', rfl, h'⟩ := mask_place g e'
  rcases List.append_eq_append_iff.1 (eb.symm.trans eb') with ⟨_ | ⟨x, l⟩, rfl, k⟩ | ⟨_ | ⟨x, l⟩, rfl, k⟩
  · simp
  · exact (h' A (by simp [(List.cons.inj k).1])).elim
  · simp
  · exact (h A' (by simp [(List.cons.inj k).1])).elim

theorem op_pos (g : F.Good C P B) {a i b op} (e : follow C.listing F.out.1 = a ++ i :: b) (h : C.settings.ops a i = [op]) :
    F.op (pos C.settings P.inputs a) = op := by
  have := opAt_pos C.settings P.inputs a i b (k := 0) (by simp [h])
  rw [h] at this
  rw [Full.op, g.path, Choice.path, e]; exact this

theorem layer_mem (g : F.Good C P B) {ps sh p} (e : F.op r = .layer ps sh) (hp : p ∈ ps) : p ∈ products (follow C.listing F.out.1) := by
  obtain ⟨a, b, eb, -⟩ := place' g e nofun
  exact List.mem_flatMap.2 ⟨.layer ps, by simp [eb], hp⟩

theorem layer_of (g : F.Good C P B) {p} (hp : p ∈ products (follow C.listing F.out.1)) : ∃ r ps sh, F.op r = .layer ps sh ∧ p ∈ ps := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨a, b, e⟩ := List.append_of_mem hi
  cases i with
  | layer ps => exact ⟨_, ps, _, op_pos g e rfl, hp⟩
  | _ => cases hp

theorem mask_drawn (g : F.Good C P B) {ps sh p} (e : F.op r = .layer ps sh) (hp : p ∈ ps) (m : p.masked = true) :
    ∃ s, s < r ∧ F.op s = .random (.mask p.name) p.field := by
  obtain ⟨a, b, eb, rfl, -⟩ := place' g e nofun
  obtain ⟨x, y, rfl⟩ := List.append_of_mem ((g.wellFormed.allowed a _ b eb p hp).2 m)
  exact ⟨pos C.settings P.inputs x, pos_le C.settings P.inputs x (.mask p.name p.field) y,
    op_pos g (i := .mask p.name p.field) (eb.trans (List.append_assoc ..)) rfl⟩

theorem layer_unique (g : F.Good C P B) {p q} (hp : p ∈ productsOf (F.op r)) (hq : q ∈ productsOf (F.op s)) (e : p.name = q.name) :
    r = s := by
  have no {r s p q} (hp : p ∈ productsOf (F.op r)) (hq : q ∈ productsOf (F.op s)) (e : p.name = q.name) (l : r < s) : False := by
    have m : p ∈ made (F.path.take s) := by
      clear hq
      induction l with
      | refl => rw [made_succ]; exact List.mem_append_right _ hp
      | step _ ih => rw [made_succ]; exact List.mem_append_left _ ih
    have := g.shape.namesUpTo (s + 1)
    rw [made_succ, List.map_append, List.nodup_append] at this
    exact this.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem hq) e
  exact Nat.le_antisymm (Nat.le_of_not_lt (no hq hp e.symm)) (Nat.le_of_not_lt (no hp hq e))

theorem eq_of_name {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p q} (hp : p ∈ ps) (hq : q ∈ ps) (e : p.name = q.name) : p = q := by
  induction ps with
  | nil => cases hp
  | cons a l ih => simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at nd hp hq; grind

theorem of_productsOf {op : Op} {p} (h : p ∈ productsOf op) : ∃ ps sh, op = .layer ps sh ∧ p ∈ ps := by
  cases op with
  | layer ps sh => exact ⟨ps, sh, rfl, h⟩
  | _ => cases h

theorem mask_val (g : F.Good C P B) {n A} (e : F.op s = .random (.mask n) A) (l : s < r) :
    (F.left r).own.state.val (.mask n) = A.decode (hid F s) := by
  induction l with
  | refl => rw [left_own, e]; simp only [Full.hand, Hand.update, State.set, ite_true, drawnL]
  | @step r l ih =>
    have l : s < r := l
    rw [left_own, ← ih]
    cases e' : F.op r with simp only [Full.hand, Hand.update]
    | input => have := g.shape.input e'; omega
    | random w A' => exact ite_eq_right fun (x : Wire.mask n = w) => by subst x; have := mask_unique g e e'; omega
    | layer ps sh =>
      refine List.foldlRecOn (motive := fun t : State => t.val (.mask n) = (F.left r).own.state.val (.mask n)) ps _ rfl fun t h p _ => ?_
      split <;> simpa [State.set, State.publish] using h

/-- The last four steps of a check. -/
theorem after_parts (g : F.Good C P B) {p} (e : F.op r = .parts p) :
    F.op (r + 3) = .verify p ∧ (∃ ps, p.Valid ps) ∧ ∀ l, (F.left (r + 3)).own.memory (.part l) = element (hid F r) l := by
  obtain ⟨b, h, er⟩ := g.shape.parts e
  have e1 : F.op (r + 1) = .reshare p p.folds.length := by
    rw [show r + 1 = b + reshareAt p p.folds.length by simp [reshareAt]; omega]; exact h.reshare (Nat.le_refl _)
  have e2 : F.op (r + 2) = .toss p (p.folds.length + 1) := er ▸ h.lastToss
  refine ⟨er ▸ h.verify, ⟨_, h.valid⟩, fun l => ?_⟩
  rw [left_own, e2]; simp only [Full.hand, Hand.update]
  rw [left_own, e1]; simp only [Full.hand, Hand.update]
  rw [left_own, e]; simp only [Full.hand, Hand.update, drawnL]

theorem unpack_toPrev {me : Me} {ps sh p} (z : me.Sized (.layer ps sh)) (nd : (ps.map (·.name)).Nodup) (hp : p ∈ ps) :
    unpack ps (me.toPrev (.layer ps sh)) p.name =
      p.field.proj (cross (sh.shamir p && p.field != .F2) (me.operand p p.x) (me.operand p p.y) + me.own.operand p p.a) +
        p.field.proj (me.own.mask p) + unpack ps (me.own.drawn .main) p.name + unpack ps (me.nxt.drawn .main) p.name := by
  have a : (me.own.drawn .main).length = packedSize ps := z.own .main
  have b : (me.nxt.drawn .main).length = packedSize ps := z.nxt .main
  simp only [Me.toPrev]
  rw [unpack_xor (by simp [a, b]), unpack_xor (by simp [a]), unpack_pack nd hp, Subfield.proj_add]

theorem val_update {a b : Hand} {op x w w' v v'} (j : b.j = a.j) (old : b.state.val x = a.state.val x)
    (input : ∀ z, op = .input z → w' = w ∧ b.drawn .main = a.drawn .main)
    (random : ∀ A, op = .random x A → b.drawn .main = a.drawn .main)
    (layer : ∀ ps sh, op = .layer ps sh → ∀ p ∈ ps, x = .result p.name → unpack ps w' p.name = unpack ps w p.name ∧ b.mask p = a.mask p) :
    (b.update w' v' op).state.val x = (a.update w v op).state.val x := by
  cases op with simp only [Hand.update]
  | input z => rw [j, (input z rfl).1, (input z rfl).2]
  | random y A => exact ite_congr rfl (fun (e : x = y) => by rw [random A (by rw [e])]) fun _ => old
  | layer ps sh =>
    refine foldl_rel (fun s t : State => s.val x = t.val x) old fun p hp s t e => ?_
    split <;> exact ite_congr rfl (fun k => by rw [(layer ps sh rfl p hp k).1, (layer ps sh rfl p hp k).2]) fun _ => e
  | _ => exact old

theorem Outer.get {a b : Hand} (h : Outer a b) {l : Lin} (e : l b.state = l a.state) : b.get l = a.get l := by
  unfold Hand.get; rw [e, h.j, h.fixed, h.pub]

/-- What step V5 shows of the hidden share of a random part. -/
def shown (F : Full) (r : Nat) (p : Plan) (l : Nat) : K :=
  if p.stops (F.tosses r 0) then (F.left r).own.memory (.part l) else (p.revealed (F.tosses r))[l]?.elim 0 (· (F.left r).own.memory)

/-- The hidden streams are the same after the change of variables, coins aside. -/
structure Twin (F G : Full) : Prop extends Alike F G where
  unused : ∀ r n A, F.op r = .random (.mask n) A → (∀ s, ¬ Publishes (productsOf (F.op s)) n) → hid G r = hid F r
  parts : ∀ r p, F.op r = .verify p → ∀ l, l < 2 * p.length → shown G r p l = shown F r p l

theorem cancel_left {a x y : K} (h : a + x = a + y) : x = y := by grind
theorem cancel_right {a x y : K} (h : x + a = y + a) : x = y := by grind
theorem cancel_mul {a x y : K} (n : a ≠ 0) (h : a * x = a * y) : x = y := by grind

end Faest.Rep3.Three.Priv
