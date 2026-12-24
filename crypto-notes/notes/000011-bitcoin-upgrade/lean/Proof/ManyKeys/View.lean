import Proof.ManyKeys.Public
/-! What the answers depend on while no query is bad. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V} [Nonempty K.Draw] {ω x y z : K.Cells} {s : K.Past}

theorem pub_node {p} (h : K.Node p) : ω.Pub p := .base (.inl (.inl h))
theorem pub_opens {p} (j) (h : p ∈ K.opens (ω.tl j)) : ω.Pub p := .base (.inl (.inr ⟨j, h⟩))
omit [Nonempty K.Draw] in
theorem climbs_node {p l r} (h : K.Climbs p l r) : ∀ e ∈ l, ∀ j ≠ e.2, K.Node (K.ins e.1 j) := by
  induction l generalizing p with
  | nil => simp
  | cons e l ih =>
    intro e' he
    rcases List.mem_cons.1 he with rfl | he
    exacts [h.2.1, ih h.2.2 e' he]
theorem pub_order {k w p} (h : ω.found k = some w) (hp : p ∈ order k w.2) : ω.Pub p := by
  simp only [order, siblings, List.mem_append, List.mem_ofFn, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
  rcases hp with ⟨c, rfl⟩ | ⟨e, he, j, hj, rfl⟩
  · exact .base (.inr ⟨k, w, c, h, rfl⟩)
  · exact pub_node (climbs_node (K.climbs k) e he j (by simpa using hj.2))

/-- The calls of a key's own counter search. -/
def Searched (ω : K.Cells) (k : K.KL ⊕ K.KF) (c : Fin K.counters) : Prop := ∀ c₀ y, ω.found k = some (some c₀, y) → c ≤ c₀

structure Sees (s : K.Past) (x y : K.Cells) : Prop where
  tl : x.tl = y.tl
  tf : x.tf = y.tf
  found : x.found = y.found
  val : ∀ p, x.Pub p → x.val p = y.val p
  rl : ∀ m, slotL s m ≠ none → x.rl m = y.rl m
  rf : ∀ p m, SlotF s p m → x.rf p m = y.rf p m
  look : ∀ i, Queried s i → x.look i = y.look i
  ctr : ∀ k c, x.Searched k c → x.bg (.ctr k (x.msg k) c) = y.bg (.ctr k (x.msg k) c)
def RelB (s : K.Past) (x y : K.Cells) : Prop := (Demanded s → x = y) ∧ Sees s x y

namespace Sees
theorem draw (h : Sees s x y) : x.draw = y.draw := funext fun j => Subtype.ext (by simp only [Cells.draw, h.tl])
theorem pub (h : Sees s x y) : x.Pub = y.Pub := by unfold Pub; rw [h.draw, h.found]
theorem roots (h : Sees s x y) : x.roots = y.roots :=
  Prod.ext (h.val _ (pub_node K.nodes.1)) (h.val _ (pub_node K.nodes.2.1))
theorem msg (h : Sees s x y) : x.msg = y.msg := by
  funext k; cases k <;> simp only [Cells.msg, h.tf, h.val _ (pub_node (K.nodes.2.2 _))]
theorem refl : Sees s x x := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
  fun _ _ _ => rfl⟩
theorem searched (h : Sees s x y) : x.Searched = y.Searched := by unfold Searched; rw [h.found]
theorem symm (h : Sees s x y) : Sees s y x :=
  ⟨h.tl.symm, h.tf.symm, h.found.symm, fun p k => (h.val p (h.pub ▸ k)).symm, fun m k => (h.rl m k).symm,
    fun p m k => (h.rf p m k).symm, fun i k => (h.look i k).symm,
    fun k c e => h.msg ▸ (h.ctr k c (h.searched ▸ e)).symm⟩
theorem trans (h : Sees s x y) (g : Sees s y z) : Sees s x z :=
  ⟨h.tl.trans g.tl, h.tf.trans g.tf, h.found.trans g.found, fun p k => (h.val p k).trans (g.val p (h.pub ▸ k)),
    fun m k => (h.rl m k).trans (g.rl m k), fun p m k => (h.rf p m k).trans (g.rf p m k),
    fun i k => (h.look i k).trans (g.look i k), fun k c e => (h.ctr k c e).trans (h.msg ▸ g.ctr k c (h.searched ▸ e))⟩
theorem anti {e} (h : Sees (e :: s) x y) : Sees s x y :=
  ⟨h.tl, h.tf, h.found, h.val, fun m k => h.rl m fun a => k (slotL_none a), fun p m k => h.rf p m (.inl k),
    fun i k => h.look i (queried_cons.2 (.inr k)), h.ctr⟩
theorem lay (h : Sees s x y) (k) : (x.found k).map (x.lay k) = (y.found k).map (y.lay k) := by
  rw [← h.found]
  cases e : x.found k with
  | none => rfl
  | some w => exact congrArg some (Prod.ext rfl (List.map_congr_left fun p hp => h.val p (pub_order e hp)))
theorem honest (h : Sees s x y) {t a} (nb : ¬ x.BadAt s (.hash t a)) (k : x.Honest t a) : y.Honest t a :=
  ⟨k.1, k.2.trans (funext fun i => h.val _ (by_contra fun n => nb (.inl ⟨k, i, n⟩)))⟩
end Sees

theorem relB_eqv (s : K.Past) : Equivalence (RelB s) :=
  ⟨fun _ => ⟨fun _ => rfl, .refl⟩, fun h => ⟨fun d => (h.1 d).symm, h.2.symm⟩,
    fun h g => ⟨fun d => (h.1 d).trans (g.1 d), h.2.trans g.2⟩⟩
theorem RelB.anti {e} (h : RelB (e :: s) x y) : RelB s x y := ⟨fun d => h.1 (dem_cons.2 (.inr d)), h.2.anti⟩
theorem relB_ind {c} (a b) : RelB (K := K) (⟨c, a⟩ :: s) = RelB (⟨c, b⟩ :: s) := by
  have : ∀ a b x y, RelB (K := K) (⟨c, a⟩ :: s) x y → RelB (⟨c, b⟩ :: s) x y := fun a b x y h =>
    ⟨fun d => h.1 (dem_cons.2 ((dem_cons (e := ⟨c, b⟩)).1 d)), h.2.tl, h.2.tf, h.2.found, h.2.val, h.2.rl, h.2.rf,
      fun i k => h.2.look i (queried_cons.2 ((queried_cons (e := ⟨c, b⟩)).1 k)), h.2.ctr⟩
  exact funext₂ fun x y => propext ⟨this _ _ _ _, this _ _ _ _⟩

theorem RelB.same {c a} (h : RelB (⟨c, a⟩ :: s) x y) (ox : Ok x.Bad₂ (⟨c, a⟩ :: s)) (oy : Ok y.Bad₂ (⟨c, a⟩ :: s)) :
    x.ansT s c = y.ansT s c := by
  by_cases d : Demanded (⟨c, a⟩ :: s)
  · rw [h.1 d]
  rw [ansT_eq ox d, ansT_eq oy d]
  have d' : ¬ Demanded s := fun k => d (dem_cons.2 (.inr k))
  replace h := h.2
  cases c with
  | pub => exact h.roots
  | demand => exact (d (dem_cons.2 (.inl rfl))).elim
  | signL m =>
    simp only [ansI]; split_ifs with k
    swap; · rfl
    obtain ⟨j, e⟩ := slotL_new (m := m) (a := a) k
    rw [← h.rl m (by simp [e]), ← h.tl]
    have l := fun k => h.lay (.inl k)
    simp only [found, msg] at l
    simp only [sigL, l, List.map_congr_left fun p hp => h.val p (pub_opens _ hp)]
  | signF p m =>
    simp only [ansI]; split_ifs with k
    swap; · rfl
    have l := h.lay (.inr p)
    simp only [found, msg] at l
    simp only [sigF, l, h.rf p m (.inr ⟨rfl, k⟩)]
  | query i =>
    have nx : ¬ x.BadAt s i := fun b => ox.2 ⟨d', i, rfl, b⟩
    have ny : ¬ y.BadAt s i := fun b => oy.2 ⟨d', i, rfl, b⟩
    have lk := h.look i (queried_cons.2 (.inl rfl))
    replace h := h.anti
    cases i with
    | hash t v =>
      simp only [ansI]
      by_cases k : x.Honest t v
      · rw [ite_eq_left k, ite_eq_left (h.honest nx k)]
        exact h.val _ (.hash k.1 fun i => by_contra fun n => nx (.inl ⟨k, i, n⟩))
      · rw [ite_eq_right k, ite_eq_right fun k' => k (h.symm.honest ny k')]; exact lk
    | hashL r b =>
      have : (fun j => ∃ m, b = K.bind .hashL x.roots m ∧ r = x.rl m ∧ slotL s m = some j) =
          fun j => ∃ m, b = K.bind .hashL y.roots m ∧ r = y.rl m ∧ slotL s m = some j := by
        rw [h.roots]; funext j
        exact propext (exists_congr fun m => and_congr_right fun _ => and_congr_left fun e => by rw [h.rl m (by simp [e])])
      simp only [ansI]
      by_cases k : ∃ j m, b = K.bind .hashL x.roots m ∧ r = x.rl m ∧ slotL s m = some j
      · rw [dite_eq_left k, dite_eq_left (this ▸ k :), h.tl]; congr 3
      · rw [dite_eq_right k, dite_eq_right (this ▸ k :)]; exact lk
    | hashF r p b =>
      have key : ∀ {x y : K.Cells}, Sees s x y → ¬ x.BadAt s (.hashF r p b) →
          (∃ m, b = K.bind .hashF x.roots m ∧ r = x.rf p m) → ∃ m, b = K.bind .hashF y.roots m ∧ r = y.rf p m :=
        fun h n ⟨m, e, e'⟩ => ⟨m, h.roots ▸ e, e'.trans (h.rf p m (by_contra fun k => n ⟨m, e, .inl ⟨k, e'⟩⟩))⟩
      simp only [ansI]
      by_cases k : ∃ m, b = K.bind .hashF x.roots m ∧ r = x.rf p m
      · rw [ite_eq_left k, ite_eq_left (key h nx k), h.tf]
      · rw [ite_eq_right k, ite_eq_right fun k' => k (key h.symm ny k')]; exact lk
    | _ => exact lk
end Upgrade.ManyKeys.Key.Cells
