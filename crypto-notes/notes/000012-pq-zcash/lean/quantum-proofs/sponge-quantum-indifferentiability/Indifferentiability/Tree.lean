import Indifferentiability.Records
/-! Collision-free records, filed under their strings. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc Mt rows cols)

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
/-- The state after absorbing a string with the pairs of D. -/
def node (D : Rc (R × C)) : List R → Option (R × C)
  | [] => some 0
  | m :: w => (node D w).bind fun s => val false (s + (m, 0)) D
def Rooted (ℓ : ℕ) (D : Rc (R × C)) (x : R × C) : Prop := ∃ w s, w.length < ℓ ∧ node D w = some s ∧ s.2 = x.2
def CF (ℓ : ℕ) (D : Rc (R × C)) : Prop := Mt univ univ D ∧
  ∀ w w' s s', w.length ≤ ℓ → w'.length ≤ ℓ → node D w = some s → node D w' = some s' → s.2 = s'.2 → w = w'
/-- The inner part of y is not 0 and does not occur in D. -/
def Fresh (D : Rc (R × C)) (y : R × C) : Prop := y.2 ≠ 0 ∧ ∀ e ∈ D, e.1.2 ≠ y.2 ∧ e.2.2 ≠ y.2
abbrev GTab (R C : Type) (ℓ : ℕ) := Str R ℓ → Option (R × C)
/-- The tables O and G of a record. -/
def unf (ℓ : ℕ) (D : Rc (R × C)) : OTab R C × GTab R C ℓ := (fun x => if Rooted ℓ D x then none else val false x D, fun w => node D w.1)
/-- The compression of the intermediate oracle. -/
abbrev parH : Addr R C → Rc (R × C) → Option (Rc (R × C)) := parX Fresh
/-- The strings with a value form a tree. -/
def PC (g : GTab R C ℓ) : Prop := ∀ w v, w.up = some v → g w ≠ none → g v ≠ none
def Internal (g : GTab R C ℓ) (v : Str R ℓ) : Prop := ∃ w, w.up = some v ∧ g w ≠ none
/-- Full compression of the cell w, if it is not internal. -/
def parG (w : Str R ℓ) (g : GTab R C ℓ) : Option (GTab R C ℓ) :=
  (if Internal g w then none else (g w).map fun _ => none).map (Function.update g w)
/-- The compressions of O. -/
def parF (x : R × C) (O : OTab R C) : Option (OTab R C) := (O x).map fun _ => Function.update O x none
def parB (y : R × C) (O : OTab R C) : Option (OTab R C) :=
  if ∃ x x', x ≠ x' ∧ O x = some y ∧ O x' = some y then none else (least (O · = some y)).map fun x => Function.update O x none
/-- The fraction of values left out beside t pairs. -/
def zeta (C : Type) [Fintype C] (t : ℕ) : ℝ := (2 * t + 1) / Fintype.card C
variable {D E : Rc (R × C)} {q : Addr R C} {t : ℕ} {x y s : R × C} {m : R} {v : List R} {w : Str R ℓ}

theorem up_iff {w v : Str R ℓ} : w.up = some v ↔ w.1.tail = v.1 := by
  unfold Str.up; split_ifs with h
  · exact ⟨nofun, fun k => absurd (k ▸ h) v.2.1⟩
  · exact ⟨fun k => congrArg Subtype.val (Option.some.inj k), fun k => congrArg some (Subtype.ext k)⟩
theorem up_none {w : Str R ℓ} : w.up = none ↔ w.1.tail = [] := by
  unfold Str.up; split_ifs with h <;> simp [h]
theorem Str.eq_cons (w : Str R ℓ) : w.1 = w.last :: w.1.tail := (List.cons_head_tail w.2.1).symm
theorem push_val (h : w.1.length < ℓ) (m : R) : (w.push m).1 = m :: w.1 := congrArg Subtype.val (dif_pos h : w.push m = ⟨m :: w.1, by simp, h⟩)
theorem val_iff (c : Mt univ univ D) : val false x D = some y ↔ (x, y) ∈ D := ⟨val_mem, fun h => val_of (b := false) c h⟩
theorem node_cons (c : Mt univ univ D) : node D (m :: v) = some y ↔ ∃ s, node D v = some s ∧ (s + (m, 0), y) ∈ D := by
  simp only [node, Option.bind_eq_some_iff, val_iff c]
theorem node_mono (c : Mt univ univ D) (h : E ⊆ D) : ∀ {u a}, node E u = some a → node D u = some a
  | [], _, k => k
  | _ :: _, _, k => by
    obtain ⟨s, k1, k2⟩ := (node_cons (c.sub h)).1 k
    exact (node_cons c).2 ⟨s, node_mono c h k1, h k2⟩
theorem Fresh.node (f : Fresh D y) (h : node D v = some s) : s.2 ≠ y.2 := by
  rcases v with _ | ⟨m, v⟩
  · obtain rfl := Option.some.inj h; exact f.1.symm
  · obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 h
    exact (f.2 _ (val_mem k)).2
theorem CF.sub (c : CF ℓ D) (h : E ⊆ D) : CF ℓ E :=
  ⟨c.1.sub h, fun w w' s s' a b k k' => c.2 w w' s s' a b (node_mono c.1 h k) (node_mono c.1 h k')⟩
theorem Rooted.mono (c : Mt univ univ D) (h : E ⊆ D) (r : Rooted ℓ E x) : Rooted ℓ D x :=
  let ⟨w, s, a, b, e⟩ := r; ⟨w, s, a, node_mono c h b, e⟩
theorem node_uses (c : Mt univ univ D) (x y : R × C) : ∀ {u a}, node D u = some a → node (D.erase (x, y)) u = some a ∨
    ∃ v s, v.length < u.length ∧ node (D.erase (x, y)) v = some s ∧ s.2 = x.2
  | [], _, k => Or.inl k
  | m :: u, a, k => by
    obtain ⟨s, k1, k2⟩ := (node_cons c).1 k
    rcases node_uses c x y k1 with h | ⟨v, s', h1, h2⟩
    · by_cases e : (s + (m, 0), a) = (x, y)
      · exact Or.inr ⟨u, s, by simp, h, by rw [← (Prod.mk.inj e).1]; simp⟩
      · exact Or.inl ((node_cons (c.sub (erase_subset _ _))).2 ⟨s, h, mem_erase.2 ⟨e, k2⟩⟩)
    · exact Or.inr ⟨v, s', by simp; omega, h2⟩
theorem opt_eq {α : Type} {a b : Option α} (h : ∀ x, a = some x ↔ b = some x) : a = b := Option.ext h
theorem erase_off (c : Mt univ univ D) (n : ¬ Rooted ℓ (D.erase (x, y)) x) {u : List R} (lu : u.length ≤ ℓ) :
    node D u = node (D.erase (x, y)) u := opt_eq fun _ => ⟨fun k => (node_uses c x y k).resolve_right fun ⟨v, s, a, b, e⟩ =>
  n ⟨v, s, by omega, b, e⟩, node_mono c (erase_subset _ _)⟩
theorem fresh_new (c : Mt univ univ D) (f : Fresh (D.erase (x, y)) y) : ∀ {u a}, node D u = some a → node (D.erase (x, y)) u = some a ∨
    ∃ m v s, u = m :: v ∧ node (D.erase (x, y)) v = some s ∧ s + (m, 0) = x ∧ a = y
  | [], _, k => Or.inl k
  | m :: u, a, k => by
    obtain ⟨s, k1, k2⟩ := (node_cons c).1 k
    by_cases e : (s + (m, 0), a) = (x, y)
    · rcases fresh_new c f k1 with h | ⟨m', v, s', -, h1, h2, rfl⟩
      · exact Or.inr ⟨m, u, s, rfl, h, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
      · exact absurd (by simpa using congrArg Prod.snd (h2.trans (Prod.mk.inj e).1.symm)) (f.node h1)
    · rcases fresh_new c f k1 with h | ⟨m', v, s', -, h1, h2, rfl⟩
      · exact Or.inl ((node_cons (c.sub (erase_subset _ _))).2 ⟨s, h, mem_erase.2 ⟨e, k2⟩⟩)
      · exact absurd (by simp) (f.2 _ (mem_erase.2 ⟨e, k2⟩)).1
theorem cf_empty : CF ℓ (∅ : Rc (R × C)) := by
  have m : Mt univ univ (∅ : Rc (R × C)) := by simp [Mt]
  have k : ∀ w s, node (∅ : Rc (R × C)) w = some s → w = [] := fun w s h => by
    rcases w with _ | ⟨m', w⟩
    exacts [rfl, by simpa using (node_cons m).1 h]
  exact ⟨m, fun w w' s s' _ _ a b _ => (k w s a).trans (k w' s' b).symm⟩
theorem unf_empty : unf ℓ (∅ : Rc (R × C)) = (fun _ => none, fun _ => none) := by
  refine Prod.ext (funext fun x => ?_) (funext fun w => ?_)
  · simp only [unf]; split_ifs; exacts [rfl, val_none.2 (by simp)]
  · simp only [unf]; rw [w.eq_cons]
    exact opt_eq fun _ => by simp [node_cons (cf_empty (ℓ := ℓ)).1]
theorem add_back (s x : R × C) (e : s.2 = x.2) : s + (x.1 + s.1, 0) = x :=
  Prod.ext (by simp only [Prod.fst_add]; rw [add_left_comm, ZModModule.add_self, add_zero]) (by simpa using e)
theorem unf_inj (a : Mt univ univ D) (b : Mt univ univ E) (h : unf ℓ D = unf ℓ E) : D = E := by
  have k : ∀ {D E : Rc (R × C)}, Mt univ univ D → Mt univ univ E → unf ℓ D = unf ℓ E → D ⊆ E := fun {D E} a b h e he => by
    have g : ∀ u : List R, u.length ≤ ℓ → node D u = node E u := fun u l => by
      rcases u with _ | ⟨m, u⟩
      exacts [rfl, congrFun (congrArg Prod.snd h) ⟨m :: u, by simp, l⟩]
    by_cases r : Rooted ℓ D e.1
    · obtain ⟨w, s, l, n, c⟩ := r
      have := (node_cons (m := e.1.1 + s.1) a).2 ⟨s, n, by rwa [add_back s e.1 c]⟩
      rw [g _ (by simpa using l)] at this
      obtain ⟨s', n', k⟩ := (node_cons b).1 this
      obtain rfl : s = s' := Option.some.inj (n.symm.trans ((g w l.le).trans n'))
      rwa [add_back s e.1 c] at k
    · have := congrFun (congrArg Prod.fst h) e.1
      simp only [unf, if_neg r, (val_iff a).2 he] at this
      split_ifs at this
      exact (val_iff b).1 this.symm
  exact (k a b h).antisymm (k b a h.symm)
theorem unf_pc (D : Rc (R × C)) : PC (unf ℓ D).2 := fun w v h k n => k (by
  simp only [unf] at n ⊢
  rw [w.eq_cons, up_iff.1 h, node, n]; rfl)
theorem tree_card (c : CF ℓ D) : (univ.filter fun w => (unf ℓ D).2 w ≠ none).card ≤ D.card := by
  refine le_trans (card_le_card_of_injOn (t := cols D) (fun w => ((unf ℓ D).2 w).getD 0) (fun w h => ?_) fun w h w' h' e => ?_) card_image_le
  · obtain ⟨y, k⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 h).2
    beta_reduce; rw [k]
    simp only [unf] at k; rw [w.eq_cons] at k
    obtain ⟨s, -, k⟩ := (node_cons c.1).1 k
    exact mem_image_of_mem Prod.snd k
  · obtain ⟨y, k⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 h).2
    obtain ⟨y', k'⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 h').2
    beta_reduce at e; rw [k, k'] at e
    exact Subtype.ext (c.2 _ _ y y' w.2.2 w'.2.2 k k' (congrArg Prod.snd e))
theorem erase_inv (c : Mt univ univ D) (f : Fresh (D.erase (x, y)) x) (u : List R) : node D u = node (D.erase (x, y)) u :=
  opt_eq fun _ => ⟨fun k => (node_uses c x y k).resolve_right fun ⟨_, _, _, b, e⟩ => f.node b e, node_mono c (erase_subset _ _)⟩
theorem cf_cl (q : Addr R C) : Cl (parH q) (CF ℓ) := fun D E h => by
  rcases q with _ | ⟨b, x⟩
  · cases h
  obtain ⟨y, m, -, rfl, f⟩ := parX_iff.1 h
  refine ⟨fun c => c.sub (erase_subset _ _), fun c => ⟨m, fun w w' s s' l l' a a' e => ?_⟩⟩
  cases b
  · rcases fresh_new m f a with k | ⟨n, v, r, rfl, k1, k2, rfl⟩ <;> rcases fresh_new m f a' with k' | ⟨n', v', r', rfl, k1', k2', rfl⟩
    · exact c.2 _ _ _ _ l l' k k' e
    · exact absurd e (f.node k)
    · exact absurd e.symm (f.node k')
    · have e := k2.trans k2'.symm
      obtain rfl := c.2 v v' r r' (by simp at l; omega) (by simp at l'; omega) k1 k1' (by simpa using congrArg Prod.snd e)
      obtain rfl := Option.some.inj (k1.symm.trans k1')
      rw [(Prod.mk.inj (add_left_cancel e)).1]
  · exact c.2 _ _ _ _ l l' (erase_inv m f w ▸ a) (erase_inv m f w' ▸ a') e
theorem fresh_many (b : Bool) (m : Mt univ univ D) (l : D.card ≤ t) :
    (1 - zeta C t) * Fintype.card (R × C) ≤ (univ.filter fun y => val b y D = none ∧ Fresh D y).card := by
  set L : Finset C := insert 0 (D.image (·.1.2) ∪ D.image (·.2.2)) with hL
  have a : L.card ≤ 2 * t + 1 := (card_insert_le _ _).trans (by
    have := card_union_le (D.image (·.1.2)) (D.image (·.2.2))
    have := card_image_le (s := D) (f := (·.1.2)); have := card_image_le (s := D) (f := (·.2.2)); omega)
  have s : (univ : Finset R) ×ˢ Lᶜ ⊆ univ.filter fun y => val b y D = none ∧ Fresh D y := fun y hy => by
    have := mem_compl.1 (mem_product.1 hy).2
    simp only [hL, mem_insert, mem_union, mem_image, not_or, not_exists, not_and] at this
    refine mem_filter.2 ⟨mem_univ _, val_none.2 fun z k => ?_, this.1, fun e he => ⟨this.2.1 e he, this.2.2 e he⟩⟩
    cases b
    exacts [this.2.1 _ k rfl, this.2.2 _ k rfl]
  refine le_trans ?_ (Nat.cast_le.2 (card_le_card s))
  have c0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have a' : (L.card : ℝ) ≤ 2 * t + 1 := by exact_mod_cast a
  rw [card_product, card_compl, card_univ, Fintype.card_prod, zeta]
  push_cast [Nat.cast_sub (card_le_univ L)]
  rw [show (1 - (2 * t + 1) / (Fintype.card C : ℝ)) * (Fintype.card R * Fintype.card C) = Fintype.card R * (Fintype.card C - (2 * t + 1)) by
    field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
theorem int_upd (g : GTab R C ℓ) (w : Str R ℓ) (a : Option (R × C)) : Internal (Function.update g w a) w ↔ Internal g w :=
  exists_congr fun u => and_congr_right fun h => by
    rw [Function.update_of_ne fun e => by
      have := congrArg List.length (up_iff.1 h)
      have := List.length_pos_iff.2 w.2.1
      rw [e, List.length_tail] at *; omega]
theorem parG_iff {g e : GTab R C ℓ} : parG w g = some e ↔ ¬ Internal g w ∧ g w ≠ none ∧ e = Function.update g w none := by
  unfold parG; split_ifs with h
  · simp [h]
  · cases g w <;> simp [h, eq_comm]
theorem parF_iff {O e : OTab R C} : parF x O = some e ↔ O x ≠ none ∧ e = Function.update O x none := by
  unfold parF; cases O x <;> simp [eq_comm]
theorem parB_iff {O e : OTab R C} : parB y O = some e ↔ ∃ x, O x = some y ∧ (∀ x', O x' = some y → x' = x) ∧ e = Function.update O x none := by
  unfold parB; split_ifs with h
  · obtain ⟨x, x', n, a, b⟩ := h
    exact ⟨nofun, fun ⟨_, _, u, _⟩ => absurd ((u x a).trans (u x' b).symm) n⟩
  · rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨x, a, b⟩ => have a := least_some (p := (O · = some y)) a; ⟨x, a, fun x' k => by_contra fun n => h ⟨x', x, n, k, a⟩, b.symm⟩,
      fun ⟨x, a, u, b⟩ => ⟨x, least_uniq a u, b.symm⟩⟩
theorem parG_wf (w : Str R ℓ) : WF (parG w : GTab R C ℓ → _) := fun g e h =>
  opt_eq fun e' => ⟨fun k => absurd (by rw [(parG_iff.1 h).2.2, Function.update_self]) (parG_iff.1 k).2.1, nofun⟩
theorem parF_wf (x : R × C) : WF (parF x) := fun g e h =>
  opt_eq fun e' => ⟨fun k => absurd (by rw [(parF_iff.1 h).2, Function.update_self]) (parF_iff.1 k).1, nofun⟩
theorem parB_wf (y : R × C) : WF (parB y) := fun g e h => opt_eq fun e' => ⟨fun k => by
  obtain ⟨x, -, u, rfl⟩ := parB_iff.1 h
  obtain ⟨x', a, -⟩ := parB_iff.1 k
  by_cases c : x' = x
  · rw [c, Function.update_self] at a; cases a
  · exact absurd (u x' (by rwa [Function.update_of_ne c] at a)) c, nofun⟩
/-- The pair of a node without children can be erased alone. -/
theorem erase_node (c : CF ℓ D) (a : node D v = some s) (l : v.length < ℓ)
    (n : ∀ m', (m' :: m :: v).length ≤ ℓ → node D (m' :: m :: v) = none) (y : R × C) :
    ∀ {u : List R}, u.length ≤ ℓ → u ≠ m :: v → node D u = node (D.erase (s + (m, 0), y)) u
  | [], _, _ => rfl
  | m' :: u, lu, ne => opt_eq fun b => ⟨fun k => by
      obtain ⟨s', k1, k2⟩ := (node_cons c.1).1 k
      have lu' : u.length < ℓ := lu
      refine (node_cons (c.1.sub (erase_subset _ _))).2 ⟨s', erase_node c a l n y lu'.le (fun e => ?_) ▸ k1, mem_erase.2 ⟨fun e => ?_, k2⟩⟩
      · rw [e, n m' (e ▸ lu)] at k; cases k
      · have e := (Prod.mk.inj e).1
        obtain rfl := c.2 u v s' s lu'.le l.le k1 a (by simpa using congrArg Prod.snd e)
        obtain rfl := Option.some.inj (k1.symm.trans a)
        exact ne (by rw [(Prod.mk.inj (add_left_cancel e)).1]), node_mono c.1 (erase_subset _ _)⟩
theorem fresh_leaf (c : CF ℓ D) (a : node D v = some s) (h : (s + (m, 0), y) ∈ D) (f : Fresh (D.erase (s + (m, 0), y)) y) (m' : R)
    (l : (m' :: m :: v).length ≤ ℓ) : node D (m' :: m :: v) = none := opt_eq fun b => ⟨fun k => by
  have g := (node_cons c.1).2 ⟨s, a, h⟩
  obtain ⟨s', k1, k2⟩ := (node_cons c.1).1 k
  obtain rfl := Option.some.inj (g.symm.trans k1)
  simp only [List.length_cons] at l
  by_cases e : (y + (m', 0), b) = (s + (m, 0), y)
  · exact absurd (c.2 _ _ _ _ (by simp; omega) (by omega) g a (by simpa using congrArg (·.1.2) e)) (List.cons_ne_self _ _)
  · exact absurd (by simp) (f.2 _ (mem_erase.2 ⟨e, k2⟩)).1, nofun⟩
/-- A forward query at the point of (x.1 + s.1) :: v leaves every other string of length at most ℓ alone. -/
theorem node_keep (c : CF ℓ D) (l : v.length < ℓ) (h : parH (some (false, x)) D = some E) (n : node D v = some s ∨ node E v = some s)
    (e : s.2 = x.2) {u : List R} (lu : u.length ≤ ℓ) (ne : u ≠ (x.1 + s.1) :: v) : node D u = node E u := by
  obtain ⟨y, -, k, rfl, f⟩ := parX_iff.1 h
  have a := n.elim id (node_mono c.1 (erase_subset _ _))
  generalize hm : x.1 + s.1 = m at ne
  obtain rfl : x = s + (m, 0) := by rw [← hm, add_back s x e]
  exact erase_node c a l (fresh_leaf c a k f) y lu ne
/-- Off the tree, or in the inverse direction, the tree does not change. -/
theorem node_keep_off (c : CF ℓ D) (h : parH (some (false, x)) D = some E) (n : ¬ Rooted ℓ D x ∨ ¬ Rooted ℓ E x)
    {u : List R} (lu : u.length ≤ ℓ) : node D u = node E u := by
  obtain ⟨y, -, -, rfl, -⟩ := parX_iff.1 h
  exact erase_off c.1 (n.elim (mt (Rooted.mono c.1 (erase_subset _ _))) id) lu
theorem node_keep_inv (c : CF ℓ D) (h : parH (some (true, y)) D = some E) {u : List R} (lu : u.length ≤ ℓ) : node D u = node E u := by
  obtain ⟨x, -, -, rfl, f⟩ := parX_iff.1 h
  exact erase_inv c.1 f u
/-- An inverse query at the value of a node is a plain lookup. -/
theorem inv_node (c : CF ℓ D) (l : v.length < ℓ) (a : node D v = some s) (h : node D (m :: v) = some y) :
    val true y D = some (s + (m, 0)) ∧ parH (some (true, y)) D = none ∧ ∀ E, parH (some (true, y)) E ≠ some D := by
  obtain ⟨s', k1, k⟩ := (node_cons c.1).1 h
  obtain rfl := Option.some.inj (a.symm.trans k1)
  refine ⟨val_of (b := true) c.1 k, opt_eq fun E => ⟨fun z => ?_, nofun⟩, fun E z => ?_⟩
  · obtain ⟨x, -, k', rfl, f⟩ := parX_iff.1 z
    obtain rfl : x = s + (m, 0) := congrArg Prod.fst (c.1.2 _ k' _ k (Or.inr rfl))
    exact absurd (by simp) (f.node (erase_inv c.1 f v ▸ a))
  · obtain ⟨x, b, k', e, -⟩ := parX_iff.1 z
    rw [e] at k
    exact (mem_erase.1 k).1 (b.2 _ (mem_of_mem_erase k) _ k' (Or.inr rfl))
theorem val_other {x' : R × C} (n : x' ≠ x) : val false x' (D.erase (x, y)) = val false x' D :=
  least_congr fun _ => by simp [pair, n]
theorem val_gone {b : Bool} (c : Mt univ univ D) (h : pair b x y ∈ D) : val b x (D.erase (pair b x y)) = none := val_none.2 fun z k =>
  (mem_erase.1 k).1 (c.2 _ (mem_of_mem_erase k) _ h (by cases b <;> simp [pair]))
theorem rest_some {b : Bool} (h : val b x D = some y) : rest (some (b, x)) D = D.erase (pair b x y) := by simp [rest, h]
theorem rest_none {b : Bool} (h : val b x D = none) : rest (some (b, x)) D = D := by simp [rest, h]
theorem unf_node (c : CF ℓ D) (l : v.length < ℓ) (e : w.1 = m :: v) (a : node D v = some s) (h : (s + (m, 0), y) ∈ D)
    (n : ¬ Internal (unf ℓ D).2 w) :
    unf ℓ (D.erase (s + (m, 0), y)) = ((unf ℓ D).1, Function.update (unf ℓ D).2 w none) := by
  have n' : ∀ m', (m' :: m :: v).length ≤ ℓ → node D (m' :: m :: v) = none := fun m' l' => by_contra fun k =>
    n ⟨⟨m' :: m :: v, by simp, l'⟩, up_iff.2 e.symm, k⟩
  have k := @erase_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c a l n' y
  have av := k l.le (List.cons_ne_self _ _).symm ▸ a
  refine Prod.ext (funext fun x => ?_) (funext fun u => ?_)
  · simp only [unf]
    split_ifs with r r' r'
    · rfl
    · exact absurd (r.mono c.1 (erase_subset _ _)) r'
    · obtain ⟨u, s', lu, b, d⟩ := r'
      obtain rfl : u = m :: v := by_contra fun ne => r ⟨u, s', lu, k lu.le ne ▸ b, d⟩
      refine val_none.2 fun z g => ?_
      have := (node_cons (m := x.1 + s'.1) c.1).2 ⟨s', b, by rw [add_back s' x d]; exact mem_of_mem_erase g⟩
      rw [n' _ lu] at this; cases this
    · exact val_other fun g => r' ⟨v, s, l, a, by simp [g]⟩
  · by_cases g : u = w
    · subst g
      simp only [unf, Function.update_self, e, node, av, Option.bind_some]
      exact val_gone (b := false) c.1 h
    · simp only [Function.update_of_ne g]
      exact (k u.2.2 fun z => g (Subtype.ext (z.trans e.symm))).symm
theorem unf_off (c : Mt univ univ D) (h : (x, y) ∈ D) (n : ¬ Rooted ℓ (D.erase (x, y)) x) :
    unf ℓ (D.erase (x, y)) = (Function.update (unf ℓ D).1 x none, (unf ℓ D).2) ∧ (unf ℓ D).1 x = some y := by
  have r : ∀ x', Rooted ℓ (D.erase (x, y)) x' ↔ Rooted ℓ D x' := fun x' =>
    ⟨Rooted.mono c (erase_subset _ _), fun ⟨u, s, l, a, e⟩ => ⟨u, s, l, erase_off c n l.le ▸ a, e⟩⟩
  refine ⟨Prod.ext (funext fun x' => ?_) (funext fun u => (erase_off c n u.2.2).symm), by
    simp only [unf, if_neg (mt (r x).2 n), (val_iff c).2 h]⟩
  by_cases g : x' = x
  · subst g
    simp only [unf, Function.update_self, if_neg n]; exact val_gone (b := false) c h
  · simp only [Function.update_of_ne g, unf, r, val_other g]
theorem kids_many {b : Bool} {n : ℕ} (z : zeta C t ≤ 1 / 2) (c : Mt univ univ D) (l : D.card ≤ t) (h : val b x D = none)
    (k : n ≤ Fintype.card (R × C)) : (1 - zeta C t) * n ≤ (kids (parH (some (b, x))) D).card := by
  rw [parX_kids c h]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 k) (by linarith)).trans (by convert fresh_many (!b) c l)
theorem kids_le {B X : Type} [Fintype B] [Fintype X] {par : B → Option B} {e : B} (g : X → B) (h : ∀ b, par b = some e → ∃ x, g x = b) :
    (kids par e).card ≤ Fintype.card X :=
  (card_le_card fun b k => mem_image.2 ((h b (mem_kids.1 k)).imp fun _ a => ⟨mem_univ _, a⟩)).trans (card_image_le (f := g))
theorem zeta0 : 0 ≤ zeta C t := by unfold zeta; positivity
theorem wf_right {A B : Type} {p : B → Option B} (h : WF p) : WF fun x : A × B => (p x.2).map (x.1, ·) := fun b e k => by
  obtain ⟨e', k1, rfl⟩ := Option.map_eq_some_iff.1 k
  simp [h _ _ k1]
theorem wf_left {A B : Type} {p : A → Option A} (h : WF p) : WF fun x : A × B => (p x.1).map (·, x.2) := fun b e k => by
  obtain ⟨e', k1, rfl⟩ := Option.map_eq_some_iff.1 k
  simp [h _ _ k1]
theorem swp_relabel {B B' : Type} [Fintype B] [Fintype B'] (e : B ≃ B') (p : B → Option B) (p' : B' → Option B')
    (h : ∀ b, p' (e b) = (p b).map e) (b b₁ : B) : swp p' (e b) (e b₁) = swp p b b₁ := by
  have k : ∀ a r, e a ∈ kids p' (e r) ↔ a ∈ kids p r := fun a r => by
    rw [mem_kids, mem_kids, h]; cases p a <;> simp
  have c : ∀ r, kids p' (e r) = (kids p r).map e.toEmbedding := fun r => by
    ext a; obtain ⟨a, rfl⟩ := e.surjective a; rw [k]; simp
  have d : ∀ r a, dif p' (e r) (e a) = dif p r a := fun r a => by simp only [dif, k, c r, card_map, e.injective.eq_iff, mem_map_equiv, e.symm_apply_apply]
  simp only [swp, of_apply, e.injective.eq_iff]
  rw [← e.sum_comp]; simp only [d, c, map_nonempty]
theorem swp_lft {A B : Type} [Fintype A] [Fintype B] (p : A → Option A) :
    swp (fun x : A × B => (p x.1).map (·, x.2)) = lft (swp p) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [← swp_relabel (Equiv.prodComm A B) _ (fun x : B × A => (p x.2).map (x.1, ·)) (fun x => by simp [Function.comp_def]), swp_bk fun _ => p]
  rfl
/-- The intermediate oracle against full compressions of the tables. -/
theorem file_node (z : zeta C t ≤ 1 / 2) (l : v.length < ℓ) (e : w.1 = m :: v) :
    Near (fun D => CF ℓ D ∧ (rest (some (false, s + (m, 0))) D).card ≤ t ∧ node D v = some s)
      (pk (fun D => some (unf ℓ D)) * swp (parH (some (false, s + (m, 0))))) (bk (fun _ => swp (parG w)) * pk fun D => some (unf ℓ D))
      (1.5 * √(zeta C t)) := by
  have up : ∀ {D : Rc (R × C)} {y}, CF ℓ D → node D v = some s → (s + (m, 0), y) ∈ D → (unf ℓ D).2 w = some y := fun c a h => by
    simp only [unf, e]; exact (node_cons c.1).2 ⟨s, a, h⟩
  have kl : ∀ e', (kids (fun x : OTab R C × GTab R C ℓ => (parG w x.2).map (x.1, ·)) e').card ≤ Fintype.card (R × C) := fun e' =>
    kids_le (fun y => (e'.1, Function.update e'.2 w (some y))) fun b k => by
      obtain ⟨g, k1, rfl⟩ := Option.map_eq_some_iff.1 k
      obtain ⟨-, a, rfl⟩ := parG_iff.1 k1
      obtain ⟨y, a⟩ := Option.ne_none_iff_exists'.1 a
      exact ⟨y, by simp [← a]⟩
  rw [← swp_bk fun _ => parG w]
  refine swp_near (unf ℓ) (parX_wf _ _) (wf_right (parG_wf w)) (fun D E h => ?_) (fun _ _ a b => unf_inj a.1.1 b.1.1)
    (fun D E a h => ?_) (fun D e' a h k => ?_) zeta0 z
  · have g : CF ℓ D → (node D v = some s ∨ node E v = some s) → node D v = node E v := fun c n =>
      node_keep c l h n (by simp) l.le (List.cons_ne_self _ _).symm
    rw [(parX_rest h).1, (parX_rest h).2]
    exact ⟨fun a => ⟨(cf_cl _ _ _ h).1 a.1, a.2.1, g a.1 (Or.inl a.2.2) ▸ a.2.2⟩,
      fun a => ⟨(cf_cl _ _ _ h).2 a.1, a.2.1, (g ((cf_cl _ _ _ h).2 a.1) (Or.inr a.2.2)).trans a.2.2⟩⟩
  · obtain ⟨y, -, k, rfl, f⟩ := parX_iff.1 h
    have n : ¬ Internal (unf ℓ D).2 w := fun ⟨u, u1, u2⟩ => u2 (by
      have := u.2.2
      simp only [unf]; rw [u.eq_cons, up_iff.1 u1, e] at this ⊢; exact fresh_leaf a.1 a.2.2 k f _ this)
    rw [show pair false _ y = (s + (m, 0), y) from rfl, unf_node a.1 l e a.2.2 k n,
      parG_iff.2 ⟨n, by rw [up a.1 a.2.2 k]; nofun, rfl⟩]; rfl
  rcases g : parG w (unf ℓ D).2 with _ | g'
  · rw [g] at h; subst h
    obtain ⟨b, k⟩ := k
    rw [mem_kids] at k
    obtain ⟨_, k1, k2⟩ := Option.map_eq_some_iff.1 k
    have n : val false (s + (m, 0)) D = none := val_none.2 fun y p => by
      have := up a.1 a.2.2 p
      rw [show (unf ℓ D).2 = _ from (congrArg Prod.snd k2).symm, (parG_iff.1 k1).2.2] at this; simp at this
    exact ⟨D, a, rfl, kids_many z a.1.1 (rest_none n ▸ a.2.1) n (kl _)⟩
  · obtain ⟨n, p, rfl⟩ := parG_iff.1 g
    obtain ⟨y, p⟩ := Option.ne_none_iff_exists'.1 p
    simp only [unf, e] at p
    obtain ⟨s', p1, p⟩ := (node_cons a.1.1).1 p
    obtain rfl := Option.some.inj (a.2.2.symm.trans p1)
    have u := unf_node a.1 l e a.2.2 p n
    have r := a.2.1
    rw [rest_some ((val_iff a.1.1).2 p)] at r
    have c := a.1.sub (erase_subset (s + (m, 0), y) D)
    have o := val_gone (b := false) a.1.1 p
    refine ⟨_, ⟨c, (rest_none o).symm ▸ r, ?_⟩, u.trans (by rw [g] at h; exact h), kids_many z c.1 r o (kl _)⟩
    exact erase_node a.1 a.2.2 l (fun m' l' => by_contra fun k => n ⟨⟨m' :: m :: v, by simp, l'⟩, up_iff.2 e.symm, k⟩) y l.le
      (List.cons_ne_self _ _).symm ▸ a.2.2
theorem file_fwd (z : zeta C t ≤ 1 / 2) :
    Near (fun D => CF ℓ D ∧ (rest (some (false, x)) D).card ≤ t ∧ ¬ Rooted ℓ D x)
      (pk (fun D => some (unf ℓ D)) * swp (parH (some (false, x)))) (lft (swp (parF x)) * pk fun D => some (unf ℓ D))
      (1.5 * √(zeta C t)) := by
  have kl : ∀ e', (kids (fun a : OTab R C × GTab R C ℓ => (parF x a.1).map (·, a.2)) e').card ≤ Fintype.card (R × C) := fun e' =>
    kids_le (fun y => (Function.update e'.1 x (some y), e'.2)) fun b k => by
      obtain ⟨g, k1, rfl⟩ := Option.map_eq_some_iff.1 k
      obtain ⟨a, rfl⟩ := parF_iff.1 k1
      obtain ⟨y, a⟩ := Option.ne_none_iff_exists'.1 a
      exact ⟨y, by simp [← a]⟩
  have off : ∀ {D : Rc (R × C)} {y}, Mt univ univ D → ¬ Rooted ℓ D x → ¬ Rooted ℓ (D.erase (x, y)) x := fun c =>
    mt (Rooted.mono c (erase_subset _ _))
  rw [← swp_lft]
  refine swp_near (unf ℓ) (parX_wf _ _) (wf_left (parF_wf x)) (fun D E h => ?_) (fun _ _ a b => unf_inj a.1.1 b.1.1)
    (fun D E a h => ?_) (fun D e' a h k => ?_) zeta0 z
  · rw [(parX_rest h).1, (parX_rest h).2, ← cf_cl _ _ _ h]
    refine and_congr_right fun c => and_congr_right fun _ => ⟨fun n ⟨u, s, l, a, b⟩ => n ⟨u, s, l, ?_, b⟩, fun n ⟨u, s, l, a, b⟩ => n ⟨u, s, l, ?_, b⟩⟩
    exacts [node_keep_off c h (Or.inl n) l.le ▸ a, node_keep_off c h (Or.inr n) l.le ▸ a]
  · obtain ⟨y, -, k, rfl, -⟩ := parX_iff.1 h
    have u := unf_off a.1.1 k (off a.1.1 a.2.2)
    rw [show pair false x y = (x, y) from rfl, u.1, parF_iff.2 ⟨by rw [u.2]; nofun, rfl⟩]; rfl
  rcases g : val false x D with _ | y
  · refine ⟨D, a, ?_, kids_many z a.1.1 (rest_none g ▸ a.2.1) g (kl _)⟩
    rw [← h, show parF x (unf ℓ D).1 = none by simp [parF, unf, g]]; rfl
  · have p := (val_iff a.1.1).1 g
    have u := unf_off a.1.1 p (off a.1.1 a.2.2)
    have r := a.2.1
    rw [rest_some g] at r
    have c := a.1.sub (erase_subset (x, y) D)
    have o := val_gone (b := false) a.1.1 p
    refine ⟨_, ⟨c, (rest_none o).symm ▸ r, off a.1.1 a.2.2⟩, ?_, kids_many z c.1 r o (kl _)⟩
    rw [← h, parF_iff.2 ⟨by rw [u.2]; nofun, rfl⟩]; exact u.1
theorem bwd_off (c : CF ℓ D) (h : ∀ w : Str R ℓ, node D w.1 ≠ some y) (p : (x, y) ∈ D) : ¬ Rooted ℓ D x := fun ⟨u, s, l, a, e⟩ =>
  h ⟨(x.1 + s.1) :: u, by simp, l⟩ ((node_cons c.1).2 ⟨s, a, by rwa [add_back s x e]⟩)
/-- With no node of value y, the table O holds the preimage of y. -/
theorem off_bwd (c : CF ℓ D) (h : ∀ w : Str R ℓ, node D w.1 ≠ some y) (x : R × C) : (unf ℓ D).1 x = some y ↔ (x, y) ∈ D := by
  refine ⟨fun k => ?_, fun p => by simp only [unf, if_neg (bwd_off c h p), (val_iff c.1).2 p]⟩
  simp only [unf] at k; split_ifs at k
  exact (val_iff c.1).1 k
theorem file_bwd (z : zeta C t ≤ 1 / 2) :
    Near (fun D => CF ℓ D ∧ (rest (some (true, y)) D).card ≤ t ∧ ∀ w : Str R ℓ, node D w.1 ≠ some y)
      (pk (fun D => some (unf ℓ D)) * swp (parH (some (true, y)))) (lft (swp (parB y)) * pk fun D => some (unf ℓ D))
      (1.5 * √(zeta C t)) := by
  have kl : ∀ e', (kids (fun a : OTab R C × GTab R C ℓ => (parB y a.1).map (·, a.2)) e').card ≤ Fintype.card (R × C) := fun e' =>
    kids_le (fun x => (Function.update e'.1 x (some y), e'.2)) fun b k => by
      obtain ⟨g, k1, rfl⟩ := Option.map_eq_some_iff.1 k
      obtain ⟨x, a, -, rfl⟩ := parB_iff.1 k1
      exact ⟨x, by simp [← a]⟩
  have key : ∀ {D : Rc (R × C)} {x}, CF ℓ D → (∀ w : Str R ℓ, node D w.1 ≠ some y) → (x, y) ∈ D →
      (parB y (unf ℓ D).1).map (·, (unf ℓ D).2) = some (unf ℓ (D.erase (x, y))) := fun {D x} c h p => by
    have u := unf_off c.1 p (mt (Rooted.mono c.1 (erase_subset _ _)) (bwd_off c h p))
    rw [u.1, parB_iff.2 ⟨x, u.2, fun x' k => congrArg Prod.fst (c.1.2 _ ((off_bwd c h x').1 k) _ p (Or.inr rfl)), rfl⟩]; rfl
  rw [← swp_lft]
  refine swp_near (unf ℓ) (parX_wf _ _) (wf_left (parB_wf y)) (fun D E h => ?_) (fun _ _ a b => unf_inj a.1.1 b.1.1)
    (fun D E a h => ?_) (fun D e' a h k => ?_) zeta0 z
  · rw [(parX_rest h).1, (parX_rest h).2, ← cf_cl _ _ _ h]
    exact and_congr_right fun c => and_congr_right fun _ => forall_congr' fun w => by rw [node_keep_inv c h w.2.2]
  · obtain ⟨x, -, k, rfl, -⟩ := parX_iff.1 h
    exact key a.1 a.2.2 k
  rcases g : val true y D with _ | x
  · refine ⟨D, a, ?_, kids_many z a.1.1 (rest_none g ▸ a.2.1) g (kl _)⟩
    rw [← h, show parB y (unf ℓ D).1 = none from opt_eq fun _ => ⟨fun k => by
      obtain ⟨x, k, -⟩ := parB_iff.1 k
      exact absurd ((off_bwd a.1 a.2.2 x).1 k) (val_none.1 g x), nofun⟩]; rfl
  · have p : (x, y) ∈ D := val_mem g
    have r := a.2.1
    rw [rest_some g] at r
    have c := a.1.sub (erase_subset (x, y) D)
    have o := val_gone (b := true) a.1.1 p
    refine ⟨_, ⟨c, (rest_none o).symm ▸ r, fun w k => a.2.2 w (node_mono a.1.1 (erase_subset _ _) k)⟩, ?_, kids_many z c.1 r o (kl _)⟩
    rw [← h, key a.1 a.2.2 p]; rfl

end SpongeIndiff
