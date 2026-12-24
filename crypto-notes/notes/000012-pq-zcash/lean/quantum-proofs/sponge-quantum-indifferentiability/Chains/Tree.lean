import Chains.Function
import Indifferentiability.Tree
/-! Collision-free databases, filed under their strings. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {M X R C : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {c : Chain M X C}
abbrev DB (X R C : Type) := X → Option (R × C)
abbrev GTab (c : Chain M X C) (R : Type) := c.Str → Option (R × C)
variable (c)
def node (D : DB X R C) : List M → Option (R × C)
  | [] => some 0
  | m :: v => (node D v).bind fun s => D (c.x (m :: v) s.2)
def Reached (D : DB X R C) (x : X) : Prop := ∃ w ∈ c.S, ∃ s, node c D w.tail = some s ∧ c.x w s.2 = x
/-- The empty string or an inner string. -/
def Open (v : List M) : Prop := v = [] ∨ v ∈ c.S ∧ ¬ c.input v
def CF (D : DB X R C) : Prop := ∀ v v' s s', Open c v → Open c v' → node c D v = some s → node c D v' = some s' → s.2 = s'.2 → v = v'
/-- The inner part of y is not 0, and is neither a slot nor the inner part of a value in D. -/
def Fresh (D : DB X R C) (y : R × C) : Prop := y.2 ≠ 0 ∧ ∀ x y', D x = some y' → y'.2 ≠ y.2 ∧ ∀ w ∈ c.S, w.tail ≠ [] → c.x w y.2 ≠ x
def unf (D : DB X R C) : DB X R C × GTab c R := (fun x => if Reached c D x then none else D x, fun w => node c D w.1)
abbrev parH : Option X → DB X R C → Option (DB X R C) := parX (Fresh c)
variable {c}
def PC (g : GTab c R) : Prop := ∀ w v : c.Str, w.1.tail = v.1 → g w ≠ none → g v ≠ none
def Internal (g : GTab c R) (v : c.Str) : Prop := ∃ w : c.Str, w.1.tail = v.1 ∧ g w ≠ none
def parG (w : c.Str) (g : GTab c R) : Option (GTab c R) := (if Internal g w then none else (g w).map fun _ => none).map (Function.update g w)
def parF (x : X) (O : DB X R C) : Option (DB X R C) := (O x).map fun _ => Function.update O x none
variable {D E : DB X R C} {q : Option X} {t : ℕ} {x : X} {s y : R × C} {w : c.Str}
variable {m m' : M} {v v' : List M} {s' : R × C}
theorem open_of (h : m :: v ∈ c.S) : Open c v := (Classical.em (v = [])).imp_right fun n => ⟨c.closed m v h n, c.last m v h⟩
theorem Open.good (h : Open c v) : v = [] ∨ v ∈ c.S := h.imp_right And.left
theorem str_cons (w : c.Str) : ∃ m, w.1 = m :: w.1.tail := by
  obtain ⟨_ | ⟨m, v⟩, h⟩ := w
  exacts [absurd h c.ne, ⟨m, rfl⟩]
theorem open_tail (w : c.Str) : Open c w.1.tail := let ⟨_, e⟩ := str_cons w; open_of (e ▸ w.2)
theorem node_eq (D : DB X R C) (w : c.Str) : node c D w.1 = (node c D w.1.tail).bind fun s => D (c.x w.1 s.2) := by
  obtain ⟨_ | ⟨m, v⟩, h⟩ := w
  exacts [absurd h c.ne, rfl]
theorem node_cons : node c D (m :: v) = some y ↔ ∃ s, node c D v = some s ∧ D (c.x (m :: v) s.2) = some y := Option.bind_eq_some_iff
theorem node_mono (h : ∀ x y, E x = some y → D x = some y) : ∀ {u a}, node c E u = some a → node c D u = some a
  | [], _, k => k
  | _ :: _, _, k => let ⟨s, k1, k2⟩ := node_cons.1 k; node_cons.2 ⟨s, node_mono h k1, h _ _ k2⟩
theorem er_sub (D : DB X R C) (x : X) (u : X) (y : R × C) (h : Function.update D x none u = some y) : D u = some y := by
  by_cases e : u = x
  · rw [e, Function.update_self] at h; cases h
  · rwa [Function.update_of_ne e] at h
theorem Fresh.node (f : Fresh c D y) (h : node c D v = some s) : s.2 ≠ y.2 := by
  rcases v with _ | ⟨m, v⟩
  · obtain rfl := Option.some.inj h; exact f.1.symm
  · obtain ⟨_, -, k⟩ := node_cons.1 h
    exact (f.2 _ _ k).1
theorem CF.sub (h : CF c D) (x : X) : CF c (Function.update D x none) :=
  fun v v' s s' a b k k' => h v v' s s' a b (node_mono (er_sub D x) k) (node_mono (er_sub D x) k')
theorem Reached.mono {u : X} (r : Reached c (Function.update D x none) u) : Reached c D u :=
  let ⟨w, a, s, b, e⟩ := r; ⟨w, a, s, node_mono (er_sub D x) b, e⟩
theorem CF.ne (h : CF c D) (o : Open c v) (n : v ≠ []) (a : node c D v = some s) : s.2 ≠ 0 := fun e => n (h v [] s 0 o (Or.inl rfl) a rfl e)
theorem pt_uniq (h : CF c D) (w : m :: v ∈ c.S) (w' : m' :: v' ∈ c.S) (a : node c D v = some s) (b : node c D v' = some s')
    (e : c.x (m :: v) s.2 = c.x (m' :: v') s'.2) : m :: v = m' :: v' := by
  by_cases n : v = [] <;> by_cases n' : v' = []
  · subst n n'
    obtain rfl := Option.some.inj a
    obtain rfl := Option.some.inj b
    rw [c.one m m' w w' e]
  · subst n; obtain rfl := Option.some.inj a
    exact absurd e.symm (c.other _ _ _ _ w' n' (h.ne (open_of w') n' b) w)
  · subst n'; obtain rfl := Option.some.inj b
    exact absurd e (c.other _ _ _ _ w n (h.ne (open_of w) n a) w')
  · have k := c.slot _ _ _ _ _ _ w n (h.ne (open_of w) n a) w' n' (h.ne (open_of w') n' b) e
    obtain rfl := h v v' s s' (open_of w) (open_of w') a b k
    rw [c.block m m' v s.2 w w' n (h.ne (open_of w) n a) (k ▸ e)]
theorem mem_of (g : m :: v = [] ∨ m :: v ∈ c.S) : m :: v ∈ c.S := g.resolve_left (List.cons_ne_nil _ _)
theorem node_uses (x : X) : ∀ {u a}, (u = [] ∨ u ∈ c.S) → node c D u = some a →
    node c (Function.update D x none) u = some a ∨ Reached c (Function.update D x none) x
  | [], _, _, k => Or.inl k
  | m :: u, a, g, k => by
    obtain ⟨s, k1, k2⟩ := node_cons.1 k
    rcases node_uses x (open_of (mem_of g)).good k1 with h | h
    · by_cases e : c.x (m :: u) s.2 = x
      · exact Or.inr ⟨m :: u, mem_of g, s, h, e⟩
      · exact Or.inl (node_cons.2 ⟨s, h, by rwa [Function.update_of_ne e]⟩)
    · exact Or.inr h
theorem erase_off (n : ¬ Reached c (Function.update D x none) x) {u : List M} (g : u = [] ∨ u ∈ c.S) :
    node c D u = node c (Function.update D x none) u :=
  opt_eq fun _ => ⟨fun k => (node_uses x g k).resolve_right n, node_mono (er_sub D x)⟩
theorem fresh_new (h : CF c (Function.update D x none)) (d : D x = some y) (f : Fresh c (Function.update D x none) y) :
    ∀ {u a}, (u = [] ∨ u ∈ c.S) → node c D u = some a → node c (Function.update D x none) u = some a ∨
      ∃ m v s, u = m :: v ∧ node c (Function.update D x none) v = some s ∧ c.x u s.2 = x ∧ a = y
  | [], _, _, k => Or.inl k
  | m :: u, a, g, k => by
    obtain ⟨s, k1, k2⟩ := node_cons.1 k
    have g' := (open_of (mem_of g)).good
    by_cases e : c.x (m :: u) s.2 = x
    · rcases fresh_new h d f g' k1 with k | ⟨m', v, s', rfl, h1, h2, rfl⟩
      · exact Or.inr ⟨m, u, s, rfl, k, e, Option.some.inj ((e ▸ k2 :).symm.trans d)⟩
      · by_cases n : v = []
        · subst n; obtain rfl := Option.some.inj h1
          exact absurd (e.trans h2.symm) (c.other _ _ _ _ (mem_of g) (by simp) f.1 (mem_of g'))
        · exact absurd (c.slot _ _ _ _ _ _ (mem_of g') n (h.ne (open_of (mem_of g')) n h1) (mem_of g) (by simp) f.1 (h2.trans e.symm)) (f.node h1)
    · rcases fresh_new h d f g' k1 with k | ⟨m', v, s', rfl, h1, h2, rfl⟩
      · exact Or.inl (node_cons.2 ⟨s, k, by rwa [Function.update_of_ne e]⟩)
      · exact absurd rfl ((f.2 _ a (by rwa [Function.update_of_ne e])).2 _ (mem_of g) (by simp))
theorem cf_empty : CF c (fun _ => none : DB X R C) := by
  have k : ∀ w s, node c (fun _ => none : DB X R C) w = some s → w = [] := fun w s h => by
    rcases w with _ | ⟨m', w⟩
    exacts [rfl, by simpa using node_cons.1 h]
  exact fun w w' s s' _ _ a b _ => (k w s a).trans (k w' s' b).symm
theorem unf_empty : unf c (fun _ => none : DB X R C) = (fun _ => none, fun _ => none) :=
  Prod.ext (funext fun x => ite_self _) (funext fun w => by simp only [unf]; rw [node_eq]; simp)
theorem unf_inj (h : unf c D = unf c E) : D = E := funext fun x => by
  have g : ∀ u : List M, (u = [] ∨ u ∈ c.S) → node c D u = node c E u := fun u l => by
    rcases l with rfl | l
    exacts [rfl, congrFun (congrArg Prod.snd h) ⟨u, l⟩]
  by_cases r : Reached c D x
  · obtain ⟨w, l, s, n, rfl⟩ := r
    have := g w (Or.inr l)
    rwa [node_eq D ⟨w, l⟩, node_eq E ⟨w, l⟩, ← g _ (open_tail ⟨w, l⟩).good, n] at this
  · have := congrFun (congrArg Prod.fst h) x
    simp only [unf] at this
    rwa [if_neg r, if_neg fun ⟨w, l, s, n, e⟩ => r ⟨w, l, s, g _ (open_tail ⟨w, l⟩).good ▸ n, e⟩] at this
theorem unf_pc (D : DB X R C) : PC (unf c D).2 := fun w v h k n => k (by
  simp only [unf] at n ⊢
  rw [node_eq, h, n]; rfl)
/-- No point is reached by two strings. -/
theorem reach_uniq (h : CF c D) {w' : c.Str} {s' : R × C} (a : node c D w.1.tail = some s) (b : node c D w'.1.tail = some s')
    (e : c.x w.1 s.2 = c.x w'.1 s'.2) : w = w' := by
  obtain ⟨m, k⟩ := str_cons w
  obtain ⟨m', k'⟩ := str_cons w'
  exact Subtype.ext (k.trans ((pt_uniq h (k ▸ w.2) (k' ▸ w'.2) a b (k ▸ k' ▸ e)).trans k'.symm))
theorem tree_card (h : CF c D) : (univ.filter fun w => (unf c D).2 w ≠ none).card ≤ size D := by
  have k : ∀ w : c.Str, (unf c D).2 w ≠ none → ∃ s, node c D w.1.tail = some s ∧ D (c.x w.1 s.2) ≠ none := fun w n => by
    obtain ⟨y, k⟩ := Option.ne_none_iff_exists'.1 n
    simp only [unf] at k; rw [node_eq] at k
    obtain ⟨s, a, b⟩ := Option.bind_eq_some_iff.1 k
    exact ⟨s, a, by rw [b]; nofun⟩
  refine card_le_card_of_injOn (fun w => c.x w.1 ((node c D w.1.tail).getD 0).2) (fun w n => ?_) fun w n w' n' e => ?_
  · obtain ⟨s, a, b⟩ := k w (mem_filter.1 n).2
    exact mem_filter.2 ⟨mem_univ _, by beta_reduce; rw [a]; exact b⟩
  · obtain ⟨s, a, -⟩ := k w (mem_filter.1 n).2
    obtain ⟨s', a', -⟩ := k w' (mem_filter.1 n').2
    beta_reduce at e; rw [a, a'] at e
    exact reach_uniq h a a' e
theorem cf_cl (q : Option X) : Cl (parH c q : DB X R C → _) (CF c) := fun D E h => by
  rcases q with _ | x
  · cases h
  obtain ⟨y, d, rfl, f⟩ := parX_iff.1 h
  refine ⟨fun k => k.sub x, fun k w w' s s' l l' a a' e => ?_⟩
  rcases fresh_new k d f l.good a with g | ⟨n, v, r, rfl, k1, k2, rfl⟩ <;> rcases fresh_new k d f l'.good a' with g' | ⟨n', v', r', rfl, k1', k2', rfl⟩
  · exact k _ _ _ _ l l' g g' e
  · exact absurd e (f.node g)
  · exact absurd e.symm (f.node g')
  · exact pt_uniq k (mem_of l.good) (mem_of l'.good) k1 k1' (k2.trans k2'.symm)
theorem fresh_many (l : size D ≤ t) : (1 - zeta C t) * Fintype.card (R × C) ≤ (univ.filter (Fresh c D)).card := by
  let sl : X → C := fun x => if h : ∃ κ, κ ≠ 0 ∧ ∃ w ∈ c.S, w.tail ≠ [] ∧ c.x w κ = x then h.choose else 0
  set U := univ.filter fun x => D x ≠ none with hU
  set L : Finset C := insert 0 (U.image (fun x => ((D x).getD 0).2) ∪ U.image sl) with hL
  have a : L.card ≤ 2 * t + 1 := (card_insert_le _ _).trans (by
    have := card_union_le (U.image fun x => ((D x).getD 0).2) (U.image sl)
    have := card_image_le (s := U) (f := fun x => ((D x).getD 0).2); have := card_image_le (s := U) (f := sl)
    have : U.card ≤ t := l
    omega)
  have s : (univ : Finset R) ×ˢ Lᶜ ⊆ univ.filter (Fresh c D) := fun y hy => by
    have := mem_compl.1 (mem_product.1 hy).2
    simp only [hL, mem_insert, mem_union, mem_image, not_or, not_exists, not_and] at this
    refine mem_filter.2 ⟨mem_univ _, this.1, fun x y' d => ?_⟩
    have u : x ∈ U := mem_filter.2 ⟨mem_univ _, by rw [d]; nofun⟩
    refine ⟨by simpa [d] using this.2.1 x u, fun w hw n e => this.2.2 x u ?_⟩
    have ex : ∃ κ, κ ≠ 0 ∧ ∃ w ∈ c.S, w.tail ≠ [] ∧ c.x w κ = x := ⟨_, this.1, w, hw, n, e⟩
    obtain ⟨z, w', hw', n', e'⟩ := ex.choose_spec
    obtain ⟨m, k⟩ := str_cons ⟨w, hw⟩
    obtain ⟨m', k'⟩ := str_cons ⟨w', hw'⟩
    simp only at k k'
    simp only [sl, dif_pos ex]
    exact c.slot m' _ _ m _ _ (k' ▸ hw') n' z (k ▸ hw) n this.1 (k ▸ k' ▸ e'.trans e.symm)
  refine le_trans ?_ (Nat.cast_le.2 (card_le_card s))
  have c0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have a' : (L.card : ℝ) ≤ 2 * t + 1 := by exact_mod_cast a
  rw [card_product, card_compl, card_univ, Fintype.card_prod, zeta]
  push_cast [Nat.cast_sub (card_le_univ L)]
  rw [show (1 - (2 * t + 1) / (Fintype.card C : ℝ)) * (Fintype.card R * Fintype.card C) = Fintype.card R * (Fintype.card C - (2 * t + 1)) by
    field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
theorem tail_ne (w : c.Str) : w.1.tail ≠ w.1 := fun e => by
  obtain ⟨m, k⟩ := str_cons w
  exact List.cons_ne_self _ _ (k.symm.trans e.symm)
theorem int_upd (g : GTab c R) (w : c.Str) (a : Option (R × C)) : Internal (Function.update g w a) w ↔ Internal g w :=
  exists_congr fun u => and_congr_right fun h => by rw [Function.update_of_ne fun e : u = w => tail_ne w (e ▸ h)]
theorem parG_iff {g e : GTab c R} : parG w g = some e ↔ ¬ Internal g w ∧ g w ≠ none ∧ e = Function.update g w none := by
  unfold parG; split_ifs with h
  · simp [h]
  · cases g w <;> simp [h, eq_comm]
theorem parF_iff {O e : DB X R C} : parF x O = some e ↔ O x ≠ none ∧ e = Function.update O x none := by
  unfold parF; cases O x <;> simp [eq_comm]
theorem parG_wf (w : c.Str) : WF (parG w : GTab c R → _) := fun g e h =>
  opt_eq fun e' => ⟨fun k => absurd (by rw [(parG_iff.1 h).2.2, Function.update_self]) (parG_iff.1 k).2.1, nofun⟩
theorem parF_wf (x : X) : WF (parF x : DB X R C → _) := fun g e h =>
  opt_eq fun e' => ⟨fun k => absurd (by rw [(parF_iff.1 h).2, Function.update_self]) (parF_iff.1 k).1, nofun⟩
theorem cl_G (w : c.Str) : Cl (parG w) fun g : GTab c R => PC g ∧ ∀ u : c.Str, w.1.tail = u.1 → g u ≠ none := fun g g' a => by
  obtain ⟨n, a', rfl⟩ := parG_iff.1 a
  have ne : ∀ u : c.Str, w.1.tail = u.1 → u ≠ w := fun u a b => tail_ne w (b ▸ a)
  refine ⟨fun ⟨c, d⟩ => ⟨fun u u' b f => ?_, fun u b => by rw [Function.update_of_ne (ne u b)]; exact d u b⟩,
    fun ⟨c, d⟩ => ⟨fun u u' b f => ?_, fun u b => by have := d u b; rwa [Function.update_of_ne (ne u b)] at this⟩⟩
  · have uw : u ≠ w := fun k => f (k ▸ Function.update_self _ _ _)
    rw [Function.update_of_ne uw] at f
    rw [Function.update_of_ne fun k : u' = w => n ⟨u, k ▸ b, f⟩]; exact c u u' b f
  · by_cases k : u' = w
    · rw [k]; exact a'
    by_cases uw : u = w
    · have := d u' (uw ▸ b); rwa [Function.update_of_ne k] at this
    · have := c u u' b (by rwa [Function.update_of_ne uw]); rwa [Function.update_of_ne k] at this
/-- The pair of a node without children can be erased alone. -/
theorem erase_node (h : CF c D) (a : node c D w.1.tail = some s) (n : ∀ m', m' :: w.1 ∈ c.S → node c D (m' :: w.1) = none) :
    ∀ {u : List M}, (u = [] ∨ u ∈ c.S) → u ≠ w.1 → node c D u = node c (Function.update D (c.x w.1 s.2) none) u
  | [], _, _ => rfl
  | m' :: u, g, ne => opt_eq fun b => ⟨fun k => by
      obtain ⟨s', k1, k2⟩ := node_cons.1 k
      have ne' : u ≠ w.1 := fun e => by rw [e, n m' (e ▸ mem_of g)] at k; cases k
      exact node_cons.2 ⟨s', erase_node h a n (open_of (mem_of g)).good ne' ▸ k1, by
        rwa [Function.update_of_ne fun e => ne (congrArg Subtype.val (reach_uniq (w := ⟨_, mem_of g⟩) h k1 a e))]⟩, node_mono (er_sub D _)⟩
theorem fresh_leaf (h : CF c D) (a : node c D w.1.tail = some s) (d : D (c.x w.1 s.2) = some y)
    (f : Fresh c (Function.update D (c.x w.1 s.2) none) y) (m' : M) (l : m' :: w.1 ∈ c.S) : node c D (m' :: w.1) = none := opt_eq fun b => ⟨fun k => by
  have g : node c D w.1 = some y := by rw [node_eq, a]; exact d
  obtain ⟨s', k1, k2⟩ := node_cons.1 k
  obtain rfl := Option.some.inj (g.symm.trans k1)
  by_cases e : c.x (m' :: w.1) y.2 = c.x w.1 s.2
  · exact absurd (congrArg Subtype.val (reach_uniq (w := ⟨_, l⟩) h g a e)) (List.cons_ne_self _ _)
  · exact absurd rfl ((f.2 _ b (by rwa [Function.update_of_ne e])).2 _ l fun z => c.ne (z ▸ w.2)), nofun⟩
theorem node_keep (h : CF c D) (p : parH c (some (c.x w.1 s.2)) D = some E) (n : node c D w.1.tail = some s ∨ node c E w.1.tail = some s)
    {u : List M} (lu : u = [] ∨ u ∈ c.S) (ne : u ≠ w.1) : node c D u = node c E u := by
  obtain ⟨y, d, rfl, f⟩ := parX_iff.1 p
  have a := n.elim id (node_mono (er_sub D _))
  exact erase_node h a (fresh_leaf h a d f) lu ne
theorem node_keep_off (_h : CF c D) (p : parH c (some x) D = some E) (n : ¬ Reached c D x ∨ ¬ Reached c E x) {u : List M} (lu : u = [] ∨ u ∈ c.S) :
    node c D u = node c E u := by
  obtain ⟨y, -, rfl, -⟩ := parX_iff.1 p
  exact erase_off (n.elim (mt Reached.mono) id) lu
theorem leaf_of (n : ¬ Internal (unf c D).2 w) (m' : M) (l : m' :: w.1 ∈ c.S) : node c D (m' :: w.1) = none := by_contra fun k => n ⟨⟨_, l⟩, rfl, k⟩
theorem unf_node (h : CF c D) (a : node c D w.1.tail = some s) (n : ¬ Internal (unf c D).2 w) :
    unf c (Function.update D (c.x w.1 s.2) none) = ((unf c D).1, Function.update (unf c D).2 w none) := by
  have k := @erase_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h a (leaf_of n)
  have av := k (open_tail w).good (tail_ne w) ▸ a
  refine Prod.ext (funext fun x => ?_) (funext fun u => ?_)
  · simp only [unf]
    split_ifs with r r' r'
    · rfl
    · exact absurd r.mono r'
    · obtain ⟨u, lu, s', b, rfl⟩ := r'
      have e : u.tail = w.1 := by_contra fun ne => r ⟨u, lu, s', k (open_tail ⟨u, lu⟩).good ne ▸ b, rfl⟩
      refine opt_eq fun z => ⟨fun g => ?_, nofun⟩
      have : node c D u = some z := by rw [node_eq D ⟨u, lu⟩, b]; exact er_sub D _ _ _ g
      exact absurd ⟨⟨u, lu⟩, e, by simp only [unf]; rw [this]; nofun⟩ n
    · exact Function.update_of_ne (fun g => r' ⟨w.1, w.2, s, a, g.symm⟩) _ _
  · by_cases g : u = w
    · subst g
      simp only [unf, Function.update_self]
      rw [node_eq, av]; exact Function.update_self _ _ _
    · simp only [Function.update_of_ne g]
      exact (k (Or.inr u.2) fun z => g (Subtype.ext z)).symm
theorem unf_off (n : ¬ Reached c D x) :
    unf c (Function.update D x none) = (Function.update (unf c D).1 x none, (unf c D).2) ∧ (unf c D).1 x = D x := by
  have n' : ¬ Reached c (Function.update D x none) x := mt Reached.mono n
  have r : ∀ x', Reached c (Function.update D x none) x' ↔ Reached c D x' := fun x' =>
    ⟨Reached.mono, fun ⟨u, l, s, a, e⟩ => ⟨u, l, s, erase_off n' (open_tail ⟨u, l⟩).good ▸ a, e⟩⟩
  refine ⟨Prod.ext (funext fun x' => ?_) (funext fun u => (erase_off n' (Or.inr u.2)).symm), if_neg n⟩
  by_cases g : x' = x
  · subst g; simp [unf]
  · simp only [Function.update_of_ne g, unf, r]
theorem rest_none (h : D x = none) : rest (some x) D = D := by
  show Function.update D x none = D
  rw [← h, Function.update_eq_self]
theorem kids_many {n : ℕ} (z : zeta C t ≤ 1 / 2) (l : size D ≤ t) (h : D x = none) (k : n ≤ Fintype.card (R × C)) :
    (1 - zeta C t) * n ≤ (kids (parH c (some x)) D).card := by
  rw [parX_kids h]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 k) (by linarith)).trans (by convert fresh_many (c := c) l)
theorem cl_node : Cl (parH c (some (c.x w.1 s.2))) fun D => CF c D ∧ size (rest (some (c.x w.1 s.2)) D) ≤ t ∧ node c D w.1.tail = some s :=
  fun D E h => by
  have g : CF c D → (node c D w.1.tail = some s ∨ node c E w.1.tail = some s) → node c D w.1.tail = node c E w.1.tail := fun k n =>
    node_keep k h n (open_tail w).good (tail_ne w)
  beta_reduce
  rw [(parX_rest h).1, (parX_rest h).2, ← cf_cl _ _ _ h]
  exact and_congr_right fun k => and_congr_right fun _ => ⟨fun n => (g k (Or.inl n)).symm.trans n, fun n => (g k (Or.inr n)).trans n⟩
theorem file_node (z : zeta C t ≤ 1 / 2) :
    Near (fun D => CF c D ∧ size (rest (some (c.x w.1 s.2)) D) ≤ t ∧ node c D w.1.tail = some s)
      (pk (fun D => some (unf c D)) * swp (parH c (some (c.x w.1 s.2)))) (bk (fun _ => swp (parG w)) * pk fun D => some (unf c D))
      (1.5 * √(zeta C t)) := by
  have up : ∀ {D : DB X R C}, node c D w.1.tail = some s → (unf c D).2 w = D (c.x w.1 s.2) := fun a => by
    simp only [unf]; rw [node_eq, a]; rfl
  have kl : ∀ e', (kids (fun x : DB X R C × GTab c R => (parG w x.2).map (x.1, ·)) e').card ≤ Fintype.card (R × C) := fun e' =>
    kids_le (fun y => (e'.1, Function.update e'.2 w (some y))) fun b k => by
      obtain ⟨g, k1, rfl⟩ := Option.map_eq_some_iff.1 k
      obtain ⟨-, a, rfl⟩ := parG_iff.1 k1
      obtain ⟨y, a⟩ := Option.ne_none_iff_exists'.1 a
      exact ⟨y, by simp [← a]⟩
  rw [← swp_bk fun _ => parG w]
  refine swp_near (unf c) (parX_wf _ _) (wf_right (parG_wf w)) cl_node (fun _ _ _ _ => unf_inj)
    (fun D E a h => ?_) (fun D e' a h k => ?_) zeta0 z
  · obtain ⟨y, k, rfl, f⟩ := parX_iff.1 h
    have n : ¬ Internal (unf c D).2 w := fun ⟨u, u1, u2⟩ => u2 (by
      obtain ⟨m, e⟩ := str_cons u
      have := u.2
      simp only [unf]; rw [e, u1] at this ⊢; exact fresh_leaf a.1 a.2.2 k f _ this)
    rw [unf_node a.1 a.2.2 n, parG_iff.2 ⟨n, by rw [up a.2.2, k]; nofun, rfl⟩]; rfl
  rcases g : parG w (unf c D).2 with _ | g'
  · rw [g] at h; subst h
    obtain ⟨b, k⟩ := k
    rw [mem_kids] at k
    obtain ⟨_, k1, k2⟩ := Option.map_eq_some_iff.1 k
    have n : D (c.x w.1 s.2) = none := by
      rw [← up a.2.2, show (unf c D).2 = _ from (congrArg Prod.snd k2).symm, (parG_iff.1 k1).2.2]; simp
    exact ⟨D, a, rfl, kids_many z (rest_none n ▸ a.2.1) n (kl _)⟩
  · obtain ⟨n, -, rfl⟩ := parG_iff.1 g
    have o : Function.update D (c.x w.1 s.2) none (c.x w.1 s.2) = none := Function.update_self _ _ _
    exact ⟨_, ⟨a.1.sub _, (rest_none o).symm ▸ a.2.1, erase_node a.1 a.2.2 (leaf_of n) (open_tail w).good (tail_ne w) ▸ a.2.2⟩,
      (unf_node a.1 a.2.2 n).trans (by rw [g] at h; exact h), kids_many z a.2.1 o (kl _)⟩
theorem file_free (z : zeta C t ≤ 1 / 2) :
    Near (fun D : DB X R C => CF c D ∧ size (rest (some x) D) ≤ t ∧ ¬ Reached c D x)
      (pk (fun D => some (unf c D)) * swp (parH c (some x))) (lft (swp (parF x)) * pk fun D => some (unf c D)) (1.5 * √(zeta C t)) := by
  have kl : ∀ e', (kids (fun a : DB X R C × GTab c R => (parF x a.1).map (·, a.2)) e').card ≤ Fintype.card (R × C) := fun e' =>
    kids_le (fun y => (Function.update e'.1 x (some y), e'.2)) fun b k => by
      obtain ⟨g, k1, rfl⟩ := Option.map_eq_some_iff.1 k
      obtain ⟨a, rfl⟩ := parF_iff.1 k1
      obtain ⟨y, a⟩ := Option.ne_none_iff_exists'.1 a
      exact ⟨y, by simp [← a]⟩
  rw [← swp_lft]
  refine swp_near (unf c) (parX_wf _ _) (wf_left (parF_wf x)) (fun D E h => ?_) (fun _ _ _ _ => unf_inj)
    (fun D E a h => ?_) (fun D e' a h k => ?_) zeta0 z
  · rw [(parX_rest h).1, (parX_rest h).2, ← cf_cl _ _ _ h]
    refine and_congr_right fun k => and_congr_right fun _ => ⟨fun n ⟨u, l, s, a, b⟩ => n ⟨u, l, s, ?_, b⟩, fun n ⟨u, l, s, a, b⟩ => n ⟨u, l, s, ?_, b⟩⟩
    exacts [node_keep_off k h (Or.inl n) (open_tail ⟨u, l⟩).good ▸ a, node_keep_off k h (Or.inr n) (open_tail ⟨u, l⟩).good ▸ a]
  · obtain ⟨y, k, rfl, -⟩ := parX_iff.1 h
    have u := unf_off a.2.2
    rw [u.1, parF_iff.2 ⟨by rw [u.2, k]; nofun, rfl⟩]; rfl
  have u := unf_off a.2.2
  rcases g : D x with _ | y
  · refine ⟨D, a, ?_, kids_many z (rest_none g ▸ a.2.1) g (kl _)⟩
    rw [← h, show parF x (unf c D).1 = none by rw [parF, u.2, g]; rfl]; rfl
  · have o : Function.update D x none x = none := Function.update_self _ _ _
    refine ⟨_, ⟨a.1.sub _, (rest_none o).symm ▸ a.2.1, mt Reached.mono a.2.2⟩, ?_, kids_many z a.2.1 o (kl _)⟩
    rw [← h, parF_iff.2 ⟨by rw [u.2, g]; nofun, rfl⟩]; exact u.1
/-- A cell that holds a known value is hardly moved. -/
theorem thin (z : zeta C t ≤ 1 / 2) : Near (fun D : DB X R C => size (rest (some x) D) ≤ t ∧ D x = some y)
    (swp (parH c (some x))) (pk some) (2 * (√(Fintype.card C))⁻¹) := fun v o => by
  have N : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have g : ∀ D E : DB X R C, parH c (some x) D = some E → E x = none := fun D E h => by
    obtain ⟨y', -, rfl, -⟩ := parX_iff.1 h; exact Function.update_self _ _ _
  rw [pk_one]
  refine (swp_thin (σ := 2 / Fintype.card C) (parX_wf _ _) (by positivity) (fun D E h k => by rw [g D E h] at k; exact nomatch k.2)
    (fun E => ?_) o).trans_eq ?_
  · by_cases e : ∃ D, parH c (some x) D = some E ∧ size (rest (some x) D) ≤ t
    swap
    · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun D k => e ⟨D, by simp only [mem_filter, mem_kids] at k; exact ⟨k.1, k.2.1⟩⟩)]
      simp; positivity
    obtain ⟨D, h, e⟩ := e
    have k := kids_many (c := c) (n := Fintype.card C) z ((parX_rest h).1 ▸ e) (g D E h) (by
      rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos)
    refine le_trans (Nat.cast_le.2 (card_le_card (t := {Function.update E x (some y)}) fun D' e' => mem_singleton.2 ?_)) ?_
    · simp only [mem_filter, mem_kids] at e'
      obtain ⟨y', -, rfl, -⟩ := parX_iff.1 e'.1
      rw [Function.update_idem, ← e'.2.2, Function.update_eq_self]
    · rw [card_singleton, div_mul_eq_mul_div, le_div_iff₀ N]; push_cast; nlinarith
  · rw [show 2 * (2 / (Fintype.card C : ℝ)) = 2 ^ 2 / Fintype.card C by ring, Real.sqrt_div (by norm_num), Real.sqrt_sq two_pos.le,
      div_eq_mul_inv]

end ChainIndiff
