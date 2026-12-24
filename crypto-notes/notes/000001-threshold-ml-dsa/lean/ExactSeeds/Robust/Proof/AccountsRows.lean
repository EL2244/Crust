import ExactSeeds.Robust.Proof.AccountsDefs
/-! The rows of an account are the messages, and they are zero on the store of an honest prover. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)

section Forms
variable {Γ : Profile} {G : Engine Γ} {η : Type} (A : Mat) (t : Vec 6 Fq) (get : η → G.Store) (v : η) {c : Rg}

theorem sum_flat {α β K : Type} [AddCommMonoid K] (s : Finset α) (f : α → List β) (g : β → K) :
    ((s.toList.flatMap f).map g).sum = ∑ a ∈ s, ((f a).map g).sum := by
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem sum_range_list {K : Type} [AddCommMonoid K] (n : ℕ) (g : ℕ → K) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
/-- An inner place has the home of its place. -/
theorem home_inner (s : G.Seen) : ∀ {c x n z}, Seen.inner (Γ := Γ) c x n = some z → s.home c z = s.home c x
  | .short, .shift x, n, z, e => by
    simp only [Seen.inner] at e
    split at e
    · cases e; rfl
    · cases e
  | .two, _, _, _, e | .long, _, _, _, e | .short, .fetch .., _, _, e => by cases e
theorem products_false (s : G.Seen) (u : G.Hand) (c x) : s.products u false c x = s.cross u c x := by
  refine sum_congr rfl fun n _ => ?_
  cases Seen.inner c x n <;> rfl
/-- The products of a place add up to those of its form. -/
theorem prods_sum (s : G.Seen) (x : Place Γ.σ c) (k : G.K c) (cubic : Bool) (wire : Place Γ.σ c → η → G.K c)
    (e : cubic = true → ∀ n < Seen.count c x, ∀ z, Seen.inner c x n = some z →
      wire z v = G.emb c (s.cross ((get v).hand s (s.home c z)) c z)) :
    ((s.prods get c x k fun z => if cubic then some (wire z) else none).map fun y => y.1 v * y.2 v).sum =
      k * G.emb c (s.products ((get v).hand s (s.home c x)) cubic c x) := by
  rw [Seen.prods, List.map_map, sum_range_list, Seen.products, map_sum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [Function.comp_apply, map_mul, mul_assoc]
  congr 2
  cases q : Seen.inner c x n with
  | none => rfl
  | some z =>
    cases cubic
    · rfl
    · have := e rfl n (mem_range.1 hn) z q
      rw [home_inner s q] at this
      exact this
theorem prods_cross (s : G.Seen) (x : Place Γ.σ c) (k : G.K c) :
    ((s.prods get c x k fun _ => none).map fun y => y.1 v * y.2 v).sum = k * G.emb c (s.cross ((get v).hand s (s.home c x)) c x) := by
  rw [← products_false]
  exact prods_sum get v s x k false (fun _ _ => 0) nofun
variable (u : G.Sight)
theorem inner_left (h : G.Store) (y : Fin G.most × Place Γ.σ c) : (u.innerForm A t c (.inl y)).eval h =
    G.emb c ((u.seen y.1).cross (h.hand (u.seen y.1) ((u.seen y.1).home c y.2)) c y.2) := by
  simp only [Sight.innerForm, Quad.eval]
  rw [prods_cross id h, one_mul]
  exact add_zero _
theorem summed_eval (x : G.Test) (w) (s : G.Sl) (h : G.Store) : (x.summed A w c s).eval h =
    ∑ n, ∑ y with x.covers n c y, G.weight c (w c) n y * G.emb c ((x.seen n).row A h c y s) := by
  simp only [Test.summed, Quad.eval, sum_flat, prods_cross id h, Seen.row, map_add, mul_add, sum_add_distrib, id]
  congr 1
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : x.covers n c y <;> by_cases b : (x.seen n).home c y = s <;> simp [a, b]
theorem mem_needs {e : G.Elem c} {y} (f : u.full = true) (p : y ∈ u.places t e) {n z} (l : n < Seen.count c y.2)
    (q : Seen.inner c y.2 n = some z) : .inl (y.1, z) ∈ u.needs t c (some e) := by
  simp only [Sight.needs, f, if_true, List.mem_flatMap, List.mem_filterMap, mem_toList, List.mem_range]
  exact ⟨y, p, n, l, by rw [q]; rfl⟩

variable (wire : (Fin G.most × Place Γ.σ c) ⊕ G.Sl → η → G.K c) (j : G.H)
/-- Products and rests over the places of an element give its weighted term. -/
theorem places_eval (e : G.Elem c) (ω : G.Sl → G.P c) (k : ∀ z ∈ u.needs t c (some e), wire z v = (u.innerForm A t c z).eval (get v)) :
    (((u.places t e).toList.flatMap fun y => (u.seen y.1).prods get c y.2 (G.emb c (u.factor t y e * ω (u.home c y)))
        fun z => if u.full then some (wire (.inl (y.1, z))) else none).map fun y => y.1 v * y.2 v).sum +
      G.emb c (∑ y ∈ u.places t e, u.factor t y e * ∑ s, ω s * (u.seen y.1).less A (get v) c y.2 0 s) =
      G.emb c (∑ y ∈ u.places t e, u.factor t y e * ∑ s, ω s * (u.seen y.1).part A (get v) u.full c y.2 s) := by
  rw [sum_flat, map_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [prods_sum get v (u.seen y.1) y.2 _ u.full (fun z => wire (.inl (y.1, z))) fun f n l z q =>
    (k _ (mem_needs t u f hy l q)).trans (inner_left A t u _ (y.1, z)), ← map_mul, ← map_add]
  congr 1
  simp only [Seen.part, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, Sight.home, mul_assoc]
/-- The row of an element. -/
theorem row_eval (m : G.Packet) (e : G.Elem c) (q : u.Sends t e)
    (k : ∀ z ∈ u.needs t c (some e), wire z v = (u.innerForm A t c z).eval (get v)) :
    (u.row A t get wire j m e).eval v = e.emb (u.message A t j (get v) c e - m c e) := by
  rw [Sight.message, if_pos q, add_sub_assoc, map_add]
  cases e with
  | packed n =>
    simp only [Sight.row, Sight.term, Quad.eval]
    rw [← add_assoc, places_eval A t get v u wire (.packed n) (fun s => u.weight t j s (.packed n : G.Elem c)) k]
    rfl
  | summed n =>
    simp only [Sight.row, Sight.term, Quad.eval]
    rw [← add_assoc, places_eval A t get v u wire (.summed n) (fun s => u.weight t j s (.summed n : G.Elem c)) k]
    rfl
  | bare x =>
    simp only [Sight.row, Sight.term, Quad.eval]
    rw [← add_assoc, places_eval A t get v u wire (.bare x) (fun s => u.weight t j s (.bare x : G.Elem c)) k]
    rfl
  | level n i =>
    simp only [Sight.row, Sight.term, Quad.eval, sum_flat, List.map_map, sum_range_list, Function.comp_apply, mul_sum, mul_assoc, neg_mul,
      Elem.emb, RingHom.id_apply, sub_eq_add_neg, add_assoc]
  | opened s => simp only [Sight.row, Quad.eval, List.map_nil, List.sum_nil, zero_add, Elem.emb, RingHom.id_apply]
/-- The row of an entry. -/
theorem entryRow_eval {x : G.Test} (p : u.check t = some x) (m : G.tallies.Entry) (q : x.Uses c)
    (k : ∀ z ∈ u.needs t c none, wire z v = (u.innerForm A t c z).eval (get v)) :
    (u.entryRow A t get wire j x m).eval v = u.entry A x j (get v) c - m c := by
  have e (y : Option G.Sl × G.Sl) : (if y.1 = none ∧ .inr y.2 ∈ u.needs t c none then wire (.inr y.2)
      else fun v => x.tested A (get v) u.last c y.1 y.2) v = x.tested A (get v) u.last c y.1 y.2 := by
    split
    · rename_i h
      have n : ¬ x.Folds c := by
        have := h.2
        simp only [Sight.needs] at this
        split at this
        · rename_i g
          obtain ⟨-, x', hx, -, n⟩ := g
          rw [p] at hx; cases hx; exact n
        · cases this
      rw [k _ h.2, Sight.innerForm, p, Option.map_some, Option.getD_some, summed_eval, Test.tested, if_neg n, if_pos h.1]
    · rfl
  simp only [Sight.entryRow, Sight.entry, Quad.eval, List.map_map, Function.comp_def, e, if_pos q, sum_map_toList]
  rw [add_sub_assoc, Fintype.sum_prod_type_right]
  simp only [mul_sum, mul_assoc]
end Forms

theorem rows : RowsAreMessages := fun _ _ A t u _ j h _ =>
  ⟨fun m e q => row_eval A t id h u _ j m e q fun _ _ => rfl, fun _ p m q => entryRow_eval A t id h u _ j p m q fun _ _ => rfl⟩

/-! ## The statement of an honest prover -/

section Claims
variable {C : Checks} (S : C.Statement) (hand : C.Hand) (c : C.Rg)
/-- The wires of the inputs of an honest prover are the inner forms on its hand. -/
theorem wires_part : (S c).wires (hand c) (Checks.part S [] hand c) =
    ((hand c).1, fun i => ((S c).inner[i]?.map (·.eval (hand c).1)).getD 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases l : i < (S c).inner.length
  · simp [Claim.wires, Checks.part, Checks.Used, l]
  · simp [Claim.wires, l]
theorem holds_of (k : ∀ q ∈ (S c).rows, q.eval ((hand c).1, fun i => ((S c).inner[i]?.map (·.eval (hand c).1)).getD 0) = 0) :
    (S c).Holds ((S c).wires (hand c) (Checks.part S [] hand c)) := fun y hy => by
  rw [wires_part]
  rcases List.mem_append.1 (List.fst_mem_of_mem_zipIdx hy) with h | h
  · obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 h
    rw [← e]
    simp only [Quad.less, Quad.eval, List.map_map, Function.comp_def, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    rw [← add_sub_assoc, sub_self]
  · exact k _ h
end Claims

/-- The test of equality on a sum of two types is sound. -/
theorem lawful_sum {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] : LawfulBEq (α ⊕ β) where
  rfl {a} := by cases a <;> simp [BEq.beq, Sum.instBEq.beq]
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp_all [BEq.beq, Sum.instBEq.beq]
variable {X : Setup} (m : X.Mem) (j : X.G.H) (l : X.G.Items ℕ) (c : Rg)
/-- The items of an account, with their rounds. -/
def items : List (ℕ × X.G.Said × Option (X.G.Elem c)) := (l c).filterMap fun y => (m.trail j)[y.1]?.map (y.1, ·, y.2)
/-- The inputs of one kind, with their rounds and views. -/
def wants (small : Bool) : List (ℕ × X.G.Sight × ((Fin X.G.most × Place X.Γ.σ c) ⊕ X.G.Sl)) :=
  (items m j l c).flatMap fun y => ((y.2.1.u.needs X.t c y.2.2).filter (·.isLeft = small)).map (y.1, y.2.1.u, ·)
/-- The wire of an input. -/
def wireAt (n : ℕ) (z : (Fin X.G.most × Place X.Γ.σ c) ⊕ X.G.Sl) (v : X.G.Store × (ℕ → X.G.K c)) : X.G.K c :=
  v.2 (((wants m j l c true ++ wants m j l c false).map fun y => (y.1, y.2.2)).idxOf (n, z))
theorem claim_inner : (m.claim X.A X.t j l c).inner =
    (wants m j l c true ++ wants m j l c false).map fun y => y.2.1.innerForm X.A X.t c y.2.2 := rfl
theorem claim_count : (m.claim X.A X.t j l c).small = (wants m j l c true).length := rfl
theorem claim_rows : (m.claim X.A X.t j l c).rows = (items m j l c).map fun y => y.2.2.elim
    (((y.2.1.u.check X.t).map fun x => y.2.1.u.entryRow X.A X.t Prod.fst (wireAt m j l c y.1) j x (y.2.1.entry.getD 0)).getD ⟨[], 0⟩)
    (y.2.1.u.row X.A X.t Prod.fst (wireAt m j l c y.1) j y.2.1.msg) := rfl
variable {m j l c}
theorem mem_items {y} (h : y ∈ items m j l c) : (y.1, y.2.2) ∈ l c ∧ (m.trail j)[y.1]? = some y.2.1 := by
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨hz, hw⟩
theorem mem_wants {small y} (h : y ∈ wants m j l c small) :
    y.2.2.isLeft = small ∧ ∃ z, (m.trail j)[y.1]? = some z ∧ z.u = y.2.1 := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
  exact ⟨by simpa using (List.mem_filter.1 hz).2, _, (mem_items hw).2, rfl⟩
theorem wants_mem {y z} (h : y ∈ items m j l c) (p : z ∈ y.2.1.u.needs X.t c y.2.2) :
    (y.1, y.2.1.u, z) ∈ wants m j l c true ++ wants m j l c false := by
  have k : (y.1, y.2.1.u, z) ∈ wants m j l c z.isLeft :=
    List.mem_flatMap.2 ⟨y, h, List.mem_map.2 ⟨z, List.mem_filter.2 ⟨p, by simp⟩, rfl⟩⟩
  cases e : z.isLeft <;> rw [e] at k
  exacts [List.mem_append_right _ k, List.mem_append_left _ k]
/-- The wire of an input that a row needs holds its inner form. -/
theorem wireAt_eq {y z} (h : y ∈ items m j l c) (p : z ∈ y.2.1.u.needs X.t c y.2.2) (s : X.G.Store) :
    wireAt m j l c y.1 z (s, fun i => ((m.claim X.A X.t j l c).inner[i]?.map (·.eval s)).getD 0) =
      (y.2.1.u.innerForm X.A X.t c z).eval s := by
  have k : (y.1, z) ∈ (wants m j l c true ++ wants m j l c false).map fun y => (y.1, y.2.2) :=
    List.mem_map.2 ⟨_, wants_mem h p, rfl⟩
  have := lawful_sum (α := Fin X.G.most × Place X.Γ.σ c) (β := X.G.Sl)
  have e := List.getElem?_idxOf k
  rw [List.getElem?_map] at e
  obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨z', hz, e'⟩ : ∃ z, (m.trail j)[w.1]? = some z ∧ z.u = w.2.1 :=
    (List.mem_append.1 (List.mem_of_getElem? hw)).elim (fun a => (mem_wants a).2) fun a => (mem_wants a).2
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  rw [e₁, (mem_items h).2] at hz
  cases hz
  simp only [wireAt, claim_inner, List.getElem?_map, hw, Option.map_some, Option.getD_some, ← e', e₂]

variable {h : X.G.Store} {hand : X.G.accounts.Hand}
/-- All rows are zero on a store that gives the messages and entries of the trail. -/
theorem claim_sound (s : ∀ z ∈ m.trail j, Carries j h z) (has : ∀ c, ∀ y ∈ l c, m.Has X.t j c y) (e : ∀ c, (hand c).1 = h) :
    Checks.Sound (m.claim X.A X.t j l) hand (Checks.part (m.claim X.A X.t j l) [] hand) := fun c => by
  refine holds_of (C := X.G.accounts.toChecks) _ hand c fun q hq => ?_
  rw [e c]
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (claim_rows m j l c ▸ hq)
  obtain ⟨z, hz, a⟩ := has c _ (mem_items hy).1
  obtain rfl : y.2.1 = z := Option.some.inj ((mem_items hy).2.symm.trans hz)
  have k := s _ (List.mem_of_getElem? hz)
  have w := fun z p => wireAt_eq (z := z) hy p h
  obtain ⟨n, y, _ | el⟩ := y
  · obtain ⟨ne, x, hx, us⟩ := a
    obtain ⟨en, hen⟩ := Option.ne_none_iff_exists'.1 ne
    have hx : y.u.check X.t = some x := hx
    have hen : y.entry = some en := hen
    simp only [Option.elim, hx, Option.map_some, Option.getD_some, hen]
    rw [entryRow_eval X.A X.t Prod.fst _ y.u _ j hx en us w, k.2 en hen x hx]
    exact sub_self _
  · refine (row_eval X.A X.t Prod.fst _ y.u _ j y.msg el a w).trans ?_
    rw [k.1, sub_self, map_zero]
/-- The first inputs lie in the ring of points. -/
theorem claim_small {c : Rg} (e : ∀ i < (m.claim X.A X.t j l c).small, (hand c).2 (.input i) ∈ (X.G.emb c).range) :
    ∀ i < (m.claim X.A X.t j l c).small, Checks.part (m.claim X.A X.t j l) [] hand c i ∈ (X.G.emb c).range := fun i hi => by
  have li : i < (wants m j l c true).length := hi
  have q : (m.claim X.A X.t j l c).inner[i]? = some ((wants m j l c true)[i].2.1.innerForm X.A X.t c (wants m j l c true)[i].2.2) := by
    rw [claim_inner, List.getElem?_map, List.getElem?_append_left li, List.getElem?_eq_getElem li]; rfl
  have u : Checks.Used (G := X.G.accounts.toChecks) (m.claim X.A X.t j l) c 0 i := (List.getElem?_eq_some_iff.1 q).1
  have p : Checks.part (m.claim X.A X.t j l) [] hand c i =
      ((m.claim X.A X.t j l c).inner[i]?.map (·.eval (hand c).1)).getD 0 - (hand c).2 (.input i) := (if_pos u).trans (if_pos rfl)
  rw [p, q]
  refine sub_mem ?_ (e i hi)
  obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (mem_wants (List.getElem_mem li)).1
  rw [hy]
  exact ⟨_, (inner_left X.A X.t _ _ y).symm⟩
end ExactSeeds.Robust.Proof.Acc
