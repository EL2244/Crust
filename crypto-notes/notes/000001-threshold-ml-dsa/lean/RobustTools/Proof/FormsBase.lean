import RobustTools.Statement.Forms
import SeedEngine.Proof.CheckLevel
/-! What the steps of an account read of the transcript and of the hand, and the error of the first claim. -/
noncomputable section
namespace RobustTools.Proof.Form
open Finset Function Classical Common Checks
open SeedEngine (Triple)
open SeedEngine.Proof.Check

section OneRing
variable {η K : Type} [CommRing K] (x : Claim η K)

theorem sum_getD (l : List K) {n : ℕ} (h : l.length ≤ n) : ∑ k ∈ range n, l.getD k 0 = l.sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [sum_range_succ', List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih (by simpa using h)]

theorem start_mul (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) (k : ℕ) : (x.start ω v x₀).X () k * (x.start ω v x₀).Y () k =
    (x.products.map fun y => ω y.1 * (y.2.1 v * y.2.2 v)).getD k 0 := by
  simp only [Claim.start, List.getD_eq_getElem?_getD]
  by_cases h : k < x.products.length
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_eq_getElem h, mul_assoc]
  · simp [List.getElem?_eq_none (not_lt.1 h)]

theorem sum_products (ω : ℕ → K) (v : η × (ℕ → K)) (l : List (Quad (η × (ℕ → K)) K × ℕ)) :
    ((l.flatMap fun y => y.1.prods.map (y.2, ·)).map fun y => ω y.1 * (y.2.1 v * y.2.2 v)).sum + (l.map fun y => ω y.2 * y.1.rest v).sum =
      (l.map fun y => ω y.2 * y.1.eval v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [← ih, Quad.eval, mul_add, ← List.sum_map_mul_left]
    abel

/-- The error of the first claim is the weighted sum of the rows. -/
theorem start_error (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) {n : ℕ} (h : x.products.length ≤ n) :
    (x.start ω v x₀).error n = (x.all.map fun y => ω y.2 * y.1.eval v).sum := by
  rw [Triple.error, Fintype.sum_unique, SeedEngine.inner]
  simp only [PUnit.default_eq_unit, start_mul]
  rw [sum_getD _ (by simpa using h), ← sum_products]
  simp [Claim.start, Claim.products]

theorem error_zero (c : Triple Unit K) : c.error 0 = -c.Z () := by simp [Triple.error, SeedEngine.inner]
theorem error_one (c : Triple Unit K) : c.error 1 = c.X () 0 * c.Y () 0 - c.Z () := by simp [Triple.error, SeedEngine.inner]

theorem drop_prod (l : List ℕ) {n : ℕ} (h : n < l.length) : (l.drop n).prod = l.getD n 0 * (l.drop (n + 1)).prod := by
  rw [List.drop_eq_getElem_cons h, List.prod_cons, List.getD_eq_getElem _ _ h]

/-- A step reads the kept values at the nodes 1 to `2b - 2` only. -/
theorem next_congr (c : Triple Unit K) (ν : ℕ → K) (b B : ℕ) {g g' : ℕ → K} (h : ∀ m, 1 ≤ m → m + 1 < 2 * b → g m = g' m) (z : K) :
    c.next ν b B () g z = c.next ν b B () g' z := by
  simp only [Triple.next]
  rw [sum_congr rfl fun m hm => by rw [h m (mem_Ico.1 hm).1 (by have := (mem_Ico.1 hm).2; omega)],
    sum_congr (s₁ := Ico 1 b) rfl fun m hm => h m (mem_Ico.1 hm).1 (by have := mem_Ico.1 hm; omega)]
end OneRing

variable {G : Checks} {S : G.Statement} {t t' : G.Talk} {c : G.Rg}

theorem le_depth (S : G.Statement) (c : G.Rg) : (S c).blocks.length ≤ depth S :=
  le_sup (f := fun c => (S c).blocks.length) (mem_univ c)

theorem said_congr {n : ℕ} (h : t[n]? = t'[n]?) : said t c n = said t' c n := by rw [said, said, h]
theorem coin_congr {n : ℕ} (h : t[n]? = t'[n]?) : coin t c n = coin t' c n := by rw [coin, coin, h]
theorem weight_congr (h : t[0]? = t'[0]?) : omega t c = omega t' c := funext fun _ => by rw [Checks.omega, Checks.omega, h]

/-- The claim after `n` levels reads the first `n + 1` parts. -/
theorem folded_congr (h : G.Held c) {n : ℕ} (e : ∀ i ≤ n, t[i]? = t'[i]?) : folded S t c h n = folded S t' c h n := by
  induction n with
  | zero => rw [folded, folded, weight_congr (e 0 le_rfl), said_congr (e 0 le_rfl)]
  | succ n ih => rw [folded, folded, ih fun i hi => e i (by omega), said_congr (e _ le_rfl), coin_congr (e _ le_rfl)]

theorem folded_append (h : G.Held c) {n : ℕ} (hn : n < t.length) (l : G.Talk) : folded S (t ++ l) c h n = folded S t c h n :=
  folded_congr h fun _ hi => List.getElem?_append_left (by omega)

theorem folded_take (h : G.Held c) {n k : ℕ} (hn : n < k) : folded S (t.take k) c h n = folded S t c h n :=
  folded_congr h fun i hi => by rw [List.getElem?_take, if_pos (by omega)]

theorem delta_congr (h : G.Held c) (e : ∀ i ≤ depth S + 1, t[i]? = t'[i]?) : delta S t c h = delta S t' c h := by
  have := le_depth S c
  rw [delta, delta, folded_congr h fun i hi => e i (by omega), said_congr (e _ le_rfl), coin_congr (e _ le_rfl)]

theorem said_last (e : G.Part) (a : G.Coins) : said (t ++ [(e, a)]) c t.length = e c := by simp [said]
theorem coin_last (e : G.Part) (a : G.Coins) : coin (t ++ [(e, a)]) c t.length = (a c).2 := by simp [coin]
theorem said_of_lt {n : ℕ} (hn : n < t.length) : said t c n = t[n].1 c := by simp [said, List.getElem?_eq_getElem hn]

theorem blocks_ok (v : Valid S) (c : G.Rg) {n : ℕ} (hn : n < (S c).blocks.length) :
    ¬ (S c).Plain ∧ 1 ≤ (S c).blocks.getD n 0 ∧ (S c).blocks.getD n 0 ≤ 8 := by
  have := (v c).2
  split_ifs at this with p
  · simp [this] at hn
  · exact ⟨p, List.getD_eq_getElem _ _ hn ▸ this.1 _ (List.getElem_mem hn)⟩

/-- The length on which the error is read. -/
def len (S : G.Statement) (c : G.Rg) (n : ℕ) : ℕ := if (S c).Plain then 0 else ((S c).blocks.drop n).prod

theorem products_le (v : Valid S) (c : G.Rg) : (S c).products.length ≤ len S c 0 := by
  have := (v c).2
  unfold len
  split_ifs at this ⊢ with p
  · simp [show (S c).products = [] from p]
  · simpa using this.2.le

theorem first_error (v : Valid S) (h : G.Held c) : (folded S t c h 0).error (len S c 0) =
    ((S c).all.map fun y => omega t c y.2 * y.1.eval ((S c).wires h (said t c 0))).sum := start_error _ _ _ _ (products_le v c)

/-! ## The hand -/

/-- Two hands give all factors and rests of the statement one value, and hold the same masks. -/
def Agree (x : Claim (G.η c) (G.K c)) (h h' : G.Held c) : Prop := h.2 = h'.2 ∧
  (∀ q ∈ x.inner, q.All fun φ => φ h.1 = φ h'.1) ∧ ∀ q ∈ x.rows, q.All fun φ => ∀ v, φ (h.1, v) = φ (h'.1, v)

theorem eval_congr {η K : Type} [CommRing K] {q : Quad η K} {u u' : η} (h : q.All fun φ => φ u = φ u') : q.eval u = q.eval u' := by
  rw [Quad.eval, Quad.eval, h.2, List.map_congr_left fun y hy => by rw [(h.1 y hy).1, (h.1 y hy).2]]

theorem mem_all {η K : Type} [CommRing K] {x : Claim η K} {y} (hy : y ∈ x.all) : (∃ q ∈ x.inner, ∃ i, y.1 = q.less i) ∨ y.1 ∈ x.rows := by
  rcases List.mem_append.1 (List.fst_mem_of_mem_zipIdx hy) with h | h
  · obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 h
    exact .inl ⟨_, List.getElem_mem hi, i, e.symm⟩
  · exact .inr h

theorem Agree.all {h h' : G.Held c} (a : Agree (S c) h h') (e : ℕ → G.K c) :
    ∀ y ∈ (S c).all, y.1.All fun φ => φ ((S c).wires h e) = φ ((S c).wires h' e) := fun y hy => by
  have w : ((S c).wires h e).2 = ((S c).wires h' e).2 := by simp only [Claim.wires, a.1]
  rcases mem_all hy with ⟨q, hq, i, e'⟩ | hr
  · rw [e']
    refine ⟨fun z hz => ?_, by simp only [Quad.less, w]; exact congrArg (· - _) (a.2.1 q hq).2⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact (a.2.1 q hq).1 z' hz'
  · have k {φ : G.η c × (ℕ → G.K c) → G.K c} (k : ∀ v, φ (h.1, v) = φ (h'.1, v)) : φ ((S c).wires h e) = φ ((S c).wires h' e) :=
      (k _).trans (congrArg (fun v => φ (h'.1, v)) w)
    exact ⟨fun z hz => ⟨k ((a.2.2 _ hr).1 z hz).1, k ((a.2.2 _ hr).1 z hz).2⟩, k (a.2.2 _ hr).2⟩

theorem mem_products {η K : Type} [CommRing K] {x : Claim η K} {z} (hz : z ∈ x.products) : ∃ y ∈ x.all, z.1 = y.2 ∧ z.2 ∈ y.1.prods := by
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  exact ⟨y, hy, rfl, hp⟩

theorem start_congr {η K : Type} [CommRing K] {x : Claim η K} {v v' : η × (ℕ → K)} (a : ∀ y ∈ x.all, y.1.All fun φ => φ v = φ v')
    (ω : ℕ → K) (x₀ : K) : x.start ω v x₀ = x.start ω v' x₀ := by
  have l (z) (hz : z ∈ x.products) : z.2.1 v = z.2.1 v' ∧ z.2.2 v = z.2.2 v' := by
    obtain ⟨y, hy, -, hp⟩ := mem_products hz
    exact (a y hy).1 _ hp
  have e₁ : x.products.map (fun y => ω y.1 * y.2.1 v) = x.products.map fun y => ω y.1 * y.2.1 v' :=
    List.map_congr_left fun z hz => by rw [(l z hz).1]
  have e₂ : x.products.map (fun y => y.2.2 v) = x.products.map fun y => y.2.2 v' := List.map_congr_left fun z hz => (l z hz).2
  have e₃ : x.all.map (fun y => ω y.2 * y.1.rest v) = x.all.map fun y => ω y.2 * y.1.rest v' :=
    List.map_congr_left fun y hy => by rw [(a y hy).2]
  simp only [Claim.start, e₁, e₂, e₃]

theorem Agree.folded {h h' : G.Held c} (a : Agree (S c) h h') (t : G.Talk) (n : ℕ) : folded S t c h n = folded S t c h' n := by
  induction n with
  | zero => rw [Checks.folded, Checks.folded, start_congr (a.all _), a.1]
  | succ n ih => rw [Checks.folded, Checks.folded, ih, a.1]

theorem Agree.delta {h h' : G.Held c} (a : Agree (S c) h h') (t : G.Talk) : delta S t c h = delta S t c h' := by
  rw [Checks.delta, Checks.delta, a.folded]

theorem Agree.gap {h h' : G.Held c} (a : Agree (S c) h h') (t : G.Talk) : slip S t c h = slip S t c h' := by
  simp only [Checks.slip, a.folded, a.delta]

theorem Agree.holds {h h' : G.Held c} (a : Agree (S c) h h') (e : ℕ → G.K c) :
    (S c).Holds ((S c).wires h e) ↔ (S c).Holds ((S c).wires h' e) :=
  forall₂_congr fun y hy => by rw [eval_congr (a.all e y hy)]

/-- **Congruence.** All steps of an account read a hand only through the factors and rests of the statement and the masks. -/
theorem agree {h h' : G.Hand} (a : ∀ c, Agree (S c) (h c) (h' c)) (t : G.Talk) (e : G.Part) :
    part S t h = part S t h' ∧ (Sound S h e ↔ Sound S h' e) ∧ (Caught S t h ↔ Caught S t h') ∧ (Fooled S t h ↔ Fooled S t h') ∧
      ∀ c, delta S t c (h c) = delta S t c (h' c) ∧ slip S t c (h c) = slip S t c (h' c) := by
  refine ⟨funext fun c => funext fun m => ?_, forall_congr' fun c => (a c).holds _, ?_, ?_, fun c => ⟨(a c).delta t, (a c).gap t⟩⟩
  · have i : (S c).inner[m]?.map (·.eval (h c).1) = (S c).inner[m]?.map (·.eval (h' c).1) := by
      cases k : (S c).inner[m]? with
      | none => rfl
      | some q => exact congrArg some (eval_congr ((a c).2.1 q (List.mem_of_getElem? k)))
    simp only [part, i, (a c).folded, (a c).1]
  · simp only [Caught, fun c => (a c).holds, fun c => (a c).gap]
  · simp only [Fooled, fun c => (a c).holds, fun c => (a c).delta]

end RobustTools.Proof.Form
