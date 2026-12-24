import GyreHelped.Engine.Witness.RunMoves
import GyreHelped.Engine.Proof.Deal.Moves
import GyreHelped.Engine.Proof.Check.Reads
import GyreHelped.Engine.Proof.Check.Natural
/-! # Tables for a chosen tape

For any lane values there are streams among the helpers, at the places that one take reads, from which every helper, given what
each dealer sent it, extracts its point of the polynomials of degree below `κ` through those values (`exists_streams`, from
`Deal.Moves` on the zero streams). Zero streams and zero deliveries give zero tapes and zero forms. A table takes any such
streams for each take (`tableOf`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial

section Zero
variable (g : Geometry)

theorem getD_zero {l : List Fq} (h : ∀ y ∈ l, y = 0) (u : ℕ) : l.getD u 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hu : l[u]? with
  | none => rfl
  | some y => exact h y (List.mem_of_getElem? hu)

theorem mapIdx_zero {l : List Fq} {f : ℕ → Fq} (h : ∀ z ∈ l, z = 0) (hf : ∀ x, f x = 0) :
    ∀ y ∈ l.mapIdx fun x v => v + f x, y = 0 := by
  intro y hy
  obtain ⟨u, hu, rfl⟩ := List.mem_mapIdx.1 hy
  rw [h _ (List.getElem_mem hu), hf, add_zero]

theorem randomPoly_zero (i : Fin g.M) (u : ℕ) : Deal.randomPoly g 0 i u = 0 := map_zero _
theorem coverPoly_zero (i : Fin g.M) (u : ℕ) : Deal.coverPoly g 0 i u = 0 := by
  unfold Deal.coverPoly
  rw [show Sum.elim (fun j => (0 : Deal.Streams g.M) i j (Deal.place .cover u)) (0 : Fin g.κ → Fq) = 0 by
    funext x; cases x <;> rfl, map_zero]

theorem sent_zero (c : Deal.Count) (i j : Fin g.M) : ∀ y ∈ Deal.sent g c 0 i j, y = 0 := by
  unfold Deal.sent
  split_ifs
  · simp
  all_goals refine mapIdx_zero ?_ fun _ => rfl
  all_goals simp [randomPoly_zero, coverPoly_zero]

theorem tape_zero {got : Fin g.M → List Fq} (h : ∀ i, ∀ y ∈ got i, y = 0) (j : Fin g.M) : Deal.tape g 0 got j = 0 := by
  funext x
  show ∑ i, helperPt i ^ (x % (g.M - g.h)) * Deal.takenRandom g 0 i j (got i) (x / (g.M - g.h)) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have : Deal.takenRandom g 0 i j (got i) (x / (g.M - g.h)) = 0 := by
    unfold Deal.takenRandom
    split_ifs
    · rw [randomPoly_zero, eval_zero]
    · rfl
    · rw [getD_zero (h i)]; simp
  rw [this, mul_zero]

theorem formPoly_zero {M : ℕ} (S : Finset (Fin M)) (c : ℕ) (f : Deal.Form) : Deal.formPoly S 0 0 c f = 0 := by
  cases f with
  | share =>
    show Deal.sharePoly S 0 0 c = 0
    unfold Deal.sharePoly
    rw [show (fun o : Option (Fin M) => o.elim ((0 : ℕ → Fq) c) fun b => (0 : Fin M → ℕ → Fq) b (Deal.place .share c)) = 0 by
      funext o; cases o <;> rfl, map_zero]
  | level l =>
    show Deal.levelPoly l S 0 0 c = 0
    unfold Deal.levelPoly
    rw [show Sum.elim (fun _ : Fin l => (0 : ℕ → Fq) c) (fun b => (0 : Fin M → ℕ → Fq) b (Deal.place (.level l) c)) = 0 by
      funext o; cases o <;> rfl, map_zero]

theorem formSent_zero {M : ℕ} (levels : List ℕ) (S : Finset (Fin M)) (self : Option (Fin M)) (n : ℕ) (b : Fin M) :
    ∀ y ∈ Deal.formSent levels S self n 0 0 b, y = 0 := by
  unfold Deal.formSent
  split_ifs
  · simp
  · refine mapIdx_zero ?_ fun _ => rfl
    simp only [formPoly_zero, eval_zero, List.mem_flatMap, List.mem_map]
    rintro _ ⟨_, _, _, _, rfl⟩
    rfl

theorem formTaken_zero {M : ℕ} (levels : List ℕ) (S : Finset (Fin M)) (self : Option (Fin M)) (b : Fin M) {got : List Fq}
    (h : ∀ y ∈ got, y = 0) (c : ℕ) (f : Deal.Form) : Deal.formTaken levels S self 0 0 b got c f = 0 := by
  unfold Deal.formTaken
  split_ifs
  · rw [formPoly_zero, eval_zero]
  · rfl
  · rw [getD_zero h]; simp
end Zero

/-! ## Streams for a chosen tape -/

theorem dealings_le {g : Geometry} (hg : g.Ok) (n : ℕ) : Deal.dealings g n ≤ n ∧ n ≤ (g.M - g.h) * Deal.dealings g n := by
  have hm : 0 < g.M - g.h := by have := hg.1; have := hg.2.2.1; unfold Geometry.D₀ at *; omega
  unfold Deal.dealings
  generalize g.M - g.h = m at hm
  refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 ?_), ?_⟩
  · have : n ≤ n * m := Nat.le_mul_of_pos_right _ hm
    rw [Nat.succ_mul]; omega
  · have := Nat.div_add_mod (n + m - 1) m
    have := Nat.mod_lt (n + m - 1) hm
    omega

theorem place_lt {g : Geometry} (hg : g.Ok) {c : Deal.Count} (hc : c.random + c.cover ≤ 2 ^ 25) {x : ℕ}
    (hx : x ∈ Deal.batchPlaces g c) : x < 2 ^ 60 := by
  have h1 := (dealings_le hg c.random).1
  have h2 := (dealings_le hg c.cover).1
  have key : ∀ a b : ℕ, a ≤ 2 → b ≤ 2 ^ 25 → Nat.pair a b < 2 ^ 60 := fun a b ha hb =>
    (Nat.pair_lt_max_add_one_sq a b).trans_le (le_trans (Nat.pow_le_pow_left (by omega : max a b + 1 ≤ 2 ^ 30) 2) (by norm_num))
  simp only [Deal.batchPlaces, mem_union, mem_image, mem_range] at hx
  rcases hx with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩ <;> exact key _ _ (by simp [Deal.Use.tag]) (by omega)

/-- Streams from which each helper extracts its point of the public polynomials through the lanes `τ`. -/
theorem exists_streams {g : Geometry} (hg : g.Ok) (c : Deal.Count) (hc : c.random + c.cover ≤ 2 ^ 25) (τ : ℕ → Fin g.κ → Fq) :
    ∃ st : Deal.Streams g.M, (∀ i j x, 2 ^ 60 ≤ x → st i j x = 0) ∧
      ∀ j, ∀ x < c.random, Deal.tape g st (fun i => Deal.sent g c st i j) j x = At g.κ (helperPt j) (τ x) := by
  obtain ⟨δ, hδ⟩ := Deal.moves g c ∅ hg (by simp)
  obtain ⟨h1, h2⟩ := hδ (fun x => lanePoly g.κ (τ x), 0)
  obtain ⟨h3, h4⟩ := h2 (fun x => ⟨(lanePoly_natDegree_le _).trans (by unfold Geometry.D₀; omega), by simp⟩)
    (fun x => ⟨by simp, map_zero _⟩) 0
  refine ⟨0 + δ (fun x => lanePoly g.κ (τ x), 0), fun i j x hx => ?_, fun j x hx => ?_⟩
  · rw [zero_add]
    exact h1 i j x (.inr (.inr fun h => absurd (place_lt hg hc h) (by omega)))
  · rw [(h4 _ j (by simp)).1 x (hx.trans_le (dealings_le hg _).2), tape_zero g (fun i => by rw [h3 i j (by simp)]; exact sent_zero g c i j)]
    exact zero_add _

variable {p : Setup} {L : Layer.LockField}

/-- The table with the given streams among helpers, and every other stream, key and blind zero. -/
def tableOf (St : Run p → Dealing p → ℕ → Deal.Streams p.M) : Table p L :=
  (fun z => match z.2.2.2.1, z.2.2.2.2.1 with
    | .inl i, .inl j => St z.1 z.2.1 z.2.2.1 i j z.2.2.2.2.2
    | _, _ => 0, 0, 0)

theorem tableOf_streams (hp : p.Ok) (St : Run p → Dealing p → ℕ → Deal.Streams p.M) (r : Run p) (d : Dealing p) {k : ℕ}
    (hk : k < 8) (h : ∀ i j x, 2 ^ 60 ≤ x → St r d k i j x = 0) :
    (fun i j => (tableOf (L := L) St).streams r d k (.inl i) (.inl j)) = St r d k := by
  funext i j x
  unfold Table.streams
  split_ifs with hx
  · rfl
  · exact (h i j x (le_trans hp.2.2.2.2.2.2.2.2.2 (by omega))).symm

theorem tableOf_zero (St : Run p → Dealing p → ℕ → Deal.Streams p.M) (r : Run p) (d : Dealing p) {k : ℕ} (h : St r d k = 0)
    (a b : Role p) : (tableOf (L := L) St).streams r d k a b = 0 := by
  funext x
  unfold Table.streams
  split_ifs
  · rcases a with i | i <;> rcases b with j | j <;> simp [tableOf, h]
  · rfl

/-! ## What a process holds -/

/-- What the coordinator delivers at the next take of a batch: what each helper sent. -/
def relay (ω : Table p L) (r : Run p) (d : Dealing p) {κ : ℕ} (j : Fin p.M) (R : Rec p κ) : Role p → List Fq
  | .inl i => Deal.sent ⟨p.M, p.h, κ⟩ (R.cs.getD R.gs.length ⟨0, 0⟩) (fun a b => ω.streams r d R.gs.length (.inl a) (.inl b)) i j
  | .inr _ => []

theorem stream_honest (hC : p.Ch = ∅ ∧ p.Cs = ∅) {κ : ℕ} (ω : Table p L) (x : Proc p κ) (d : Dealing p) (k : ℕ) (a b : Role p) :
    x.stream ω d k a b = ω.streams x.run d k a b := by
  have : ∀ y : Role p, ¬ y.Bad := fun y => by cases y <;> simp [Role.Bad, hC.1, hC.2]
  simp [Proc.stream, this]

theorem held_zero (hC : p.Ch = ∅ ∧ p.Cs = ∅) {κ : ℕ} (ω : Table p L) (x : Proc p κ) (d : Dealing p) (V : List (Input κ)) (k : ℕ)
    (hs : ∀ a b, ω.streams x.run d k a b = 0) (hg : ∀ a, ∀ y ∈ (x.got.getD k fun _ => []) a, y = 0) :
    (x.held ω d V k).1 = 0 := by
  unfold Proc.held
  split
  · split_ifs
    · have e : x.streams ω d k = 0 := by funext i j; exact (stream_honest hC ω x d k _ _).trans (hs _ _)
      rw [e]
      exact tape_zero _ (fun i => hg _) _
    · rfl
  · rfl

theorem batch_congr {S α : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ)
    {τ₁ τ₂ : ℕ → S} (τ' : ℕ → S) (c : Circ g.κ S α) (h : ∀ u < n, τ₁ u = τ₂ u) :
    batch g pub n nC τ₁ τ' c = batch g pub n nC τ₂ τ' c := by
  have e : (fun (a : α) log => check g pub n τ₁ τ' log (.pass a)) = fun a log => check g pub n τ₂ τ' log (.pass a) := by
    funext a log
    exact Check.reads g pub n τ₁ τ₂ τ' τ' log _ h fun _ _ => rfl
  unfold batch
  rw [e]
end GyreHelped.Engine.Witness
