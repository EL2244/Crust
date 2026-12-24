-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.ShapeWalk`.
import MoulinMajority.Adaptive.Static.Proof.FlowStageDefs
import MoulinMajority.Adaptive.Static.Proof.PostPut
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β : Type}
namespace Shape

abbrev bare (c : List (Relation Affine)) (n : Bool → ℕ) : List (List (Affine × Affine) × Affine) :=
  List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1
def flightsOf : Program Affine β → (Bool → ℕ) → List (Got G) → List (List (List (Affine × Affine) × Affine))
  | .step c k, n, g :: γ => bare c n :: flightsOf (k (results c n ((List.range c.length).map fun j => (g.1.sum j).1))) (assign c n).2 γ
  | _, _, _ => []
theorem masks_length (c : List (Relation Affine)) (n : Bool → ℕ) : (assign c n).1.length = c.length := by
  induction c generalizing n with
  | nil => rfl
  | cons a l ih => simp [assign, ih]
theorem bare_length (c : List (Relation Affine)) (n : Bool → ℕ) : (bare c n).length = c.length := by simp [masks_length]
theorem cursor_le (c : List (Relation Affine)) (n : Bool → ℕ) (b : Bool) : n b ≤ (assign c n).2 b := by
  induction c generalizing n with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans (by split_ifs <;> omega) (ih (fun b => if a.mask = some b then n b + 1 else n b))
theorem below_cell {top : Bool → ℕ} {b : Bool} {n : ℕ} (h : n < top b) : Below top (cell b n) := fun _ _ e => e b n h
theorem below_zero (top : Bool → ℕ) : Below top 0 := fun _ _ _ => rfl
theorem Below.sub {top : Bool → ℕ} {x y : Affine} (hx : Below top x) (hy : Below top y) : Below top (x - y) := fun v v' e => by
  show x v' - y v' = x v - y v
  rw [hx v v' e, hy v v' e]
theorem masks_below {top : Bool → ℕ} (c : List (Relation Affine)) (n : Bool → ℕ) (h : ∀ b, (assign c n).2 b ≤ top b) :
    ∀ r ∈ (assign c n).1, Below top r := by
  induction c generalizing n with
  | nil => simp [assign]
  | cons a l ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rcases e : a.mask with _ | b
      · exact below_zero top
      · have := cursor_le l (fun b => if a.mask = some b then n b + 1 else n b) b
        have h' : (assign l fun b => if a.mask = some b then n b + 1 else n b).2 b ≤ top b := h b
        simp only [e, if_true] at this h'
        exact below_cell (by omega)
    · exact ih _ h r hr
theorem mem_bare {c : List (Relation Affine)} {n : Bool → ℕ} {x} (h : x ∈ bare c n) :
    ∃ y ∈ c, ∃ r ∈ (assign c n).1, x = (y.pairs, y.v - r) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_zipWith] at hi
  exact ⟨_, List.getElem_mem (by omega : i < c.length), _, List.getElem_mem (by omega : i < (assign c n).1.length), by simp⟩
theorem products_zip (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Moulin.Fp) :
    products ((bare c n).zip y) ≤ (c.map (·.pairs.length)).sum := by
  induction c generalizing n y with
  | nil => simp [products]
  | cons a l ih =>
    cases y with
    | nil => simp [products]
    | cons z y =>
      have := ih (fun b => if a.mask = some b then n b + 1 else n b) y
      simp only [products, bare, assign, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

variable {p : Program Affine β} {n : Bool → ℕ} {seen s : List OpenedRelation} {γ γ' : List (Got G)} {b : β}
theorem reach_take (h : reach p n seen γ = some (.inl (b, s, γ'))) (m : ℕ) :
    (m < (flightsOf p n γ).length → ∃ c cur s', reach p n seen (γ.take m) = some (.inr (c, cur, s')) ∧
      (flightsOf p n γ)[m]? = some (bare c cur)) ∧
    ((flightsOf p n γ).length ≤ m → reach p n seen (γ.take m) = some (.inl (b, s, γ'.take (m - (flightsOf p n γ).length)))) := by
  induction γ generalizing p n seen m with
  | nil => cases p <;> simp_all [reach, flightsOf]
  | cons g γ ih =>
    cases p with
    | done b' =>
      simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [reach, flightsOf]
    | fail => simp [reach] at h
    | step c k =>
      simp only [reach] at h
      cases m with
      | zero => exact ⟨fun _ => ⟨c, n, seen, by simp [reach], by simp [flightsOf]⟩, fun e => by simp [flightsOf] at e⟩
      | succ m =>
        have := ih h m
        simp only [flightsOf, List.length_cons, List.take_succ_cons, reach, Nat.add_lt_add_iff_right,
          Nat.add_le_add_iff_right, List.getElem?_cons_succ, Nat.add_sub_add_right]
        exact this
theorem reach_within {top : Bool → ℕ} {last : β → Prop} {st cl pr : ℕ} (hp : p.Within top last n st cl pr)
    (h : reach p n seen γ = some (.inl (b, s, γ'))) :
    last b ∧ (flightsOf p n γ).length ≤ st ∧ (∀ l ∈ flightsOf p n γ, l.length ≤ 2 ^ 21 ∧ ∀ c ∈ l, ∃ v, (c, v) ∈ s) ∧
      (∀ y ∈ seen, y ∈ s) ∧ (∀ y ∈ s, y ∈ seen ∨ Below top y.1.2 ∧ ∀ z ∈ y.1.1, Below top z.1 ∧ Below top z.2) ∧
      products s ≤ products seen + pr := by
  induction γ generalizing p n seen st cl pr with
  | nil => cases p <;> simp_all [reach, flightsOf, Program.Within]
  | cons g γ ih =>
    cases p with
    | done b' =>
      simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hp, by simp [flightsOf], by simp [flightsOf], fun _ h => h, fun _ h => .inl h, by omega⟩
    | fail => simp [reach] at h
    | step c k =>
      simp only [reach] at h
      obtain ⟨h0, -, hc, hpr, htop, hb, next⟩ := hp
      obtain ⟨l1, l2, l3, l4, l5, l6⟩ := ih (next _ (by simp)) h
      refine ⟨l1, by simp only [flightsOf, List.length_cons]; omega, fun l hl => ?_, fun y hy => l4 y (List.mem_append_left _ hy),
        fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.1 hl with rfl | hl
        · refine ⟨by rw [bare_length]; exact hc, fun x hx => ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          refine ⟨(g.1.sum i).1, l4 _ (List.mem_append_right _ ?_)⟩
          refine List.mem_iff_getElem.2 ⟨i, by simpa [masks_length] using (bare_length c n ▸ hi), ?_⟩
          simp
        · exact l3 l hl
      · rcases l5 y hy with e | e
        · rcases List.mem_append.1 e with e | e
          · exact .inl e
          · obtain ⟨x, hx, r, hr, e'⟩ := mem_bare (List.of_mem_zip e).1
            rw [e']
            exact .inr ⟨Below.sub (hb x hx).1 (masks_below c n htop r hr), (hb x hx).2⟩
        · exact .inr e
      · have := products_zip c n ((List.range c.length).map fun j => (g.1.sum j).1)
        simp only [products, bare, List.map_append, List.sum_append] at l6 this ⊢
        have hpr' : (c.map (·.pairs.length)).sum ≤ pr := hpr
        omega
end Shape
end MoulinMajority.Adaptive
