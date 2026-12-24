import Cost.Statement.DesignCharges
import Cost.Proof.Charges
import Cost.Proof.Control.Coins
import Cost.Proof.Control.Data
/-! # The prices, read back from the counted claims on designs -/
noncomputable section
set_option synthInstance.maxSize 8000
namespace Cost.Budgets
open Classical Common Val Circuit Shape Cost.Ladder
open Data (code)

section
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ : ℕ}
theorem requests_pay (short : Replied R' ρ) {v : Val} : ∀ {k m} {P : Val × ℕ → ℕ → Prop}, Ends R' E ρ P (run E (requests k) v) m →
    ∃ r j, m + k * E.toll (.inl (pair (num 1) (num 1))) ≤ j ∧ P r j
  | 0, m, _, h => ⟨_, m, by omega, h⟩
  | k + 1, m, _, h => by
    obtain ⟨r, j, le, ⟨x, e⟩, h⟩ := requests_pay short (k := k) (ends_then.1 h)
    obtain ⟨y, hy⟩ := short x
    exact ⟨_, _, by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right le _, h x e y hy⟩
variable [Data I] [Nonempty I] [Data Q] [∀ x, Nonempty (R x)] [∀ x, Data (R x)] [Data α] [Data I'] [Data α'] {M : Reduction} {o : Q → Bool}
theorem few_of (short : Replied R' ρ) {b A ι T' ok} (h : M.Costs I' α' R' E o ρ b (I := I) (R := R) (α := α) A ι T' ok) {i : I'}
    (hi : (code i).size ≤ ι) {T n} (eq : T' = T + n * (T + 1)) (dear : T + 1 ≤ E.toll (.inl (pair (num 1) (num 1)))) : Few M n := fun f k e => by
  subst eq
  have := h i hi
  rw [Pays, e] at this
  obtain ⟨r, j, le, h⟩ := requests_pay short (ends_then.1 this)
  obtain ⟨r', j', le', h, -⟩ := Ends.some E short _ (ends_then.1 h)
  have := Nat.mul_le_mul_left k dear
  have : k * (T + 1) < (n + 1) * (T + 1) := by rw [Nat.succ_mul n]; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
end
theorem holds_size : ∀ {t : Shape} {w : Val}, t.Holds w → w.size ≤ t.size
  | known _, _, h | .table .., _, ⟨h, _⟩ => by cases h; exact le_rfl
  | node .., num _, h => h.elim
  | cell .., num _, h => le_max_of_le_left (Nat.succ_le_succ h)
  | node .., pair .., h => Nat.succ_le_succ (Nat.add_le_add (holds_size h.1) (holds_size h.2))
  | cell .., pair .., h => le_max_of_le_right (Nat.succ_le_succ (Nat.add_le_add (holds_size h.1) (holds_size h.2)))
theorem passed {E : Library} {c kind : Code} {t : Shape} {v : Val} {u n : ℕ} (h : ∃ w k, t.Holds w ∧ k ≤ w.size + u ∧ run E c v = .ask (.inl w) fun r => .ret (r, k))
    (le : t.size + u ≤ n) (z : ∃ j, run E kind v = pure (num 0, j)) :
    ∃ v w k, k ≤ n ∧ (run E c v = .ask (.inl w) fun r => .ret (r, k)) ∧ ∃ j, run E kind v = pure (num 0, j) :=
  let ⟨w, k, a, b, e⟩ := h; ⟨v, w, k, by have := holds_size a; omega, e, z⟩
theorem seed_fits {i : Instance} (h : (code i).size ≤ 2 ^ 18) : (code i.1).size ≤ 2 ^ 18 :=
  le_trans (show _ ≤ (code i.1).size + (code i.2).size + 1 by omega) h
theorem nilas_toll (g : ℕ) (v : Val) : 61 * g ≤ (Nilas.prices g).library.toll (.inl v) := by
  show _ ≤ g * (v.size / 1088 + 2 ^ 16 / 1088 + 1); rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
theorem range_toll (g : ℕ) (more : Val → ℕ) (v : Val) : 2 * g ≤ (Range.library g more).toll (.inl v) := by
  show _ ≤ g * (v.size / 1088 + 2) + more v; rw [Nat.mul_comm]; exact le_add_right (Nat.mul_le_mul_left g (by omega))
theorem flat (n : ℕ) : Monotone fun _ : ℕ => n := monotone_const
theorem no_fee (T n : ℕ) : T + n * 0 ≤ T := le_rfl
theorem dear {T : ℕ} (a b : ℕ) : T + 1 ≤ a + if num 1 = num 1 then T + 1 else b := by rw [if_pos rfl]; omega
theorem libraries : Libraries := fun g => by
  have base (j u) := Controls.coins (Nilas.prices g) j u
  refine ⟨fun H ζ => ⟨fun j u => ?_, fun x => congrArg (fun y => pure (code (H y))) (decode_faithful x)⟩,
    fun j u => ⟨fun _ => rfl, .inr (base j u).2⟩, fun _ j u => ⟨fun _ => rfl, .inr (base j u).2⟩, fun _ j u => ⟨fun _ => rfl, .inr (base j u).2⟩⟩
  match j with
  | 0 => exact ⟨fun _ => rfl, .inr (base 0 u).2⟩
  | 1 => exact ⟨fun _ => rfl, .inr (base 1 u).2⟩
  | 2 => exact ⟨fun h => absurd (List.mem_singleton_self 2) h, .inl rfl⟩
  | j + 3 => exact ⟨fun _ => rfl, .inl rfl⟩

open Cost.Nilas in
theorem ofNilas : OfNilas := fun P L F g A x i hi s₁ s₂ s₃ h => by
  have c : 2 * (prices g).toll (6 + 2 ^ 10) + 8 * 6 + 2 ^ 16 ≤ 122 * g + 2 ^ 16 + 48 := by simp only [Oracles.toll, prices]; omega
  refine ⟨fun p hp => ⟨tight_of_passed s₁ (h.1 p hp).2.1 hi le_rfl fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩,
    few_of s₁ ((h.1 p hp).1 _ (flat (steps g P.cap L x + 1))) hi rfl (dear _ 0)⟩,
    tight_of_passed s₂ h.2.1.1 (seed_fits hi) le_rfl fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩, fun u hu => ⟨?_, ?_⟩⟩
  · exact calling_of s₃ (h.2.2 u hu).1.1 hi (.point (.h [])) rfl (nilas_toll g) (by omega) fun s h => ⟨⟨_, h.1.1, c, _, rfl⟩, _, _, 20, h.2.2.1 0 0, le_rfl, _, _, rfl⟩
  · exact calling_of s₃ (h.2.2 u hu).2.1 hi (.point (.h [])) rfl (nilas_toll g) (by omega) fun s h => ⟨⟨_, h.1.1, c, _, rfl⟩, _, _, 20, h.2.2.1 0 0, le_rfl, _, _, rfl⟩
theorem other_tag {a b : ℕ} : (if num 0 = num 1 then a else b) = b := if_neg nofun
open Cost.Range in
theorem ofRange : OfRange := fun F S g A x i hi s₁ s₂ h => by
  have c : toll g (4 + 16) + 6 * 4 + 2 ^ 16 + (if num 0 = num 1 then 64 * g else 0) ≤ 2 * g + 2 ^ 16 + 24 := by simp only [toll, other_tag]; omega
  refine ⟨fun p => ⟨tight_of_passed s₁ (h.1 p _ (flat 0)).1 hi (no_fee _ _) fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩,
    few_of s₁ (h.1 p _ (flat (steps F g x + 1))).1 hi rfl (dear (toll g _) (long g _))⟩,
    tight_of_passed s₂ h.2.1.1 (seed_fits hi) le_rfl fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩, fun u => ⟨?_, ?_⟩⟩
  · exact calling_of s₂ (h.2.2 u).1.1 hi (.hash []) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1, c, _, rfl⟩, _, _, 16, h.2.1 0 0, le_rfl, _, _, rfl⟩
  · exact calling_of s₂ (h.2.2 u).2.1 hi (.hash []) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1, c, _, rfl⟩, _, _, 16, h.2.1 0 0, le_rfl, _, _, rfl⟩
open Cost.Range.Seeds in
theorem ofSeeds : OfSeeds := fun F k S g A x i hi s₁ s₂ h => by
  have c : Range.toll g (6 + 16) + 6 * 6 + 2 ^ 16 + 16 + (if num 0 = num 1 then 1482 * g else if num 0 = num 1 then 64 * g else 0) ≤
      2 * g + 2 ^ 16 + 52 := by simp only [Range.toll, other_tag]; omega
  refine ⟨fun p => ⟨tight_of_passed s₁ (h.1 p _ (flat 0)).1 hi (no_fee _ _) fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩,
    few_of s₁ (h.1 p _ (flat (steps F g x + 1))).1 hi rfl (dear (Range.toll g _) (longer g _))⟩,
    tight_of_passed s₂ h.2.1.1 (seed_fits hi) le_rfl fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩, fun u => ⟨?_, ?_⟩⟩
  · exact calling_of s₂ (h.2.2 u).1.1 hi (.base (.hash [])) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1.1, c, _, rfl⟩, _, _, 32, h.2.1 0 0, le_rfl, _, _, rfl⟩
  · exact calling_of s₂ (h.2.2 u).2.1 hi (.base (.hash [])) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1.1, c, _, rfl⟩, _, _, 32, h.2.1 0 0, le_rfl, _, _, rfl⟩
open Cost.Range.Lists in
theorem ofLists : OfLists := fun P S g A x i hi s₁ s₂ h => by
  have c : Range.toll g (4 + 16) + 8 * 4 + (if num 0 = num 0 then 2 ^ 16 + 64 else
      2 ^ 18 + if num 0 = num 2 then 1484 * g else if num 0 = num 1 then 66 * g else 4 * g) ≤ 2 * g + 2 ^ 16 + 96 := by
    simp only [Range.toll, if_true]; omega
  refine ⟨fun p => ⟨tight_of_passed s₁ (h.1 p _ (flat 0)).1 hi (no_fee _ _) fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩,
    few_of s₁ (h.1 p _ (flat (steps P g x + 1))).1 hi rfl (dear (Range.toll g _) (longest g _))⟩,
    tight_of_passed s₂ h.2.1.1 (seed_fits hi) le_rfl fun s h =>
      ⟨passed (h.2.1 (num 1)) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, h.2.2.1 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩, fun u hu => ⟨?_, ?_⟩⟩
  · exact calling_of s₂ (h.2.2 u hu).1.1 hi (.hash []) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1.1, c, _, rfl⟩, _, _, 48, h.2.1 0 0, le_rfl, _, _, rfl⟩
  · exact calling_of s₂ (h.2.2 u hu).2.1 hi (.hash []) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1.1, c, _, rfl⟩, _, _, 48, h.2.1 0 0, le_rfl, _, _, rfl⟩
open Cost.Flurry in
theorem ofFlurry : OfFlurry := fun F w S g t A x i j hi hj s₁ s₂ s₃ h => by
  have c' (v : Val) (e : v = pair (num 0) (num 1)) : 2 * (Range.toll g (v.size + 2 ^ 10) + long g (pair v.fst v)) + 8 * v.size + 2 ^ 16 ≤ 4 * g + 2 ^ 16 + 32 := by
    subst e
    have a : long g (pair (num 0) (pair (num 0) (num 1))) = 0 := if_pos nofun
    have b : (pair (num 0) (num 1)).size = 4 := rfl
    simp only [Range.toll, Val.fst, a, b]; omega
  have dear' (T : ℕ) : T + 1 ≤ (Range.library g (Flurry.beside g fun _ => T + 1)).toll (.inl (pair (num 1) (num 1))) := dear (Range.toll g _) (long g _)
  have c := c' (code (.core (.h []) : Step F)) rfl
  refine ⟨fun p => ⟨tight_of_passed s₁ ((h.1 _ (flat 0)).1 p).1 hi (no_fee _ _) fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1) (pair (num 0) (num 1)) ⟨rfl, rfl⟩) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩,
    few_of s₁ ((h.1 _ (flat (steps F w g t x + 1))).1 p).1 hi rfl (dear' _)⟩,
    fun y => ⟨tight_of_passed s₂ ((h.1 _ (flat 0)).2 y).1 hj (no_fee _ _) fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1) (pair (num 0) (num 1)) ⟨rfl, rfl⟩) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩,
    few_of s₂ ((h.1 _ (flat (steps F w g t x + 1))).2 y).1 hj rfl (dear' _)⟩,
    tight_of_passed s₃ h.2.1.1 (seed_fits hi) le_rfl fun s h =>
      ⟨passed ((h.2 0 (by simp)).1 (num 1) (pair (num 0) (num 1)) ⟨rfl, rfl⟩) (by decide) ⟨_, rfl⟩, free, 0, _, _, _, _, (h.2 0 (by simp)).2 free 0 (bits 1) _ rfl, le_rfl, _, _, rfl⟩, fun u hu => ⟨?_, ?_⟩⟩
  · exact calling_of s₃ (h.2.2 u hu).1.1 hi (.core (.h [])) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1, c, _, rfl⟩, _, _, 32, h.2.2.1 0 0, le_rfl, _, _, rfl⟩
  · exact calling_of s₃ (h.2.2 u hu).2.1 hi (.core (.h [])) rfl (range_toll g _) (by omega) fun s h => ⟨⟨_, h.1, c, _, rfl⟩, _, _, 32, h.2.2.1 0 0, le_rfl, _, _, rfl⟩
theorem wired_kind {L a g M φ t n s tag j u} (h : Wired L a g M φ t n s) (le : n .none ≤ u)
    (e : ∃ p b, lay L a g tag (node t (φ.fill s)) = some ⟨known (num j), p, b⟩) : OnKind M tag j u := fun f f' k e' => by
  obtain ⟨p, b, e⟩ : ∃ p b, lay L a g (.comp (.op .eq) (.pair tag (.num j))) (node t (φ.fill s)) = some ⟨known (num 1), p, b⟩ := by
    obtain ⟨p, b, e⟩ := e
    simp [lay, e, laid, Shape.both, Shape.value, Shape.left, Shape.right, Op.run, Val.fst, Val.snd]
  obtain ⟨-, x, hx, le'⟩ := h
  simp only [e', lay.eq_7, e, Option.bind_eq_bind, Option.bind_some, Option.mem_def] at hx
  obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.1 hx
  cases hx
  have := lay_slow hy; have : p + y.pre + 1 + _ ≤ _ := le' .none; omega
theorem left_pays {κ φ φ' s s' n} (h : (node φ φ').Writes κ s s' n) : ∃ m < n, φ.Writes κ s.fst s'.fst m := let ⟨m, a, b, _⟩ := h; ⟨m, a, b⟩
theorem no_depth : ∀ n, Nilas.depth n .none = 0 | 0 => rfl | _ + 1 => rfl
theorem otherKinds : OtherKinds := fun Q' R' _ _ g E M s C => by
  have w : slot.whole = 2059 := by decide
  have two {φ s n} (h : (node form φ).Writes keyBits (num 0) s n) (d : Differ C (num 0) s.fst.fst) : C.card * 2059 < n := by
    obtain ⟨m, a, h⟩ := left_pays h; obtain ⟨m', a', h⟩ := left_pays h
    have := table_pays h d; rw [w] at this; omega
  refine ⟨fun L P x h => ⟨wired_kind (h.2.2.2.2.1 0 0) ?_ ⟨_, _, rfl⟩, wired_kind (h.2.2.2.2.2.1 0 0) ?_ ⟨_, _, rfl⟩, two h.2.2.2.2.2.2.1⟩,
    fun F x h => ⟨wired_kind (h.2.2.2.1 0) ?_ ⟨_, _, rfl⟩, two h.2.2.2.2.1⟩, fun F k x h => wired_kind (h.1.2.1 0) ?_ ⟨_, _, rfl⟩,
    fun P x h => ⟨wired_kind (h.2.2.2 0) ?_ ⟨_, _, rfl⟩, wired_kind (h.1.2.1 0) ?_ ⟨_, _, rfl⟩⟩,
    fun F x h => ⟨wired_kind (h.2.2.2.2.1 0 (by decide) 0 0) ?_ ⟨_, _, rfl⟩, fun d => ?_⟩⟩
  rotate_right
  · obtain ⟨m, a, h⟩ := left_pays h.2.2.2.2.2.1
    exact (two h d).trans a
  all_goals
    simp only [Nilas.cellUnits, Range.commitUnits, Range.Seeds.drawUnits, Range.Seeds.reach, Range.Seeds.streams, Range.Lists.movedUnits,
        Flurry.commitUnits, Range.blocks, Range.blocks', Need.fst, Need.snd, no_depth, if_true, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reduceDiv,
        Nat.max_self, Nat.max_eq_left (Nat.zero_le 1)]
    omega
end Cost.Budgets
