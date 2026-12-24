import Seed.Proof.SessionDigestsSame
import Seed.Proof.CapsulesTree
import Seed.Proof.UniqueHit
/-! # The event Collide -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
  [Fintype Col] [Fintype Dg] [Nonempty Dg] {c : Code w Dg} {h : In w Dg → Dg} {st : Dict w Dg} {rule : w.Rule}
  {real : Bool} {N B : ℕ} {ε η : ℝ} {x : Call w Dg} {ω : w.Draws Y × Spare w Dg Y} {xs : List (Call w Dg)}

instance : Finite (Spare w Dg Y) := .of_injective (β := Draws w Dg Y)
  (fun e => ⟨e.hash, 0, 0, e.key, e.pad, e.stream, e.weigh, e.seed, fun _ _ => choice ‹_›, 0⟩)
  fun a b h => by cases a; cases b; simp_all
instance : Fintype (Spare w Dg Y) := .ofFinite _
instance : Nonempty (Spare w Dg Y) := ⟨⟨fun _ => choice ‹_›, fun _ _ _ _ _ => choice ‹_›, fun _ _ _ _ _ => 0, 0,
  fun _ _ _ => choice ‹_›, fun _ _ _ => choice ‹_›⟩⟩

/-- On a path of a program with at most n marked calls there are at most n marked calls. -/
theorem prob_calls {Ω Q : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (rep : Tree.Rep Ω Q R) {𝒜 : Prog Q R α}
    {o : Q → Bool} {n : ℕ} (hn : 𝒜.Calls o n) (E : α → Ω → List Q → Prop) :
    Tree.prob rep 𝒜 E ≤ Tree.prob rep 𝒜 fun a ω xs => E a ω xs ∧ xs.countP o ≤ n := by
  have key : ∀ ω (𝒜 : Prog Q R α) (m : ℕ) (xs : List Q), 𝒜.Calls o m → xs.countP o + m ≤ n →
      Tree.val (rep ω) (fun a xs => if E a ω xs then 1 else 0) 𝒜 xs ≤
        Tree.val (rep ω) (fun a xs => if E a ω xs ∧ xs.countP o ≤ n then 1 else 0) 𝒜 xs := fun ω 𝒜 => by
    induction 𝒜 with
    | ret a => intro m xs _ b; simp [Tree.val, show xs.countP o ≤ n by omega]
    | draw q k ih => exact fun m xs a b => ENNReal.tsum_le_tsum fun t => by gcongr; exact ih t m xs (a t) b
    | ask x k ih =>
      refine fun m xs a b => ih _ _ _ (a.2 _) ?_
      have := a.1
      rw [List.countP_cons]
      cases hx : o x <;> simp [hx] at this ⊢ <;> omega
  exact ENNReal.div_le_div_right (sum_le_sum fun ω _ => (key ω 𝒜 n [] hn (by simp)).trans_eq (by congr!)) _

theorem setH_get {a g} : (setH ω a g).2.hash a = g := by simp [setH]
theorem setH_back {a g} : setH (setH ω a g) a (ω.2.hash a) = ω := by
  simp only [setH, Function.update_idem, Function.update_eq_self]
/-- A new input meets one of W digests with chance W / |Dg| at most. -/
theorem fresh_set (D : Finset (w.Draws Y × Spare w Dg Y)) (old all : w.Draws Y × Spare w Dg Y → Finset (In w Dg))
    (out : w.Draws Y × Spare w Dg Y → Finset Dg) (m W : ℕ) (hm : ∀ ω ∈ D, #(all ω \ old ω) ≤ m)
    (hD : ∀ ω ∈ D, ∀ a ∉ old ω, ∀ g, setH ω a g ∈ D ∧ old (setH ω a g) = old ω ∧ all (setH ω a g) = all ω ∧
      out (setH ω a g) = out ω) :
    #{ω ∈ D | #(out ω) + #(all ω) ≤ W ∧ ∃ a ∈ all ω \ old ω, ω.2.hash a ∈ out ω ∪ ((all ω).erase a).image ω.2.hash} *
      Fintype.card Dg ≤ m * (W * #D) := by
  let el (n : ℕ) (ω : w.Draws Y × Spare w Dg Y) : In w Dg := (all ω \ old ω).toList.getD n (.part none)
  let E (n : ℕ) := D.filter fun ω => #(out ω) + #(all ω) ≤ W ∧ n < #(all ω \ old ω)
  let T (n : ℕ) (ω : w.Draws Y × Spare w Dg Y) := out ω ∪ ((all ω).erase (el n ω)).image ω.2.hash
  have mem : ∀ n, ∀ ω ∈ E n, el n ω ∉ old ω := fun n ω hω => by
    have : n < (all ω \ old ω).toList.length := by rw [length_toList]; exact (mem_filter.1 hω).2.2
    rw [show el n ω = _ from List.getD_eq_getElem _ _ this]
    exact (mem_sdiff.1 (mem_toList.1 (List.getElem_mem this))).2
  have keep : ∀ n, ∀ ω ∈ E n, ∀ g, el n (setH ω (el n ω) g) = el n ω := fun n ω hω g => by
    obtain ⟨-, a, b, -⟩ := hD ω (mem_filter.1 hω).1 _ (mem n ω hω) g
    simp only [el, a, b]
  have one : ∀ n, #{ω ∈ E n | ω.2.hash (el n ω) ∈ T n ω} * Fintype.card Dg ≤ W * #D := fun n => by
    refine (Tree.card_meets_on (fun ω => ω.2.hash (el n ω)) (fun ω g => setH ω (el n ω) g) (E n)
      (fun ω hω g => by rw [keep n ω hω, setH_get]) (fun ω hω g => by rw [keep n ω hω, setH_back]) (fun ω hω g => ?_)
      (T n) (fun ω hω g => ?_) (fun _ => W) fun ω hω => ?_).trans ?_
    · obtain ⟨a, b, d, e⟩ := hD ω (mem_filter.1 hω).1 _ (mem n ω hω) g
      exact mem_filter.2 ⟨a, by rw [b, d, e]; exact (mem_filter.1 hω).2⟩
    · obtain ⟨-, -, d, e⟩ := hD ω (mem_filter.1 hω).1 _ (mem n ω hω) g
      simp only [T, keep n ω hω, d, e]
      exact congrArg _ (image_congr fun t ht => setH_same (notMem_erase _ _) t ht)
    · exact (card_union_le _ _).trans ((add_le_add le_rfl (card_image_le.trans card_erase_le)).trans
        (mem_filter.1 hω).2.1)
    · rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card (t := (range m).biUnion fun n =>
    {ω ∈ E n | ω.2.hash (el n ω) ∈ T n ω}) fun ω hω => ?_).trans card_biUnion_le)) ?_
  · obtain ⟨h1, h2, a, h3, h4⟩ := mem_filter.1 hω
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem (mem_toList.2 h3)
    have e' : el n ω = a := (List.getD_eq_getElem _ _ hn).trans e
    rw [length_toList] at hn
    exact mem_biUnion.2 ⟨n, mem_range.2 (hn.trans_le (hm ω h1)),
      mem_filter.2 ⟨mem_filter.2 ⟨h1, h2, hn⟩, by simp only [T, e']; exact h4⟩⟩
  · rw [sum_mul]
    exact (sum_le_card_nsmul _ _ _ fun n _ => one n).trans (by simp)

/-! ## Counts -/
def IsRound : Call w Dg → Bool := (· matches .round ..)
/-- The most inputs in one layer of a round. -/
def width (N : ℕ) : ℕ → ℕ | 0 => N * N + 4 * N + 1 | 1 => N + 1 | 3 => N | _ => 1
theorem card_bi {β γ : Type} {T : Finset β} {f : β → Finset γ} {a b : ℕ} (h1 : #T ≤ a) (h2 : ∀ t, #(f t) ≤ b) :
    #(T.biUnion f) ≤ a * b := (card_biUnion_le_card_mul _ _ _ fun t _ => h2 t).trans (Nat.mul_le_mul_right _ h1)
theorem card_opt {β : Type} (o : Option β) : #o.toFinset ≤ 1 := by cases o <;> simp
theorem card_layer (hN : ∀ s, #(p.committee s) ≤ N) (o : Option (Post p w.τ)) (n : ℕ) :
    #(layer c h st x o n) ≤ if IsRound x then width N n else if n = 0 then 1 else 0 := by
  cases x with
  | round π u =>
    change _ ≤ width N n
    rcases n with _ | _ | n
    · refine (card_union_le _ _).trans ((add_le_add (card_bi (b := 2 + 2) (hN _) fun j => (card_union_le _ _).trans
        (add_le_add ?_ ?_)) (?_ : _ ≤ N * (N * 1) + 1)).trans (by simp only [width, mul_one]; omega))
      · cases u j <;> simp
      · cases o <;> simp
      · cases runAfter (st.R π) o with
        | none => simp
        | some r =>
          refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_bi (hN _) fun i => ?_))
          split
          · exact card_bi (hN _) fun j => card_opt _
          · simp
    · refine (card_union_le _ _).trans (add_le_add ?_ (by split <;> simp))
      cases runAfter (st.R π) o with
      | none => simp
      | some r => exact (card_bi (b := 1) (hN _) fun i => by split <;> simp).trans (by simp)
    · change #(ctxIn c h n o) ≤ _
      unfold ctxIn
      split
      · simp [width]
      · simp [width]
      · exact (card_bi (hN _) fun j => card_opt _).trans (by simp [width])
      · simp [width]
      · simp
  | _ => rcases n with _ | n <;> simp [layer, low, IsRound]
theorem card_named (hN : ∀ s, #(p.committee s) ≤ N) : #(named h st x) ≤ if IsRound x then N * N else N + 1 := by
  have one : ∀ (δ : Dg) (f : F → Dg), #(insert δ (((upRun h st.L δ).map fun r => (p.committee r.1).image f).getD ∅)) ≤
      N + 1 := fun δ f => (card_insert_le _ _).trans (Nat.succ_le_succ (by
    cases upRun h st.L δ with
    | none => simp
    | some r => exact card_image_le.trans (hN _)))
  cases x with
  | hash a =>
    cases a with
    | id => exact one _ _
    | _ => simp [named]
  | hashWeigh => exact one _ _
  | round π u =>
    refine card_bi (hN _) fun j => ?_
    rcases u j with _ | ⟨b, a⟩
    · simp
    cases b with
    | deal => exact card_image_le.trans (hN _)
    | state => exact (card_bi (hN _) fun i => card_opt _).trans (by simp)
    | spread y =>
      cases y with
      | none => simp [names]
      | some y => exact card_image_le.trans (hN _)
    | _ => simp [names]
  | _ => simp [named, IsRound]
theorem size_le (hN : ∀ s, #(p.committee s) ≤ N) : #(hafter c rule ω xs).2.J + #(hafter c rule ω xs).2.L ≤
    (N + 2) * xs.countP (fun _ => true) + 9 * (N + 1) ^ 2 * xs.countP IsRound + 2 := by
  induction xs with
  | nil => simp [hafter]
  | cons x xs ih =>
    rw [hafter_cons, hstep]
    generalize hafter c rule ω xs = a at ih
    have h1 := card_named (h := ω.2.hash) (st := a.2) (x := x) hN
    have h2 : #(note c ω.2.hash a.2 x (postOf c ω.2.hash a.2 ω.1 a.1 x)).L ≤ #a.2.L + _ := (card_union_le _ _).trans
      (add_le_add le_rfl (card_biUnion_le.trans (sum_le_sum fun n _ => card_layer hN _ n)))
    have h3 : #(note c ω.2.hash a.2 x (postOf c ω.2.hash a.2 ω.1 a.1 x)).J ≤ #a.2.J + #(named ω.2.hash a.2 x) :=
      (card_union_le _ _).trans (add_le_add le_rfl (card_filter_le _ _))
    simp only [List.countP_cons, if_true]
    generalize List.countP (fun _ => true) xs = q at *
    cases hx : IsRound x <;> simp [hx, sum_range_succ, width] at h1 h2 ⊢ <;> nlinarith

/-! ## The first collision -/
def under (c : Code w Dg) (rule : w.Rule) (xs : List (Call w Dg)) (x : Call w Dg) (n : ℕ)
    (ω : w.Draws Y × Spare w Dg Y) : Finset (In w Dg) := below c ω.2.hash (hafter c rule ω xs).2 x
  (postOf c ω.2.hash (hafter c rule ω xs).2 ω.1 (hafter c rule ω xs).1 x) n
def barred (c : Code w Dg) (rule : w.Rule) (xs : List (Call w Dg)) (x : Call w Dg) (ω : w.Draws Y × Spare w Dg Y) :
    Finset Dg := (note c ω.2.hash (hafter c rule ω xs).2 x none).J
/-- In layer n of the call x a new input meets a digest, and at most W digests are there to meet. -/
def Meets (c : Code w Dg) (rule : w.Rule) (W n : ℕ) (ω : w.Draws Y × Spare w Dg Y) (xs : List (Call w Dg))
    (x : Call w Dg) : Prop := #(barred c rule xs x ω) + #(under c rule xs x (n + 1) ω) ≤ W ∧
  ∃ t ∈ under c rule xs x (n + 1) ω \ under c rule xs x n ω,
    ω.2.hash t ∈ barred c rule xs x ω ∪ ((under c rule xs x (n + 1) ω).erase t).image ω.2.hash
theorem clear_step {L L' : Finset (In w Dg)} {J : Finset Dg} (a : Clear h L J) (b : ¬ Clear h L' J) :
    ∃ t ∈ L' \ L, h t ∈ J ∪ (L'.erase t).image h := by
  by_contra hn
  refine b ⟨fun t ht t' ht' e => by_contra fun ne => ?_, fun t ht e => ?_⟩
  · by_cases h1 : t ∈ L
    · by_cases h2 : t' ∈ L
      · exact ne (a.1 h1 h2 e)
      · exact hn ⟨t', mem_sdiff.2 ⟨ht', h2⟩, mem_union_right _ (mem_image.2 ⟨t, mem_erase.2 ⟨ne, ht⟩, e⟩)⟩
    · exact hn ⟨t, mem_sdiff.2 ⟨ht, h1⟩, mem_union_right _ (mem_image.2 ⟨t', mem_erase.2 ⟨Ne.symm ne, ht'⟩, e.symm⟩)⟩
  · by_cases h1 : t ∈ L
    · exact a.2 t h1 e
    · exact hn ⟨t, mem_sdiff.2 ⟨ht, h1⟩, mem_union_left _ e⟩
theorem first_meet {W : ℕ} (hW : #(hafter c rule ω xs).2.J + #(hafter c rule ω xs).2.L ≤ W) (hf : ¬ Fine c rule ω xs) :
    ω.2.hash (.part none) = ω.2.hash (.slice none) ∨ ∃ x ys, x :: ys <:+ xs ∧ ∃ n < 5, Meets c rule W n ω ys x := by
  induction xs with
  | nil =>
    refine .inl (by_contra fun ne => hf ⟨fun t ht t' ht' e => ?_, fun _ _ => notMem_empty _⟩)
    simp only [hafter, List.foldr, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> first | rfl | exact absurd e ne | exact absurd e.symm ne
  | cons x xs ih =>
    have m1 := dict_mono (c := c) (rule := rule) (ω := ω) (List.suffix_cons x xs)
    by_cases hx : Fine c rule ω xs
    swap
    · exact (ih ((add_le_add (card_le_card m1.2) (card_le_card m1.1)).trans hW) hx).imp_right fun ⟨y, ys, a, b⟩ =>
        ⟨y, ys, a.trans (List.suffix_cons _ _), b⟩
    refine .inr ⟨x, xs, List.suffix_rfl, ?_⟩
    unfold Fine Meets under barred at *
    rw [hafter_cons, hstep] at hf hW
    generalize hafter c rule ω xs = a at *
    by_contra hn
    have : ∀ n ≤ 5, Clear ω.2.hash (below c ω.2.hash a.2 x (postOf c ω.2.hash a.2 ω.1 a.1 x) n)
        (note c ω.2.hash a.2 x (postOf c ω.2.hash a.2 ω.1 a.1 x)).J := fun n hn' => by
      induction n with
      | zero =>
        rw [below, range_zero, biUnion_empty, union_empty]
        exact ⟨hx.1, fun t ht e => (mem_union.1 e).elim (hx.2 t ht) fun e => (mem_filter.1 e).2 ⟨t, ht, rfl⟩⟩
      | succ n ih =>
        exact by_contra fun b => hn ⟨n, hn', (add_le_add le_rfl (card_le_card (below_mono hn'))).trans hW,
          clear_step (ih (Nat.le_of_succ_le hn')) b⟩
    exact hf (this 5 le_rfl)
attribute [local irreducible] hafter
theorem meets_le (hw : w.Ok N B ε η) (W n : ℕ) (D : Finset (w.Draws Y × Spare w Dg Y))
    (hD : Tree.Whole (hrep c rule real) xs D) : #{ω ∈ D | Meets c rule W n ω xs x} * Fintype.card Dg ≤
      (if IsRound x then width N n else if n = 0 then 1 else 0) * (W * #D) := by
  refine le_trans (le_of_eq (by unfold Meets; congr!)) (fresh_set D (under c rule xs x n) (under c rule xs x (n + 1))
    (barred c rule xs x) _ W (fun ω _ => le_trans (card_le_card fun t ht => ?_)
    (card_layer (c := c) (h := ω.2.hash) (st := (hafter c rule ω xs).2) (fun s => (hw.setup.2.1 s).2.1)
      (postOf c ω.2.hash (hafter c rule ω xs).2 ω.1 (hafter c rule ω xs).1 x) n)) fun ω hω a ha g => ?_)
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
    rw [under, below, range_add_one, biUnion_insert, union_comm (layer ..), ← union_assoc] at h1
    exact (mem_union.1 h1).resolve_left h2
  · have h0 : a ∉ (hafter c rule ω xs).2.L := fun b => ha (le_below b)
    have a0 := setH_same (ω := ω) (g := g) h0
    have ht := tame_after (c := c) (rule := rule) (ω := ω) (xs := xs) hw
    have hi := inv_hafter (c := c) (rule := rule) (ω := ω) (xs := x :: xs) hw
    rw [hafter_cons] at hi
    have up := below_same (lite_at hw) ht rfl hi n (setH_same (ω := ω) (g := g) ha)
    refine ⟨hD ω hω _ fun y ys hy => rep_setH hw h0 hy, ?_, ?_, ?_⟩ <;>
      simp only [under, barred, after_setH hw h0, show (setH ω a g).1 = ω.1 from rfl, postOf_same a0 ht.base]
    · rcases n with _ | n
      · rfl
      · exact below_same (lite_at hw) ht rfl hi n fun t b => setH_same ha t (below_mono (Nat.le_succ n) b)
    · exact up
    · simp only [note, named_same a0]
      congr 1
      exact filter_congr fun δ _ => not_congr (exists_congr fun t => and_congr_right fun b => by rw [a0 t b])
theorem div_card {a b : ℕ} (e : a * Fintype.card Dg ≤ b) : (a : ℝ≥0∞) ≤ b / Fintype.card Dg :=
  (ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (.inl (ENNReal.natCast_ne_top _))).2
    (by exact_mod_cast e)
theorem hits_kind (hw : w.Ok N B ε η) (𝒜 : Prog (Call w Dg) (Call.Reply Y) α) (W M : ℕ) (b : Bool)
    (hM : ∑ n ∈ range 5, (if b then width N n else if n = 0 then 1 else 0) ≤ M) (o : Call w Dg → Bool)
    (ho : ∀ x, IsRound x = b → o x) (q : ℕ) (hq : 𝒜.Calls o q) :
    Tree.prob (hrep c rule real) 𝒜 (fun _ ω xs => ∃ x ys, x :: ys <:+ xs ∧ IsRound x = b ∧
      ∃ n < 5, Meets c rule W n ω ys x) ≤ q * ((M * W : ℕ) / Fintype.card Dg) := by
  refine (Tree.hits_pot (hrep c rule real) _ (fun _ _ => 0) o _ 0 (fun _ => le_rfl) (fun xs x D hD => ?_) 𝒜 q
        hq).trans_eq
    (zero_add _)
  by_cases hb : IsRound x = b
  swap
  · simp [hb]
  simp only [sum_const_zero, add_zero, zero_add, ho x hb, Bool.toNat_true, Nat.cast_one, one_mul]
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← Nat.cast_mul, ← ENNReal.div_eq_inv_mul]
  refine div_card (le_trans (Nat.mul_le_mul_right _ ((card_le_card (t := (range 5).biUnion fun n =>
    {ω ∈ D | Meets c rule W n ω xs x}) fun ω hω => ?_).trans card_biUnion_le)) ?_)
  · obtain ⟨h1, -, n, h2, h3⟩ := Uq.mem_filter'.1 hω
    exact mem_biUnion.2 ⟨n, mem_range.2 h2, mem_filter.2 ⟨h1, h3⟩⟩
  · rw [sum_mul, mul_assoc]
    refine (sum_le_sum fun n _ => meets_le hw W n D hD).trans ?_
    rw [← sum_mul, hb]
    exact Nat.mul_le_mul_right _ hM
theorem collide_le (hw : w.Ok N B ε η) (𝒜 : Prog (Call w Dg) (Call.Reply Y) α) (q r : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hr : 𝒜.Calls IsRound r) :
    (Tree.prob (hrep c rule real) 𝒜 fun _ ω xs => ¬ Fine c rule ω xs).toReal ≤ collide Dg N q r := by
  set W := (N + 2) * q + 9 * (N + 1) ^ 2 * r + 2 with hW
  have h0 : Tree.prob (hrep c rule real) 𝒜 (fun _ ω _ => ω.2.hash (.part none) = ω.2.hash (.slice none)) ≤
      (1 : ℕ) / Fintype.card Dg := by
    rw [Tree.prob_draws]
    refine ENNReal.div_le_of_le_mul ?_
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ← Nat.cast_mul, ← ENNReal.div_eq_inv_mul]
    refine div_card (le_trans (le_of_eq (by simp only [mem_singleton])) ((Tree.card_meets_on (fun ω : w.Draws Y ×
          Spare w Dg Y =>
      ω.2.hash (.part none)) (fun ω g => setH ω (.part none) g) univ (fun _ _ _ => setH_get) (fun _ _ _ => setH_back)
      (fun _ _ _ => mem_univ _) (fun ω => {ω.2.hash (.slice none)})
      (fun ω _ g => congrArg singleton (by simp [setH])) (fun _ => 1)
      fun _ _ => (card_singleton _).le).trans (by simp)))
  have h1 := hits_kind (c := c) (rule := rule) (real := real) hw 𝒜 W (9 * (N + 1) ^ 2) true
    (by simp [sum_range_succ, width]; nlinarith) IsRound (fun _ a => a) r hr
  have h2 := hits_kind (c := c) (rule := rule) (real := real) hw 𝒜 W 1 false (by simp) _ (fun _ _ => rfl) q hq
  have h3 := (prob_calls (hrep c rule real) hq fun _ ω xs => ¬ Fine c rule ω xs).trans (prob_calls _ hr _)
  refine (ENNReal.toReal_mono ?_ (h3.trans ((Tree.prob_mono _ _ fun _ ω xs a => ?_).trans ((Tree.prob_or_le _ _ _
        _).trans
    (add_le_add h0 ((Tree.prob_or_le _ _ _ _).trans (add_le_add h1 h2))))))).trans ?_
  · have : (Fintype.card Dg : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    finiteness
  · refine (first_meet (W := W) ((size_le fun s => (hw.setup.2.1 s).2.1).trans (add_le_add (add_le_add
      (Nat.mul_le_mul_left _ a.1.2) (Nat.mul_le_mul_left _ a.2)) le_rfl))
      a.1.1).imp_right fun ⟨x, ys, b, d⟩ => ?_
    cases hx : IsRound x
    · exact .inr ⟨x, ys, b, hx, d⟩
    · exact .inl ⟨x, ys, b, hx, d⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← ENNReal.add_div, ← ENNReal.add_div, ← Nat.cast_mul, ← Nat.cast_mul,
      ← Nat.cast_add, ← Nat.cast_add, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, collide]
    gcongr
    have : 1 + (r * (9 * (N + 1) ^ 2 * W) + q * (1 * W)) ≤ W ^ 2 := by
      have : W ^ 2 = ((N + 2) * q + 9 * (N + 1) ^ 2 * r + 2) * W := by rw [sq]
      nlinarith [Nat.zero_le (N * q * W), Nat.zero_le (q * W), show 2 ≤ W by omega]
    exact_mod_cast this
end Seed.Session.Real
