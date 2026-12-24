import Block.Joined.Statement.Fits
import Block.Joined.Proof.Names.RunCount
/-! # The counts of the values that a block opens -/
noncomputable section
namespace Block.Joined.Names
open Classical Finset MoulinUnaided.Box Block.Joined.Layout
open MoulinTracked.Lines (p18)

/-- 1 if `p` holds, and 0 if not. -/
def mark (p : Prop) : ℕ := if p then 1 else 0
theorem mark_false : mark False = 0 := if_neg id
theorem ncard_sum {α : Type} [Fintype α] (p : α → Prop) : {x | p x}.ncard = ∑ x, mark (p x) := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]; rfl
theorem sum_mark {n : ℕ} {p : Fin n → Prop} (a b : ℕ) (hb : b ≤ n) (h : ∀ i, p i ↔ a ≤ i.val ∧ i.val < b) : ∑ i, mark (p i) = b - a := by
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => mark (a ≤ i ∧ i < b)), ← Nat.card_Ico]
  refine (@card_filter _ _ (fun _ => propDecidable _) _).symm.trans (congrArg card (Finset.ext fun i => ?_))
  simp only [mem_filter, mem_range, mem_Ico]; omega
theorem sum_all {α : Type} [Fintype α] {f : α → ℕ} {c : ℕ} (h : ∀ x, f x = c) : ∑ x, f x = Fintype.card α * c := by
  simp only [h, sum_const, card_univ, smul_eq_mul]

/-! ## Sums by constructor -/
theorem sum_cand (f : Cand → ℕ) : ∑ c, f c = ∑ i, ∑ c, f (.try i c) + ∑ c, f (.key c) := by
  rw [← Equiv.sum_comp (proxy_equiv% Cand)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl
theorem sum_num (f : NumId → ℕ) : ∑ n, f n = ∑ i, ∑ j, f (.U i j) + ∑ c, f (.cand c) := by
  rw [← Equiv.sum_comp (proxy_equiv% NumId)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl
theorem sum_cmp (f : Cmp → ℕ) : ∑ c, f c = ∑ i, ∑ j, f (.th i j) + (∑ c, f (.good c) + ∑ x, ∑ s, f (.cap x s)) := by
  rw [← Equiv.sum_comp (proxy_equiv% Cmp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl
theorem sum_blind (f : Blind → ℕ) : ∑ β, f β = ∑ n, ∑ i, f (.pair n i) + (∑ c, ∑ r, ∑ j, ∑ s, f (.round c r j s) +
    (∑ i, ∑ c, ∑ T, f (.join i c T) + ∑ i, f (.gram i))) := by
  rw [← Equiv.sum_comp (proxy_equiv% Blind)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl
theorem sum_twin (f : Factors → ℕ) : ∑ τ, f τ = ∑ b, ∑ i, f (.gm b i) + ∑ l, f (.line l) := by
  rw [← Equiv.sum_comp (proxy_equiv% Factors)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl
theorem sum_mask (f : Mask → ℕ) : ∑ m, f m = ∑ r, ∑ u, ∑ l, f (.key r u l) + (∑ r, ∑ i, f (.mask r i) + (∑ β, f (.blind β) +
    (∑ τ, f (.left τ) + (∑ τ, f (.right τ) + (∑ v, f (.sg v) + (∑ γ, ∑ σ, ∑ x, f (.copy γ σ x) + ∑ i, f (.tw i))))))) := by
  rw [← Equiv.sum_comp (proxy_equiv% Mask)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl
theorem sum_lab (f : Lab → ℕ) : ∑ x, f x = ∑ m, f (.tie m) + (∑ c, f (.good c) + (∑ x, f (.o x) + (∑ l, f (.Y l) +
    (∑ p, f (.Δ p) + ∑ i, f (.cube i))))) := by
  rw [← Equiv.sum_comp (proxy_equiv% Lab)]
  simp only [Fintype.sum_sum_type]
  rfl
def signEquiv : (Fin (6 * 256) × Fin 20) ⊕ (Σ n : NumId, Fin n.g × Fin 2) ⊕ (Tn × Fin 124) ⊕ p18.Point ⊕ (Fin 2 × p18.Line) ⊕ Coord ≃
    Sign where
  toFun
    | .inl x => .qm x.1 x.2 | .inr (.inl x) => .bit x.1 x.2.1 x.2.2 | .inr (.inr (.inl x)) => .nb x.1 x.2
    | .inr (.inr (.inr (.inl x))) => .pt x | .inr (.inr (.inr (.inr (.inl x)))) => .own x.1 x.2
    | .inr (.inr (.inr (.inr (.inr x)))) => .sg x
  invFun
    | .qm i j => .inl (i, j) | .bit n i a => .inr (.inl ⟨n, i, a⟩) | .nb i j => .inr (.inr (.inl (i, j)))
    | .pt x => .inr (.inr (.inr (.inl x))) | .own e l => .inr (.inr (.inr (.inr (.inl (e, l)))))
    | .sg x => .inr (.inr (.inr (.inr (.inr x))))
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
theorem ncard_sign {p : Sign → Prop} {a b c d e f : ℕ} (h1 : ∑ x : Fin (6 * 256) × Fin 20, mark (p (.qm x.1 x.2)) = a)
    (h2 : ∑ n, ∑ x : Fin n.g × Fin 2, mark (p (.bit n x.1 x.2)) = b) (h3 : ∑ x : Tn × Fin 124, mark (p (.nb x.1 x.2)) = c)
    (h4 : ∑ x, mark (p (.pt x)) = d) (h5 : ∑ x : Fin 2 × p18.Line, mark (p (.own x.1 x.2)) = e) (h6 : ∑ x, mark (p (.sg x)) = f) :
    {s | p s}.ncard = a + (b + (c + (d + (e + f)))) := by
  letI := Fintype.ofEquiv _ signEquiv
  rw [ncard_sum, ← signEquiv.sum_comp, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

/-! ## The counts -/
theorem sum_used (f : NumId → ℕ) (a b : ℕ) (h : ∀ i j, f (.U i j) = a) (h' : ∀ i c, f (.cand (.try i c)) = b)
    (h'' : ∀ c, f (.cand (.key c)) = 0) : ∑ n, f n = 238 * (12 * a + 2 * b) := by
  simp only [sum_num, sum_cand, h, h', h'', sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
theorem sum_one {α : Type} [Fintype α] {p : α → Prop} (h : ∀ x, p x) : ∑ x, mark (p x) = Fintype.card α :=
  (sum_all fun x => if_pos (h x)).trans (mul_one _)
theorem sum_none {α : Type} [Fintype α] {p : α → Prop} (h : ∀ x, ¬ p x) : ∑ x, mark (p x) = 0 := sum_eq_zero fun x _ => if_neg (h x)
theorem card_line : Fintype.card p18.Line = 670400 := Fintype.card_fin _
theorem card_point : Fintype.card p18.Point = 97 * (193 * 193) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
theorem count_signs : {s : Sign | s.Uses .block}.ncard = 5805993 :=
  (ncard_sign (p := Sign.Uses .block) (sum_none fun _ => nofun)
    (sum_used _ 46 44 (fun _ _ => (sum_one fun _ => rfl).trans (by simp [NumId.g])) (fun _ _ => (sum_one fun _ => rfl).trans (by simp [NumId.g]))
      fun _ => sum_none fun _ => nofun) (c := 238 * 124) ((sum_one fun _ => rfl).trans (by simp)) ((sum_one fun _ => rfl).trans card_point)
    (e := 2 * 670400) ((sum_one fun _ => rfl).trans (by rw [Fintype.card_prod, card_line, Fintype.card_fin]))
    ((sum_one fun _ => rfl).trans (Fintype.card_fin _))).trans (by norm_num)
/-- The tie to the mask opens in a block with no void attempt. -/
def Opened (m : Mask) : Prop := m.Uses .block ∧ m.round .block ≠ 0
/-- A sum over the rows of a block. -/
theorem sum_block {f : RowId → ℕ} {a b c d e g : ℕ} (h0 : ∀ r, ¬ r.Uses .block → f r = 0) (h1 : f .tag = a) (h2 : ∀ x, f (.key x) = b)
    (h3 : ∀ i, f (.gate i) = c) (h4 : ∀ i, f (.cell i) = d) (h5 : ∀ i, ∑ x, f (.digit i x) = e) (h6 : ∀ i, ∑ x, f (.cover i x) = g) :
    ∑ r, f r = a + 982 * b + 238 * (c + d + e + g) := by
  have no : ¬ Kind.block.Deals := nofun
  rw [sum_rows, h1, sum_all h2, sum_all h3, sum_all h4, sum_all h5, sum_all h6, sum_all fun x => h0 (.tie x) no,
    sum_all fun x => h0 (.omega x) no, h0 .bits nofun, sum_all fun x => h0 (.tz x) nofun]
  simp only [Fintype.card_fin]; ring
theorem count_keys : ∑ r, ∑ u, ∑ l, mark (Opened (.key r u l)) = 8835 + 238 * 3315 := by
  have e (r : RowId) (h : r.Uses .block) : ∑ u, ∑ l, mark (Opened (.key r u l)) = 3 * ((r.size + 2) / 3 - 1) := by
    rw [← sum_mark (n := r.size) (p := fun u => 3 * u.val < r.size ∧ u.val ≠ 0) 1 _ (by cases r <;> simp [RowId.size]) fun _ => by omega,
      mul_sum]
    refine sum_congr rfl fun u _ => (sum_all fun l => congrArg mark (propext ?_)).trans (by rw [Fintype.card_fin])
    by_cases h' : u.val = 0 <;> simp [Opened, Mask.Uses, Mask.round, Kind.c, h, h']
  refine Eq.trans (sum_block (a := 2943) (b := 6) (c := 3198) (d := 117)
    (fun r h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun o => h o.1.1) (e .tag trivial)
    (fun x => (e (.key x) Kind.noConfusion).trans (by simp [RowId.size])) (fun i => (e (.gate i) rfl).trans (by simp [RowId.size]))
    (fun i => (e (.cell i) rfl).trans (by simp [RowId.size])) (e := 0)
    (fun i => sum_eq_zero fun x _ => (e (.digit i x) rfl).trans (by simp [RowId.size])) (g := 0)
    fun i => sum_eq_zero fun x _ => (e (.cover i x) rfl).trans (by simp [RowId.size])) (by norm_num)
theorem count_rows : ∑ r, ∑ i, mark (Opened (.mask r i)) = 8838 + 238 * (3201 + 120 + 426) := by
  refine Eq.trans (sum_block (fun r h => sum_eq_zero fun _ _ => if_neg fun o => h o.1) (a := 2946) (b := 6) (c := 3201) (d := 120) (e := 0) (g := 426)
    (sum_mark 0 2946 le_rfl fun i => iff_of_true ⟨trivial, by simp [Mask.round, RowId.at]⟩ ⟨Nat.zero_le _, i.2⟩) (fun b => sum_mark 3 9 le_rfl fun i => ?_)
    (fun t => sum_mark 0 3201 le_rfl fun i => iff_of_true ⟨rfl, ?_⟩ ⟨Nat.zero_le _, i.2⟩)
    (fun t => sum_mark 0 120 le_rfl fun i => iff_of_true ⟨rfl, Nat.succ_ne_zero 10⟩ ⟨Nat.zero_le _, i.2⟩)
    (fun _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun o => o.2 rfl)
    fun t => (sum_congr rfl fun g _ => Fin.sum_univ_one _).trans (sum_mark 3 429 le_rfl fun g => ?_)) (by norm_num)
  · simp only [Opened, Mask.Uses, RowId.Uses, Mask.round, RowId.at]; split_ifs <;> simp <;> omega
  · simp only [Mask.round, RowId.at]; split_ifs <;> simp
  · simp only [Opened, Mask.Uses, RowId.Uses, Mask.round, RowId.at]; split_ifs <;> simp <;> omega
set_option maxRecDepth 100000 in
theorem count_joins : ∑ T : Finset (Fin 7), mark (joinOf T).isSome = 117 := by
  have e (T) : (joinOf T).isSome ↔ Joins {5, 6} {3, 4} T ∨ Joins {1, 2} {0} T ∨ Joins {3, 4, 5, 6} {0, 1, 2} T := by
    unfold joinOf; split_ifs <;> simp [*]
  simp only [e, mark, ← card_filter]
  unfold Joins
  convert (by decide +kernel : #{T : Finset (Fin 7) | (T ⊆ {5, 6} ∪ {3, 4} ∧ (T ∩ {5, 6}).Nonempty ∧ (T ∩ {3, 4}).Nonempty) ∨
    (T ⊆ {1, 2} ∪ {0} ∧ (T ∩ {1, 2}).Nonempty ∧ (T ∩ {0}).Nonempty) ∨
    (T ⊆ {3, 4, 5, 6} ∪ {0, 1, 2} ∧ (T ∩ {3, 4, 5, 6}).Nonempty ∧ (T ∩ {0, 1, 2}).Nonempty)} = 117)
theorem count_steps (g : ℕ) : ∑ r : Fin 5, ∑ j : Fin 12, ∑ s : Fin 2, mark (2 * j.val + 1 + s.val < (g + 2 ^ r.val - 1) / 2 ^ r.val) =
    ∑ r : Fin 5, ∑ j : Fin 12, ∑ s : Fin 2, if 2 * j.val + 1 + s.val < (g + 2 ^ r.val - 1) / 2 ^ r.val then 1 else 0 :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold mark; congr
/-- A sum over the square masks of a block. -/
theorem sum_squares {p : Blind → Prop} {a b c d : ℕ} (h1 : ∑ n, ∑ i, mark (p (.pair n i)) = a)
    (h2 : ∀ i x, ∑ r, ∑ j, ∑ s, mark (p (.round (.th i x) r j s)) = b) (h3 : ∀ i x, ∑ r, ∑ j, ∑ s, mark (p (.round (.good (.try i x)) r j s)) = c)
    (h4 : ∀ i x, ∑ T, mark (p (.join i x T)) = d) (h5 : ∀ x r j s, ¬ p (.round (.good (.key x)) r j s))
    (h6 : ∀ x y r j s, ¬ p (.round (.cap x y) r j s)) (h7 : ∀ i, ¬ p (.gram i)) : ∑ β, mark (p β) = a + 238 * (13 * b + 2 * c + 2 * d) := by
  rw [sum_blind, h1, sum_cmp, sum_cand]
  simp only [h2, h3, h4, h5, h6, h7, mark_false, sum_const, card_univ, smul_eq_mul, Fintype.card_fin]; ring
theorem count_blinds : ∑ β, mark (Opened (.blind β)) = 238 * (320 + 611 + 234) := by
  have r (c : Cmp) (r : Fin 5) : c.at.1 + r ≠ 0 := by rcases c with _ | (_ | _) | _ <;> simp [Cmp.at]
  have j (i c T) : (Mask.blind (.join i c T)).round .block ≠ 0 := by simp only [Mask.round]; split_ifs <;> simp
  have a : ∑ r : Fin 5, ∑ j : Fin 12, ∑ s : Fin 2, mark (2 * j.val + 1 + s.val < (23 + 2 ^ r.val - 1) / 2 ^ r.val) = 41 :=
    (count_steps 23).trans (by decide +kernel)
  have b : ∑ r : Fin 5, ∑ j : Fin 12, ∑ s : Fin 2, mark (2 * j.val + 1 + s.val < (22 + 2 ^ r.val - 1) / 2 ^ r.val) = 39 :=
    (count_steps 22).trans (by decide +kernel)
  exact (sum_squares (p := fun β => Opened (.blind β))
    (sum_used _ 23 22 (fun _ _ => (sum_one fun _ => ⟨rfl, Nat.succ_ne_zero 3⟩).trans (Fintype.card_fin _))
      (fun _ _ => (sum_one fun _ => ⟨rfl, Nat.succ_ne_zero 3⟩).trans (Fintype.card_fin _)) fun _ => sum_none fun _ o => nomatch o.1)
    (fun i x => (sum_congr rfl fun y _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg mark (propext
      ((and_iff_left (r (.th i x) y)).trans (and_iff_right rfl)))).trans a)
    (fun i x => (sum_congr rfl fun y _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg mark (propext
      ((and_iff_left (r (.good (.try i x)) y)).trans (and_iff_right rfl)))).trans b)
    (fun i x => (sum_congr rfl fun T _ => congrArg mark (propext ((and_iff_left (j i x T)).trans (and_iff_right rfl)))).trans count_joins)
    (fun _ _ _ _ o => nomatch o.1.1) (fun _ _ _ _ _ o => nomatch o.1.1) fun _ o => nomatch o.1).trans (by norm_num)
/-- A sum over the masks of a block. -/
theorem sum_new {p : Mask → Prop} {a b c d e f g : ℕ} (h1 : ∑ r, ∑ u, ∑ l, mark (p (.key r u l)) = a) (h2 : ∑ r, ∑ i, mark (p (.mask r i)) = b)
    (h3 : ∑ β, mark (p (.blind β)) = c) (h4 : ∀ b i, ¬ p (.left (.gm b i)) ∧ ¬ p (.right (.gm b i))) (h5 : ∀ l, mark (p (.left (.line l))) = d)
    (h6 : ∀ l, mark (p (.right (.line l))) = e) (h7 : ∀ v, mark (p (.sg v)) = f) (h8 : ∀ γ σ x, mark (p (.copy γ σ x)) = g)
    (h9 : ∀ i, ¬ p (.tw i)) : ∑ m, mark (p m) = a + b + c + 670400 * (d + e) + 670208 * f + 135168 * g := by
  rw [sum_mask, h1, h2, h3, sum_twin, sum_twin, sum_all fun b => sum_none fun i => (h4 b i).1, sum_all fun b => sum_none fun i => (h4 b i).2,
    sum_all h5, sum_all h6, sum_all h7, sum_all fun γ => sum_all fun σ => sum_all (h8 γ σ), sum_none h9, card_line]
  simp only [Fintype.card_fin]; ring
theorem counts : Counts := by
  refine ⟨count_signs, fun V hk => ?_⟩
  have no {k : Kind} (h : V.k = k) (h' : k ≠ .block) : False := h' (h.symm.trans hk)
  have left (l) : V.Shows (.tie (.left (.line l))) := ⟨hk, Nat.succ_ne_zero 3, by rintro _ _ (⟨⟨⟩, -⟩ | ⟨_, ⟨⟩⟩)⟩
  have right (l) : V.Shows (.tie (.right (.line l))) := ⟨hk, Nat.succ_ne_zero 3, by rintro _ _ (⟨⟨⟩, -⟩ | ⟨_, ⟨⟩⟩)⟩
  have sg (v) : V.Shows (.tie (.sg v)) := ⟨hk, Nat.succ_ne_zero 4, by rintro _ _ (⟨⟨⟩, -⟩ | ⟨_, ⟨⟩⟩)⟩
  have copy (γ σ x) : V.Shows (.tie (.copy γ σ x)) := ⟨hk, Nat.succ_ne_zero 3, by rintro _ _ (⟨⟨⟩, -⟩ | ⟨_, ⟨⟩⟩)⟩
  have gm (b i) : ¬ V.Shows (.tie (.left (.gm b i))) ∧ ¬ V.Shows (.tie (.right (.gm b i))) :=
    ⟨fun h => no h.1 nofun, fun h => no h.1 nofun⟩
  have three {p : Mask → Prop} {d e f g : ℕ} (h1 : ∀ r u l, ¬ p (.key r u l)) (h2 : ∀ r i, ¬ p (.mask r i)) (h3 : ∀ β, ¬ p (.blind β)) :=
    sum_new (p := p) (d := d) (e := e) (f := f) (g := g) (sum_eq_zero fun r _ => sum_eq_zero fun u _ => sum_none (h1 r u))
      (sum_eq_zero fun r _ => sum_none (h2 r)) (sum_none h3)
  refine ⟨?_, ?_, ?_, fun ht => ?_⟩
  · exact (ncard_sum _).trans ((three nofun nofun nofun (fun _ _ => ⟨nofun, nofun⟩) (fun _ => if_neg nofun) (fun _ => if_neg nofun)
      (fun _ => if_neg nofun) (fun γ σ x => if_pos ⟨rfl, copy γ σ x, rfl⟩) nofun).trans (by norm_num))
  · exact (ncard_sum _).trans ((three nofun nofun nofun (fun b i => ⟨fun h => (gm b i).1 h.2.1, fun h => (gm b i).2 h.2.1⟩)
      (fun l => if_pos ⟨rfl, left l, rfl⟩) (fun l => if_pos ⟨rfl, right l, rfl⟩) (fun _ => if_neg nofun) (fun _ _ _ => if_neg nofun)
      nofun).trans (by norm_num))
  · exact (ncard_sum _).trans ((three nofun nofun nofun (fun _ _ => ⟨nofun, nofun⟩) (fun _ => if_neg nofun) (fun _ => if_neg nofun)
      (fun v => if_pos ⟨rfl, sg v, rfl⟩) (fun _ _ _ => if_neg nofun) nofun).trans (by norm_num))
  have e (m) : V.Shows (.tie m) ↔ Opened m := by
    rw [View.Shows, hk]; exact and_congr_right' (and_iff_left fun t _ _ => ht t)
  rw [ncard_sum, sum_lab, sum_new (p := fun m => V.Shows (.tie m)) (by simpa only [e] using count_keys) (by simpa only [e] using count_rows)
    (by simpa only [e] using count_blinds) gm (fun l => if_pos (left l)) (fun l => if_pos (right l)) (fun v => if_pos (sg v))
    (fun γ σ x => if_pos (copy γ σ x)) fun i h => no h.1 nofun, sum_cand, sum_all fun i => sum_one (p := fun c => V.Shows (.good (.try i c))) fun _ => hk,
    sum_none (p := fun c => V.Shows (.good (.key c))) fun _ h => no h nofun, sum_none (p := fun x => V.Shows (.o x)) fun _ h => no h nofun,
    sum_none (p := fun l => V.Shows (.Y l)) fun _ h => h.elim (no · nofun) (no · nofun),
    sum_none (p := fun x => V.Shows (.Δ x)) fun _ h => no h nofun, sum_none (p := fun x => V.Shows (.cube x)) fun _ h => no h nofun,
    Fintype.card_fin, Fintype.card_fin]
end Block.Joined.Names
