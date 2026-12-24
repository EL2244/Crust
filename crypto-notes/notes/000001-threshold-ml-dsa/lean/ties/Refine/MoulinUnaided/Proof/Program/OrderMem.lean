import Refine.MoulinUnaided.Proof.Program.OrderRise
/-! # The labels that each list of a round holds -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Ord
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Box _root_.MoulinUnaided.Proof.Placing
variable {k : Kind} {x : Lab}

theorem mem_ties {n m} : x ∈ ties n m ↔ ∃ i < n, x = .tie (m i) := by simp [ties, eq_comm]
theorem mem_each {n f} : x ∈ each n f ↔ ∃ a < n, x ∈ f a := by simp [each]
/-- A list over the attempts of a batch is a list over the tries that it has. -/
theorem mem_tries {nb : ℕ} (hnb : nb ≤ 8) {f : Tn → List Lab} {g : ℕ → List Lab} (e : ∀ a, g a = f (tn a)) :
    x ∈ each (4 * nb) g ↔ ∃ t, (Kind.batch nb).Block t.1 ∧ x ∈ f t := by
  rw [mem_each]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨tn a, tn_block hnb ha, e a ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨Tn.no t, tn_lt ht, by rw [e, tn_of]; exact h⟩⟩
theorem mem_blocks {nb : ℕ} (hnb : nb ≤ 8) {f : Fin 8 → List Lab} :
    x ∈ each nb (fun b => f (.ofNat _ b)) ↔ ∃ b, (Kind.batch nb).Block b ∧ x ∈ f b := by
  rw [mem_each]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨_, ⟨nb, rfl, by simp only [Fin.val_ofNat]; omega⟩, h⟩,
    fun ⟨b, hb, h⟩ => ⟨b, block_lt hb, by rw [ofNat_val]; exact h⟩⟩
/-- A run of masks of one row. -/
theorem mem_run {r : RowId} {n c : ℕ} (hc : c + n ≤ r.size) {m : ℕ → ℕ} (hm : ∀ i, m i = c + i) :
    x ∈ ties n (fun i => maskAt r (m i)) ↔ ∃ i : Fin r.size, c ≤ i.val ∧ i.val < c + n ∧ x = .tie (.mask r i) := by
  rw [mem_ties]
  refine ⟨fun ⟨i, hi, e⟩ => ⟨_, ?_, ?_, e⟩, fun ⟨i, h1, h2, e⟩ => ⟨i - c, by omega, ?_⟩⟩
  · rw [Fin.val_ofNat, hm, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Fin.val_ofNat, hm, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [e, maskAt, hm, show c + (i.val - c) = i.val by omega, ofNat_val]
theorem mem_fin {n : ℕ} [NeZero n] {m : Fin n → Mask} : x ∈ ties n (fun i => m (.ofNat _ i)) ↔ ∃ i, x = .tie (m i) := by
  rw [mem_ties]
  exact ⟨fun ⟨i, _, e⟩ => ⟨_, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, by rw [ofNat_val]; exact e⟩⟩
/-- The same run of d masks in each of n rows of one size. -/
theorem mem_grid {n d c : ℕ} (hd : 0 < d) {ρ : ℕ → RowId} (hc : ∀ a, c + d ≤ (ρ a).size) {m : ℕ → ℕ} (hm : ∀ i, m i = c + i % d) :
    x ∈ ties (n * d) (fun i => maskAt (ρ (i / d)) (m i)) ↔
      ∃ a < n, ∃ i : Fin (ρ a).size, c ≤ i.val ∧ i.val < c + d ∧ x = .tie (.mask (ρ a) i) := by
  rw [mem_ties]
  refine ⟨fun ⟨i, hi, e⟩ => ⟨i / d, (Nat.div_lt_iff_lt_mul hd).2 hi, _, ?_, ?_, e⟩, fun ⟨a, ha, i, h1, h2, e⟩ => ?_⟩
  · have := hc (i / d); have := Nat.mod_lt i hd
    rw [Fin.val_ofNat, hm, Nat.mod_eq_of_lt (by omega)]; omega
  · have := hc (i / d); have := Nat.mod_lt i hd
    rw [Fin.val_ofNat, hm, Nat.mod_eq_of_lt (by omega)]; omega
  · have lt : i.val - c < d := by omega
    have e1 : (d * a + (i.val - c)) / d = a := by rw [Nat.mul_add_div hd, Nat.div_eq_of_lt lt, Nat.add_zero]
    have e2 : (d * a + (i.val - c)) % d = i.val - c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
    refine ⟨d * a + (i.val - c), ?_, ?_⟩
    · calc _ < d * (a + 1) := by rw [Nat.mul_add]; omega
        _ ≤ n * d := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ ha
    · rw [e, hm, e1, e2, maskAt, show c + (i.val - c) = i.val by omega, ofNat_val]
theorem exists_fin {n : ℕ} [NeZero n] {p : Fin n → Prop} : (∃ a < n, p (.ofNat _ a)) ↔ ∃ a, p a :=
  ⟨fun ⟨_, _, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨a, a.2, by rwa [ofNat_val]⟩⟩
theorem mem_key {c : ℕ} (hc : c + 3 ≤ 9) :
    x ∈ keyTies c ↔ ∃ b, ∃ i : Fin 9, c ≤ i.val ∧ i.val < c + 3 ∧ x = .tie (.mask (.key b) i) :=
  (mem_grid (ρ := fun a => .key (.ofNat _ a)) (by decide) (fun _ => hc) fun _ => rfl).trans
    (exists_fin (p := fun b => ∃ i : Fin 9, c ≤ i.val ∧ i.val < c + 3 ∧ x = .tie (.mask (.key b) i)))
theorem mem_conv : x ∈ convTies ↔ ∃ g, ∃ i : Fin 1283, i.val < 1280 ∧ x = .tie (.mask (.tie g) i) :=
  (mem_grid (c := 0) (ρ := fun a => .tie (.ofNat _ a)) (by decide) (fun _ => (by decide : 0 + 1280 ≤ 1283)) fun _ => (Nat.zero_add _).symm).trans
    ((exists_fin (p := fun b => ∃ i : Fin 1283, 0 ≤ i.val ∧ i.val < 0 + 1280 ∧ x = .tie (.mask (.tie b) i))).trans (by simp))
theorem mem_tag : x ∈ tagTies ↔ ∃ i, x = .tie (.mask .tag i) := mem_fin (m := .mask .tag)
theorem mem_tz : x ∈ ties (512 * 8) (fun i => maskAt (.tz (.ofNat _ (i / 8 / 2), .ofNat _ (i / 8))) (i % 8)) ↔
    ∃ y i, x = .tie (.mask (.tz y) i) := by
  refine (mem_grid (c := 0) (ρ := fun a => .tz (.ofNat _ (a / 2), .ofNat _ a)) (by decide) (fun _ => le_rfl)
    fun _ => (Nat.zero_add _).symm).trans ⟨fun ⟨_, _, i, _, _, e⟩ => ⟨_, i, e⟩, fun ⟨y, i, e⟩ => ?_⟩
  have := y.1.2; have := y.2.2
  obtain ⟨a, b⟩ := y
  refine ⟨2 * a + b, by omega, ?_⟩
  rw [ofNat_eq a (by omega), ofNat_eq b (by omega)]
  exact ⟨i, Nat.zero_le _, i.2, e⟩
theorem mem_twins {n : ℕ} {τ : ℕ → Factors} : x ∈ twinTies n τ ↔ ∃ a < n, x = .tie (.left (τ a)) ∨ x = .tie (.right (τ a)) := by
  rw [twinTies, mem_ties]
  refine ⟨fun ⟨i, hi, e⟩ => ⟨i / 2, by omega, ?_⟩, fun ⟨a, ha, e⟩ => ?_⟩
  · split_ifs at e <;> simp [e]
  · rcases e with e | e
    · exact ⟨2 * a, by omega, by rw [if_pos (by omega), show 2 * a / 2 = a by omega, e]⟩
    · exact ⟨2 * a + 1, by omega, by rw [if_neg (by omega), show (2 * a + 1) / 2 = a by omega, e]⟩
theorem mem_lc {b : Fin 8} : x ∈ twinTies 11264 (fun g => .lc b (.ofNat _ g)) ↔
    ∃ g, x = .tie (.left (.lc b g)) ∨ x = .tie (.right (.lc b g)) :=
  mem_twins.trans (exists_fin (p := fun g => x = .tie (.left (.lc b g)) ∨ x = .tie (.right (.lc b g))))
theorem mem_gm : x ∈ twinTies 1408 (fun t => .gm (.ofNat _ (t / 128)) (.ofNat _ t)) ↔
    ∃ b i, x = .tie (.left (.gm b i)) ∨ x = .tie (.right (.gm b i)) := by
  refine mem_twins.trans ⟨fun ⟨_, _, e⟩ => ⟨_, _, e⟩, fun ⟨b, i, e⟩ => ⟨128 * b + i, by omega, ?_⟩⟩
  rwa [ofNat_eq b (by omega), ofNat_eq i (by omega)]
theorem mem_pair {n : NumId} : x ∈ pairTies n ↔ ∃ i, x = .tie (.blind (.pair n i)) := mem_fin (m := fun i => .blind (.pair n i))
theorem mem_rounds {cs : List Cmp} {r : ℕ} (hr : r < 5) : x ∈ roundTies cs r ↔
    ∃ c ∈ cs, ∃ j s, 2 * j.val + 1 + s.val < c.len r ∧ x = .tie (.blind (.round c ⟨r, hr⟩ j s)) := by
  simp only [roundTies, List.mem_flatMap, mem_ties, roundBlind]
  refine exists_congr fun c => and_congr_right fun _ => ⟨fun ⟨t, ht, e⟩ => ⟨_, _, ?_, by rw [e, ofNat_eq ⟨r, hr⟩ (Nat.mod_eq_of_lt hr)]⟩,
    fun ⟨j, s, h, e⟩ => ⟨2 * j + s, by omega, ?_⟩⟩
  · have := len_le c r
    simp only [Fin.val_ofNat]; omega
  · rw [e, ofNat_eq ⟨r, hr⟩ (Nat.mod_eq_of_lt hr), ofNat_eq j (by omega), ofNat_eq s (by omega)]
theorem mem_links (hk : k.Valid) : x ∈ links k ↔
    ∃ r u l, r.Uses k ∧ 0 < u.val ∧ k.c * u.val < r.size ∧ x = .tie (.key r u l) := by
  simp only [links, later, List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨y, ⟨v, _, hv⟩, l, e⟩ => have h := laterAt_spec hv; ⟨y.1, y.2, l, h.1, h.2.1, h.2.2.1, e.symm⟩,
    fun ⟨r, u, l, h1, h2, h3, e⟩ => ⟨⟨r, u⟩, ⟨k.rowAt r u, ?_, ?_⟩, l, e.symm⟩⟩
  · have := (row_lane hk (j := 0) h1 h3 ⟨by omega, fun _ => by omega⟩).1; omega
  · have ex : ∃ y : Σ r : RowId, Fin r.size, y.1.Uses k ∧ 0 < y.2.val ∧ k.c * y.2.val < y.1.size ∧ k.rowAt y.1 y.2 = k.rowAt r u :=
      ⟨⟨r, u⟩, h1, h2, h3, rfl⟩
    rw [laterAt, dif_pos ex]
    obtain ⟨a, -, b, c⟩ := ex.choose_spec
    generalize ex.choose = y at a b c
    obtain ⟨r', u'⟩ := y
    dsimp only at a b c
    obtain ⟨rfl, e'⟩ := row_inj hk a b h1 h3 c
    rw [Fin.ext e']
theorem mem_copies : x ∈ (copies k).map (fun y => .tie (.copy y.1 y.2)) ↔
    ∃ σ y, (Mask.copy σ y).Uses k ∧ x = .tie (.copy σ y) := by
  simp only [copies, List.mem_filterMap, List.mem_range, List.mem_map]
  refine ⟨fun ⟨y, ⟨v, _, hv⟩, e⟩ => ⟨y.1, y.2, (copyAt_spec hv).1, e.symm⟩,
    fun ⟨σ, y, h, e⟩ => ⟨(σ, y), ⟨16384 * (y.val % 3) + (1363 * σ.val + y.val / 3), by omega, ?_⟩, e.symm⟩⟩
  have ex : ∃ z : Fin 12 × Fin 2816, (Mask.copy z.1 z.2).Uses k ∧ 16384 * (z.2.val % 3) + (1363 * z.1.val + z.2.val / 3) =
      16384 * (y.val % 3) + (1363 * σ.val + y.val / 3) := ⟨(σ, y), h, rfl⟩
  rw [copyAt, dif_pos ex]
  obtain ⟨-, c⟩ := ex.choose_spec
  generalize ex.choose = z at c
  obtain ⟨σ', y'⟩ := z
  have e : σ'.val = σ.val ∧ y'.val = y.val := by
    have c' : 16384 * (y'.val % 3) + (1363 * σ'.val + y'.val / 3) = 16384 * (y.val % 3) + (1363 * σ.val + y.val / 3) := c
    have := y.2; have := y'.2; have := σ.2; have := σ'.2
    clear c ex
    generalize y.val = a, y'.val = a', σ.val = s, σ'.val = s' at *
    have : a' % 3 = a % 3 := by omega
    omega
  rw [Fin.ext e.1, Fin.ext e.2]
/-- The joins of a try, by its name. -/
def joinsOf (t : Tn) (joins : List (ℕ × ℕ)) : List Lab := (List.finRange 2).flatMap fun c => joins.flatMap fun j =>
  (joinPairs j.1 j.2).map fun x => .tie (.blind (.join t c (setOf (x.1 ||| x.2))))
theorem mem_join5 {t : Tn} : x ∈ joinsOf t [(96, 24), (6, 1)] ↔
    ∃ c T, (joinOf T).isSome ∧ ¬ Joins {3, 4, 5, 6} {0, 1, 2} T ∧ x = .tie (.blind (.join t c T)) := by
  simp only [joinsOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  refine exists_congr fun c => ⟨?_, fun ⟨T, h1, h2, e⟩ => ?_⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · have := (splits_a y hy).1; exact ⟨_, by rw [this]; rfl, by rw [join_level, this]; decide, rfl⟩
    · have := (splits_b y hy).1; exact ⟨_, by rw [this]; rfl, by rw [join_level, this]; decide, rfl⟩
  · have := joined T h1; rw [if_neg h2] at this
    exact this.imp (fun ⟨y, hy, e'⟩ => ⟨y, hy, by rw [e', e]⟩) fun ⟨y, hy, e'⟩ => ⟨y, hy, by rw [e', e]⟩
theorem mem_join6 {t : Tn} : x ∈ joinsOf t [(120, 7)] ↔
    ∃ c T, (joinOf T).isSome ∧ Joins {3, 4, 5, 6} {0, 1, 2} T ∧ x = .tie (.blind (.join t c T)) := by
  simp only [joinsOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_left]
  refine exists_congr fun c => ⟨?_, fun ⟨T, h1, h2, e⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have := (splits_c y hy).1; exact ⟨_, by rw [this]; rfl, join_level _ |>.2 this, rfl⟩
  · have := joined T h1; rw [if_pos h2] at this
    exact this.imp fun y ⟨hy, e'⟩ => ⟨hy, by rw [e', e]⟩
/-- The comparisons and numbers of a try, by its name. -/
def cmpsAt (t : Tn) : List Cmp := (List.finRange 13).map (.th t) ++ (List.finRange 2).map fun c => .good (.try t c)
def numAt (t : Tn) (u : ℕ) : NumId := if u < 12 then .U t (.ofNat _ u) else .cand (.try t (.ofNat _ (u - 12)))
theorem mem_cmps {t : Tn} {c : Cmp} : c ∈ cmpsAt t ↔ (∃ j, c = .th t j) ∨ ∃ j, c = .good (.try t j) := by
  simp [cmpsAt, eq_comm]
theorem mem_nums {t : Tn} : x ∈ each 14 (fun u => pairTies (numAt t u)) ↔
    (∃ j i, x = .tie (.blind (.pair (.U t j) i))) ∨ ∃ c i, x = .tie (.blind (.pair (.cand (.try t c)) i)) := by
  simp only [mem_each, mem_pair]
  refine ⟨fun ⟨u, hu, h⟩ => ?_, ?_⟩
  · unfold numAt at h
    by_cases e : u < 12
    · rw [if_pos e] at h; exact .inl ⟨_, h⟩
    · rw [if_neg e] at h; exact .inr ⟨_, h⟩
  · rintro (⟨j, h⟩ | ⟨c, h⟩)
    · exact ⟨j, by omega, by rw [numAt, if_pos j.2, ofNat_val]; exact h⟩
    · exact ⟨12 + c, by omega, by rw [numAt, if_neg (by omega), ofNat_eq c (by omega)]; exact h⟩
theorem mem_cover {t : Tn} : x ∈ ties 426 (fun i => maskAt (.cover t (.ofNat _ (3 + i))) 0) ↔
    ∃ g i, 3 ≤ g.val ∧ x = .tie (.mask (.cover t g) i) := by
  rw [mem_ties]
  refine ⟨fun ⟨i, hi, e⟩ => ⟨_, _, by simp only [Fin.val_ofNat]; omega, e⟩, fun ⟨g, i, h, e⟩ => ⟨g - 3, by omega, ?_⟩⟩
  rw [e, ofNat_eq g (by omega), maskAt, Subsingleton.elim (α := Fin 1) i (.ofNat _ 0)]
theorem mem_tw : x ∈ ties 5632 (fun i => .tw (tritAt i)) ↔ ∃ i, x = .tie (.tw i) :=
  mem_ties.trans ⟨fun ⟨_, _, e⟩ => ⟨_, e⟩, fun ⟨i, e⟩ => ⟨tritNo i, tritNo_lt i, by rwa [trit_of]⟩⟩
theorem mem_cube : x ∈ (List.range 5632).map (fun i => Lab.cube (tritAt i)) ↔ ∃ i, x = .cube i := by
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨_, _, e⟩ => ⟨_, e.symm⟩, fun ⟨i, e⟩ => ⟨tritNo i, tritNo_lt i, by rw [trit_of, e]⟩⟩
theorem spot_of (p : Spot) : spotAt (spotNo p) = p := by
  rcases p with ⟨a, b⟩ | l | ⟨a, b⟩ <;> unfold spotAt spotNo <;> dsimp only <;> split_ifs <;>
    first | omega | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]; omega)
theorem mem_spots : x ∈ (List.finRange 5895).map (fun i => Lab.Δ (spotAt i)) ↔ ∃ p, x = .Δ p := by
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨_, e⟩ => ⟨_, e.symm⟩, fun ⟨p, e⟩ => ⟨spotNo p, by rw [spot_of, e]⟩⟩
theorem mem_sums : x ∈ sums ↔ ∃ l, x = .Y l := by simp [sums, Fin.exists_fin_succ]
end Refine.MoulinUnaided.Prog.Ord
