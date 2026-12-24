import MoulinUnaided.Proof.Placing.A5Busy
import MoulinUnaided.Proof.Placing.A5No
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Proof.Placing
open Finset MoulinUnaided.Box
variable {k : Kind}

theorem sum_count {ι : Type} [Fintype ι] [DecidableEq ι] (l : List (ι × ι)) (y : ι → ℝ) (i : ι) :
    ∑ j, ((l.countP fun p => p = (i, j)) + (l.countP fun p => p = (j, i)) : ℝ) * y j =
      (l.map fun p => (if p.1 = i then y p.2 else 0) + if p.2 = i then y p.1 else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨u, v⟩ := p
    rw [List.map_cons, List.sum_cons, ← ih]
    have e : ((if u = i then y v else 0) + if v = i then y u else 0) =
        ∑ j, ((if (u, v) = (i, j) then 1 else 0 : ℝ) + if (u, v) = (j, i) then 1 else 0) * y j := by
      simp only [add_mul, sum_add_distrib, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
        sum_ite_irrel, sum_const_zero]
    rw [e, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [List.countP_cons, decide_eq_true_eq]
    push_cast
    ring
theorem schur {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ M i j) (hs : ∀ i j, M i j = M j i) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, M i j * w j ≤ c * w i) (y : ι → ℝ) :
    ∑ i, (∑ j, M i j * y j) ^ 2 ≤ c ^ 2 * ∑ i, y i ^ 2 := by
  have a (i) : (∑ j, M i j * y j) ^ 2 ≤ c * w i * ∑ j, M i j * (y j ^ 2 / w j) := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun j => M i j * w j) (g := fun j => M i j * (y j ^ 2 / w j))
      (fun j _ => mul_nonneg (h0 i j) (hw j).le) (fun j _ => mul_nonneg (h0 i j) (div_nonneg (sq_nonneg _) (hw j).le))
      fun j _ => le_of_eq (by have := (hw j).ne'; field_simp)).trans ?_
    exact mul_le_mul_of_nonneg_right (h i) (sum_nonneg fun j _ => mul_nonneg (h0 i j) (div_nonneg (sq_nonneg _) (hw j).le))
  refine (sum_le_sum fun i _ => a i).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have e : ∑ i, c * w i * (M i j * (y j ^ 2 / w j)) = c * (y j ^ 2 / w j) * ∑ i, M j i * w i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hs i j]; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left (h j) (mul_nonneg hc (div_nonneg (sq_nonneg _) (hw j).le))).trans (le_of_eq ?_)
  have := (hw j).ne'; field_simp
def heavy : Kind → List ℕ | .batch 4 => [11] | .batch 6 => [16, 17] | .batch 7 => [17] | _ => []
def weigh (k : Kind) (i : Fin 176) : ℕ := if i.val ∈ heavy k then 2 else 1
def Listed (k : Kind) : Prop := k.pairs.length ≤ 192 ∧ k.pairs.Nodup ∧ (∀ p ∈ k.pairs, p.1 ≤ p.2 ∧ p.2 < k.cts) ∧
  (∀ i : Fin 176, ((placing k).pairs.map fun p => (if p.1 = i then weigh k p.2 else 0) + if p.2 = i then weigh k p.1 else 0).sum ≤
    5 * weigh k i) ∧ ∀ g < k.twins, k.blind - k.spare < 16384 * (g + 1) → k.twinsAt + 2 * g ∈ k.squares.1
instance : Decidable (Listed k) := by unfold Listed; infer_instance
theorem listed (hk : k.Valid) : Listed k := by
  rcases ten hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem checked (hk : k.Valid) : Checked k (needs k) := by
  rcases ten hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open Classical
theorem counts (hk : k.Valid) : k.plains ≤ Nat.count k.Empty (16384 * k.plainAt) ∧
    needs k ≤ Nat.count k.Free (16384 * k.cts) ∧ k.cts ≤ 176 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := checked hk
  have em (x) (hx : x ∈ (runs k).1 ++ (runs k).2.2) (a) (l : x.1 ≤ a) (u : a < x.1 + x.2) : k.Empty a :=
    empty_of hk (idle_all (h1 x hx) a l u).1
  have a := count_runs k.Empty _ _ _ h2 fun x hx => em x (List.mem_append_left _ hx)
  have rise : ∀ (l : List (ℕ × ℕ)) b e, Rising b l e = true → b ≤ e ∧ ∀ x ∈ l, b ≤ x.1 := by
    intro l; induction l with
    | nil => intro b e h; simpa [Rising] using h
    | cons x l ih =>
      intro b e h
      simp only [Rising, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨i1, i2⟩ := ih _ _ h.2
      exact ⟨by omega, fun y hy => (List.mem_cons.1 hy).elim (· ▸ h.1) fun hy => by have := i2 y hy; omega⟩
  have pl (a) (l : (runs k).2.1 ≤ a) : k.plains ≤ Nat.count k.Empty a := by
    have := Nat.count_monotone k.Empty l; omega
  have b := count_runs k.Free _ _ _ h4 fun x hx y l u => by
    exact ⟨List.mem_append_left _ ((idle_all (h1 x (List.mem_append_right _ hx)) y l u).2 ▸ h5 x hx), em x (List.mem_append_right _ hx) y l u,
      pl y (((rise _ _ _ h4).2 x hx).trans l)⟩
  have c := count_runs k.Free [(16384 * k.plainAt, 16384 * k.squares.2)] (16384 * k.plainAt) (16384 * k.cts)
    (by simp [Rising, Kind.cts, mul_add]) fun x hx y l u => by
      obtain rfl := List.mem_singleton.1 hx
      refine ⟨List.mem_append_right _ (List.mem_range'_1.2 (by omega)), fun z hz e => ?_, pl y ((rise _ _ _ h4).1.trans l)⟩
      rw [fixed_eq] at e
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
      have := at_below hk (site_ok hz hs); omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c
  exact ⟨pl _ (rise _ _ _ h4).1, by omega, h7⟩
theorem nth_facts {p : ℕ → Prop} {i b : ℕ} (h : i < Nat.count p b) :
    p (Nat.nth p i) ∧ Nat.nth p i < b ∧ Nat.count p (Nat.nth p i) = i :=
  have hf (hf : (setOf p).Finite) : i < #hf.toFinset := h.trans_le (Nat.count_le_card hf b)
  ⟨Nat.nth_mem i hf, Nat.nth_lt_of_lt_count h, Nat.count_nth hf⟩
theorem plain_facts {p : Place} (h : (Name.plain p).Uses k) : k.plainNo p < k.plains ∧
    ∀ p', (Name.plain p').Uses k → k.plainNo p = k.plainNo p' → p = p' := by
  refine ⟨?_, fun p' h' => ?_⟩
  · rcases k with _ | nb | _ <;> rcases p with (⟨b, a⟩ | l | ⟨b, a⟩) | l <;>
      simp [Name.Uses, Kind.plainNo, Kind.plains, spotNo] at h ⊢ <;> omega
  · intro e
    have sp : ∀ x y : Spot, (spotNo x).val = (spotNo y).val → x = y := by
      rintro (⟨b, a⟩ | l | ⟨b, a⟩) (⟨b', a'⟩ | l' | ⟨b', a'⟩) e <;> simp only [spotNo] at e <;>
        first | omega | (congr 2 <;> ext <;> omega) | (congr 3 <;> ext <;> omega) | (congr 1; ext <;> dsimp only <;> omega)
    have lo {x : Spot} (hx : (Name.plain (.inl x)).Uses k) (hm : k ≠ .keygen) : 2949 ≤ (spotNo x).val := by
      rcases hx with hx | ⟨y, hy⟩ | ⟨-, l, hl⟩
      · exact absurd hx hm
      · cases hy; simp only [spotNo]; omega
      · cases hl
    have nb {l : Fin 6} (hx : (Name.plain (.inr l)).Uses k) (hm : k ≠ .keygen) : k = .reshare := by
      rcases hx with hx | ⟨y, hy⟩ | ⟨hh, -⟩
      · exact absurd hx hm
      · cases hy
      · exact hh
    by_cases hm : k = .keygen <;> rcases p with x | l <;> rcases p' with x' | l' <;>
      simp only [Kind.plainNo, hm, if_true, if_false] at e
    · rw [sp _ _ e]
    · have := (spotNo x).2; omega
    · have := (spotNo x').2; omega
    · congr 1; ext; omega
    · have := lo h hm; have := lo h' hm; rw [sp x x' (by split_ifs at e <;> omega)]
    · have := lo h hm; rw [if_pos (nb h' hm)] at e; omega
    · have := lo h' hm; rw [if_pos (nb h hm)] at e; omega
    · congr 1; ext; omega
theorem kinds {x : Name} (hx : x.Uses k) : (∃ s, site k x = some s ∧ k.address x = s.at k) ∨
    (∃ p, x = .plain p ∧ k.address x = Nat.nth k.Empty (k.plainNo p)) ∨
    ∃ y, Loose k y ∧ x = y.elim .sign (.mask ∘ .blind) ∧ k.address x = Nat.nth k.Free (no k y) := by
  rcases x with s | p | (_ | _ | β | _ | _ | _ | _ | _) | _
  · by_cases h : ∃ b g, s = .sg b g
    · obtain ⟨b, g, rfl⟩ := h; exact .inl ⟨_, rfl, rfl⟩
    · refine .inr (.inr ⟨.inl s, ?_, rfl, ?_⟩) <;> cases s <;> first | exact hx | rfl | exact absurd ⟨_, _, rfl⟩ h
  · exact .inr (.inl ⟨p, rfl, rfl⟩)
  iterate 2 exact .inl ⟨_, rfl, rfl⟩
  · exact .inr (.inr ⟨.inr β, hx, rfl, rfl⟩)
  all_goals exact .inl ⟨_, rfl, rfl⟩
theorem address_lt (hk : k.Valid) {x : Name} (hx : x.Uses k) : k.address x / 16384 < k.cts := by
  obtain ⟨c1, c2, -⟩ := counts hk
  have : k.plainAt ≤ k.cts := Nat.le_add_right _ _
  obtain ⟨s, hs, e⟩ | ⟨p, rfl, e⟩ | ⟨y, hy, rfl, e⟩ := kinds hx <;> rw [e]
  · have := at_below hk (site_ok hx hs); omega
  · have := (nth_facts ((plain_facts hx).1.trans_le c1)).2.1; omega
  · have := (nth_facts ((no_lt hy).trans_le c2)).2.1; omega
theorem address_inj (hk : k.Valid) {x y : Name} (hx : x.Uses k) (hy : y.Uses k) (h : k.address x = k.address y) : x = y := by
  obtain ⟨c1, c2, -⟩ := counts hk
  have full {z s} (hz : Name.Uses k z) (hs : site k z = some s) : ¬ k.Empty (s.at k) :=
    fun e => e z hz (by rw [fixed_eq, hs]; rfl)
  obtain ⟨s, hs, e⟩ | ⟨p, rfl, e⟩ | ⟨u, hu, rfl, e⟩ := kinds hx <;>
    obtain ⟨s', hs', e'⟩ | ⟨p', rfl, e'⟩ | ⟨u', hu', rfl, e'⟩ := kinds hy <;> rw [e, e'] at h
  · exact site_inj hx hy hs (at_injective hk (site_ok hx hs) (site_ok hy hs') h ▸ hs')
  · exact absurd (h ▸ (nth_facts ((plain_facts hy).1.trans_le c1)).1) (full hx hs)
  · exact absurd (h ▸ (nth_facts ((no_lt hu').trans_le c2)).1.2.1) (full hx hs)
  · exact absurd (h ▸ (nth_facts ((plain_facts hx).1.trans_le c1)).1) (full hy hs')
  · have a := (nth_facts ((plain_facts hx).1.trans_le c1)).2.2
    rw [h, (nth_facts ((plain_facts hy).1.trans_le c1)).2.2] at a
    rw [(plain_facts hx).2 p' hy a.symm]
  · have a := (nth_facts ((no_lt hu').trans_le c2)).1.2.2
    rw [← h, (nth_facts ((plain_facts hx).1.trans_le c1)).2.2] at a
    exact absurd (plain_facts hx).1 (not_lt.2 a)
  · exact absurd (h ▸ (nth_facts ((no_lt hu).trans_le c2)).1.2.1) (full hy hs')
  · have a := (nth_facts ((no_lt hu).trans_le c2)).1.2.2
    rw [h, (nth_facts ((plain_facts hy).1.trans_le c1)).2.2] at a
    exact absurd (plain_facts hy).1 (not_lt.2 a)
  · have a := (nth_facts ((no_lt hu).trans_le c2)).2.2
    rw [h, (nth_facts ((no_lt hu').trans_le c2)).2.2] at a
    rw [no_inj hu hu' a.symm]

theorem mem_stack {v l j : ℕ} (hl : l < 3) (h : Lane k v (3 + j)) :
    (k.atPlace v l / 16384, k.atPlace v (3 + j) / 16384) ∈ k.pairs := by
  rw [at_div, at_div]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, h.1, j, by have := h.2; omega, l, hl, by rw [add_assoc]⟩
theorem mem_square {a : ℕ} (h : a ∈ k.squared) : (a, a) ∈ k.pairs := List.mem_append_right _ (List.mem_map.2 ⟨a, h, rfl⟩)
theorem twin_pair (hk : k.Valid) {t : ℕ} (h : t < k.blind + 11264 * k.blocks) : k.twinAt t 0 % 16384 = k.twinAt t 1 % 16384 ∧
    (k.twinAt t 0 / 16384, k.twinAt t 1 / 16384) ∈ k.pairs := by
  unfold Kind.twinAt
  split_ifs with ht
  · obtain ⟨f, p, p'⟩ := twin_facts (side := 1) hk ht (by norm_num)
    have := Nat.mod_lt t p
    rw [mul_one, add_comm (t % k.each)] at f
    rw [mul_zero, add_zero, mul_one, add_comm (t % k.each) 3]
    exact ⟨by rw [at_mod, at_mod], mem_stack (by omega) f⟩
  · have := spare_le (k := k)
    refine ⟨by omega, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(t - k.spare) / 16384,
      List.mem_range.2 (by unfold Kind.twins; omega), Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩))⟩
theorem source_div (i : Trit) : Kind.keygen.address (.source i) / 16384 = 3 + (1408 + tritNo i) % 2 := by
  have := tritNo_lt i
  show Kind.keygen.twinAt (1408 + tritNo i) 1 / 16384 = _
  rw [Kind.twinAt, if_pos (by rw [show Kind.keygen.spare = 7040 by decide]; omega), at_div,
    show Kind.keygen.each = 2 by decide, show Kind.keygen.rowed = 1473 by decide,
    show Kind.keygen.gap (1473 + (1408 + tritNo i) / 2) / 16384 = 0 by simp only [Kind.gap]; omega,
    show Kind.keygen.first 0 = 0 by decide]
  omega
theorem sides (hk : k.Valid) {p : Pr} (hp : p.Uses k) :
    k.address (p.sides k).1 % 16384 = k.address (p.sides k).2 % 16384 ∧
      (k.address (p.sides k).1 / 16384, k.address (p.sides k).2 / 16384) ∈ k.pairs := by
  have free {y} (hy : Loose k y) := (nth_facts ((no_lt hy).trans_le (counts hk).2.1)).1.1
  rcases p with ⟨r, l, i⟩ | s | β | τ | ⟨b, g⟩ | ⟨i, x⟩ | i | i
  · have o := site_ok hp.2 rfl
    exact ⟨(at_mod _ _).trans (at_mod _ _).symm, mem_stack l.2 (row_lane hk o.1 o.2.1 o.2.2)⟩
  · refine ⟨rfl, mem_square ?_⟩
    by_cases h : ¬ ∃ b g, s = .sg b g
    · have f := free (y := .inl s) (by cases s <;> first | exact hp.1 | exact absurd ⟨_, _, rfl⟩ h)
      cases s <;> first | exact f | exact absurd ⟨_, _, rfl⟩ h
    obtain ⟨b, g, rfl⟩ := not_not.1 h
    have := block_lt hp.1
    have := spare_le (k := k)
    have := (listed hk).2.2.2.2 ((k.blind + 11264 * b + g - k.spare) / 16384) (by unfold Kind.twins; omega) (by omega)
    refine List.mem_append_left _ ?_
    show k.twinAt _ 0 / 16384 ∈ _
    rwa [Kind.twinAt, if_neg (by omega), show ∀ a c : ℕ, (16384 * (a + 0) + c % 16384) / 16384 = a from fun a c => by omega]
  · exact ⟨rfl, mem_square (free (y := .inr β) hp.1)⟩
  · exact twin_pair hk (by have := twin_lt hp.1; omega)
  · exact twin_pair hk (by have := block_lt hp.2; omega)
  · obtain ⟨nb, rfl, hb⟩ : k.Block i.1 := hp.1
    have m := (main_try (o := x / 3) i (by omega) hb).2
    have σ := Nat.mod_lt (Tn.no i + 3) (show 0 < 12 by norm_num)
    show (Kind.batch nb).atPlace (Tn.start i + x / 3) (3 + x % 3) % 16384 = (16384 * (_ + x % 3) +
      (1363 * ((Tn.no i + 3) % 12) + x / 3)) % 16384 ∧ ((Kind.batch nb).atPlace (Tn.start i + x / 3) (3 + x % 3) / 16384,
        (16384 * (_ + x % 3) + (1363 * ((Tn.no i + 3) % 12) + x / 3)) / 16384) ∈ _
    rw [at_mod, at_div]
    have q : x.val / 3 < 939 := by omega
    have l : 1363 * ((Tn.no i + 3) % 12) + x / 3 < 16384 := by omega
    refine ⟨by unfold Tn.start; rw [add_assoc, Nat.mul_add_mod, Nat.mul_add_mod], List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))⟩
    rw [if_neg (show ¬ (Kind.batch nb).blocks = 0 from Nat.ne_zero_of_lt hb)]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, Nat.lt_succ_of_le m, x % 3, by omega, Prod.ext (add_assoc _ _ _) (by dsimp only; omega)⟩
  · obtain rfl : k = .keygen := hp.1
    refine ⟨rfl, mem_square (List.mem_append_left _ ?_)⟩
    show Kind.keygen.address (.source i) / 16384 ∈ _
    rw [source_div]
    have := Nat.mod_lt (1408 + tritNo i) two_pos
    simp only [Kind.squares, List.mem_cons]
    omega
  · exact twin_pair hk (by have := trit_ok hp.1 i; omega)
theorem placingOk : PlacingOk := fun k hk => by
  have c := (counts hk).2.2
  obtain ⟨l1, l2, l3, l4, -⟩ := listed hk
  have val {x : Name} (hx : x.Uses k) : ((placing k).spot x).1.val = k.address x / 16384 :=
    Nat.mod_eq_of_lt ((address_lt hk hx).trans_le c)
  refine ⟨fun x hx y hy e => address_inj hk hx hy ?_, fun x hx => (val hx).trans_lt (address_lt hk hx), fun p hp => ⟨Fin.ext
    (sides hk hp).1, ?_⟩, ⟨by rwa [placing, List.length_map], l2.map_on fun p hp p' hp' e => ?_, fun p hp => ?_⟩, fun y => ?_⟩
  · have a := congrArg (·.1.val) e
    have b : k.address x % 16384 = k.address y % 16384 := congrArg (·.2.val) e
    simp only [val hx, val hy] at a
    omega
  · have m := List.idxOf_lt_length_of_mem (sides hk hp).2
    show (k.pairs.map _)[_ % 192]? = _
    rw [Nat.mod_eq_of_lt (m.trans_le l1), List.getElem?_map, List.getElem?_eq_getElem m, List.getElem_idxOf]
    rfl
  · have a := l3 p hp; have a' := l3 p' hp'
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    ext <;> omega
  · obtain ⟨p, hq, rfl⟩ := List.mem_map.1 hp
    have a := l3 p hq
    simp only [Fin.le_def, Fin.val_ofNat, placing]
    omega
  · refine (schur _ (fun i j => by positivity) (fun i j => add_comm _ _) (fun i => weigh k i)
      (fun i => by unfold weigh; split_ifs <;> norm_num) (c := 5) (by norm_num) (fun i => ?_) y).trans (by norm_num)
    rw [sum_count]
    have := l4 i
    have e : (((placing k).pairs.map fun p => (if p.1 = i then weigh k p.2 else 0) + if p.2 = i then weigh k p.1 else 0).sum : ℝ) =
        ((placing k).pairs.map fun p => (if p.1 = i then (weigh k p.2 : ℝ) else 0) + if p.2 = i then (weigh k p.1 : ℝ) else 0).sum := by
      rw [Nat.cast_list_sum, List.map_map]; congr 2; funext p; simp
    rw [← e]; exact_mod_cast this
end MoulinUnaided.Proof.Placing
