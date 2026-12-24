import Block.Joined.Proof.Placing.Busy
import Block.Joined.Proof.Placing.No
import Block.Joined.Statement.Fits
import Block.Engine.Proof.Layouts
/-! # The placing is sound, and its lists are those of the specification -/
noncomputable section
namespace Block.Joined.Placing
open Finset MoulinUnaided.Box Block.Joined.Layout
open MoulinUnaided.Proof.Placing (Rising count_runs nth_facts tritNo_lt)
variable {k : Kind}

def runs : Kind → List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)
  | .keygen => ([(11544, 4840), (27928, 1061)], 28989, [(40792, 8360), (60696, 4840), (77080, 4840)])
  | .reshare => ([(10885, 2952)], 13837, [])
  | .block => ([(69464, 161), (81892, 28), (85848, 161), (98276, 28)] ++ ((List.range 19).flatMap fun s =>
      [(16384 * (6 * s + 10) + 16356, 28), (16384 * (6 * s + 11) + 16356, 28)]) ++ [(2032979, 1504)], 2034483,
      [(2034483, 13517), (2049363, 15021), (2412888, 11944), (2429272, 11944), (5309976, 14824), (5326360, 14824)])
def Checked (k : Kind) : Prop :=
  (∀ x ∈ (runs k).1 ++ (runs k).2.2, Idle (fig k) x.1 x.2) ∧ Rising 0 (runs k).1 (runs k).2.1 = true ∧
  k.plains ≤ ((runs k).1.map Prod.snd).sum ∧ Rising (runs k).2.1 (runs k).2.2 (16384 * k.plainAt) = true ∧
  (∀ x ∈ (runs k).2.2, x.1 / 16384 ∈ k.squares.1) ∧
  k.needs ≤ ((runs k).2.2.map Prod.snd).sum + 16384 * k.squares.2 ∧ k.cts ≤ 656
instance : Decidable (Checked k) := by unfold Checked; infer_instance
theorem checked : Checked k := by cases k <;> decide +kernel
theorem listed : (∀ p ∈ k.pairs, p.1 ≤ p.2 ∧ p.2 < k.cts) ∧
    ∀ g < k.twins, k.blind - k.spare < 16384 * (g + 1) → k.twinsAt + 2 * g ∈ k.squares.1 := by cases k <;> decide +kernel
theorem same : (Kind.keygen.cts, Kind.keygen.pairs) = (6, MoulinUnaided.Layout.Kind.keygen.pairs) ∧
    (Kind.block.cts, Kind.block.pairs) = (652, MoulinBlock.Engine.blockPairs) ∧
    (Kind.reshare.cts, Kind.reshare.pairs) = (5, MoulinUnaided.Layout.Kind.reshare.pairs) := by decide +kernel

open Classical
theorem counts : k.plains ≤ Nat.count k.Empty (16384 * k.plainAt) ∧
    k.needs ≤ Nat.count k.Free (16384 * k.cts) ∧ k.cts ≤ 656 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := checked (k := k)
  have em (x) (hx : x ∈ (runs k).1 ++ (runs k).2.2) (a) (l : x.1 ≤ a) (u : a < x.1 + x.2) : k.Empty a :=
    empty_of (idle_all (h1 x hx) a l u).1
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
      have := at_below (site_ok hz hs); omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c
  exact ⟨pl _ (rise _ _ _ h4).1, by omega, h7⟩
theorem plain_facts {p : Place} (h : (Name.plain p).Uses k) : k.plainNo p < k.plains ∧
    ∀ p', (Name.plain p').Uses k → k.plainNo p = k.plainNo p' → p = p' := by
  refine ⟨?_, fun p' h' => ?_⟩
  · rcases k with _ | _ | _ <;> rcases p with (⟨b, a⟩ | l | ⟨b, a⟩) | l <;>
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
    ∃ y, Loose k y ∧ x = y.elim .sign (.mask ∘ .blind) ∧ k.address x = Nat.nth k.Free (no y) := by
  rcases x with s | p | (_ | _ | β | _ | _ | _ | _ | _) | _
  · by_cases h : ∃ v, s = .sg v
    · obtain ⟨v, rfl⟩ := h; exact .inl ⟨_, rfl, rfl⟩
    · refine .inr (.inr ⟨.inl s, ?_, rfl, ?_⟩) <;> cases s <;> first | exact hx | rfl | exact absurd ⟨_, rfl⟩ h
  · exact .inr (.inl ⟨p, rfl, rfl⟩)
  iterate 2 exact .inl ⟨_, rfl, rfl⟩
  · exact .inr (.inr ⟨.inr β, hx, rfl, rfl⟩)
  all_goals exact .inl ⟨_, rfl, rfl⟩
theorem address_lt {x : Name} (hx : x.Uses k) : k.address x / 16384 < k.cts := by
  obtain ⟨c1, c2, -⟩ := counts (k := k)
  have : k.plainAt ≤ k.cts := Nat.le_add_right _ _
  obtain ⟨s, hs, e⟩ | ⟨p, rfl, e⟩ | ⟨y, hy, rfl, e⟩ := kinds hx <;> rw [e]
  · have := at_below (site_ok hx hs); omega
  · have := (nth_facts ((plain_facts hx).1.trans_le c1)).2.1; omega
  · have := (nth_facts ((no_lt hy).trans_le c2)).2.1; omega
theorem address_inj {x y : Name} (hx : x.Uses k) (hy : y.Uses k) (h : k.address x = k.address y) : x = y := by
  obtain ⟨c1, c2, -⟩ := counts (k := k)
  have full {z s} (hz : Name.Uses k z) (hs : site k z = some s) : ¬ k.Empty (s.at k) :=
    fun e => e z hz (by rw [fixed_eq, hs]; rfl)
  obtain ⟨s, hs, e⟩ | ⟨p, rfl, e⟩ | ⟨u, hu, rfl, e⟩ := kinds hx <;>
    obtain ⟨s', hs', e'⟩ | ⟨p', rfl, e'⟩ | ⟨u', hu', rfl, e'⟩ := kinds hy <;> rw [e, e'] at h
  · exact site_inj hx hy hs (at_injective (site_ok hx hs) (site_ok hy hs') h ▸ hs')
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
theorem twin_pair {t : ℕ} (h : t < k.blind + 2816 * k.tries) : k.twinAt t 0 % 16384 = k.twinAt t 1 % 16384 ∧
    (k.twinAt t 0 / 16384, k.twinAt t 1 / 16384) ∈ k.pairs := by
  unfold Kind.twinAt
  split_ifs with ht
  · obtain ⟨f, p, p'⟩ := twin_facts (side := 1) ht (by norm_num)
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
theorem sides {p : Pr} (hp : p.Uses k) :
    k.address (p.sides k).1 % 16384 = k.address (p.sides k).2 % 16384 ∧
      (k.address (p.sides k).1 / 16384, k.address (p.sides k).2 / 16384) ∈ k.pairs := by
  have free {y} (hy : Loose k y) := (nth_facts ((no_lt hy).trans_le (counts (k := k)).2.1)).1.1
  rcases p with ⟨r, l, i⟩ | s | β | τ | v | ⟨i, x⟩ | i | i
  · have o := site_ok hp.2 rfl
    exact ⟨(at_mod _ _).trans (at_mod _ _).symm, mem_stack l.2 (row_lane o.1 o.2.1 o.2.2)⟩
  · refine ⟨rfl, mem_square ?_⟩
    by_cases h : ¬ ∃ v, s = .sg v
    · have f := free (y := .inl s) (by cases s <;> first | exact hp.1 | exact absurd ⟨_, rfl⟩ h)
      cases s <;> first | exact f | exact absurd ⟨_, rfl⟩ h
    obtain ⟨v, rfl⟩ := not_not.1 h
    have := block_lt v hp.1
    have := spare_le (k := k)
    have := (listed (k := k)).2 ((k.blind + v - k.spare) / 16384) (by unfold Kind.twins; omega) (by omega)
    refine List.mem_append_left _ ?_
    show k.twinAt _ 0 / 16384 ∈ _
    rwa [Kind.twinAt, if_neg (by omega), show ∀ a c : ℕ, (16384 * (a + 0) + c % 16384) / 16384 = a from fun a c => by omega]
  · exact ⟨rfl, mem_square (free (y := .inr β) hp.1)⟩
  · exact twin_pair (by have := twin_lt hp.1; omega)
  · exact twin_pair (by have := block_lt v hp.2; omega)
  · obtain rfl : k = .block := hp.1
    have m := (main_try (o := x / 3) i (by omega)).2
    have σ := Nat.mod_lt (i.val + 3) (show 0 < 12 by norm_num)
    show Kind.block.atPlace (Tn.start i + x.val / 3) (3 + x.val % 3) % 16384 = (16384 * (_ + 3 * ((i.val + 3) / 12 / 6 % 4) + x.val % 3) +
      (1363 * ((i.val + 3) % 12) + x.val / 3)) % 16384 ∧ (Kind.block.atPlace (Tn.start i + x.val / 3) (3 + x.val % 3) / 16384,
        (16384 * (_ + 3 * ((i.val + 3) / 12 / 6 % 4) + x.val % 3) + (1363 * ((i.val + 3) % 12) + x.val / 3)) / 16384) ∈ _
    rw [at_mod, at_div]
    have q : x.val / 3 < 939 := by omega
    have l : 1363 * ((i.val + 3) % 12) + x / 3 < 16384 := by omega
    have st : (Tn.start i + x / 3) / 16384 = (i + 3) / 12 := by unfold Tn.start; omega
    refine ⟨by unfold Tn.start; rw [add_assoc, Nat.mul_add_mod, Nat.mul_add_mod], List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))⟩
    rw [if_neg (show ¬ Kind.block.tries = 0 from nofun)]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, Nat.lt_succ_of_le m, x % 3, by omega, Prod.ext (add_assoc _ _ _) (by
      rw [st, Nat.mod_eq_of_lt (show (i.val + 3) / 12 / 6 < 4 by omega)]
      exact ((Nat.mul_add_div (by norm_num) _ _).trans ((congrArg _ (Nat.div_eq_of_lt l)).trans (add_zero _))).symm)⟩
  · obtain rfl : k = .keygen := hp.1
    refine ⟨rfl, mem_square (List.mem_append_left _ ?_)⟩
    show Kind.keygen.address (.source i) / 16384 ∈ _
    rw [source_div]
    have := Nat.mod_lt (1408 + tritNo i) two_pos
    simp only [Kind.squares, List.mem_cons]
    omega
  · exact twin_pair (by have := trit_ok hp.1 i; omega)
theorem listsAgree : ListsAgree := fun G t r => by
  have c := (counts (k := kindOf t)).2.2
  have e : ((placing (kindOf t)).pairs.map fun p => (p.1.val, p.2.val)) = (kindOf t).pairs := by
    rw [placing, List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    have := listed.1 p hp
    exact Prod.ext (Nat.mod_eq_of_lt (by omega)) (Nat.mod_eq_of_lt (by omega))
  refine ⟨(congrArg (Prod.mk _) e).trans ?_, ?_⟩ <;> obtain ⟨_ | _ | _⟩ := t
  exacts [same.1, same.2.1, same.2.2, rfl, rfl, rfl]
theorem placingOk : PlacingOk := fun k => by
  have c := (counts (k := k)).2.2
  let G : Moulin.Engine.Setup := { n := 0, C := ∅, R := 0, home := nofun, point := nofun, t := 0, B := 0, N := 0, L := 0 }
  obtain ⟨t, rfl⟩ : ∃ t : MoulinBlock.Engine.Task G, kindOf t = k := by
    cases k; exacts [⟨⟨.make 0⟩, rfl⟩, ⟨⟨.batch ∅ 0 0 0⟩, rfl⟩, ⟨⟨.hand ∅ 0 0 0⟩, rfl⟩]
  obtain ⟨l1, l2⟩ := MoulinBlock.Engine.lists_fit (listsAgree G t Moulin.Proof.Class.c128.row).1
  generalize kindOf t = k at *
  have val {x : Name} (hx : x.Uses k) : ((placing k).spot x).1.val = k.address x / 16384 :=
    Nat.mod_eq_of_lt ((address_lt hx).trans_le c)
  refine ⟨fun x hx y hy e => address_inj hx hy ?_, fun x hx => (val hx).trans_lt (address_lt hx), fun p hp => ⟨Fin.ext
    (sides hp).1, ?_⟩, l1, l2, fun h => ?_⟩
  · have a := congrArg (·.1.val) e
    have b : k.address x % 16384 = k.address y % 16384 := congrArg (·.2.val) e
    simp only [val hx, val hy] at a
    omega
  · have m := List.idxOf_lt_length_of_mem (sides hp).2
    have l : k.pairs.length ≤ 728 := (List.length_map _).symm.trans_le l1.1
    show (k.pairs.map _)[_ % 728]? = _
    rw [Nat.mod_eq_of_lt (m.trans_le l), List.getElem?_map, List.getElem?_eq_getElem m, List.getElem_idxOf]
    rfl
  · cases k; exacts [by decide, absurd rfl h, by decide]
end Block.Joined.Placing
