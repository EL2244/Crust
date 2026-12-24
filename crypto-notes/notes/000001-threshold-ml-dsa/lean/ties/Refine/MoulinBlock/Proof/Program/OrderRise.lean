import Refine.MoulinBlock.Proof.Program.OrderBase
/-! # Places rise along each round -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Ord
open Classical _root_.Block.Joined.Layout _root_.MoulinUnaided.Box _root_.Block.Joined.Placing
variable {k : Kind}

theorem first_lt {s s' : ℕ} (h : s < s') : k.first s < k.first s' := by
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  unfold Kind.first; rcases hc with e | e <;> rw [e] <;> omega
theorem twins_few : k.twinsAt ≤ 656 := by
  have := (counts (k := k)).2.2
  unfold Kind.cts Kind.plainAt at this; omega
theorem laterAt_spec {v : ℕ} {x} (h : laterAt k v = some x) :
    x.1.Uses k ∧ 0 < x.2.val ∧ k.c * x.2.val < x.1.size ∧ k.rowAt x.1 x.2 = v := by
  unfold laterAt at h
  split_ifs at h with e
  obtain rfl := Option.some.inj h
  exact e.choose_spec
theorem copyAt_spec {a : ℕ} {x} (h : copyAt k a = some x) :
    (Mask.copy x.1 x.2.1 x.2.2).Uses k ∧ 16384 * (3 * x.1.val + x.2.2.val % 3) + (1363 * x.2.1.val + x.2.2.val / 3) = a := by
  unfold copyAt at h
  split_ifs at h with e
  obtain rfl := Option.some.inj h
  exact e.choose_spec
theorem key_place {r : RowId} {u : Fin r.size} (hr : r.Uses k) (hu : k.c * u.val < r.size) (l : Fin 3) :
    pl k (.tie (.key r u l)) = [if k.Deals then 1 else 0, k.first (k.rowAt r u / 16384), k.rowAt r u % 16384, l.val] := by
  have lane := row_lane (j := 0) hr hu ⟨by omega, fun _ => by omega⟩
  have a := at_lt lane
  have b := (copies_le (k := k)).1.trans twins_few
  rw [at_div] at a
  show [_, (k.atPlace (k.rowAt r u) 0 / 16384) % 656, k.atPlace (k.rowAt r u) 0 % 16384, _] = _
  rw [at_div, at_mod, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
theorem links_pre : Pre k [if k.Deals then 1 else 0] (links k) := by
  refine .flat (fun x => [k.first (k.rowAt x.1 x.2 / 16384), k.rowAt x.1 x.2 % 16384]) (fun x hx => ?_) ?_
  · obtain ⟨v, -, hv⟩ := List.mem_filterMap.1 hx
    obtain ⟨h1, -, h3, -⟩ := laterAt_spec hv
    exact .map (fun l => [l.val]) (fun l _ => key_place h1 h3 l)
      ((List.pairwise_lt_finRange 3).imp fun h => lt_at [] _ _ h)
  · refine List.pairwise_filterMap.2 (List.pairwise_lt_range.imp fun {v v'} h x hx y hy t t' => ?_)
    rw [(laterAt_spec hx).2.2.2, (laterAt_spec hy).2.2.2]
    rcases (show v / 16384 < v' / 16384 ∨ v / 16384 = v' / 16384 ∧ v % 16384 < v' % 16384 by omega) with e | ⟨e, e'⟩
    · exact lt_at [] _ _ (first_lt e)
    · rw [e]; exact lt_at [_] _ _ e'
theorem copies_pre : Pre .block [3] ((copies .block).map fun x => .tie (.copy x.1 x.2.1 x.2.2)) := by
  have b : Kind.block.copies + 12 ≤ 656 := twins_few (k := .block)
  refine .map (fun x => [Kind.block.copies + 3 * x.1.val + x.2.2.val % 3, 1363 * x.2.1.val + x.2.2.val / 3]) (fun x _ => ?_) ?_
  · have := x.1.2; have := x.2.1.2; have := x.2.2.2
    show [3, (16384 * (Kind.block.copies + 3 * x.1.val + x.2.2.val % 3) + (1363 * x.2.1.val + x.2.2.val / 3)) / 16384 % 656,
      (16384 * (Kind.block.copies + 3 * x.1.val + x.2.2.val % 3) + (1363 * x.2.1.val + x.2.2.val / 3)) % 16384] = [3, _, _]
    have o : 1363 * x.2.1.val + x.2.2.val / 3 < 16384 := by omega
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt o, Nat.mul_add_mod, Nat.mod_eq_of_lt o, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega)]
  · refine List.pairwise_filterMap.2 (List.pairwise_lt_range.imp fun {v v'} h x hx y hy => ?_)
    have a := (copyAt_spec hx).2; have a' := (copyAt_spec hy).2
    have := x.2.1.2; have := x.2.2.2; have := y.2.1.2; have := y.2.2.2
    simp only [List.cons_lt_cons_iff, List.lt_irrefl, and_false, or_false]; omega
theorem key3_pre : Pre k [if k = .reshare then 3 else 1] (keyTies 3) :=
  .ties (fun i => [i / 3, 3 + i % 3]) (fun i hi => by
    simp only [pl, maskAt, Lab.place, RowId.at, Fin.val_ofNat, RowId.size]
    rw [if_neg (by omega), if_pos (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl)
    fun _ _ h _ => two_lt (by decide) h
theorem key6_pre : Pre k [0] (keyTies 6) :=
  .ties (fun i => [i / 3, 6 + i % 3]) (fun i hi => by
    simp only [pl, maskAt, Lab.place, RowId.at, Fin.val_ofNat, RowId.size]
    rw [if_neg (by omega), if_neg (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl)
    fun _ _ h _ => two_lt (by decide) h
theorem tag_pre : Pre k [if k = .keygen then 0 else if k = .reshare then 4 else 2] tagTies :=
  .run 0 fun i hi => by
    simp only [pl, maskAt, Lab.place, RowId.at, Fin.val_ofNat, RowId.size]
    rw [Nat.mod_eq_of_lt hi, Nat.zero_add]; rfl
theorem pair_pre (n : NumId) : Pre k ((if k = .keygen then 5 else 7) :: n.no) (pairTies n) :=
  .run 0 fun i hi => by
    simp only [pl, Lab.place, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt hi, Nat.zero_add]
theorem len_le (c : Cmp) (r : ℕ) : c.len r ≤ 23 := by
  have g : c.g ≤ 23 := by cases c <;> simp [Cmp.g]
  have p : 0 < 2 ^ r := by positivity
  unfold Cmp.len
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul p).2 (by omega))
theorem round_one {r : ℕ} (hr : r < 5) (c : Cmp) :
    Pre k (roundItem k (c.at.1 + r) :: c.at.2) (ties (c.len r - 1) fun t => .blind (roundBlind c r t)) :=
  .ties (fun t => [t / 2, 0 + t % 2]) (fun t ht => by
    have := len_le c r
    simp only [pl, roundBlind, Lab.place, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega), Nat.zero_add])
    fun _ _ h _ => two_lt (by decide) h
theorem round_pre {r f : ℕ} (hr : r < 5) {cs : List Cmp} {q : List ℕ} (g : Cmp → ℕ) (hc : ∀ c ∈ cs, c.at = (f, q ++ [g c]))
    (hg : cs.Pairwise fun a b => g a < g b) : Pre k (roundItem k (f + r) :: q) (roundTies cs r) :=
  .flat₁ g (fun c h => by have := round_one (k := k) hr c; rwa [hc c h] at this) hg
theorem tries_pre {r : ℕ} (hr : r < 5) :
    Pre k [roundItem k (5 + r)] (each 238 fun a => roundTies (cmpsOf a) r) := .each fun a ha => by
  refine round_pre (q := [a]) hr (fun c => c.at.2.getLastD 0) (fun c hc => ?_) ?_
  · simp only [cmpsOf, List.mem_append, List.mem_map] at hc
    obtain ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ := hc <;> simp [Cmp.at, tn_no (show a < 238 by omega)]
  · simp [cmpsOf, Cmp.at, List.finRange_succ]
theorem join_one {a : ℕ} (ha : a < 238) (c : Fin 2) {A B l r} (h : ∀ x ∈ joinPairs l r, Splits A B x) :
    Pre k [if A = {3, 4, 5, 6} then 2 else 3, a, c, if A = {1, 2} then 1 else 0]
      ((joinPairs l r).map fun x => .tie (.blind (.join (tn a) c (setOf (x.1 ||| x.2))))) :=
  .map (fun x => [x.1, x.2]) (fun x hx => by
    obtain ⟨h1, h2, h3⟩ := h x hx
    simp only [pl, Lab.place, h1, Option.elim, h2, h3, tn_no ha]; rfl) (pairs_rise l r)
theorem joins5_pre : Pre k [3] (each 238 fun a => joinTies a [(96, 24), (6, 1)]) := .each fun a ha =>
  .flat₁ (·.val) (fun c _ => .flat₁ (fun j => if j.1 = 6 then 1 else 0) (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact join_one (by omega) c splits_a
    · exact join_one (by omega) c splits_b) (by decide)) (List.pairwise_lt_finRange 2)
theorem joins6_pre : Pre k [2] (each 238 fun a => joinTies a [(120, 7)]) := .each fun a ha =>
  .flat₁ (·.val) (fun c _ => .flat₁ (fun _ => 0) (fun j hj => by
    obtain rfl := List.mem_singleton.1 hj
    exact join_one (by omega) c splits_c) (by simp)) (List.pairwise_lt_finRange 2)
theorem twin_side (τ : Factors) (i : ℕ) {q : List ℕ} (h0 : pl k (.tie (.left τ)) = q ++ [0]) (h1 : pl k (.tie (.right τ)) = q ++ [1]) :
    pl k (.tie (if i % 2 = 0 then .left τ else .right τ)) = q ++ [0 + i % 2] := by
  split_ifs with e
  · rw [h0, e]
  · rw [h1, show i % 2 = 1 by omega]
theorem gate_pre {n c item : ℕ} (hc : c + n ≤ 3201) {m : ℕ → ℕ} (hm : ∀ i, m i = c + i)
    (h : ∀ t i, c ≤ i → i < c + n → ((RowId.gate t).at k i).2 = [item, t.val, i]) :
    Pre k [item] (each 238 fun a => ties n fun i => maskAt (.gate (tn a)) (m i)) := .each fun a ha => .run c fun i hi => by
  simp only [pl, maskAt, Lab.place, Fin.val_ofNat, RowId.size, hm]
  rw [Nat.mod_eq_of_lt (by omega), h _ _ (by omega) (by omega), tn_no (by omega)]; rfl

theorem Pre.as {e c : ℕ} {l} (h : Pre k [e] l) (he : e = c) : Pre k [c] l := he ▸ h
theorem block_rising (V : View) (n : ℕ) : (round V n).Pairwise fun x y => pl .block x < pl .block y := by
  have ky : ¬ Kind.block.Deals := by simp [Kind.Deals]
  unfold round
  split
  · have l := links_pre (k := .block); rw [if_neg ky] at l
    refine (((((((l.under.add (c := 1) (key3_pre.as (by simp))).add (c := 2) (tag_pre.as (by simp))).add copies_pre).add (c := 4) ?_).add (c := 5) ?_).add
      (c := 6) ?_).add (c := 7) ?_).1
    · exact .ties (fun i => [i / 2, 0 + i % 2]) (fun i hi => by
        refine twin_side _ i (q := [4, i / 2]) ?_ ?_ <;> simp only [pl, Lab.place, Fin.val_ofNat] <;>
          rw [Nat.mod_eq_of_lt (show i / 2 < 670400 by omega)] <;> rfl) fun _ _ h _ => two_lt (by decide) h
    · exact gate_pre (c := 3072) (by decide) (fun _ => rfl) fun t i h1 h2 => by
        simp only [RowId.at]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · exact .each fun a ha => .run 3 fun i hi => by
        simp only [pl, maskAt, Lab.place, RowId.at, Fin.val_ofNat]
        rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega), tn_no (by omega)]; rfl
    · exact .each fun a ha => .each fun u hu => by
        have e : (numOf a u).no = [a, u] := by
          unfold numOf; split_ifs <;> simp only [NumId.no, Fin.val_ofNat, tn_no (show a < 238 by omega)] <;> congr 2 <;> omega
        have := pair_pre (k := .block) (numOf a u); rwa [e, if_neg (by simp)] at this
  · refine (((key6_pre.under.add (c := 1) ?_).add (c := 2) ((tries_pre (r := 0) (by decide)).as (by simp [roundItem]))).add joins5_pre).1
    exact .run 0 fun i hi => by
      simp only [pl, Lab.place, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt hi, Nat.zero_add]; rfl
  · refine (((Pre.under (c := 0) ?_).add (c := 1) ((tries_pre (r := 1) (by decide)).as (by simp [roundItem]))).add joins6_pre).1
    exact gate_pre (c := 0) (m := fun i => i) (by decide) (fun _ => (Nat.zero_add _).symm) fun t i h1 h2 => by
      simp only [RowId.at]; rw [if_pos (by omega)]
  · refine ((Pre.under (c := 0) ?_).add (c := 1) ((tries_pre (r := 2) (by decide)).as (by simp [roundItem]))).1
    exact gate_pre (c := 2816) (by decide) (fun _ => rfl) fun t i h1 h2 => by
      simp only [RowId.at]; rw [if_neg (by omega), if_pos (by omega)]
  · exact (tries_pre (r := 3) (by decide)).1
  · exact (tries_pre (r := 4) (by decide)).1
  · exact (Pre.each (p := []) fun a ha => Pre.map (s := List.finRange 2) (f := fun c => .good (.try (tn a) c)) (fun c => [c.val])
      (fun c _ => by simp only [pl, Lab.place, tn_no (show a < 238 by omega)]; rfl)
      ((List.pairwise_lt_finRange 2).imp fun h => lt_at [] _ _ h)).1
  · refine ((Pre.under (c := 0) (.each fun a ha => ?_)).add (c := 1) (.each fun a ha => ?_)).1 <;> split_ifs
    · exact .ties (fun _ => []) (fun i _ => by
        simp only [pl, maskAt, Lab.place, RowId.at, Fin.val_ofNat, RowId.size, tn_no (show a < 238 by omega)]; rfl)
        fun _ _ _ _ => by omega
    · exact .nil
    · exact .run 0 fun i hi => by
        simp only [pl, maskAt, Lab.place, RowId.at, Fin.val_ofNat, RowId.size, tn_no (show a < 238 by omega)]
        rw [Nat.mod_eq_of_lt hi, Nat.zero_add]; rfl
    · exact .nil
  · exact .nil

end Refine.MoulinBlock.Prog.Ord
