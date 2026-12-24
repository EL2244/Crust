import MoulinProg.CFacts
/-! Columns read from the row of all products, and interpolation over renamed points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]
theorem c_block_get {α : Type} {f : Nat → List α} {k : Nat} : ∀ {A : Nat}, (∀ a, a < A → (f a).length = k) →
    ((List.range A).flatMap f).length = A * k ∧ ∀ a i, a < A → i < k → ((List.range A).flatMap f)[k * a + i]? = (f a)[i]?
  | 0, _ => ⟨by simp, fun _ _ h => nomatch h⟩
  | A + 1, h => by
    obtain ⟨l, g⟩ := c_block_get (A := A) fun a ha => h a (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, l, h A (by omega), Nat.succ_mul], fun a i ha hi => ?_⟩
    by_cases c : a < A
    · rw [List.getElem?_append_left (by rw [l, Nat.mul_comm A]; exact Packed.place_lt c hi), g a i c hi]
    · obtain rfl : a = A := by omega
      rw [List.getElem?_append_right (by rw [l, Nat.mul_comm]; omega), l, Nat.mul_comm, Nat.add_sub_cancel_left]
theorem colOf_le : ∀ (l : List (Nat × Nat)) (e p b : Nat), (colOf l e p b).2.2.1 ≤ 972
  | [], _, _, _ => Nat.zero_le _
  | _ :: l, _, _, _ => by rw [colOf]; split; exact Nat.min_le_right ..; exact colOf_le l ..
/-- An entry of a column, read from the row of all products. -/
theorem entry_flat {α : Type} (pr : Nat → List α) {j : Nat} (hj : j < 972) : ∀ (l : List (Nat × Nat)) (e b n : Nat) (pre : List α),
    (List.range n).map (fun k => (pr (b + k)).length) = Grid.spread l → ∀ z, z = colOf l e pre.length b →
    Grid.entry pr j ((Grid.cols 972 l b).getD e (0, 0, 0)) =
      if j < z.2.2.1 then (pre ++ (List.range n).flatMap fun k => pr (b + k))[z.1 + z.2.1 * j]?.map fun p => (z.2.2.2, p) else none
  | [], _, _, _, _, _, _, rfl => by simp [Grid.cols, Grid.entry, colOf]
  | (N, k) :: l, e, b, n, pre, h, z, hz => by
    have ln := congrArg List.length h
    rw [Grid.spread, List.flatMap_cons] at h ln
    rw [List.length_map, List.length_range, List.length_append, List.length_replicate] at ln
    obtain ⟨n, rfl⟩ : ∃ n', n = N + n' := ⟨_, ln⟩
    rw [List.range_add, List.map_append, List.map_map] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    obtain ⟨f1, f2⟩ := c_block_get (f := fun r => pr (b + r)) (k := k) (A := N) fun r hr =>
      List.eq_of_mem_replicate (h1 ▸ List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)
    obtain ⟨c1, c2⟩ := c_block_get (f := fun a => (List.range k).map fun i => (b + 972 * a, b + N, i)) (k := k) (A := (N + 971) / 972) fun _ _ => by simp
    rw [List.range_add, List.flatMap_append, List.flatMap_map, List.getD_eq_getElem?_getD]
    show Grid.entry pr j ((((List.range ((N + 971) / 972)).flatMap fun a => (List.range k).map fun i => (b + 972 * a, b + N, i)) ++ Grid.cols 972 l (b + N))[e]?.getD _) = _
    rw [colOf] at hz
    dsimp only at hz
    split at hz
    · next c =>
      have k0 : 0 < k := Nat.pos_of_ne_zero fun z => by rw [z] at c; omega
      have i := Nat.mod_lt e k0
      have := c2 (e / k) (e % k) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) i
      rw [Nat.div_add_mod, List.getElem?_map, List.getElem?_range i] at this
      rw [List.getElem?_append_left (by omega), this, hz]
      simp only [Option.map_some, Option.getD_some, Grid.entry]
      generalize e / k = a
      by_cases d : 972 * a + j < N
      · have := Packed.place_lt d i
        rw [if_pos (by omega), if_pos (by omega), show pre.length + k * (972 * a) + e % k + k * j = pre.length + (k * (972 * a + j) + e % k) by
          rw [Nat.mul_add]; omega, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by rw [f1, Nat.mul_comm N]; exact this), f2 _ _ d i, Nat.add_assoc]
      · rw [if_neg (by omega), if_neg (by omega)]
    · rw [List.getElem?_append_right (by omega), c1, ← List.getD_eq_getElem?_getD, ← List.append_assoc,
        entry_flat pr hj l _ (b + N) n (pre ++ (List.range N).flatMap fun r => pr (b + r)) (by simpa only [Function.comp_def, Nat.add_assoc, Grid.spread] using h2) z
          (by rw [List.length_append, f1]; exact hz)]
      simp only [Nat.add_assoc]
/-- A place of the model is the entry of the row. -/
theorem row_place (D : RowD) (γ : EP) {pr : Nat → List (FP × FP)} {R : Nat} (h : (List.range R).map (fun k => (pr k).length) = Grid.spread D.l)
    (hn : ((List.range R).flatMap pr).length = D.n) (hu : ∀ t, (D.u t, D.v t) = ((List.range R).flatMap pr).getD t (0, 0)) {n t e : Nat}
    (hc : D.col e = colOf D.l (t % n) 0 0) :
    (Grid.place 972 n D.l pr t).elim (0, 0) (fun p => (γ ^ (D.w0 + p.1 + 1) * XP.emb p.2.1, XP.emb p.2.2)) =
      (D.wt γ e * XP.emb (D.get D.u e (t / n)), XP.emb (D.get D.v e (t / n))) := by
  have z : ((0, 0) : EP × EP) = (D.wt γ e * XP.emb 0, XP.emb 0) := by rw [XP.hom.zero, Lean.Grind.Semiring.mul_zero]
  have b : (D.col e).2.2.1 ≤ 972 := hc ▸ colOf_le D.l (t % n) 0 0
  rw [Grid.place, RowD.get, RowD.get]
  split
  · next c =>
    rw [entry_flat pr c D.l _ 0 R [] (by simpa only [Nat.zero_add] using h) _ hc]
    simp only [Nat.zero_add, List.nil_append]
    by_cases d : t / n < (D.col e).2.2.1 ∧ (D.col e).1 + (D.col e).2.1 * (t / n) < D.n
    · have := hu ((D.col e).1 + (D.col e).2.1 * (t / n))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hn ▸ d.2), Option.getD_some] at this
      rw [if_pos d.1, if_pos d, if_pos d, List.getElem?_eq_getElem (hn ▸ d.2), ← this]; rfl
    · rw [if_neg d, if_neg d, ← z]
      split
      · rw [List.getElem?_eq_none (l := (List.range R).flatMap pr) (by omega)]; rfl
      · rfl
  · rw [if_neg (by omega), if_neg (by omega), ← z]; rfl
theorem c_flat_length {α : Type} {pr : Nat → List α} {R : Nat} {l : List (Nat × Nat)} (h : (List.range R).map (fun k => (pr k).length) = Grid.spread l) :
    ((List.range R).flatMap pr).length = (l.map fun s => s.1 * s.2).sum := by
  rw [List.length_flatMap, h, Grid.spread]
  clear h
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.flatMap_cons, List.sum_append, ih, List.sum_replicate_nat, List.map_cons, List.sum_cons]
theorem c_row_at {α : Type} (D : RowD) (γ : EP) {pr : Nat → List α} (G : α → FP × FP) {R : Nat}
    (h : (List.range R).map (fun k => (pr k).length) = Grid.spread D.l) (hn : (D.l.map fun s => s.1 * s.2).sum = D.n)
    {F} (hF : F = (List.range R).flatMap fun k => (pr k).map G) (hu : ∀ t, D.u t = (F.getD t (0, 0)).1 ∧ D.v t = (F.getD t (0, 0)).2) {n t e : Nat}
    (hc : D.col e = colOf D.l (t % n) 0 0) :
    (Grid.place 972 n D.l pr t).elim 0 (fun p => γ ^ (D.w0 + p.1 + 1) * XP.emb (G p.2).1) = D.wt γ e * XP.emb (D.get D.u e (t / n)) ∧
    (Grid.place 972 n D.l pr t).elim 0 (fun p => XP.emb (G p.2).2) = XP.emb (D.get D.v e (t / n)) := by
  have h' : (List.range R).map (fun k => ((pr k).map G).length) = Grid.spread D.l := by simpa only [List.length_map] using h
  have := row_place D γ h' ((c_flat_length h').trans hn) (fun t => hF ▸ Prod.ext (hu t).1 (hu t).2) hc
  rw [Grid.place_map] at this
  revert this
  cases Grid.place 972 n D.l pr t <;> exact fun h => Prod.mk.inj h

section
variable {F : Type} [Lean.Grind.Field F]
theorem interp_pts {pt pt' : Nat → F} {S : List Nat} (h : ∀ i ∈ S, pt i = pt' i) (v : Nat → F) (x : F) : interp pt S v x = interp pt' S v x :=
  lsum_congr fun i hi => congrArg (· * v i) (lprod_congr fun j hj => by rw [h i hi, h j (List.mem_filter.1 hj).1])
theorem interp_perm {pt : Nat → F} {S S' : List Nat} (h : S.Perm S') (v : Nat → F) (x : F) : interp pt S v x = interp pt S' v x := by
  unfold interp lag
  rw [lsum_perm h]
  exact lsum_congr fun i _ => by rw [lprod_perm (h.filter _)]
theorem interp_map {pt : Nat → F} {S : List Nat} {g : Nat → Nat} (h : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) (v : Nat → F) (x : F) :
    interp pt (S.map g) v x = interp (fun j => pt (g j)) S (fun j => v (g j)) x := by
  unfold interp lag
  rw [lsum_map]
  refine lsum_congr fun i hi => ?_
  rw [List.filter_map, lprod_map, List.filter_congr (q := fun j => decide (j ≠ i)) fun j hj => by
    simp only [Function.comp_def, decide_eq_decide]; exact ⟨fun a b => a (b ▸ rfl), fun a b => a (h j hj i hi b)⟩]
end
/-- The exponent of point j of the first fold. -/
def expo (M j : Nat) : Nat := if j < M then 2 * j else 2 * (j - M) + 1
theorem expo_perm {M : Nat} (h : 1 ≤ M) : (List.range (2 * M - 1)).Perm ((List.range (2 * M - 1)).map (expo M)) := by
  refine (List.perm_ext_iff_of_nodup List.nodup_range (List.pairwise_map.2 (List.nodup_range.imp fun ne e => ne (by
    unfold expo at e; split at e <;> split at e <;> omega)))).2 fun a => ?_
  · rw [List.mem_map, List.mem_range]
    refine ⟨fun ha => ?_, fun ⟨j, hj, e⟩ => ?_⟩
    · by_cases c : a % 2 = 0
      · exact ⟨a / 2, List.mem_range.2 (by omega), by unfold expo; rw [if_pos (by omega)]; omega⟩
      · exact ⟨M + a / 2, List.mem_range.2 (by omega), by unfold expo; rw [if_neg (by omega)]; omega⟩
    · have := List.mem_range.1 hj
      unfold expo at e; split at e <;> omega
end Threshold.JPf
