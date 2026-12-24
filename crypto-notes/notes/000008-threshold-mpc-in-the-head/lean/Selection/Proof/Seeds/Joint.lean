import Selection.Proof.Seeds.Counting
/-! The hidden calls of one tree, with all values drawn from the root down. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {lam s m : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s m}

abbrev Calls (lam : Nat) := List (Call lam lam)

def zipCalls (k : BitVec lam) (xs ys : List (BitVec lam)) : Calls lam := List.zipWith (fun x y => ⟨k, x, y⟩) xs ys

def uroot (p : BitVec lam → Prog Sig.empty (Calls lam)) : Prog Sig.empty (BitVec lam × Calls lam) :=
  (bits lam).bind fun a => (p a).bind fun H => .pure (a, H)

theorem expect_uroot (p : BitVec lam → Prog Sig.empty (Calls lam)) (g) :
    (uroot p).expect g = avg fun a => (p a).expect fun H => g (a, H) := by
  simp only [uroot, expect_bind, expect_pure, expect_bits]

variable (labT labΛ) (salt : BitVec s)

def gen : Paths → BitVec lam → Prog Sig.empty (Calls lam)
  | .opened _, _ => .pure []
  | .leaf v, k => (vec (bits lam) m).bind fun o => .pure (zipCalls k (labΛ salt v).toList o.toList)
  | .node v l r, k => (uroot (gen l)).bind fun x => (uroot (gen r)).bind fun y =>
      .pure (⟨k, (labT salt v)[0], x.1⟩ :: ⟨k, (labT salt v)[1], y.1⟩ :: (x.2 ++ y.2))
  | .free l r, _ => (uroot (gen l)).bind fun x => (uroot (gen r)).bind fun y => .pure (x.2 ++ y.2)

def labs : Paths → List (BitVec lam)
  | .opened _ => []
  | .leaf v => (labΛ salt v).toList
  | .node v l r => (labT salt v)[0] :: (labT salt v)[1] :: (labs l ++ labs r)
  | .free l r => labs l ++ labs r

theorem toList_two (c : Blocks lam 2) : c.toList = [c[0], c[1]] :=
  List.ext_getElem (by simp) fun i h _ => by
    match i, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, h => simp at h; omega

theorem labs_perm (t : Paths) : (labs labT labΛ salt t).Perm (nodeLabels labT labΛ salt t).flatten := by
  rw [List.perm_iff_count]
  intro x
  induction t <;>
    simp_all [labs, nodeLabels, labelsOf, Paths.inner, Paths.leaves, toList_two, List.count_cons] <;> omega

theorem length_labs (t : Paths) : (labs labT labΛ salt t).length = t.size m := by
  rw [(labs_perm ..).length_eq, length_nodeLabels]

theorem fill_top (t : Paths) (h : ∀ v, t ≠ .opened v) : All (·.top = bits lam) (fill (m := m) t) :=
  (all_fill_paths t).mono fun F hF => by
    cases F with
    | opened v => exact absurd hF.symm (h v)
    | _ => rfl

theorem fill_calls (t : Paths) :
    (∀ k g, (fill t).expect (fun F => (F.calls labT labΛ salt k).expect g) = (gen labT labΛ salt t k).expect g) ∧
    ∀ g, (fill t).expect (fun F => F.top.expect fun a => (F.calls labT labΛ salt a).expect fun H => g (a, H)) =
      (uroot (gen labT labΛ salt t)).expect g := by
  have step {t : Paths} (ht : ∀ v, t ≠ .opened v) (h : ∀ k g, (fill t).expect
      (fun F => (F.calls labT labΛ salt k).expect g) = (gen labT labΛ salt t k).expect g) (g) :
      (fill t).expect (fun F => F.top.expect fun a => (F.calls labT labΛ salt a).expect fun H => g (a, H)) =
      (uroot (gen labT labΛ salt t)).expect g := by
    rw [expect_congr_on (fill_top t ht) (g := fun F => avg fun a => (F.calls labT labΛ salt a).expect fun H => g (a, H))
      fun F hF => by rw [hF, expect_bits], expect_avg_comm, expect_uroot]
    exact avg_congr fun a => h a _
  have two {l r : Paths} (il : ∀ g, (fill l).expect (fun F => F.top.expect fun a =>
        (F.calls labT labΛ salt a).expect fun H => g (a, H)) = (uroot (gen labT labΛ salt l)).expect g)
      (ir : ∀ g, (fill r).expect (fun F => F.top.expect fun a =>
        (F.calls labT labΛ salt a).expect fun H => g (a, H)) = (uroot (gen labT labΛ salt r)).expect g)
      (G : _ → _ → Rat) :
      ((fill l).expect fun A => (fill r).expect fun B => A.top.expect fun a => B.top.expect fun b =>
        (A.calls labT labΛ salt a).expect fun H => (B.calls labT labΛ salt b).expect fun H' => G (a, H) (b, H')) =
      (uroot (gen labT labΛ salt l)).expect fun x => (uroot (gen labT labΛ salt r)).expect fun y => G x y := by
    rw [← il]
    congr 1; funext A
    rw [expect_comm]
    congr 1; funext a
    simp only [← ir]
    rw [expect_comm (A.calls labT labΛ salt a)]
    congr 1; funext B
    exact expect_comm ..
  induction t with
  | opened v =>
    constructor <;> intros <;>
      simp [fill, gen, Filled.calls, Filled.top, expect_bind, expect_uroot, expect_bits]
  | leaf v =>
    refine (fun h => ⟨h, step nofun h⟩) fun k g => ?_
    simp [fill, gen, Filled.calls, expect_bind, zipCalls]
  | node v l r il ir =>
    refine (fun h => ⟨h, step nofun h⟩) fun k g => ?_
    simp only [fill, gen, Filled.calls, expect_bind, expect_pure]
    exact two il.2 ir.2 fun x y => g (⟨k, (labT salt v)[0], x.1⟩ :: ⟨k, (labT salt v)[1], y.1⟩ :: (x.2 ++ y.2))
  | free l r il ir =>
    refine (fun h => ⟨h, step nofun h⟩) fun k g => ?_
    simp only [fill, gen, Filled.calls, expect_bind, expect_pure]
    exact two il.2 ir.2 fun x y => g (x.2 ++ y.2)

theorem all_uroot {p : BitVec lam → Prog Sig.empty (Calls lam)} {P : Calls lam → Prop} (h : ∀ k, All P (p k)) :
    All (fun x => P x.2) (uroot p) := by
  refine all_bind.2 (all_of_forall (fun k => all_bind.2 ((h k).mono fun _ h => ?_)) _)
  exact h

theorem zip_inp (k : BitVec lam) {xs ys} (h : xs.length = ys.length) : (zipCalls k xs ys).map (·.inp) = xs :=
  List.ext_getElem (by simp [zipCalls, h]) (by simp [zipCalls])
theorem zip_out (k : BitVec lam) {xs ys} (h : xs.length = ys.length) : (zipCalls k xs ys).map (·.out) = ys :=
  List.ext_getElem (by simp [zipCalls, h]) (by simp [zipCalls])
theorem zip_key {k : BitVec lam} {xs ys} : ∀ c ∈ zipCalls k xs ys, c.key = k := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hc
  simp [zipCalls]

theorem all_gen_inp (t k) : All (·.map (·.inp) = labs labT labΛ salt t) (gen labT labΛ salt t k) := by
  induction t generalizing k with
  | opened => rfl
  | leaf v => exact all_bind.2 (all_of_forall (fun o => zip_inp k (by simp)) _)
  | node v l r il ir =>
    exact (all_uroot il).bind fun x hx => (all_uroot ir).bind fun y hy => by
      show List.map _ _ = _
      simp only [List.map_cons, List.map_append, hx, hy, labs]
  | free l r il ir =>
    exact (all_uroot il).bind fun x hx => (all_uroot ir).bind fun y hy => by
      show List.map _ _ = _
      simp only [List.map_append, hx, hy, labs]

theorem expect_vec_hits (y : BitVec lam) (n : Nat) :
    (vec (bits lam) n).expect (fun o => hits Eq y o.toList) = n * (1 / 2 ^ lam) := by
  induction n with
  | zero => simp [vec, hits]
  | succ n ih =>
    simp only [vec, expect_bind, expect_pure, Vector.toList_push, hits_append, expect_add, expect_const, ih,
      expect_bits]
    simp only [hits, lsum_cons, lsum_nil, Rat.add_zero, avg_eq_bits]
    push_cast; grind

theorem expect_vec_prs (n : Nat) :
    (vec (bits lam) n).expect (fun o => prs Eq o.toList) = (n * (n - 1) / 2 : Nat) * (1 / 2 ^ lam) := by
  induction n with
  | zero => simp [vec, prs]
  | succ n ih =>
    have e : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => rfl
      | succ n => simp only [Nat.add_sub_cancel]; rw [← Nat.add_mul_div_right _ _ (by decide : 0 < 2)]; congr 1; grind
    simp only [vec, expect_bind, expect_pure, Vector.toList_push, prs_append, expect_add, expect_const, ih,
      expect_bits, avg_lsum, e]
    simp only [prs, hits, lsum_cons, lsum_nil, Rat.add_zero, avg_eq_bits, lsum_const, Vector.length_toList, expect_const,
      avg_const]
    push_cast; grind

/-- Each output is uniform, whatever the root. -/
theorem gen_outs (y t k) : (gen labT labΛ salt t k).expect (fun H => hits Eq y (H.map (·.out))) ≤
    (labs labT labΛ salt t).length * (1 / 2 ^ lam) := by
  induction t generalizing k with
  | opened => simp [gen, labs, hits]
  | leaf v =>
    simp only [gen, expect_bind, expect_pure, labs]
    rw [show (fun o : Blocks lam m => hits Eq y ((zipCalls k (labΛ salt v).toList o.toList).map (·.out))) =
      fun o => hits Eq y o.toList from funext fun o => by rw [zip_out k (by simp)], expect_vec_hits]
    simp
  | node v l r il ir =>
    have hl := avg_le il
    have hr := avg_le ir
    simp only [gen, expect_bind, expect_pure, labs, List.map_cons, List.map_append, hits_cons, hits_append, expect_add,
      expect_const, expect_uroot, avg_eq_bits, List.length_cons, List.length_append]
    push_cast; grind
  | free l r il ir =>
    have hl := avg_le il
    have hr := avg_le ir
    simp only [gen, expect_bind, expect_pure, labs, List.map_append, hits_append, expect_add,
      expect_const, expect_uroot, List.length_append]
    push_cast; grind

abbrev Clash (c c' : Call lam lam) : Prop := c.clash c' = true

theorem ind_clash_le (c c' : Call lam lam) :
    ind (Clash c c') ≤ ind (c.key = c'.key) * (ind (c.inp = c'.inp) + ind (c.out = c'.out)) := by
  have : Clash c c' ↔ c.key = c'.key ∧ (c.inp = c'.inp ∨ c.out = c'.out) := by simp [Clash, Call.clash]
  rw [ind_congr this, ind_and]
  exact Rat.mul_le_mul_of_nonneg_left (ind_or_le _ _) (ind_nonneg _)

/-- A call with a fresh key. -/
theorem fresh_key (x y : BitVec lam) (H : Calls lam) : avg (fun k => hits Clash ⟨k, x, y⟩ H) ≤
    1 / 2 ^ lam * (hits Eq x (H.map (·.inp)) + hits Eq y (H.map (·.out))) := by
  simp only [hits, avg_lsum, lsum_map, ← lsum_add, ← lsum_mul_left]
  refine lsum_mono fun c _ => Rat.le_trans (avg_mono fun k => ind_clash_le _ c) ?_
  simp only [avg_mul_right, eq_comm (b := c.key), avg_eq_bits]
  exact Rat.le_refl

theorem hits_same_key (c : Call lam lam) {k} {H : Calls lam} (h : ∀ c ∈ H, c.key = k) :
    hits Clash c H ≤ ind (c.key = k) * (hits Eq c.inp (H.map (·.inp)) + hits Eq c.out (H.map (·.out))) := by
  simp only [hits, lsum_map, ← lsum_add, ← lsum_mul_left]
  exact lsum_mono fun c' hc => h c' hc ▸ ind_clash_le c c'

/-- A fixed call against a tree with a uniform root. -/
theorem gen_hits (c : Call lam lam) (t) : avg (fun k => (gen labT labΛ salt t k).expect (hits Clash c)) ≤
    1 / 2 ^ lam * (hits Eq c.inp (labs labT labΛ salt t) + (labs labT labΛ salt t).length * (1 / 2 ^ lam)) := by
  induction t with
  | opened => simp [gen, labs, hits]
  | leaf v =>
    simp only [gen, expect_bind, expect_pure, labs]
    refine Rat.le_trans (avg_mono fun k => expect_mono _ fun o => hits_same_key c (k := k) zip_key) ?_
    have e1 (k) (o : Blocks lam m) := zip_inp k (xs := (labΛ salt v).toList) (ys := o.toList) (by simp)
    have e2 (k) (o : Blocks lam m) := zip_out k (xs := (labΛ salt v).toList) (ys := o.toList) (by simp)
    simp only [e1, e2, expect_mul_left, expect_add, expect_const, expect_vec_hits, avg_mul_right, avg_eq_bits,
      Vector.length_toList]
    exact Rat.le_refl
  | node v l r il ir =>
    have own (x : BitVec lam) : avg (fun k => avg fun a => ind (Clash c ⟨k, x, a⟩)) ≤
        1 / 2 ^ lam * (ind (c.inp = x) + 1 / 2 ^ lam) := by
      refine Rat.le_trans (avg_mono fun k => avg_mono fun a => ind_clash_le c _) ?_
      simp only [avg_mul_left, avg_mul_right, avg_add, avg_const, avg_eq_bits]
      exact Rat.le_refl
    have h0 := own (labT salt v)[0]
    have h1 := own (labT salt v)[1]
    simp only [gen, expect_bind, expect_pure, labs, hits_cons, hits_append, expect_add,
      expect_const, expect_uroot, avg_add, avg_const, List.length_cons, List.length_append]
    push_cast; grind
  | free l r il ir =>
    simp only [gen, expect_bind, expect_pure, labs, hits_append, expect_add,
      expect_const, expect_uroot, avg_add, avg_const, List.length_append]
    push_cast; grind

end Selection.Seeds
