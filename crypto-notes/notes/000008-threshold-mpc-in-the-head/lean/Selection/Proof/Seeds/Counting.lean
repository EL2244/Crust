import Faest.Proof.ProbFat
import Selection.Proof.Seeds.Filled
/-! Counting pairs, and the labels of a list of nodes. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {lam s m : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s m}
variable {α β ι : Type}

/-- The number of elements related to `a`. -/
noncomputable def hits (R : α → α → Prop) (a : α) (l : List α) : Rat := lsum l fun b => ind (R a b)

/-- The number of related pairs. -/
noncomputable def prs (R : α → α → Prop) : List α → Rat
  | [] => 0
  | a :: l => hits R a l + prs R l

theorem hits_nonneg (R : α → α → Prop) (a l) : 0 ≤ hits R a l := lsum_nonneg fun _ _ => ind_nonneg _
theorem hits_append (R : α → α → Prop) (a l l') : hits R a (l ++ l') = hits R a l + hits R a l' := lsum_append ..
theorem hits_cons (R : α → α → Prop) (a b l) : hits R a (b :: l) = ind (R a b) + hits R a l := rfl

theorem prs_nonneg (R : α → α → Prop) (l) : 0 ≤ prs R l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih => have := hits_nonneg R a l; simp only [prs]; grind

theorem prs_append (R : α → α → Prop) (l l') :
    prs R (l ++ l') = prs R l + prs R l' + lsum l fun a => hits R a l' := by
  induction l with
  | nil => simp [prs]
  | cons a l ih => simp only [List.cons_append, prs, ih, hits_append, lsum_cons]; grind

theorem hits_eq [DecidableEq α] (a : α) (l) : hits Eq a l = l.count a := by
  induction l with
  | nil => simp [hits]
  | cons b l ih =>
    rw [hits_cons, ih, List.count_cons]
    by_cases h : a = b
    · subst h; simp [ind_true]; grind
    · have : ¬b = a := fun e => h e.symm
      simp [ind_false h, this]

theorem two_prs (l : List α) : 2 * prs Eq l + l.length = lsum l fun a => hits Eq a l := by
  induction l with
  | nil => simp [prs]
  | cons a l ih =>
    have e : lsum l (fun b => ind (b = a)) = hits Eq a l := lsum_congr fun _ _ => ind_congr eq_comm
    simp only [prs, lsum_cons, hits_cons, lsum_add, e, ← ih, ind_true trivial, List.length_cons]
    push_cast; grind

theorem prs_le_of_count [DecidableEq α] {l : List α} {n : Nat} (h : ∀ a, l.count a ≤ n) :
    prs Eq l ≤ l.length * ((n : Rat) - 1) / 2 := by
  have h1 := two_prs l
  have h2 : (lsum l fun a => hits Eq a l) ≤ l.length * (n : Rat) :=
    lsum_le_length_mul fun a _ => by rw [hits_eq]; exact Rat.natCast_le_natCast.2 (h a)
  grind

theorem ind_clashes_le (H : List (Call lam lam)) : ind (clashes H [] = true) ≤ prs (fun c c' => c.clash c' = true) H := by
  induction H with
  | nil => simp [clashes, prs, ind_false]
  | cons c H ih =>
    simp only [clashes, List.append_nil, Bool.or_eq_true, List.any_eq_true, prs]
    have := ind_or_le (∃ x, x ∈ H ∧ c.clash x = true) (clashes H [] = true)
    have h2 : _ ≤ hits (fun c c' : Call lam lam => c.clash c' = true) c H := ind_exists_le H fun x => c.clash x = true
    grind

theorem count_flatten_le [DecidableEq α] {ls : List (List α)} (h : ∀ l ∈ ls, l.Nodup) (x : α) :
    ls.flatten.count x ≤ ls.countP (x ∈ ·) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have h1 := ih fun l hl => h l (.tail _ hl)
    have h2 := List.nodup_iff_count.1 (h l (.head _)) x
    rw [List.flatten_cons, List.count_append, List.countP_cons]
    by_cases hx : x ∈ l
    · simp [hx]; omega
    · simp [hx, List.count_eq_zero.2 hx]; omega

theorem Apart.count_le {ls : List (List (BitVec lam))} {n} (h : Apart ls n) (x) : ls.flatten.count x ≤ n :=
  Nat.le_trans (count_flatten_le h.1 x) (h.2 x)

theorem length_labelsOf (lab : Labels lam s m) (salt nodes) :
    (labelsOf lab salt nodes).flatten.length = nodes.length * m := by
  induction nodes with
  | nil => simp [labelsOf]
  | cons v l ih => simp only [labelsOf, List.map_cons, List.flatten_cons, List.length_append] at *; simp [ih]; grind

theorem Spread.hits_le {lab : Labels lam s m} {lam'} (h : Spread lab lam') (x nodes) :
    avg (fun salt => hits Eq x (labelsOf lab salt nodes).flatten) ≤ nodes.length * m * (1 / 2 ^ lam') := by
  induction nodes with
  | nil => simp [labelsOf, hits]
  | cons v l ih =>
    have e (salt) : hits Eq x (lab salt v).toList = lsum (List.finRange m) fun b => ind (x = (lab salt v)[b]) := by
      rw [show (lab salt v).toList = (List.finRange m).map fun b => (lab salt v)[b] from
        List.ext_getElem (by simp) (by simp), hits, lsum_map]
    have h1 : avg (fun salt => hits Eq x (lab salt v).toList) ≤ m * (1 / 2 ^ lam') := by
      simp only [e, avg_lsum]
      have := lsum_le_length_mul (l := List.finRange m) (c := 1 / 2 ^ lam')
        (f := fun b => avg fun salt => ind (x = (lab salt v)[b])) fun b _ => by
          have := h v b x
          simp only [prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, expect_bits, beq_iff_eq] at this
          simpa only [eq_comm] using this
      simpa using this
    simp only [labelsOf, List.map_cons, List.flatten_cons, hits_append, avg_add, List.length_cons] at *
    push_cast; grind

/-- The number of hidden calls. -/
def Paths.size (m : Nat) (t : Paths) : Nat := t.inner.length * 2 + t.leaves.length * m

theorem length_nodeLabels (salt t) : (nodeLabels labT labΛ salt t).flatten.length = t.size m := by
  simp only [nodeLabels, List.flatten_append, List.length_append, length_labelsOf, Paths.size]

variable {lam' τ D ν₀ qp : Nat} {ts : List Paths}

theorem Good.size_le (h : Good labT labΛ lam' τ D ν₀ qp ts) {t} (ht : t ∈ ts) : t.size m ≤ τ * (2 * D + m) := by
  have h1 := h.inner t ht
  have h2 := Nat.mul_le_mul_right m (h.leaves t ht)
  simp only [Paths.size]; grind

theorem Good.hits_le (h : Good labT labΛ lam' τ D ν₀ qp ts) {t} (ht : t ∈ ts) (x) :
    avg (fun salt => hits Eq x (nodeLabels labT labΛ salt t).flatten) ≤ t.size m * (1 / 2 ^ lam') := by
  have h2 := h.spreadΛ.hits_le x t.leaves
  have h1 : avg (fun salt => hits Eq x (labelsOf labT salt t.inner).flatten) ≤
      t.inner.length * (2 : Nat) * (1 / 2 ^ lam') := by
    by_cases e : t.inner = []
    · simp [e, labelsOf, hits]
    · exact (h.spreadT t ht e).hits_le x _
  simp only [nodeLabels, List.flatten_append, hits_append, avg_add, Paths.size]
  push_cast at *; grind

theorem all_fill_paths (t : Paths) : All (·.paths = t) (fill (lam := lam) (m := m) t) := by
  induction t with
  | opened v => exact all_bind.2 (all_of_forall (fun _ => rfl) _)
  | leaf v => exact all_bind.2 (all_of_forall (fun _ => rfl) _)
  | node v l r il ir =>
    exact il.bind fun a ha => ir.bind fun b hb => by show Paths.node _ _ _ = _; rw [ha, hb]
  | free l r il ir =>
    exact il.bind fun a ha => ir.bind fun b hb => by show Paths.free _ _ = _; rw [ha, hb]

theorem avg_eq_bits (x : BitVec lam) : avg (fun a => ind (x = a)) = 1 / 2 ^ lam := by
  have := avg_ind_eq x
  simp only [card_bitVec] at this; push_cast at this
  simpa only [eq_comm] using this

theorem inv_pow_pos (n : Nat) : (0 : Rat) < 1 / 2 ^ n := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.2 (Rat.pow_pos (by decide))

theorem inv_pow_add (a b : Nat) : (1 : Rat) / 2 ^ (a + b) = 1 / 2 ^ a * (1 / 2 ^ b) := by
  induction b with
  | zero => simp; grind
  | succ b ih =>
    have e (n : Nat) : (1 : Rat) / 2 ^ (n + 1) = 1 / 2 ^ n * (1 / 2) := by
      have : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
      rw [Rat.pow_succ]; grind
    rw [← Nat.add_assoc, e, e, ih, Rat.mul_assoc]

theorem inv_pow_anti {a b : Nat} (h : a ≤ b) : (1 : Rat) / 2 ^ b ≤ 1 / 2 ^ a := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => have := inv_pow_pos ‹_›; rw [Nat.succ_eq_add_one, inv_pow_add]; grind

end Selection.Seeds
