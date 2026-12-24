import Selection.Proof.Seeds.Joint
/-! Clashes among the hidden calls. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {lam s m : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s m}

/-- The number of pairs of calls with a common node. -/
def Paths.within (m : Nat) (t : Paths) : Nat := t.inner.length + t.leaves.length * (m * (m - 1) / 2)

theorem add_le {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind

theorem prs_zip (k : BitVec lam) {xs : List (BitVec lam)} (h : xs.Nodup) (ys) :
    prs Clash (zipCalls k xs ys) ≤ prs Eq ys := by
  induction xs generalizing ys with
  | nil => exact prs_nonneg _ _
  | cons x xs ih =>
    cases ys with
    | nil => exact Rat.le_refl
    | cons y ys =>
      have ⟨hx, hn⟩ := List.nodup_cons.1 h
      have h1 : hits Clash ⟨k, x, y⟩ (zipCalls k xs ys) ≤ hits Eq y ys := by
        clear ih h hn
        induction xs generalizing ys with
        | nil => exact hits_nonneg ..
        | cons x' xs ih =>
          cases ys with
          | nil => exact Rat.le_refl
          | cons y' ys =>
            have := ih ys fun h => hx (.tail _ h)
            have hne : x ≠ x' := fun e => hx (e ▸ .head _)
            have : ind (Clash ⟨k, x, y⟩ ⟨k, x', y'⟩) ≤ ind (y = y') := ind_mono (by simp [Clash, Call.clash, hne])
            show _ + hits Clash _ (zipCalls k xs ys) ≤ _ + hits Eq y ys
            grind
      exact add_le h1 (ih hn ys)

variable (salt : BitVec s)

theorem cross_le (l r : Paths) :
    ((uroot (gen labT labΛ salt l)).expect fun x => (uroot (gen labT labΛ salt r)).expect fun y =>
      lsum x.2 fun c => hits Clash c y.2) ≤
    1 / 2 ^ lam * (lsum (labs labT labΛ salt l) (fun a => hits Eq a (labs labT labΛ salt r)) +
      (labs labT labΛ salt l).length * ((labs labT labΛ salt r).length * (1 / 2 ^ lam))) := by
  refine expect_le_on (all_uroot (all_gen_inp labT labΛ salt l)) fun x hx => ?_
  rw [expect_lsum, ← hx, ← lsum_const, ← lsum_add, ← lsum_mul_left, lsum_map]
  refine lsum_mono fun c _ => ?_
  rw [expect_uroot]
  exact gen_hits labT labΛ salt c r

theorem gen_prs (t : Paths) (hT : ∀ v ∈ t.inner, (labT salt v).toList.Nodup)
    (hΛ : ∀ v ∈ t.leaves, (labΛ salt v).toList.Nodup) :
    (uroot (gen labT labΛ salt t)).expect (fun x => prs Clash x.2) ≤
      1 / 2 ^ lam * (prs Eq (labs labT labΛ salt t) + t.within m +
        (labs labT labΛ salt t).length * ((labs labT labΛ salt t).length * (1 / 2 ^ lam)) / 2) := by
  have hε := inv_pow_pos lam
  induction t with
  | opened => simp [gen, labs, prs, expect_uroot, Paths.within, Paths.inner, Paths.leaves]; grind
  | leaf v =>
    rw [expect_uroot]
    refine avg_le fun k => ?_
    simp only [gen, expect_bind, expect_pure, labs, Paths.within, Paths.inner, Paths.leaves]
    refine Rat.le_trans (expect_mono _ fun o => prs_zip k (hΛ v (.head _)) _) ?_
    rw [expect_vec_prs]
    have h1 := Rat.mul_nonneg (Rat.le_of_lt hε) (prs_nonneg Eq (labΛ salt v).toList)
    have h2 := Rat.mul_nonneg (Rat.le_of_lt hε) (Rat.mul_nonneg (Rat.natCast_nonneg (a := m))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt hε)))
    simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.one_mul, Vector.length_toList]
    generalize ((m * (m - 1) / 2 : Nat) : Rat) = c
    grind
  | free l r il ir =>
    have il := il (fun v h => hT v (List.mem_append_left _ h)) fun v h => hΛ v (List.mem_append_left _ h)
    have ir := ir (fun v h => hT v (List.mem_append_right _ h)) fun v h => hΛ v (List.mem_append_right _ h)
    have hc := cross_le (labT := labT) (labΛ := labΛ) salt l r
    rw [expect_uroot]
    simp only [gen, expect_bind, expect_pure, labs, prs_append, expect_add, expect_const, avg_const, Paths.within,
      Paths.inner, Paths.leaves, List.length_append] at *
    generalize m * (m - 1) / 2 = c at *
    push_cast at *; grind
  | node v l r il ir =>
    have il := il (fun v h => hT v (.tail _ (List.mem_append_left _ h))) fun v h => hΛ v (List.mem_append_left _ h)
    have ir := ir (fun v h => hT v (.tail _ (List.mem_append_right _ h))) fun v h => hΛ v (List.mem_append_right _ h)
    have hc := cross_le (labT := labT) (labΛ := labΛ) salt l r
    have hne : (labT salt v)[0] ≠ (labT salt v)[1] := by simpa [toList_two] using hT v (.head _)
    have own : avg (fun k => (uroot (gen labT labΛ salt l)).expect fun x => (uroot (gen labT labΛ salt r)).expect
        fun y => ind (Clash ⟨k, (labT salt v)[0], x.1⟩ ⟨k, (labT salt v)[1], y.1⟩)) ≤ 1 / 2 ^ lam := by
      refine avg_le fun k => expect_le _ fun x => ?_
      refine Rat.le_trans (expect_mono _ (g := fun y => ind (x.1 = y.1)) fun y =>
        ind_mono (by simp [Clash, Call.clash, hne])) ?_
      simp [expect_uroot, avg_eq_bits]
    have same (x) (t : Paths) : avg (fun k => (uroot (gen labT labΛ salt t)).expect fun y => hits Clash ⟨k, x, y.1⟩ y.2) ≤
        1 / 2 ^ lam * (hits Eq x (labs labT labΛ salt t) + (labs labT labΛ salt t).length * (1 / 2 ^ lam)) := by
      rw [← expect_avg_comm]
      refine Rat.le_trans (expect_mono_on (all_uroot (all_gen_inp labT labΛ salt t)) (g := fun y => 1 / 2 ^ lam *
        (hits Eq x (labs labT labΛ salt t) + hits Eq y.1 (y.2.map (·.out)))) fun y hy => hy ▸ fresh_key ..) ?_
      rw [expect_mul_left, expect_add, expect_const, expect_uroot]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (avg_le fun k => gen_outs labT labΛ salt k t k))
        (Rat.le_of_lt hε)
    have other (x) (u t : Paths) : avg (fun k => (uroot (gen labT labΛ salt u)).expect fun z =>
        (uroot (gen labT labΛ salt t)).expect fun y => hits Clash ⟨k, x, z.1⟩ y.2) ≤
        1 / 2 ^ lam * (hits Eq x (labs labT labΛ salt t) + (labs labT labΛ salt t).length * (1 / 2 ^ lam)) :=
      avg_le fun k => expect_le _ fun z => by rw [expect_uroot]; exact gen_hits labT labΛ salt ⟨k, x, z.1⟩ t
    have h1 := same (labT salt v)[0] l
    have h2 := other (labT salt v)[0] l r
    have h3 := other (labT salt v)[1] r l
    have h4 := same (labT salt v)[1] r
    simp only [expect_comm (uroot (gen labT labΛ salt r))] at h3
    have h5 := Rat.mul_nonneg (Rat.le_of_lt hε) (ind_nonneg ((labT salt v)[0] = (labT salt v)[1]))
    have h6 := Rat.mul_nonneg (Rat.le_of_lt hε) (Rat.le_of_lt hε)
    rw [expect_uroot]
    simp only [gen, expect_bind, expect_pure, labs, prs, hits_cons, hits_append, prs_append, expect_add, expect_const,
      avg_add, avg_const, Paths.within, Paths.inner, Paths.leaves, List.length_append, List.length_cons]
    refine Rat.le_trans (add_le (add_le own (add_le h1 h2)) (add_le (add_le h3 h4) (add_le (add_le il ir) hc))) ?_
    simp only [Paths.within]
    generalize m * (m - 1) / 2 = c
    generalize (1 : Rat) / 2 ^ lam = ε at h5 h6 ⊢
    clear own same other h1 h2 h3 h4 hc il ir
    push_cast; grind

/-! ## Sessions -/

variable (labT labΛ) in
def ses (t : Paths) : Prog Sig.empty (Calls lam) :=
  (bits s).bind fun salt => (uroot (gen labT labΛ salt t)).bind fun x => .pure x.2

theorem expect_cons {ι β : Type} (p : ι → Prog Sig.empty β) (i is) (g : List β → Rat) :
    (mapList p (i :: is)).expect g = (p i).expect fun b => (mapList p is).expect fun bs => g (b :: bs) := by
  simp [mapList, expect_bind]

theorem expect_sessions (ts : List Paths) (g : Calls lam → Rat) :
    (drawAll ts).expect (fun vs => (hiddenAll labT labΛ vs).expect g) =
      (mapList (ses labT labΛ) ts).expect fun Hs => g Hs.flatten := by
  induction ts generalizing g with
  | nil => simp [drawAll, hiddenAll, mapList]
  | cons t ts ih =>
    simp only [drawAll, hiddenAll, ses, expect_cons, expect_bind, expect_pure, List.flatten_cons] at *
    congr 1; funext salt
    rw [← (fill_calls labT labΛ salt t).2]
    congr 1; funext F
    rw [expect_comm]
    congr 1; funext a
    rw [expect_comm]
    congr 1; funext H
    exact ih fun R => g (H ++ R)

variable {lam' τ D ν₀ qp : Nat} {ts : List Paths}

theorem hits_perm {α : Type} (R : α → α → Prop) (a) {l l' : List α} (h : l.Perm l') : hits R a l = hits R a l' :=
  lsum_perm h _

theorem ses_length (t : Paths) : All (·.length = t.size m) (ses labT labΛ t) :=
  all_bind.2 <| all_of_forall (fun salt => (all_uroot (all_gen_inp labT labΛ salt t)).bind fun x hx => by
    show x.2.length = _
    rw [← length_labs labT labΛ salt, ← hx, List.length_map]) _

theorem ses_hits (h : Good labT labΛ lam' τ D ν₀ qp ts) {t} (ht : t ∈ ts) (c) :
    (ses labT labΛ t).expect (hits Clash c) ≤ (τ * (2 * D + m) : Nat) * (2 * (1 / 2 ^ lam * (1 / 2 ^ lam'))) := by
  have hε := Rat.le_of_lt (inv_pow_pos lam)
  have hδ := Rat.le_of_lt (inv_pow_pos lam')
  simp only [ses, expect_bind, expect_pure, expect_bits, expect_uroot]
  refine Rat.le_trans (avg_mono fun salt => gen_hits labT labΛ salt c t) ?_
  simp only [avg_mul_left, avg_add, length_labs, avg_const, hits_perm _ _ (labs_perm ..)]
  have h1 := Rat.mul_le_mul_of_nonneg_left (h.hits_le ht c.inp) hε
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (inv_pow_anti h.le)
    (Rat.natCast_nonneg (a := t.size m))) hε
  have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (h.size_le ht)) (Rat.mul_nonneg hε hδ)
  grind

theorem ses_prs (h : Good labT labΛ lam' τ D ν₀ qp ts) (h₀ : 1 ≤ ν₀) {t} (ht : t ∈ ts) :
    let n : Rat := (τ * (2 * D + m) : Nat)
    (ses labT labΛ t).expect (prs Clash) ≤ 1 / 2 ^ lam * (τ * (D + (m * (m - 1) / 2 : Nat)) + n * (ν₀ - 1) / 2) +
      n * n * (1 / 2 ^ lam * (1 / 2 ^ lam')) := by
  intro n
  have hε := Rat.le_of_lt (inv_pow_pos lam)
  have hδ := Rat.le_of_lt (inv_pow_pos lam')
  simp only [ses, expect_bind, expect_pure, expect_bits]
  refine avg_le fun salt => ?_
  have ha := h.apart t ht salt
  refine Rat.le_trans (gen_prs salt t
    (fun v hv => ha.1 _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
    fun v hv => ha.1 _ (List.mem_append_right _ (List.mem_map_of_mem hv))) ?_
  have h1 := prs_le_of_count (l := labs labT labΛ salt t) fun x => by
    rw [(labs_perm ..).count_eq]; exact ha.count_le x
  have hn : (t.size m : Rat) ≤ n := Rat.natCast_le_natCast.2 (h.size_le ht)
  have hz : (0 : Rat) ≤ t.size m := Rat.natCast_nonneg
  have h2 : (t.within m : Rat) ≤ τ * (D + (m * (m - 1) / 2 : Nat)) := by
    have := Nat.add_le_add (h.inner t ht) (Nat.mul_le_mul_right (m * (m - 1) / 2) (h.leaves t ht))
    have := Rat.natCast_le_natCast.2 this
    simp only [Paths.within]
    generalize m * (m - 1) / 2 = c at *
    push_cast at *; grind
  have hν : (0 : Rat) ≤ ν₀ - 1 := by have := Rat.natCast_le_natCast.2 h₀; push_cast at this; grind
  have h3 := Rat.mul_le_mul_of_nonneg_right hn hν
  have h4 : (t.size m : Rat) * t.size m ≤ n * n :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hn hz) (Rat.mul_le_mul_of_nonneg_left hn (Rat.le_trans hz hn))
  have h5 := Rat.mul_le_mul_of_nonneg_right h4 (Rat.mul_nonneg hε hε)
  have hnn := Rat.mul_nonneg (Rat.le_trans hz hn) (Rat.le_trans hz hn)
  have h6 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (inv_pow_anti h.le) hε) hnn
  have h7 := Rat.mul_nonneg hnn (Rat.mul_nonneg hε hδ)
  have h8 := Rat.mul_le_mul_of_nonneg_left (show prs Eq (labs labT labΛ salt t) + t.within m ≤
    τ * (D + (m * (m - 1) / 2 : Nat)) + n * (ν₀ - 1) / 2 by rw [length_labs] at h1; grind) hε
  rw [length_labs]
  grind

theorem sessions_prs {ι : Type} {p : ι → Prog Sig.empty (Calls lam)} {n : Nat} {a b : Rat} (hb : 0 ≤ b) {is : List ι}
    (hn : ∀ i ∈ is, All (·.length ≤ n) (p i)) (h1 : ∀ i ∈ is, ∀ c, (p i).expect (hits Clash c) ≤ n * (2 * b))
    (h2 : ∀ i ∈ is, (p i).expect (prs Clash) ≤ a + n * n * b) :
    (∀ c, (mapList p is).expect (fun Hs => hits Clash c Hs.flatten) ≤ is.length * (n * (2 * b))) ∧
    (mapList p is).expect (fun Hs => prs Clash Hs.flatten) ≤ is.length * a + is.length * is.length * (n * n * b) := by
  induction is with
  | nil => simp [mapList, hits, prs]
  | cons i is ih =>
    have ⟨i1, i2⟩ := ih (fun i hi => hn i (.tail _ hi)) (fun i hi => h1 i (.tail _ hi)) fun i hi => h2 i (.tail _ hi)
    have h2 := h2 i (.head _)
    have h3 : ((p i).expect fun H => (mapList p is).expect fun Hs => lsum H fun c => hits Clash c Hs.flatten) ≤
        n * (is.length * (n * (2 * b))) := by
      refine expect_le_on (hn i (.head _)) fun H hH => ?_
      rw [expect_lsum]
      exact Rat.le_trans (lsum_le_length_mul fun c _ => i1 c) (Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.2 hH) (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by grind))))
    simp only [expect_cons, List.flatten_cons, hits_append, prs_append, expect_add, expect_const, List.length_cons]
    refine ⟨fun c => ?_, ?_⟩
    · have := i1 c
      have := h1 i (.head _) c
      push_cast; grind
    · push_cast; grind

theorem pairs_le {lam' τ D ν₀ qp : Nat} {ts : List Paths} (h : Good labT labΛ lam' τ D ν₀ qp ts) (h₀ : 1 ≤ ν₀) :
    let M : Rat := qp * τ * (2 * D + m)
    (drawAll ts).expect (fun vs => (hiddenAll labT labΛ vs).expect fun H => ind (clashes H [] = true)) ≤
      (qp * τ * (D + (m * (m - 1) / 2 : Nat)) + M * (ν₀ - 1) / 2) / 2 ^ lam + M ^ 2 / 2 ^ (lam + lam') := by
  intro M
  have hε := Rat.le_of_lt (inv_pow_pos lam)
  have hb := Rat.mul_nonneg hε (Rat.le_of_lt (inv_pow_pos lam'))
  rw [expect_sessions]
  refine Rat.le_trans (expect_mono _ fun Hs => ind_clashes_le _) (Rat.le_trans (sessions_prs hb
    (fun t ht => (ses_length t).mono fun H hH => hH ▸ h.size_le ht) (fun t ht => ses_hits h ht)
    fun t ht => ses_prs h h₀ ht).2 ?_)
  have hq : (ts.length : Rat) ≤ qp := Rat.natCast_le_natCast.2 h.length
  have hz : (0 : Rat) ≤ ts.length := Rat.natCast_nonneg
  have hν : (0 : Rat) ≤ ν₀ - 1 := by have := Rat.natCast_le_natCast.2 h₀; push_cast at this; grind
  have hM : M = qp * (τ * (2 * D + m) : Nat) := by simp only [M]; push_cast; grind
  have e (x : Rat) (k : Nat) : x / 2 ^ k = x * (1 / 2 ^ k) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  rw [hM, e (_ + _), e (_ ^ 2), inv_pow_add]
  generalize ((m * (m - 1) / 2 : Nat)) = c
  generalize τ * (2 * D + m) = n
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have ha : (0 : Rat) ≤ 1 / 2 ^ lam * (τ * (D + c) + n * (ν₀ - 1) / 2) := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := τ))
      (Rat.add_nonneg (Rat.natCast_nonneg (a := D)) (Rat.natCast_nonneg (a := c)))
    have := Rat.mul_nonneg hn hν
    exact Rat.mul_nonneg hε (by grind)
  have h1 := Rat.mul_le_mul_of_nonneg_right hq ha
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hq hz)
    (Rat.mul_le_mul_of_nonneg_left hq (Rat.le_trans hz hq))) (Rat.mul_nonneg (Rat.mul_nonneg hn hn) hb)
  generalize (1 : Rat) / 2 ^ lam = ε at *
  generalize (1 : Rat) / 2 ^ lam' = δ at *
  grind

end Selection.Seeds
