import Selection.Proof.Seeds.Counting
/-! Blocks that recur often among the labels or the shown outputs. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {lam s m : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s m}
variable {α β ι : Type}

theorem factorial_pos (n : Nat) : (0 : Rat) < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [factorial]; push_cast; exact Rat.mul_pos (by have : (0 : Rat) ≤ n := Rat.natCast_nonneg; grind) ih

/-- `y ^ n / n!` -/
def term (y : Rat) (n : Nat) : Rat := y ^ n / factorial n

theorem term_nonneg {y : Rat} (hy : 0 ≤ y) (n) : 0 ≤ term y n := by
  rw [term, Rat.div_def]
  exact Rat.mul_nonneg (Rat.pow_nonneg hy) (Rat.le_of_lt (Rat.inv_pos.2 (factorial_pos n)))

theorem term_step {y ρ : Rat} (hy : 0 ≤ y) (hρ : 0 ≤ ρ) (n) : term y (n + 1) + ρ * term y n ≤ term (y + ρ) (n + 1) := by
  have b := div_le_div_right' (c := factorial (n + 1)) Rat.natCast_nonneg (pow_add_ge hy hρ n)
  have hf := factorial_pos n
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e2 : (factorial (n + 1) : Rat) = (n + 1) * factorial n := by simp only [factorial]; push_cast; rfl
  refine Rat.le_trans (Std.le_of_eq ?_) b
  simp only [term, e2]
  have : (n : Rat) + 1 ≠ 0 := by grind
  have : (factorial n : Rat) ≠ 0 := by grind
  generalize y ^ (n + 1) = A
  generalize y ^ n = B
  grind

theorem pow_mono {y z : Rat} (hy : 0 ≤ y) (h : y ≤ z) (n : Nat) : y ^ n ≤ z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hy)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hy h)))

theorem term_mono {y z : Rat} (hy : 0 ≤ y) (h : y ≤ z) (n) : term y n ≤ term z n := by
  exact div_le_div_right' Rat.natCast_nonneg (pow_mono hy h n)

theorem term_mul (y c : Rat) (n) : term (y * c) n = c ^ n * term y n := by
  have : (y * c) ^ n = c ^ n * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Rat.pow_succ, ih]; grind
  simp only [term, this, Rat.div_def, Rat.mul_assoc]

theorem expect_mapList_cons (p : ι → Prog Sig.empty β) (i is) (g : List β → Rat) :
    (mapList p (i :: is)).expect g = (p i).expect fun b => (mapList p is).expect fun bs => g (b :: bs) := by
  simp [mapList, expect_bind]

theorem tail_le {p : ι → Prog Sig.empty β} {P : β → Bool} {ρ : Rat} (h0 : 0 ≤ ρ) {is : List ι}
    (h : ∀ i ∈ is, (p i).expect (fun b => ind (P b = true)) ≤ ρ) (n : Nat) :
    (mapList p is).expect (fun bs => ind (n ≤ bs.countP P)) ≤ term (is.length * ρ) n := by
  induction is generalizing n with
  | nil => cases n <;> simp [mapList, term, factorial, ind_true, ind_false, Rat.pow_succ, Rat.div_def] <;> grind
  | cons i is ih =>
    cases n with
    | zero => simp [term, factorial, ind_true]; grind
    | succ n =>
      have ih := ih fun i hi => h i (.tail _ hi)
      have hy : 0 ≤ (is.length : Rat) * ρ := Rat.mul_nonneg Rat.natCast_nonneg h0
      rw [expect_mapList_cons]
      refine Rat.le_trans (expect_mono _ (g := fun b => term (is.length * ρ) (n + 1) +
        term (is.length * ρ) n * ind (P b = true)) fun b => ?_) ?_
      · refine Rat.le_trans (expect_mono _ (g := fun bs => ind (n + 1 ≤ bs.countP P) +
          ind (P b = true) * ind (n ≤ bs.countP P)) fun bs => ?_) ?_
        · rw [← ind_and]
          refine Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
          rw [List.countP_cons]; by_cases hb : P b <;> simp [hb] <;> omega
        · rw [expect_add, expect_mul_left]
          have := Rat.mul_le_mul_of_nonneg_left (ih n) (ind_nonneg (P b = true))
          have := ih (n + 1)
          grind
      · rw [expect_add, expect_mul_left, expect_const]
        have h1 := Rat.mul_le_mul_of_nonneg_left (h i (.head _)) (term_nonneg hy n)
        have h2 := term_step hy h0 n
        have e : ((i :: is).length : Rat) * ρ = is.length * ρ + ρ := by
          simp only [List.length_cons]; push_cast; grind
        rw [e]; grind

theorem crowd_le [DecidableEq α] {p : ι → Prog Sig.empty β} {view : β → List α} {ρ : Rat} {n : Nat} (h0 : 0 ≤ ρ)
    {is : List ι} (hn : ∀ i ∈ is, All (fun b => (view b).length ≤ n) (p i))
    (h : ∀ i ∈ is, ∀ x, (p i).expect (fun b => ind (x ∈ view b)) ≤ ρ) (ν : Nat) :
    (mapList p is).expect (fun bs => ind (∃ x, ν < bs.countP (x ∈ view ·))) ≤
      n * ρ ^ ν * term is.length (ν + 1) := by
  have hc : 0 ≤ (n : Rat) * ρ ^ ν := Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg h0)
  induction is with
  | nil => simp [mapList, term, ind_false, Rat.pow_succ, Rat.div_def]
  | cons i is ih =>
    have ih := ih (fun i hi => hn i (.tail _ hi)) fun i hi => h i (.tail _ hi)
    rw [expect_mapList_cons]
    refine expect_le_on (hn i (.head _)) fun b hb => ?_
    refine Rat.le_trans (expect_mono _ (g := fun bs => ind (∃ x, ν < bs.countP (x ∈ view ·)) +
      lsum (view b) fun x => ind (ν ≤ bs.countP (x ∈ view ·))) fun bs => ?_) ?_
    · refine Rat.le_trans (ind_mono (q := (∃ x, ν < bs.countP (x ∈ view ·)) ∨
        ∃ x ∈ view b, ν ≤ bs.countP (x ∈ view ·)) ?_) (Rat.le_trans (ind_or_le _ _) ?_)
      · rintro ⟨x, hx⟩
        rw [List.countP_cons] at hx
        by_cases hb : x ∈ view b
        · exact .inr ⟨x, hb, by simp [hb] at hx; omega⟩
        · exact .inl ⟨x, by simpa [hb] using hx⟩
      · exact Rat.add_le_add_left.2 (ind_exists_le _ _)
    · rw [expect_add, expect_lsum]
      have h1 := lsum_le_length_mul (l := view b)
        (f := fun x => (mapList p is).expect fun bs => ind (ν ≤ bs.countP (x ∈ view ·))) fun x _ =>
        tail_le h0 (fun i hi => by simpa using h i (.tail _ hi) x) ν
      have hy : (0 : Rat) ≤ is.length := Rat.natCast_nonneg
      have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hb)
        (term_nonneg (Rat.mul_nonneg hy h0) ν)
      have h3 := Rat.mul_le_mul_of_nonneg_left (term_step hy (show (0 : Rat) ≤ 1 by decide) ν) hc
      rw [term_mul] at h1 h2
      simp only [List.length_cons]; push_cast; grind

/-! ## The shown outputs are independent and uniform -/

def iid (lam n : Nat) : Prog Sig.empty (List (BitVec lam)) := mapList (fun _ => bits lam) (List.replicate n ())

theorem expect_iid_add (a b : Nat) (g : List (BitVec lam) → Rat) :
    (iid lam (a + b)).expect g = (iid lam a).expect fun x => (iid lam b).expect fun y => g (x ++ y) := by
  induction a generalizing g with
  | zero => simp [iid, mapList]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [iid, List.replicate_succ, expect_mapList_cons] at *
    simp only [ih, List.cons_append]

theorem expect_iid_one (g : List (BitVec lam) → Rat) : (iid lam 1).expect g = (bits lam).expect fun a => g [a] := by
  simp [iid, mapList, expect_bind]

theorem expect_vec_iid (n : Nat) (g : List (BitVec lam) → Rat) :
    (vec (bits lam) n).expect (fun v => g v.toList) = (iid lam n).expect g := by
  induction n generalizing g with
  | zero => simp [vec, iid, mapList]
  | succ n ih =>
    simp only [vec, expect_bind, expect_pure, Vector.toList_push, expect_iid_add, expect_iid_one]
    exact ih fun x => (bits lam).expect fun a => g (x ++ [a])

def Sym (g : List α → Rat) : Prop := ∀ l l', l.Perm l' → g l = g l'

def Paths.top : Paths → Nat
  | .opened _ => 1
  | _ => 0

def Paths.outs (m : Nat) : Paths → Nat
  | .opened _ => 0
  | .leaf _ => m
  | .node _ l r => (l.top + l.outs m) + (r.top + r.outs m)
  | .free l r => l.outs m + r.outs m

theorem Paths.outs_le (t : Paths) : t.outs m ≤ t.size m := by
  have (t : Paths) : t.top ≤ 1 := by cases t <;> simp [Paths.top]
  induction t with
  | opened => simp [Paths.outs]
  | leaf => simp [Paths.outs, Paths.size, Paths.inner, Paths.leaves]
  | node v l r il ir =>
    have := this l; have := ‹∀ t : Paths, t.top ≤ 1› r
    simp only [Paths.outs, Paths.size, Paths.inner, Paths.leaves, List.length_cons, List.length_append] at *; grind
  | free l r il ir =>
    simp only [Paths.outs, Paths.size, Paths.inner, Paths.leaves, List.length_append] at *; grind

theorem expect_pair {p q : Prog Sig.empty β} {u w : β → List (BitVec lam)} {a b : Nat}
    (hp : ∀ g, Sym g → p.expect (fun x => g (u x)) = (iid lam a).expect g)
    (hq : ∀ g, Sym g → q.expect (fun x => g (w x)) = (iid lam b).expect g) (g) (hg : Sym g) :
    p.expect (fun x => q.expect fun y => g (u x ++ w y)) = (iid lam (a + b)).expect g := by
  have e (x) : q.expect (fun y => g (x ++ w y)) = (iid lam b).expect fun y => g (x ++ y) :=
    hq (fun y => g (x ++ y)) fun _ _ h => hg _ _ (h.append_left _)
  simp only [e]
  rw [expect_iid_add]
  exact hp (fun x => (iid lam b).expect fun y => g (x ++ y)) fun _ _ h =>
    congrArg _ (funext fun _ => hg _ _ (h.append_right _))

theorem expect_fill_outs (t : Paths) :
    (∀ g, Sym g → (fill (m := m) t).expect (fun F => g F.outs) = (iid lam (t.outs m)).expect g) ∧
    ∀ g, Sym g → (fill (m := m) t).expect (fun F => g (F.shownRoot ++ F.outs)) =
      (iid lam (t.top + t.outs m)).expect g := by
  induction t with
  | opened v =>
    refine ⟨fun g _ => by simp [fill, expect_bind, Filled.outs, Paths.outs, iid, mapList], fun g _ => ?_⟩
    simp [fill, expect_bind, Filled.outs, Filled.shownRoot, Paths.outs, Paths.top, expect_iid_one]
  | leaf v =>
    constructor <;> intro g _ <;>
      simpa [fill, expect_bind, Filled.outs, Filled.shownRoot, Paths.outs, Paths.top] using expect_vec_iid m g
  | node v l r il ir =>
    have (g) (hg : Sym g) : (fill (m := m) (.node v l r)).expect (fun F => g F.outs) =
        (iid lam ((Paths.node v l r).outs m)).expect g := by
      simp only [fill, expect_bind, expect_pure, Filled.outs, Paths.outs]
      rw [← expect_pair il.2 ir.2 g hg]
      congr 1; funext a; congr 1; funext b
      refine hg _ _ ?_
      simp only [List.append_assoc]
      exact .append_left _ (List.perm_append_comm_assoc ..)
    refine ⟨this, fun g hg => ?_⟩
    simpa [fill, expect_bind, Filled.shownRoot, Paths.top] using this g hg
  | free l r il ir =>
    constructor <;> intro g hg <;>
      simpa [fill, expect_bind, Filled.outs, Filled.shownRoot, Paths.outs, Paths.top] using expect_pair il.1 ir.1 g hg

theorem expect_allOuts (ts : List Paths) (g) (hg : Sym g) :
    (drawAll (s := s) (m := m) ts).expect (fun vs => g (allOuts vs)) =
      (iid lam (ts.map (·.outs m)).sum).expect g := by
  induction ts generalizing g with
  | nil => simp [drawAll, mapList, allOuts, iid]
  | cons t ts ih =>
    simp only [drawAll, expect_mapList_cons, expect_bind, expect_pure, allOuts, List.flatMap_cons, expect_const,
      List.map_cons, List.sum_cons] at *
    have e (x) := ih (fun y => g (x ++ y)) fun _ _ h => hg _ _ (h.append_left _)
    simp only [e]
    rw [expect_iid_add]
    exact (expect_fill_outs t).1 (fun x => (iid lam _).expect fun y => g (x ++ y)) fun _ _ h =>
      congrArg _ (funext fun _ => hg _ _ (h.append_right _))

theorem iid_crowd (n ν : Nat) : (iid lam n).expect (fun l => ind (∃ x, ν < l.count x)) ≤
    (1 / 2 ^ lam) ^ ν * term n (ν + 1) := by
  have := crowd_le (p := fun _ : Unit => bits lam) (view := fun a => [a]) (n := 1) (is := List.replicate n ())
    (Rat.le_of_lt (inv_pow_pos lam)) (fun _ _ => all_of_forall (fun _ => Nat.le_refl _) _)
    (fun _ _ x => by simp only [expect_bits, List.mem_singleton]; exact Std.le_of_eq (avg_eq_bits x)) ν
  have e (l : List (BitVec lam)) (x) : l.countP (x ∈ [·]) = l.count x := by
    rw [List.count]; exact List.countP_congr fun a _ => by simp; exact eq_comm
  simp only [e] at this
  simpa [iid] using this

theorem count_flatMap_le [DecidableEq α] {view : β → List α} {n : Nat} {bs : List β} (x : α)
    (h : ∀ b ∈ bs, (view b).count x ≤ n) : (bs.flatMap view).count x ≤ n * bs.countP (x ∈ view ·) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h1 := ih fun b hb => h b (.tail _ hb)
    have h2 := h b (.head _)
    rw [List.flatMap_cons, List.count_append, List.countP_cons]
    by_cases hx : x ∈ view b
    · simp only [hx, decide_true, ite_true, Nat.mul_add]; omega
    · simpa [hx, List.count_eq_zero.2 hx] using h1

theorem inv_pow_pow (a n : Nat) : ((1 : Rat) / 2 ^ a) ^ n = 1 / 2 ^ (a * n) := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [Rat.pow_succ, ih, Nat.mul_succ, inv_pow_add]

theorem all_drawAll (ts : List Paths) :
    All (fun vs => ∀ v ∈ vs, v.2.paths ∈ ts) (drawAll (lam := lam) (s := s) (m := m) ts) :=
  (all_mapList (P := fun v : Session lam s m => v.2.paths ∈ ts) fun t ht => all_bind.2 <|
    all_of_forall (fun _ => (all_fill_paths t).bind fun F hF => by show F.paths ∈ ts; rwa [hF]) _).mono
    fun _ h => h.2

theorem crowded_le {lam' τ D ν₀ qp ν : Nat} {ts : List Paths} (h : Good labT labΛ lam' τ D ν₀ qp ts) (_ : 1 ≤ ν) :
    let M : Rat := qp * τ * (2 * D + m)
    (drawAll (m := m) ts).expect (fun vs =>
      ind (∃ x, ν₀ * ν < (allLabels labT labΛ vs).count x ∨ ν < (allOuts vs).count x)) ≤
      2 * M ^ (ν + 1) / (factorial (ν + 1) * 2 ^ (lam' * ν)) := by
  intro M
  let n := τ * (2 * D + m)
  let δ : Rat := 1 / 2 ^ lam'
  have hδ : 0 ≤ δ := Rat.le_of_lt (inv_pow_pos _)
  have hM : M = qp * n := by simp only [M, n]; push_cast; grind
  let view (v : Session lam s m) := (nodeLabels labT labΛ v.1 v.2.paths).flatten
  have h1 : (drawAll (m := m) ts).expect (fun vs => ind (∃ x, ν < vs.countP (x ∈ view ·))) ≤ δ ^ ν * term M (ν + 1) := by
    refine Rat.le_trans (crowd_le (n := n) (ρ := n * δ) (Rat.mul_nonneg Rat.natCast_nonneg hδ)
      (fun t ht => all_bind.2 <| all_of_forall (fun salt => (all_fill_paths t).bind fun F hF => ?_) _)
      (fun t ht x => ?_) ν) ?_
    · show (nodeLabels labT labΛ salt F.paths).flatten.length ≤ n
      rw [length_nodeLabels, hF]; exact h.size_le ht
    · simp only [expect_bind, expect_pure, expect_bits]
      refine Rat.le_trans (avg_mono fun salt => expect_le_on (all_fill_paths t) fun F hF => ?_)
        (Rat.le_trans (h.hits_le ht x) (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (h.size_le ht)) hδ))
      refine Rat.le_trans (ind_mono fun hx => ⟨x, ?_, rfl⟩) (ind_exists_le _ fun y => x = y)
      simpa only [view, hF] using hx
    · have := Rat.mul_le_mul_of_nonneg_left
        (term_mono Rat.natCast_nonneg (Rat.natCast_le_natCast.2 h.length) (ν + 1))
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.pow_nonneg (n := ν) (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hδ)))
      rw [hM, term_mul]
      have e : ((n : Rat) * δ) ^ ν = δ ^ ν * n ^ ν := by
        have := term_mul n δ ν
        have := factorial_pos ν
        simp only [term] at *; grind
      rw [e] at this ⊢
      rw [Rat.pow_succ]; grind
  have h2 : (drawAll (s := s) (m := m) ts).expect (fun vs => ind (∃ x : BitVec lam, ν < (allOuts vs).count x)) ≤
      δ ^ ν * term M (ν + 1) := by
    rw [expect_allOuts ts (fun l => ind (∃ x, ν < l.count x)) fun _ _ hp => by simp only [hp.count_eq]]
    have hN : (ts.map (·.outs m)).sum ≤ qp * n := by
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right n h.length)
      have : ∀ t ∈ ts, t.outs m ≤ n := fun t ht => Nat.le_trans t.outs_le (h.size_le ht)
      clear h h1
      induction ts with
      | nil => simp
      | cons t ts ih =>
        have := ih fun t ht => this t (.tail _ ht)
        have := ‹∀ u ∈ t :: ts, _› t (.head _)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    have hN' := Rat.natCast_le_natCast.2 hN
    rw [Rat.natCast_mul, ← hM] at hN'
    refine Rat.le_trans (iid_crowd _ ν) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (pow_mono (Rat.le_of_lt (inv_pow_pos _)) (inv_pow_anti h.le) ν) (term_nonneg Rat.natCast_nonneg _)) ?_)
    exact Rat.mul_le_mul_of_nonneg_left (term_mono Rat.natCast_nonneg hN' _) (Rat.pow_nonneg hδ)
  refine Rat.le_trans (expect_mono_on (all_drawAll ts) (g := fun vs => ind (∃ x, ν < vs.countP (x ∈ view ·)) +
    ind (∃ x : BitVec lam, ν < (allOuts vs).count x)) fun vs hv => Rat.le_trans (ind_mono ?_) (ind_or_le _ _)) ?_
  · rintro ⟨x, hx | hx⟩
    · have := count_flatMap_le (view := view) x fun v hv' => (h.apart _ (hv v hv') v.1).count_le x
      exact .inl ⟨x, Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hx this)⟩
    · exact .inr ⟨x, hx⟩
  · rw [expect_add]
    have e : 2 * M ^ (ν + 1) / (factorial (ν + 1) * 2 ^ (lam' * ν)) = 2 * (δ ^ ν * term M (ν + 1)) := by
      have := factorial_pos (ν + 1)
      have : (0 : Rat) < 2 ^ (lam' * ν) := Rat.pow_pos (by decide)
      simp only [δ, inv_pow_pow, term]; grind
    grind

end Selection.Seeds
