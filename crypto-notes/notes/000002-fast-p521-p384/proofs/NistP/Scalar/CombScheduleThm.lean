import NistP.Scalar.CombSchedule
import NistP.Scalar.CombTermThm
import NistP.Scalar.CombTestThm
import NistP.Scalar.CombLastThm

/-!
# From combs as terms to schedules and back: theorems
-/
namespace NistP
open Sched

section Steps
variable {A : Type*} [AddCommGroup A] {G H : A} {n x y : ℕ} {sg : Bool} {T : ℕ → ℕ → A} {env : List A}

/-- The step computes the term `c`, and is not exceptional exactly if `c` adds no exception to `P`. -/
def Makes (n : ℕ) (sg : Bool) (x : ℕ) (G : A) (T : ℕ → ℕ → A) (y : ℕ) (env : List A) (s : Step) (c : Comb)
    (P : Prop) : Prop :=
  s.eval T y env = c.val sg x • G ∧ (c.Ok n sg x ↔ P ∧ s.Ok T y env)

variable (hn : n % 2 = 1) (hG : addOrderOf G = n) {a b r : Comb} {i j k : ℕ}
include hn hG

theorem makes_dbl (ha : env.getD i 0 = a.val sg x • G) :
    Makes n sg x G T y env (.dbl i) (.dbl a) (a.Ok n sg x) := by
  refine ⟨by rw [eval_dbl, ha, Comb.val, two_mul, add_smul], ?_⟩
  rw [ok_dbl, ha, ← add_smul, ← two_mul, ← nzMod_iff hG]
  exact ⟨fun h => ⟨h, Comb.Ok.nzMod hn h⟩, fun h => h.1⟩

omit hn in
theorem makes_add (ha : env.getD i 0 = a.val sg x • G) (hb : env.getD j 0 = b.val sg x • G) :
    Makes n sg x G T y env (.add i j) (.add a b) (a.Ok n sg x ∧ b.Ok n sg x) :=
  ⟨by rw [eval_add, ha, hb, Comb.val, add_smul],
    by rw [ok_add, ha, hb, ← addOkZ_iff hG, Comb.Ok, and_assoc]⟩

theorem makes_dblAdd (ha : env.getD i 0 = a.val sg x • G) (hb : env.getD j 0 = b.val sg x • G) (o : Bool) :
    Makes n sg x G T y env (.dblAdd i j o) (.dblAdd a b o) (a.Ok n sg x ∧ b.Ok n sg x) := by
  refine ⟨by rw [eval_dblAdd, ha, hb, Comb.val, two_mul, add_smul, add_smul], ?_⟩
  cases o
  · rw [ok_dblAdd, ha, hb, ← dblAddOkZ_iff hG, Comb.Ok, and_assoc]
  · rw [ok_dblAdd_opp, ha, hb, ← sub_ne_zero (a := a.val sg x • G) (b := b.val sg x • G), ← sub_smul,
      ← add_smul, ← add_smul, ← two_mul]
    simp only [← nzMod_iff hG, Comb.Ok]
    have := @Comb.Ok.nzMod n sg x hn
    tauto

theorem makes_quadAdd (ha : env.getD i 0 = a.val sg x • G) (hb : env.getD j 0 = b.val sg x • G) :
    Makes n sg x G T y env (.quadAdd i j) (.quadAdd a b) (a.Ok n sg x ∧ b.Ok n sg x) := by
  refine ⟨by rw [eval_quadAdd, ha, hb, Comb.val, add_smul, mul_smul], ?_⟩
  rw [ok_quadAdd, ha, hb, ← sub_ne_zero (b := b.val sg x • G), ← sub_ne_zero (b := -_), sub_neg_eq_add,
    ← mul_smul, ← mul_smul, ← sub_smul, ← add_smul]
  simp only [← nzMod_iff hG, Comb.Ok]
  have := @Comb.Ok.nzMod n sg x hn
  have := @NzMod.two_mul n hn (a.val sg x)
  tauto

omit hn in
theorem makes_col (hr : env.getD k 0 = r.val sg x • G) (ha : env.getD i 0 = a.val sg x • G)
    (hb : env.getD j 0 = b.val sg x • G) :
    Makes n sg x G T y env (.col k i j) (.col r a b) (r.Ok n sg x ∧ a.Ok n sg x ∧ b.Ok n sg x) := by
  refine ⟨by rw [eval_col, hr, ha, hb, Comb.val, two_mul]; simp only [add_smul]; abel, ?_⟩
  rw [ok_col, hr, ha, hb, ← add_smul, ← add_smul]
  simp only [← addOkZ_iff hG, Comb.Ok, and_assoc]

omit hn hG

/-- The sum of the teeth with their signs. -/
def teethVal (x : ℕ) : List ℤ → List Sel → ℤ
  | c :: cs, s :: ss => (if s.eval x then c else -c) + teethVal x cs ss
  | _, _ => 0

theorem signedSum_index (s : Bool) {cs : List ℤ} {l : List Sel} (hl : l.length = cs.length) :
    signedSum cs (index x s l) = if s then teethVal x cs l else -teethVal x cs l := by
  induction cs generalizing l with
  | nil => simp [teethVal, signedSum]
  | cons c cs ih =>
    match l, hl with
    | b :: l, hl =>
      have e1 : index x s (b :: l) / 2 = index x s l := by
        simp only [index]; split <;> omega
      have e2 : index x s (b :: l) % 2 = 1 ↔ b.eval x = s := by
        simp only [index]; split <;> simp [*]
      simp only [teethVal, ih (l := l) (by simpa using hl), signedSum, e1, e2]
      cases s <;> by_cases hb : b.eval x = true <;> simp [hb] <;> ring

theorem look_eval {S : Schedule} (hT : S.TablesOk H T) {tab : ℕ} {top : Sel} {low : List Sel}
    (h1 : tab < S.tables.length) (h2 : low.length = (S.tables.getD tab default).low.length) :
    (Step.look tab top low).eval T x env =
      teethVal x ((S.tables.getD tab default).top :: (S.tables.getD tab default).low) (top :: low) • H := by
  simp only [Step.eval, hT tab h1 _ (h2 ▸ index_lt x _ low), Table.entry, signedSum_index _ h2, teethVal]
  split
  · rfl
  · rw [← neg_smul, neg_add, neg_neg]

theorem makes_look (hG : addOrderOf G = n) {tab : ℕ} {top : Sel} {low : List Sel} {M : ℕ} {c : ℤ}
    (h : (Step.look tab top low).eval T y env = (Comb.entry M j c).val sg x • G) :
    Makes n sg x G T y env (.look tab top low) (.entry M j c) True :=
  ⟨h, by simp [Step.Ok, Step.forbid, Step.mayVanish, h, Comb.Ok, nzMod_iff hG]⟩

theorem run_append (ss tt : List Step) : run T y env (ss ++ tt) = run T y (run T y env ss) tt := by
  induction ss generalizing env with
  | nil => rfl
  | cons s ss ih => exact ih

theorem safe_append' (ss tt : List Step) :
    Safe T y env (ss ++ tt) ↔ Safe T y env ss ∧ Safe T y (run T y env ss) tt := by
  induction ss generalizing env with
  | nil => simp [Safe, run]
  | cons s ss ih => simp only [List.cons_append, Safe, run, ih, and_assoc]

theorem length_run (ss : List Step) : (run T y env ss).length = env.length + ss.length := by
  obtain ⟨l, h1, h2⟩ := run_eq_append (T := T) (x := y) ss env
  rw [h1, List.length_append, h2]

theorem getD_run (ss : List Step) (h : i < env.length) : (run T y env ss).getD i 0 = env.getD i 0 := by
  obtain ⟨l, h1, -⟩ := run_eq_append (T := T) (x := y) ss env
  rw [h1, List.getD_append _ _ _ _ h]

end Steps

/-! ## From terms to schedules -/

namespace Comb
variable {A : Type*} [AddCommGroup A] {G H : A} {n x : ℕ} {sg : Bool} {T : ℕ → ℕ → A}

theorem teethVal_ones (x M j t : ℕ) :
    teethVal x ((ones M t).map (2 ^ ·)) ((ones M t).map fun i => .bit (i + j)) =
      sval (x >>> j) (M % 2 ^ t) := by
  have : ∀ l : List ℕ, teethVal x (l.map (2 ^ ·)) (l.map fun i => .bit (i + j)) =
      (l.map fun i => sval (x >>> j) (2 ^ i)).sum := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, teethVal, ih, List.sum_cons, sval_two_pow, signAt, Sel.eval,
        Nat.testBit_shiftRight, add_comm i]
      by_cases hb : x.testBit (j + i) = true <;> simp [hb]
  rw [this]
  induction t with
  | zero => simp [ones, Nat.mod_one]
  | succ t ih =>
    rw [ones, List.range_succ, List.filter_append, List.map_append, List.sum_append, ← ones, ih,
      Nat.mod_pow_succ, sval_add (and_mul_pow_eq_zero (Nat.mod_lt _ (by positivity)) _)]
    congr 1
    rw [List.filter_singleton, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (M / 2 ^ t) with h | h <;> simp [h]

theorem mod_log2 {M : ℕ} (h : M ≠ 0) : M = M % 2 ^ M.log2 + 2 ^ M.log2 := by
  have h1 := Nat.log2_self_le h
  have h2 := @Nat.lt_log2_self M
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by rw [pow_succ] at h2; omega)]
  omega

theorem look_spec (sg : Bool) (tab M j : ℕ) (c : ℤ) : ∃ top low, look sg tab M j c = .look tab top low ∧
    low.length = (table sg M c).low.length ∧ ∀ x,
      teethVal x ((table sg M c).top :: (table sg M c).low) (top :: low) =
        (entry M j c).val sg x * unit sg := by
  unfold look table
  split
  · rename_i h
    simp only [halved, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    refine ⟨_, _, rfl, by simp, fun x => ?_⟩
    have hd : M % 2 ^ M.log2 &&& 2 ^ M.log2 = 0 := by
      simpa using and_mul_pow_eq_zero (Nat.mod_lt M (show 0 < 2 ^ M.log2 by positivity)) 1
    rw [teethVal, teethVal_ones, val, placeSum, if_pos rfl]
    conv_rhs => rw [mod_log2 h, sval_add hd, sval_two_pow, signAt, Nat.testBit_shiftRight, add_comm j]
    simp only [Sel.eval, unit]
    by_cases hb : x.testBit (M.log2 + j) = true <;> simp [hb] <;> ring
  · refine ⟨_, _, rfl, by simp, fun x => ?_⟩
    rw [teethVal, teethVal_ones, Nat.mod_eq_of_lt Nat.lt_log2_self]
    cases sg <;> simp [Sel.eval, val, placeSum, unit, sval] <;> ring

theorem size_pos (c : Comb) : 0 < c.size := by cases c <;> simp [size]

theorem length_steps (tabs : List Table) (c : Comb) (i : ℕ) : (c.steps sg tabs i).length = c.size := by
  induction c generalizing i <;> simp [steps, size, *, add_assoc]

theorem steps_spec (hn : n % 2 = 1) (hG : addOrderOf G = n) (hH : (unit sg : ℤ) • H = G) {S : Schedule}
    (hT : S.TablesOk H T) (c : Comb) (hc : ∀ t ∈ c.tableList sg, t ∈ S.tables) (env : List A) :
    (run T x env (c.steps sg S.tables env.length)).getD (env.length + c.size - 1) 0 = c.val sg x • G ∧
    (Safe T x env (c.steps sg S.tables env.length) ↔ c.Ok n sg x) := by
  have fin : ∀ {env : List A} {ss : List Step} {s : Step} {c : Comb} {P : Prop} {m : ℕ},
      ss.length = m → (Safe T x env ss ↔ P) → Makes n sg x G T x (run T x env ss) s c P →
      (run T x env (ss ++ [s])).getD (env.length + (m + 1) - 1) 0 = c.val sg x • G ∧
        (Safe T x env (ss ++ [s]) ↔ c.Ok n sg x) := fun h1 h2 h3 =>
    ⟨by rw [run_append, run, run, getD_snoc, if_pos (by rw [length_run]; omega), h3.1],
      by rw [safe_append, h2, h3.2]⟩
  have two : ∀ {a b : Comb} {env : List A},
      (∀ env : List A, (run T x env (a.steps sg S.tables env.length)).getD (env.length + a.size - 1) 0 =
        a.val sg x • G ∧ (Safe T x env (a.steps sg S.tables env.length) ↔ a.Ok n sg x)) →
      (∀ env : List A, (run T x env (b.steps sg S.tables env.length)).getD (env.length + b.size - 1) 0 =
        b.val sg x • G ∧ (Safe T x env (b.steps sg S.tables env.length) ↔ b.Ok n sg x)) →
      let ss := a.steps sg S.tables env.length ++ b.steps sg S.tables (env.length + a.size)
      ss.length = a.size + b.size ∧ (Safe T x env ss ↔ a.Ok n sg x ∧ b.Ok n sg x) ∧
        (run T x env ss).getD (env.length + a.size - 1) 0 = a.val sg x • G ∧
        (run T x env ss).getD (env.length + a.size + b.size - 1) 0 = b.val sg x • G := by
    intro a b env ha hb
    have h1 := ha env
    have h2 := hb (run T x env (a.steps sg S.tables env.length))
    have := a.size_pos
    rw [length_run, length_steps] at h2
    refine ⟨by simp [length_steps], by rw [safe_append', h1.2, h2.2], ?_, by rw [run_append, h2.1]⟩
    rw [run_append, getD_run _ (by rw [length_run, length_steps]; omega), h1.1]
  induction c generalizing env with
  | entry M j c =>
    have hm := hc _ List.mem_cons_self
    obtain ⟨top, low, e, h1, h2⟩ := look_spec sg (S.tables.idxOf (table sg M c)) M j c
    have h3 := List.idxOf_lt_length_of_mem hm
    have h4 : S.tables.getD (S.tables.idxOf (table sg M c)) default = table sg M c := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf hm]
    rw [steps, e]
    exact fin (ss := []) (m := 0) rfl (by simp [Safe]) (makes_look hG (by
      rw [look_eval hT h3 (by rw [h4, h1]), h4, h2, mul_smul, hH]))
  | dbl a ih => exact fin (length_steps ..) (ih hc env).2 (makes_dbl hn hG (ih hc env).1)
  | add a b iha ihb =>
    rw [tableList, List.forall_mem_append] at hc
    obtain ⟨h1, h2, h3, h4⟩ := two (env := env) (iha hc.1) (ihb hc.2)
    exact fin h1 h2 (makes_add hG h3 h4)
  | dblAdd a b o iha ihb =>
    rw [tableList, List.forall_mem_append] at hc
    obtain ⟨h1, h2, h3, h4⟩ := two (env := env) (iha hc.1) (ihb hc.2)
    exact fin h1 h2 (makes_dblAdd hn hG h3 h4 o)
  | quadAdd a b iha ihb =>
    rw [tableList, List.forall_mem_append] at hc
    obtain ⟨h1, h2, h3, h4⟩ := two (env := env) (iha hc.1) (ihb hc.2)
    exact fin h1 h2 (makes_quadAdd hn hG h3 h4)
  | col r a b ihr iha ihb =>
    rw [tableList, List.forall_mem_append, List.forall_mem_append] at hc
    obtain ⟨h1, h2, h3, h4⟩ := two (env := env) (ihr hc.1.1) (iha hc.1.2)
    have h5 := ihb hc.2 (run T x env (r.steps sg S.tables env.length ++
      a.steps sg S.tables (env.length + r.size)))
    have := r.size_pos
    have := a.size_pos
    rw [length_run, h1, ← add_assoc] at h5
    refine fin (by rw [List.length_append, h1, length_steps]) (by rw [safe_append', h2, h5.2, and_assoc])
      (makes_col hG ?_ ?_ (by rw [run_append, h5.1]))
    · rw [run_append, getD_run _ (by rw [length_run, h1]; omega), h3]
    · rw [run_append, getD_run _ (by rw [length_run, h1]; omega), h4]

theorem addOrderOf_unit (hn : n % 2 = 1) (hH : addOrderOf H = n) (sg : Bool) :
    addOrderOf ((unit sg : ℤ) • H) = n := by
  rw [natCast_zsmul, Nat.Coprime.addOrderOf_nsmul, hH]
  rw [hH]
  cases sg
  · exact Nat.coprime_two_right.2 (Nat.odd_iff.2 hn)
  · simp [unit]

/-- STATUS: A comb, written as a schedule, computes its value times the base point `G`, and the schedule
meets no exceptional step exactly if `Comb.Ok` holds.  The order is odd; the tables hold multiples of `G`
(signed) or of `G / 2` (unsigned). -/
theorem toSchedule_spec (hn : n % 2 = 1) (hH : addOrderOf H = n) (hG : (unit sg : ℤ) • H = G) (c : Comb)
    (hT : (c.toSchedule sg).TablesOk H T) (x : ℕ) :
    (c.toSchedule sg).result T x = c.val sg x • G ∧ ((c.toSchedule sg).Safe T x ↔ c.Ok n sg x) := by
  simpa [Schedule.result, Schedule.Safe, toSchedule] using steps_spec (x := x) hn
    (hG ▸ addOrderOf_unit hn hH sg) hG hT c (fun t ht => List.mem_eraseDups.2 ht) []

theorem joinSums_val (a b : Comb) : (a.joinSums b).val sg x = (add a b).val sg x := by
  unfold joinSums
  split
  · split
    · subst_vars; simp only [val]; ring
    · rfl
  · rfl

theorem joinSums_ok (a b : Comb) : (a.joinSums b).Ok n sg x ↔ (add a b).Ok n sg x := by
  unfold joinSums
  split
  · split
    · subst_vars
      rename_i u v r
      have : ∀ p q : ℤ, AddOkZ n p q ↔ AddOkZ n q p := fun p q => ⟨.symm, .symm⟩
      simp only [Ok, val, this (u.val sg x) (r.val sg x), this (v.val sg x) (r.val sg x),
        add_comm (u.val sg x), add_comm (v.val sg x)]
      tauto
    · rfl
  · rfl

end Comb

/-! ## From schedules to terms -/

namespace Sched
variable {A : Type*} [AddCommGroup A] {G H : A} {n u v e x : ℕ} {T : ℕ → ℕ → A}

theorem teethMask_spec {σ : Bool} {j : ℕ} {cs : List ℤ} {ss : List Sel} {M : ℕ} {d : ℤ}
    (h : teethMask u e σ j cs ss = some (M, d)) :
    teethVal x cs ss = sgn σ * u * sval (x <<< e >>> j) M + d := by
  induction cs generalizing ss M d with
  | nil => cases h; simp [teethVal]
  | cons c cs ih =>
    cases ss with
    | nil => cases h; simp [teethVal]
    | cons s ss =>
      simp only [teethMask] at h
      split at h
      · cases h
      rename_i M' d' e'
      have bit : ∀ p, j ≤ p + e → (x <<< e >>> j).testBit (p + e - j) = x.testBit p := fun p hp => by
        rw [Nat.testBit_shiftRight, show j + (p + e - j) = p + e by omega, Nat.testBit_shiftLeft]
        simp
      rw [teethVal, ih e']
      split at h
      · cases h; simp [Sel.eval]; ring
      · cases h; simp [Sel.eval]; ring
      · split at h
        · rename_i hc
          cases h
          rw [sval_add hc.2.2, sval_two_pow, signAt, bit _ hc.1, hc.2.1, Sel.eval]
          split <;> ring
        · cases h
      · split at h
        · rename_i hc
          cases h
          rw [sval_add hc.2.2, sval_two_pow, signAt, bit _ hc.1, neg_eq_iff_eq_neg.1 hc.2.1, Sel.eval]
          cases x.testBit _ <;> simp <;> ring
        · cases h

theorem termAt_cons (env : List (Bool × Comb)) (len i : ℕ) (t : Bool × Comb) :
    termAt (t :: env) (len + 1) i = if i = len then some t else termAt env len i := by
  unfold termAt
  by_cases h : i = len
  · simp [h]
  by_cases h' : i < len
  · have e : len - i = (len - 1 - i) + 1 := by omega
    simp [h, h', Nat.lt_succ_of_lt h', e]
  · have : ¬ i < len + 1 := by omega
    simp [h, h', this]

theorem addOrderOf_sgn (hG : addOrderOf G = n) (σ : Bool) : addOrderOf (sgn σ • G) = n := by
  cases σ <;> simp [sgn, hG]

theorem Step.term_spec (hn : n % 2 = 1) (hH : addOrderOf H = n) (hv : u * v % n = 1)
    (hG : addOrderOf ((u : ℤ) • H) = n) {S : Schedule} (hT : S.TablesOk H T)
    {env : List (Bool × Comb)} {len : ℕ} {pts : List A}
    (hE : ∀ i t, termAt env len i = some t → pts.getD i 0 = t.2.val true (x <<< e) • sgn t.1 • (u : ℤ) • H)
    {s : Step} {t : Bool × Comb} {ops : List ℕ} (h : s.term u v e S.tables env len = some (t, ops)) :
    Makes n true (x <<< e) (sgn t.1 • (u : ℤ) • H) T x pts s t.2
      (∀ i ∈ ops, ∀ t', termAt env len i = some t' → t'.2.Ok n true (x <<< e)) := by
  have hG' := addOrderOf_sgn hG
  replace hE : ∀ {i σ c}, termAt env len i = some (σ, c) →
      pts.getD i 0 = c.val true (x <<< e) • sgn σ • (u : ℤ) • H := fun h => hE _ _ h
  unfold Step.term at h
  split at h
  · rename_i tab top low
    simp only [forceNat_eq, forceInt_eq] at h
    split at h
    swap
    · cases h
    rename_i hc
    split at h
    · cases h
    rename_i M d e'
    cases h
    simp only [List.not_mem_nil, false_imp_iff, implies_true]
    refine makes_look (hG' _) ?_
    rw [look_eval hT hc.1 hc.2, teethMask_spec e', Comb.val, placeSum, if_pos rfl, ← mul_smul, ← mul_smul,
      ← sub_eq_zero, ← sub_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hH]
    have h1 : (n : ℤ) ∣ u * v - 1 := by
      have := Nat.div_add_mod (u * v) n
      rw [hv] at this
      exact ⟨(u * v / n : ℕ), by rw [sub_eq_iff_eq_add]; exact_mod_cast this.symm⟩
    generalize (guessColumn u e _ _).1 = σ
    convert h1.mul_left (-d) using 1
    cases σ <;> simp [sgn] <;> ring
  · rename_i a
    split at h
    swap
    · cases h
    rename_i σ a' e'
    have := hE e'
    cases σ <;> cases h <;>
      exact ⟨by rw [eval_neg, this]; simp [sgn], by
        simp [e', Step.Ok, Step.forbid, Step.mayVanish, -Prod.forall]⟩
  · split at h
    swap
    · cases h
    rename_i σ a' e'
    cases h
    simpa only [e', List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Option.some.injEq, forall_eq'] using makes_dbl hn (hG' σ) (hE e')
  · split at h
    swap
    · cases h
    rename_i σ a' τ b' e₁ e₂
    split at h
    swap
    · cases h
    subst_vars
    cases h
    simpa only [e₁, e₂, Makes, Comb.joinSums_val, Comb.joinSums_ok, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Option.some.injEq, forall_eq'] using makes_add (hG' _) (hE e₁) (hE e₂)
  · split at h
    swap
    · cases h
    rename_i σ a' τ b' e₁ e₂
    split at h
    swap
    · cases h
    subst_vars
    cases h
    simpa only [e₁, e₂, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Option.some.injEq, forall_eq'] using makes_dblAdd hn (hG' _) (hE e₁) (hE e₂) _
  · split at h
    swap
    · cases h
    rename_i σ a' τ b' e₁ e₂
    split at h
    swap
    · cases h
    rename_i hc
    obtain ⟨rfl, hc⟩ := hc
    cases h
    rw [hc]
    simpa only [e₁, e₂, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Option.some.injEq, forall_eq'] using makes_quadAdd hn (hG' _) (hE e₁) (hE e₂)
  · split at h
    swap
    · cases h
    rename_i ρ r' σ a' τ b' e₀ e₁ e₂
    split at h
    swap
    · cases h
    rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    cases h
    simpa only [e₀, e₁, e₂, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Option.some.injEq, forall_eq'] using makes_col (hG' _) (hE e₀) (hE e₁) (hE e₂)
  · cases h

theorem testBit_clear (ops : List ℕ) (free i : ℕ) :
    (ops.foldl (fun m i => m ^^^ (m &&& 1 <<< i)) free).testBit i = true ↔
      free.testBit i = true ∧ i ∉ ops := by
  induction ops generalizing free with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow,
      List.mem_cons, not_or]
    by_cases h : a = i
    · simp [h]
    · cases free.testBit i <;> simp [h, Ne.symm h]

theorem terms_spec (hn : n % 2 = 1) (hH : addOrderOf H = n) (hv : u * v % n = 1)
    (hG : addOrderOf ((u : ℤ) • H) = n) {S : Schedule} (hT : S.TablesOk H T) {ss : List Step}
    {env env' : List (Bool × Comb)} {len len' free free' : ℕ} {pts : List A} {P : Prop}
    (h : terms u v e S.tables ss env len free = some (env', len', free')) (hl : pts.length = len)
    (hE : ∀ i t, termAt env len i = some t → pts.getD i 0 = t.2.val true (x <<< e) • sgn t.1 • (u : ℤ) • H)
    (h₁ : P → ∀ i t, termAt env len i = some t → t.2.Ok n true (x <<< e))
    (h₂ : (∀ i t, free.testBit i = true → termAt env len i = some t → t.2.Ok n true (x <<< e)) → P) :
    (∀ i t, termAt env' len' i = some t →
      (run T x pts ss).getD i 0 = t.2.val true (x <<< e) • sgn t.1 • (u : ℤ) • H) ∧
    (P ∧ Safe T x pts ss → ∀ i t, termAt env' len' i = some t → t.2.Ok n true (x <<< e)) ∧
    ((∀ i t, free'.testBit i = true → termAt env' len' i = some t → t.2.Ok n true (x <<< e)) →
      P ∧ Safe T x pts ss) := by
  induction ss generalizing env len free pts P with
  | nil => cases h; exact ⟨hE, fun h => h₁ h.1, fun h => ⟨h₂ h, trivial⟩⟩
  | cons s ss ih =>
    simp only [terms] at h
    split at h
    · cases h
    rename_i t ops e'
    simp only [forceNat_eq] at h
    obtain ⟨m1, m2⟩ := Step.term_spec hn hH hv hG hT hE e'
    have hlt : ∀ i t, termAt env len i = some t → i ≠ len := fun i t h => by
      rintro rfl; simp [termAt] at h
    simp only [Safe, run, ← and_assoc (a := P)]
    refine ih (P := P ∧ s.Ok T x pts) (pts := pts ++ [s.eval T x pts]) h (by simp [hl]) (fun i t' => ?_) (fun hP i t' => ?_) fun hf => ?_
    · rw [termAt_cons, getD_snoc, hl]
      split
      · rintro ⟨⟩; exact m1
      · exact hE i t'
    · rw [termAt_cons]
      split
      · rintro ⟨⟩; exact m2.2 ⟨fun i _ => h₁ hP.1 i, hP.2⟩
      · exact h₁ hP.1 i t'
    · have new := m2.1 (hf len t (by
        rw [Nat.testBit_or, Nat.one_shiftLeft len, Nat.testBit_two_pow_self, Bool.or_true]) (by simp [termAt_cons]))
      refine ⟨h₂ fun i t' hi ht => ?_, new.2⟩
      by_cases ho : i ∈ ops
      · exact new.1 i ho t' ht
      · exact hf i t' (by rw [Nat.testBit_or, (testBit_clear ..).2 ⟨hi, ho⟩]; rfl)
          (by rw [termAt_cons, if_neg (hlt i t' ht), ht])

/-- STATUS: If a schedule is recognised as the term `c`, then for tables of multiples of a point `H` of odd
order `n` its result is the value of `c` times `u H`, up to the stated sign, and it meets no exceptional step
exactly if `Comb.Ok` holds for `c`. -/
theorem Schedule.toComb_spec {S : Schedule} {σ : Bool} {c : Comb} (h : S.toComb n u v e = some (σ, c))
    (hn : n % 2 = 1) (hH : addOrderOf H = n) (hT : S.TablesOk H T) (x : ℕ) :
    S.result T x = c.val true (x <<< e) • sgn σ • (u : ℤ) • H ∧ (S.Safe T x ↔ c.Ok n true (x <<< e)) := by
  unfold Schedule.toComb at h
  split at h
  swap
  · cases h
  rename_i hv
  have hG : addOrderOf ((u : ℤ) • H) = n := by
    rw [natCast_zsmul, Nat.Coprime.addOrderOf_nsmul, hH]
    rw [hH]
    exact (Nat.coprime_of_mul_modEq_one v (show u * v % n = 1 % n by
      rw [← hv, Nat.mod_mod])).symm
  split at h
  swap
  · cases h
  rename_i env len free e'
  split at h
  swap
  · cases h
  rename_i hf
  obtain ⟨h1, h2, h3⟩ := terms_spec (x := x) (pts := []) (P := True) hn hH hv hG hT e' rfl
    (by simp [termAt]) (by simp [termAt]) (by simp)
  refine ⟨h1 _ _ h, fun hs => h2 ⟨trivial, hs⟩ _ _ h, fun ho => (h3 fun i t hi ht => ?_).2⟩
  obtain rfl : S.out = i := by
    rwa [hf, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  cases h.symm.trans ht
  exact ho

/-- STATUS: A schedule that is a well-formed comb is an instance of the general theorem: there is a comb on
the places `e` to `L + e - 1` such that the schedule meets no exceptional step exactly if none of the comb's
listed sums over two sets of places, with their offsets, is a multiple of `n` (signed combs). -/
theorem Schedule.isTerm_spec {S : Schedule} {L : ℕ} (h : S.isTerm n u v e L = true) (hn : n % 2 = 1) :
    ∃ σ c, S.toComb n u v e = some (σ, c) ∧ c.wf = true ∧ c.column = 0 ∧ c.places = (2 ^ L - 1) <<< e ∧
      ∀ {A : Type*} [AddCommGroup A] (H : A) (T : ℕ → ℕ → A), addOrderOf H = n → S.TablesOk H T →
        ∀ x, S.Safe T x ↔ ∀ r ∈ c.rels, NzMod n (r.val true (x <<< e)) := by
  simp only [Schedule.isTerm, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨σ, c⟩, h1, ⟨h2, h3⟩, h4⟩ := h
  exact ⟨σ, c, h1, h2, h3, h4, fun H T hH hT x =>
    (Schedule.toComb_spec h1 hn hH hT x).2.trans (Comb.ok_iff hn h2)⟩

end Sched
end NistP
