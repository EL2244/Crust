import Fips204.Statement.Samplers
/-! # Sums over strings, and a sampler that collects accepted symbols -/
noncomputable section
namespace Fips204.Count
open Finset Common Classical
open scoped ENNReal
variable {S C α : Type} [Fintype S] [Fintype C]

/-- The sum of f over all strings of m symbols. -/
def tot (m : ℕ) (f : List S → ℕ) : ℕ := ∑ o : Fin m → S, f (List.ofFn o)
theorem tot_zero (f : List S → ℕ) : tot 0 f = f [] := by simp [tot]
theorem tot_succ (m : ℕ) (f : List S → ℕ) : tot (m + 1) f = ∑ s, tot m fun l => f (s :: l) := by
  simp only [tot]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => S).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]
theorem tot_congr {m : ℕ} {f g : List S → ℕ} (h : ∀ l, l.length = m → f l = g l) : tot m f = tot m g :=
  sum_congr rfl fun _ _ => h _ List.length_ofFn
theorem tot_const (m c : ℕ) : tot m (fun _ : List S => c) = Fintype.card S ^ m * c := by simp [tot]
theorem tot_add (a b : ℕ) (f : List S → ℕ) : tot (a + b) f = tot a fun x => tot b fun y => f (x ++ y) := by
  induction a generalizing f with
  | zero => simp [tot_zero]
  | succ a ih => rw [Nat.succ_add, tot_succ, tot_succ]; simp only [ih, List.cons_append]
theorem tot_snoc (m : ℕ) (f : List S → ℕ) : tot (m + 1) f = tot m fun x => ∑ s, f (x ++ [s]) := by
  rw [tot_add]; simp only [tot_succ, tot_zero]
theorem tot_mul (m c : ℕ) (f : List S → ℕ) : tot m (fun l => c * f l) = c * tot m f := by simp [tot, mul_sum]
theorem tot_sum {ι : Type} (s : Finset ι) (m : ℕ) (f : ι → List S → ℕ) : tot m (fun l => ∑ i ∈ s, f i l) = ∑ i ∈ s, tot m (f i) :=
  sum_comm
theorem tot_comm (a b : ℕ) (f : List S → List C → ℕ) : (tot a fun x => tot b (f x)) = tot b fun y => tot a (f · y) := sum_comm
theorem tot_take {m n : ℕ} (h : m ≤ n) (f : List S → ℕ) : tot n (fun l => f (l.take m)) = Fintype.card S ^ (n - m) * tot m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tot_add, Nat.add_sub_cancel_left, ← tot_mul]
  exact tot_congr fun x hx => by simp [← hx, tot_const]
theorem tot_single (u : List S) : tot u.length (fun l => if l = u then 1 else 0) = 1 := by
  induction u with
  | nil => simp [tot_zero]
  | cons a u ih =>
    rw [List.length_cons, tot_succ, sum_eq_single a]
    · simpa using ih
    · intro s _ h; simp [h, tot_const]
    · simp
/-- Symbols that each stand for w smaller symbols. -/
theorem tot_flatMap (w : ℕ) (g : S → List C) (h : ∀ f : List C → ℕ, ∑ s, f (g s) = tot w f) (m : ℕ) (f : List C → ℕ) :
    tot m (fun l => f (l.flatMap g)) = tot (w * m) f := by
  induction m generalizing f with
  | zero => simp [tot_zero]
  | succ m ih =>
    rw [tot_succ, Nat.mul_succ, Nat.add_comm, tot_add, ← h]
    exact sum_congr rfl fun s _ => ih fun l => f (g s ++ l)

/-! ## The sampler -/
/-- The values that are accepted, from turn k on. -/
def collect (acc : ℕ → S → Option C) : ℕ → List S → List C
  | _, [] => []
  | k, s :: l => match acc k s with
    | some c => c :: collect acc (k + 1) l
    | none => collect acc k l
omit [Fintype S] [Fintype C] in
theorem collect_none {acc : ℕ → S → Option C} {k : ℕ} {s : S} (h : acc k s = none) (l : List S) :
    collect acc k (s :: l) = collect acc k l := by rw [collect, h]
omit [Fintype S] [Fintype C] in
theorem collect_some {acc : ℕ → S → Option C} {k : ℕ} {s : S} {c : C} (h : acc k s = some c) (l : List S) :
    collect acc k (s :: l) = c :: collect acc (k + 1) l := by rw [collect, h]
omit [Fintype S] [Fintype C] in
theorem collect_const (f : S → Option C) (k : ℕ) (l : List S) : collect (fun _ => f) k l = l.filterMap f := by
  induction l generalizing k with
  | nil => rfl
  | cons s l ih => rw [collect, List.filterMap_cons]; cases f s <;> simp [ih]
/-- The number of strings whose first j accepted values are given ones. -/
def ways (a : ℕ) (w r : ℕ → ℕ) : (m k j : ℕ) → ℕ
  | m, _, 0 => a ^ m
  | 0, _, _ + 1 => 0
  | m + 1, k, j + 1 => w k * ways a w r m (k + 1) j + r k * ways a w r m k (j + 1)
/-- Each value can be accepted at its turn. -/
def Valid (ok : ℕ → C → Prop) : ℕ → List C → Prop
  | _, [] => True
  | k, c :: u => ok k c ∧ Valid ok (k + 1) u
variable {acc : ℕ → S → Option C} {ok : ℕ → C → Prop} {w r : ℕ → ℕ}
theorem sum_acc (k : ℕ) (g : Option C → ℕ) :
    ∑ s, g (acc k s) = #{s | acc k s = none} * g none + ∑ c, #{s | acc k s = some c} * g (some c) := by
  rw [← Fintype.sum_option (fun o => #{s | acc k s = o} * g o), ← sum_fiberwise univ (acc k)]
  exact sum_congr rfl fun o _ => by rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, smul_eq_mul]
theorem tot_collect (N : ℕ) (hr : ∀ k < N, #{s | acc k s = none} = r k)
    (hw : ∀ k < N, ∀ c, #{s | acc k s = some c} = if ok k c then w k else 0) (m k j : ℕ) (hk : k + j ≤ N) (f : List C → ℕ) :
    tot m (fun l => if j ≤ (collect acc k l).length then f ((collect acc k l).take j) else 0) =
      ways (Fintype.card S) w r m k j * tot j fun u => if Valid ok k u then f u else 0 := by
  induction m generalizing k j f with
  | zero => cases j <;> simp [tot_zero, collect, ways, Valid]
  | succ m ih =>
    cases j with
    | zero => simp [tot_zero, tot_const, ways, Valid]
    | succ j =>
      let g : Option C → ℕ := fun o => match o with
        | none => ways (Fintype.card S) w r m k (j + 1) * tot (j + 1) fun u => if Valid ok k u then f u else 0
        | some c => ways (Fintype.card S) w r m (k + 1) j * tot j fun u => if Valid ok (k + 1) u then f (c :: u) else 0
      rw [tot_succ, sum_congr rfl fun s _ => show _ = g (acc k s) from ?_, sum_acc, hr k (by omega), ways, add_mul, add_comm]
      · congr 1
        · rw [tot_succ, mul_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [hw k (by omega)]
          by_cases h : ok k c <;> simp [g, h, Valid, tot_const, mul_assoc]
        · simp only [g, mul_assoc]
      · cases e : acc k s with
        | none => simp only [collect_none e]; exact ih k (j + 1) hk f
        | some c => simpa [collect_some e] using ih (k + 1) j (by omega) fun u => f (c :: u)
theorem tot_misses (N : ℕ) (hr : ∀ k < N, #{s | acc k s = none} = r k) (m k j : ℕ) (hk : k + j ≤ N) :
    tot m (fun l => if (collect acc k l).length < j then 1 else 0) = misses (Fintype.card S) r m k j := by
  induction m generalizing k j with
  | zero => cases j <;> simp [tot_zero, collect, misses]
  | succ m ih =>
    cases j with
    | zero => simp [tot_const, misses]
    | succ j =>
      let g : Option C → ℕ := fun o => match o with
        | none => misses (Fintype.card S) r m k (j + 1)
        | some _ => misses (Fintype.card S) r m (k + 1) j
      have all := sum_acc (acc := acc) k fun _ => 1
      rw [tot_succ, sum_congr rfl fun s _ => show _ = g (acc k s) from ?_, sum_acc, hr k (by omega), misses, add_comm]
      · simp only [g, ← sum_mul]
        simp only [mul_one, sum_const, card_univ, smul_eq_mul, hr k (by omega)] at all
        congr 2; omega
      · cases e : acc k s with
        | none => simp only [collect_none e]; exact ih k (j + 1) hk
        | some c => simpa [collect_some e] using ih (k + 1) j (by omega)

/-! ## From counts to probabilities -/
theorem unif_map_apply {β : Type} [Fintype β] [Nonempty β] (f : β → α) (a : α) :
    (f <$> unif β) a = (∑ x, if f x = a then 1 else 0 : ℕ) / (Fintype.card β : ℝ≥0∞) := by
  show ((unif β).map f) a = _
  rw [PMF.map_apply, tsum_fintype, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = a
  · simp [h, unif]
  · simp [h, Ne.symm h]
theorem strings_apply [Nonempty S] (n : ℕ) (f : List S → α) (a : α) : ((fun o : Fin n → S => f (List.ofFn o)) <$> unif _) a =
    tot n (fun l => if f l = a then 1 else 0) / (Fintype.card S : ℝ≥0∞) ^ n := by
  rw [unif_map_apply]; simp [tot]
/-- The hashes that give the bytes of l, and then zeros. -/
def ofList (l : Bytes) : Xof := ⟨fun _ i => l.getD i 0, fun _ i => l.getD i 0⟩
theorem stream_eq {n : ℕ} (o : Fin n → Fin 256) : stream o = fun i => (List.ofFn o).getD i 0 := by
  funext i; unfold stream; split <;> simp [List.getD_eq_getElem?_getD, *]
theorem onBytes_apply (n : ℕ) (f : Xof → α) (a : α) :
    onBytes n f a = tot n (fun l => if f (ofList l) = a then 1 else 0) / (256 : ℝ≥0∞) ^ n := by
  rw [onBytes, unif_map_apply]; simp [tot, stream_eq, ofList]
theorem ofList_h (l x : Bytes) {m : ℕ} (h : m ≤ l.length) : (ofList l).h x m = l.take m :=
  List.ext_getElem (by simp [Xof.h, h]) fun i a _ => by
    simp [Xof.h] at a; simp [Xof.h, ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]
theorem rate_take {n m : ℕ} (h : m ≤ n) (x : ℕ) : ((256 ^ (n - m) * x : ℕ) : ℝ≥0∞) / 256 ^ n = x / 256 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((256 : ℝ≥0∞) ^ m)]; push_cast
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)
/-- The number of strings of m symbols that meet P. -/
def num (m : ℕ) (P : List S → Prop) : ℕ := tot m fun l => @ite _ (P l) (propDecidable _) 1 0
theorem num_eq (m : ℕ) (P : List S → Prop) [∀ l, Decidable (P l)] : num m P = tot m fun l => if P l then 1 else 0 :=
  tot_congr fun _ _ => by congr
theorem num_congr {m : ℕ} {P P' : List S → Prop} (h : ∀ l, l.length = m → (P l ↔ P' l)) : num m P = num m P' :=
  tot_congr fun l hl => by rw [propext (h l hl)]
theorem num_zero {m : ℕ} {P : List S → Prop} (h : ∀ l, l.length = m → ¬ P l) : num m P = 0 :=
  (tot_congr fun l hl => if_neg (h l hl)).trans (by simp [tot])
theorem num_one {m : ℕ} {P : List S → Prop} (u : List S) (hu : u.length = m) (h : ∀ l, l.length = m → (P l ↔ l = u)) : num m P = 1 := by
  rw [num_congr h, ← hu, num_eq]; exact tot_single u
/-- From a count on the first m of n bytes to a probability. -/
theorem onBytes_take {n m : ℕ} (h : m ≤ n) (f : Xof → α) (g : Bytes → α) (e : ∀ l, l.length = n → f (ofList l) = g (l.take m)) (a : α) :
    onBytes n f a = num m (g · = a) / (256 : ℝ≥0∞) ^ m := by
  rw [onBytes_apply, tot_congr fun l hl => by rw [e l hl], tot_take h fun l => if g l = a then 1 else 0, Fintype.card_fin, rate_take h]
  rfl
/-- Equal masses on T and none outside it make a fair sampler. -/
theorem fair_of {law : PMF (Option α)} {T : Finset α} (x : ℝ≥0∞) (h : ∀ v ∈ T, law (some v) = x) (h0 : ∀ v ∉ T, law (some v) = 0) :
    Fair law T := fun v => ⟨fun hv => by
  have one := law.tsum_coe
  rw [tsum_eq_sum (s := insert none (T.map ⟨some, Option.some_injective _⟩)) ?_, sum_insert (by simp), sum_map] at one
  · simp only [Function.Embedding.coeFn_mk] at one
    rw [sum_congr rfl (g := fun _ => x) h, sum_const, nsmul_eq_mul] at one
    have hT : (#T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨v, hv⟩).ne'
    rw [h v hv, ← one, ENNReal.add_sub_cancel_left (law.apply_ne_top _), mul_comm, mul_div_assoc, ENNReal.div_self hT (by simp), mul_one]
  · rintro (_ | u) hu
    · simp at hu
    · exact h0 u (by simpa using hu), h0 v⟩

/-! ## Longer strings, and a form that the kernel evaluates -/
theorem misses_succ {a : ℕ} (hr : ∀ k, r k ≤ a) (m k j : ℕ) : misses a r (m + 1) k j ≤ a * misses a r m k j := by
  induction m generalizing k j with
  | zero =>
    have := hr k
    rcases j with _ | _ | j <;> simp [misses] <;> omega
  | succ m ih =>
    cases j with
    | zero => simp [misses]
    | succ j =>
      calc _ ≤ (a - r k) * (a * misses a r m (k + 1) j) + r k * (a * misses a r m k (j + 1)) :=
            add_le_add (Nat.mul_le_mul_left _ (ih _ _)) (Nat.mul_le_mul_left _ (ih _ _))
        _ = _ := by rw [misses]; ring
theorem missRate_le {a m m' k j e : ℕ} (ha : 0 < a) (hr : ∀ k, r k ≤ a) (h : misses a r m k j * 2 ^ e ≤ a ^ m) (hm : m ≤ m') :
    missRate a r m' k j ≤ 1 / 2 ^ e := by
  have : misses a r m' k j * 2 ^ e ≤ a ^ m' := by
    induction m', hm using Nat.le_induction with
    | base => exact h
    | succ n _ ih =>
      calc _ ≤ a * misses a r n k j * 2 ^ e := Nat.mul_le_mul_right _ (misses_succ hr _ _ _)
        _ ≤ a * a ^ n := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ']
  have a0 : ((a : ℝ≥0∞)) ^ m' ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
  rw [missRate, ENNReal.div_le_iff a0 (by simp), one_div, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast this
/-- It makes the kernel evaluate x before it goes on. -/
def force (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun y _ => f y.succ) x
theorem force_eq (x : ℕ) (f : ℕ → ℕ) : force x f = f x := by cases x <;> rfl
def column (a : ℕ) (r : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | k, j + 1 => misses a r m k (j + 1) :: column a r m (k + 1) j
def advance (a : ℕ) (r : ℕ → ℕ) (l : List ℕ) : ℕ → (List ℕ → ℕ) → ℕ :=
  List.rec (fun _ c => c []) (fun x t ih k c => force (r k) fun y => force ((a - y) * t.headD 0 + y * x) fun v =>
    force (k + 1) fun k' => ih k' fun l => c (v :: l)) l
def fast (a : ℕ) (r : ℕ → ℕ) (k m : ℕ) : List ℕ → ℕ := Nat.rec (fun l => l.headD 0) (fun _ ih l => advance a r l k ih) m
theorem column_head (a m k j : ℕ) : (column a r m k j).headD 0 = misses a r m k j := by cases j <;> simp [column, misses]
theorem advance_cons (a x k : ℕ) (t : List ℕ) (c : List ℕ → ℕ) : advance a r (x :: t) k c =
    advance a r t (k + 1) fun l => c (((a - r k) * t.headD 0 + r k * x) :: l) :=
  by simp only [advance, force_eq]
theorem advance_column (a m k j : ℕ) (c : List ℕ → ℕ) : advance a r (column a r m k j) k c = c (column a r (m + 1) k j) := by
  induction j generalizing k c with
  | zero => rfl
  | succ j ih =>
    rw [column, advance_cons, column_head, ih]; rfl
theorem misses_fast (a m k j : ℕ) : misses a r m k j = fast a r k m (List.replicate j 1) := by
  have z (k j : ℕ) : List.replicate j 1 = column a r 0 k j := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => rw [column, ← ih]; rfl
  have (m n : ℕ) : fast a r k m (column a r n k j) = misses a r (n + m) k j := by
    induction m generalizing n with
    | zero => exact column_head ..
    | succ m ih => exact (advance_column ..).trans ((ih _).trans (by rw [Nat.succ_add_eq_add_succ]))
  rw [z k, this, Nat.zero_add]
end Fips204.Count
