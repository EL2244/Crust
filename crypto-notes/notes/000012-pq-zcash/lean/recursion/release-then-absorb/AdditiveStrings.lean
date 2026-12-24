import Mathlib
open Finset
namespace AdditiveStrings

/-! The classical part of Theorem K5(c). Strings live in a commutative monoid (adjoin a zero to a
commutative semigroup); only a finite set of them, closed under addition, is counted. -/

variable {S ι : Type*} [AddCommMonoid S] [Fintype ι] [DecidableEq ι]

/-- N s is a positive multiple of the period of s that lies on its cycle. -/
def Idem (N : S → ℕ) (s : S) : Prop := 0 < N s ∧ N s • s + N s • s = N s • s

/-- The identity of the group in which the sums of cycle elements lie. -/
def base (N : S → ℕ) (h : ι → S) : S := ∑ j, N (h j) • h j

/-- x writes string i through the other strings: F(x, 0) = F(0, 1). -/
def Covers (N : S → ℕ) (h : ι → S) (i : ι) (x : ι → ℕ) : Prop :=
  x i = 0 ∧ ∑ j, x j • h j + base N h = h i + base N h

/-- i sticks out -/
def Sticks (N : S → ℕ) (h : ι → S) (i : ι) : Prop := ¬ ∃ x, Covers N h i x

/-- In a finite set closed under addition, every string has such a multiple. -/
theorem exists_idem (Str : Finset S) (hadd : ∀ a ∈ Str, ∀ b ∈ Str, a + b ∈ Str) :
    ∃ N : S → ℕ, ∀ s ∈ Str, Idem N s := by
  have key : ∀ s ∈ Str, ∃ n : ℕ, 0 < n ∧ n • s + n • s = n • s := by
    intro s hs
    have mem : ∀ n : ℕ, (n + 1) • s ∈ Str := fun n => by
      induction n with
      | zero => simpa using hs
      | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ hs
    obtain ⟨a, b, hab, e⟩ : ∃ a b : ℕ, a < b ∧ (a + 1) • s = (b + 1) • s := by
      obtain ⟨a, b, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun n : ℕ => (⟨(n + 1) • s, mem n⟩ : Str))
      have e' : (a + 1) • s = (b + 1) • s := congrArg Subtype.val e
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a, b, h, e'⟩
      · exact ⟨b, a, h, e'.symm⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have per : ∀ k m : ℕ, (a + 1 + m + k * (r + 1)) • s = (a + 1 + m) • s := fun k m => by
      induction k with
      | zero => simp
      | succ k ih =>
        have : a + 1 + m + (k + 1) * (r + 1) = (a + r + 1 + 1) + (m + k * (r + 1)) := by ring
        rw [this, add_nsmul, ← e, ← add_nsmul, ← add_assoc, ih]
    refine ⟨(a + 1) * (r + 1), by positivity, ?_⟩
    have := per (a + 1) ((a + 1) * r)
    rw [← add_nsmul]
    have e1 : a + 1 + (a + 1) * r = (a + 1) * (r + 1) := by ring
    rwa [e1] at this
  choose! N hN using key
  exact ⟨N, hN⟩

lemma absorb (N : S → ℕ) (h : ι → S) (hN : ∀ j, Idem N (h j)) (j : ι) :
    N (h j) • h j + base N h = base N h := by
  unfold base
  rw [← add_sum_erase _ _ (mem_univ j), ← add_assoc, (hN j).2]

lemma absorb_sum (N : S → ℕ) (h : ι → S) (hN : ∀ j, Idem N (h j)) (T : Finset ι) :
    ∑ j ∈ T, N (h j) • h j + base N h = base N h := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih => rw [sum_insert hj, add_assoc, ih, absorb N h hN]

/-- Two subsets with one sum cover an index in their difference. -/
lemma cover_of_eq (N : S → ℕ) (h : ι → S) (hN : ∀ j, Idem N (h j)) (T T' : Finset ι) (i : ι)
    (hi : i ∈ T) (hi' : i ∉ T') (e : ∑ j ∈ T, h j + base N h = ∑ j ∈ T', h j + base N h) :
    ∃ x, Covers N h i x := by
  refine ⟨fun j => (if j ∈ T' then 1 else 0) + (if j ∈ T.erase i then N (h j) - 1 else 0), by simp [hi'], ?_⟩
  have a1 : ∑ j, ((if j ∈ T' then 1 else 0) + (if j ∈ T.erase i then N (h j) - 1 else 0)) • h j
      = ∑ j ∈ T', h j + ∑ j ∈ T.erase i, (N (h j) - 1) • h j := by
    simp only [add_nsmul, sum_add_distrib, ite_smul, one_nsmul, zero_nsmul, sum_ite_mem, univ_inter]
  have a2 : ∑ j ∈ T.erase i, h j + ∑ j ∈ T.erase i, (N (h j) - 1) • h j
      = ∑ j ∈ T.erase i, N (h j) • h j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := (hN j).1
    conv_rhs => rw [show N (h j) = (N (h j) - 1) + 1 by omega, succ_nsmul']
  calc _ = (∑ j ∈ T', h j + base N h) + ∑ j ∈ T.erase i, (N (h j) - 1) • h j := by rw [a1]; abel
    _ = h i + ((∑ j ∈ T.erase i, h j + ∑ j ∈ T.erase i, (N (h j) - 1) • h j) + base N h) := by
        rw [← e, ← add_sum_erase _ _ hi]; abel
    _ = h i + base N h := by rw [a2, absorb_sum N h hN]

lemma sum_mem_str (Str : Finset S) (hadd : ∀ a ∈ Str, ∀ b ∈ Str, a + b ∈ Str) (h : ι → S)
    (hh : ∀ j, h j ∈ Str) (T : Finset ι) (b : S) (hb : b ∈ Str) : ∑ j ∈ T, h j + b ∈ Str := by
  induction T using Finset.induction_on with
  | empty => simpa
  | insert j T hj ih => rw [sum_insert hj, add_assoc]; exact hadd _ (hh j) _ ih

lemma smul_mem_str (Str : Finset S) (hadd : ∀ a ∈ Str, ∀ b ∈ Str, a + b ∈ Str) (s : S) (hs : s ∈ Str)
    (n : ℕ) (hn : 0 < n) : n • s ∈ Str := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  induction m with
  | zero => simpa using hs
  | succ m ih => rw [succ_nsmul]; exact hadd _ (ih (by omega)) _ hs

open Classical in
/-- At most σ indices stick out, if there are at most 2^σ strings. -/
theorem sticks_le [Nonempty ι] (Str : Finset S) (hadd : ∀ a ∈ Str, ∀ b ∈ Str, a + b ∈ Str) (σ : ℕ)
    (hσ : Str.card ≤ 2 ^ σ) (N : S → ℕ) (hN : ∀ s ∈ Str, Idem N s) (h : ι → S) (hh : ∀ j, h j ∈ Str) :
    (univ.filter (Sticks N h)).card ≤ σ := by
  have hN' : ∀ j, Idem N (h j) := fun j => hN _ (hh j)
  have hb : base N h ∈ Str := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    unfold base
    rw [← add_sum_erase _ _ (mem_univ j), add_comm]
    exact sum_mem_str Str hadd (fun j => N (h j) • h j)
      (fun j => smul_mem_str Str hadd _ (hh j) _ (hN' j).1) _ _
      (smul_mem_str Str hadd _ (hh j) _ (hN' j).1)
  have : (univ.filter (Sticks N h)).powerset.card ≤ Str.card := by
    refine card_le_card_of_injOn (fun T => ∑ j ∈ T, h j + base N h)
      (fun T _ => sum_mem_str Str hadd h hh T _ hb) fun T hT T' hT' e => ?_
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT hT'
    ext i
    constructor
    · intro hi; by_contra hi'
      exact (mem_filter.1 (hT hi)).2 (cover_of_eq N h hN' T T' i hi hi' e)
    · intro hi; by_contra hi'
      exact (mem_filter.1 (hT' hi)).2 (cover_of_eq N h hN' T' T i hi hi' e.symm)
  rw [card_powerset] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (this.trans hσ)

lemma sticks_perm (N : S → ℕ) (h : ι → S) (π : Equiv.Perm ι) (i : ι) :
    Sticks N (h ∘ π) i ↔ Sticks N h (π i) := by
  have hb : base N (h ∘ π) = base N h := Equiv.sum_comp π fun j => N (h j) • h j
  unfold Sticks Covers
  rw [hb]
  refine not_congr ⟨fun ⟨x, h0, e⟩ => ⟨x ∘ π.symm, by simpa using h0, ?_⟩,
    fun ⟨x, h0, e⟩ => ⟨x ∘ π, h0, ?_⟩⟩
  · rw [← Equiv.sum_comp π]; simpa using e
  · refine Eq.trans ?_ e; congr 1; exact Equiv.sum_comp π fun j => x j • h j

open Classical in
/-- For independent draws from one law p on pairs, a fixed index sticks out with probability at most
σ / |ι|. -/
theorem sticks_prob {P : Type*} [Fintype P] (p : P → ℝ) (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1)
    (str : P → S) (Str : Finset S) (hadd : ∀ a ∈ Str, ∀ b ∈ Str, a + b ∈ Str) (σ : ℕ)
    (hσ : Str.card ≤ 2 ^ σ) (N : S → ℕ) (hN : ∀ s ∈ Str, Idem N s) (hstr : ∀ a, str a ∈ Str) (i : ι) :
    ∑ ω : ι → P, (if Sticks N (fun j => str (ω j)) i then ∏ j, p (ω j) else 0)
      ≤ σ / Fintype.card ι := by
  haveI : Nonempty ι := ⟨i⟩
  set q : ι → ℝ := fun k => ∑ ω : ι → P, (if Sticks N (fun j => str (ω j)) k then ∏ j, p (ω j) else 0)
  have same : ∀ k, q k = q i := fun k => by
    refine (Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap i k) (Equiv.refl P)) _).symm.trans ?_
    refine sum_congr rfl fun ω _ => ?_
    have := sticks_perm N (fun j => str (ω j)) (Equiv.swap i k) k
    rw [Equiv.swap_apply_right] at this
    have e2 : ∏ j, p (ω (Equiv.swap i k j)) = ∏ j, p (ω j) :=
      Equiv.prod_comp (Equiv.swap i k) fun j => p (ω j)
    simp only [Equiv.arrowCongr_apply, Equiv.symm_swap, Equiv.coe_refl, Function.comp, id] at this ⊢
    rw [e2]; exact if_congr this rfl rfl
  have tot : ∑ ω : ι → P, ∏ j, p (ω j) = 1 := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [p1]
  have : ∑ k, q k ≤ σ := by
    rw [sum_comm]
    calc _ ≤ ∑ ω : ι → P, (σ : ℝ) * ∏ j, p (ω j) := sum_le_sum fun ω _ => by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast sticks_le Str hadd σ hσ N hN _ fun j => hstr (ω j))
            (prod_nonneg fun j _ => p0 _)
      _ = σ := by rw [← mul_sum, tot, mul_one]
  rw [sum_congr rfl fun k _ => same k, sum_const, card_univ, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  linarith

variable {W M : Type*} [AddCommMonoid W] [AddCommGroup M]

lemma pull {A : Type*} [AddCommMonoid A] (n : ι → ℕ) (i : ι) (hi : 0 < n i) (v : ι → A) :
    ∑ j, (if j = i then n j - 1 else n j) • v j + v i = ∑ j, n j • v j := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => n j • v j) (mem_univ i),
    if_pos rfl, add_right_comm, ← succ_nsmul, Nat.sub_add_cancel hi]
  congr 1
  exact sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj)]

lemma opens_sum (Opens : W → S → Prop) (hadd : ∀ w s w' s', Opens w s → Opens w' s' → Opens (w + w') (s + s'))
    (w : ι → W) (h : ι → S) (hw : ∀ j, Opens (w j) (h j)) (x : ι → ℕ) (u : W) (b : S) (hb : Opens u b)
    (T : Finset ι) : Opens (∑ j ∈ T, x j • w j + u) (∑ j ∈ T, x j • h j + b) := by
  induction T using Finset.induction_on with
  | empty => simpa
  | insert j T hj ih =>
    rw [sum_insert hj, sum_insert hj, add_assoc, add_assoc]
    induction x j with
    | zero => simpa using ih
    | succ n ihn =>
      rw [succ_nsmul', succ_nsmul', add_assoc, add_assoc]; exact hadd _ _ _ _ (hw j) ihn

/-- If x covers i, then either one string has the two displayed openings with different messages, or
the combination of the other openings has the message of opening i. No validity of the zero opening is
used. -/
theorem bind_or_show (Opens : W → S → Prop)
    (hadd : ∀ w s w' s', Opens w s → Opens w' s' → Opens (w + w') (s + s'))
    (msg : W →+ M) (N : S → ℕ) (w : ι → W) (h : ι → S) (hN : ∀ j, Idem N (h j))
    (hw : ∀ j, Opens (w j) (h j)) (i : ι) (x : ι → ℕ) (hx : Covers N h i x) :
    (Opens (∑ j, x j • w j + ∑ j, N (h j) • w j) (h i + base N h) ∧
      Opens (w i + ∑ j, N (h j) • w j) (h i + base N h) ∧
      msg (∑ j, x j • w j + ∑ j, N (h j) • w j) ≠ msg (w i + ∑ j, N (h j) • w j)) ∨
    msg (∑ j, x j • w j) = msg (w i) := by
  have hu : Opens (∑ j, N (h j) • w j) (base N h) := by
    have hi := (hN i).1
    have := opens_sum Opens hadd w h hw (fun j => if j = i then N (h j) - 1 else N (h j)) _ _ (hw i) univ
    rwa [pull (fun j => N (h j)) i hi, pull (fun j => N (h j)) i hi] at this
  by_cases hm : msg (∑ j, x j • w j) = msg (w i)
  · exact Or.inr hm
  · refine Or.inl ⟨?_, hadd _ _ _ _ (hw i) hu, fun e => hm ?_⟩
    · rw [← hx.2]; exact opens_sum Opens hadd w h hw x _ _ hu univ
    · rw [map_add, map_add] at e; exact add_right_cancel e

open Classical in
/-- Theorem K5(c), given the outcome of the quantum steps: X reads only the strings, and covers i
whenever some vector does. β is the probability that the two openings are valid for one string and
have different messages, and η that the combination of the other openings has the message of the
target i. -/
theorem bind_add_show {P : Type*} [Fintype P] (p : P → ℝ) (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1)
    (str : P → S) (opn : P → W) (Opens : W → S → Prop) (valid : ∀ a, Opens (opn a) (str a))
    (hO : ∀ w s w' s', Opens w s → Opens w' s' → Opens (w + w') (s + s')) (msg : W →+ M)
    (Str : Finset S) (hadd : ∀ a ∈ Str, ∀ b ∈ Str, a + b ∈ Str) (hstr : ∀ a, str a ∈ Str)
    (σ : ℕ) (hσ : Str.card ≤ 2 ^ σ) (N : S → ℕ) (hN : ∀ s ∈ Str, Idem N s) (i : ι)
    (X : (ι → S) → ι → ℕ) (hX : ∀ h, ¬ Sticks N h i → Covers N h i (X h)) :
    let h := fun (ω : ι → P) j => str (ω j)
    let u := fun (ω : ι → P) => ∑ j, N (h ω j) • opn (ω j)
    let v := fun (ω : ι → P) => ∑ j, X (h ω) j • opn (ω j)
    let β := ∑ ω : ι → P, (if (∃ s, Opens (v ω + u ω) s ∧ Opens (opn (ω i) + u ω) s) ∧
      msg (v ω + u ω) ≠ msg (opn (ω i) + u ω) then ∏ j, p (ω j) else 0)
    let η := ∑ ω : ι → P, (if X (h ω) i = 0 ∧ msg (v ω) = msg (opn (ω i)) then ∏ j, p (ω j) else 0)
    1 - σ / Fintype.card ι ≤ β + η := by
  intro h u v β η
  have hs := sticks_prob p p0 p1 str Str hadd σ hσ N hN hstr i
  have tot : ∑ ω : ι → P, ∏ j, p (ω j) = 1 := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [p1]
  have : (1 : ℝ) ≤ (∑ ω : ι → P, (if Sticks N (h ω) i then ∏ j, p (ω j) else 0)) + (β + η) := by
    rw [← tot, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have q0 : 0 ≤ ∏ j, p (ω j) := prod_nonneg fun j _ => p0 _
    by_cases k : Sticks N (h ω) i
    · rw [if_pos k]; split_ifs <;> linarith
    · rw [if_neg k]
      have hc := hX _ k
      rcases bind_or_show Opens hO msg N (fun j => opn (ω j)) (h ω) (fun j => hN _ (hstr _))
        (fun j => valid _) i _ hc with ⟨a, b, c⟩ | d
      · rw [if_pos ⟨⟨_, a, b⟩, c⟩]; split_ifs <;> linarith
      · rw [if_pos (show X (h ω) i = 0 ∧ msg (v ω) = msg (opn (ω i)) from ⟨hc.1, d⟩)]
        split_ifs <;> linarith
  linarith

/-! ## The count is tight, the hypotheses can hold, and unlimited addition is needed -/

/-- In (ℤ/2)^σ the σ unit vectors all stick out. -/
theorem sticks_tight (σ : ℕ) (i : Fin σ) :
    Sticks (fun _ => 2) (fun j : Fin σ => (Pi.single j 1 : Fin σ → ZMod 2)) i := by
  rintro ⟨x, h0, e⟩
  have := congrFun (add_right_cancel e) i
  simp [Finset.sum_apply, Pi.single_apply, h0] at this

/-- Pedersen commitments m + g r in ℤ/q, with integer openings, meet the hypotheses for every q
that fits in σ bits. -/
theorem pedersen_fits (q σ : ℕ) [NeZero q] (hq : q ≤ 2 ^ σ) (g : ZMod q) :
    let Opens := fun (w : ℤ × ℤ) (s : ZMod q) => (w.1 : ZMod q) + g * w.2 = s
    (∀ w s w' s', Opens w s → Opens w' s' → Opens (w + w') (s + s')) ∧
    (univ : Finset (ZMod q)).card ≤ 2 ^ σ ∧ ∀ s : ZMod q, Idem (fun _ => q) s := by
  refine ⟨fun w s w' s' a b => ?_, by simpa using hq, fun s => ⟨Nat.pos_of_ne_zero (NeZero.ne q), by simp⟩⟩
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at *
  rw [← a, ← b]; ring

/-- If only short openings are valid, a string has one opening, and openings do not add. -/
theorem short_escapes :
    let Opens := fun (w : ℤ) (s : ZMod 7) => |w| ≤ 3 ∧ (w : ZMod 7) = s
    (∀ w w' s, Opens w s → Opens w' s → w = w') ∧ Opens 3 3 ∧ ¬ Opens (3 + 3) (3 + 3) := by
  refine ⟨fun w w' s a b => ?_, ⟨by decide, by decide⟩, fun a => absurd a.1 (by decide)⟩
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub w w' 7).1 (a.2.trans b.2.symm)
  have h1 := abs_le.1 a.1
  have h2 := abs_le.1 b.1
  omega

end AdditiveStrings
#print axioms AdditiveStrings.exists_idem
#print axioms AdditiveStrings.sticks_le
#print axioms AdditiveStrings.sticks_prob
#print axioms AdditiveStrings.bind_or_show
#print axioms AdditiveStrings.bind_add_show
#print axioms AdditiveStrings.sticks_tight
#print axioms AdditiveStrings.pedersen_fits
#print axioms AdditiveStrings.short_escapes
