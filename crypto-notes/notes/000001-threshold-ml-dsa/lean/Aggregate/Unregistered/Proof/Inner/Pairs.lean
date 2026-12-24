import Aggregate.Inner.Proof.Verifier.Pairs
import Aggregate.Unregistered.Statement.Inner.Defs
open Compressed

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any

section Sample
open Aggregate.Iop.Front
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

def val1 [Algebra K E] (n lr0 : ℕ) (a : Tab K) (p : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ n), ∑ j ∈ range (2 ^ 17),
    eqv n p i * eqv 17 (fun k => p (n + k)) j * algebraMap K E (slot n lr0 a i j)

theorem val1_aff [Algebra K E] (n lr0 : ℕ) (a : Tab K) :
    AffOn (Set.Iio (n + 17)) (val1 (E := E) n lr0 a) := by
  refine AffOn.sum _ fun i _ => AffOn.sum _ fun j _ => AffOn.mul_const ?_ _
  refine (AffOn.mul (AffOn.eqv n i) ((AffOn.eqv 17 j).drop n) ?_).mono ?_
  · rw [Set.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  · intro x hx; simp at hx ⊢; omega

theorem val1_bits [Algebra K E] [CharP E 2] {n lr0 i j : ℕ} (a : Tab K) (hi : i < 2 ^ n)
    (hj : j < 2 ^ 17) :
    val1 n lr0 a (glue n (bitsOf i) (bitsOf j)) = algebraMap K E (slot n lr0 a i j) := by
  unfold val1
  have e1 : ∀ x, eqv n (glue n (bitsOf i : ℕ → E) (bitsOf j)) x = eqv n (bitsOf i) x :=
    eqv_congr fun b hb => glue_lt hb _ _
  have e2 : (fun k => glue n (bitsOf i : ℕ → E) (bitsOf j) (n + k)) = bitsOf j :=
    funext fun k => glue_add _ _ _ _
  simp only [e1, e2, mul_assoc, ← mul_sum]
  rw [sum_eqv_bits hi fun x => ∑ y ∈ range (2 ^ 17),
    eqv 17 (bitsOf j) y * algebraMap K E (slot n lr0 a x y), sum_eqv_bits hj]

theorem chance_val1 [Algebra K E] [CharP E 2] [Fintype E] {n lr0 : ℕ} {g : Group} {ids : Finset ℕ}
    (hl : lr0 ≤ 17) (hm : g.logMsg = n + lr0) (hids : ids ⊆ range (2 ^ (17 - lr0)))
    {a a' : Tab K} (ha : On g ids a) (ha' : On g ids a') (hne : a ≠ a') :
    chance {d : Fin (n + 17) → E | val1 n lr0 a (point d) = val1 n lr0 a' (point d)} ≤
      ((n + 17 : ℕ) : ℚ) / Fintype.card E := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  have hin : c ∈ ids ∧ k < 2 ^ g.logMsg := by
    by_contra h
    have h' : c ∉ ids ∨ 2 ^ g.logMsg ≤ k := by
      rcases not_and_or.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (not_lt.1 h)
    exact hk (by rw [ha c k h', ha' c k h'])
  have hc' : c < 2 ^ (17 - lr0) := mem_range.1 (hids hin.1)
  have hk' : k < 2 ^ n * 2 ^ lr0 := by rw [← pow_add, ← hm]; exact hin.2
  have hq : k / 2 ^ n < 2 ^ lr0 := Nat.div_lt_of_lt_mul hk'
  have hj : 2 ^ lr0 * c + k / 2 ^ n < 2 ^ 17 := by
    have : 2 ^ 17 = 2 ^ lr0 * 2 ^ (17 - lr0) := by rw [← pow_add]; congr 1; omega
    rw [this]; nlinarith
  have hs : ∀ T : Tab K, slot n lr0 T (k % 2 ^ n) (2 ^ lr0 * c + k / 2 ^ n) = T c k := by
    intro T
    unfold slot
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hq, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hq, add_zero, Nat.mod_add_div]
  have hz := chance_zero ((val1_aff (E := E) n lr0 a).add (val1_aff n lr0 a'))
    ⟨glue n (bitsOf (k % 2 ^ n)) (bitsOf (2 ^ lr0 * c + k / 2 ^ n)), by
      rw [val1_bits a (Nat.mod_lt _ (by positivity)) hj,
        val1_bits a' (Nat.mod_lt _ (by positivity)) hj, hs, hs]
      intro h
      exact hk ((algebraMap K E).injective (CharTwo.add_eq_zero.1 h))⟩
  refine (chance_mono fun d hd => ?_).trans hz
  exact CharTwo.add_eq_zero.2 hd

theorem chance_fst_eq {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (S : Set A) :
    chance {d : A × B | d.1 ∈ S} = chance S := chance_fst S

theorem chance_snd_eq {A B : Type} [Fintype A] [Fintype B] [Nonempty A] (S : Set B) :
    chance {d : A × B | d.2 ∈ S} = chance S := by
  have h : {d : A × B | d.2 ∈ S} = {d : A × B | d.1 ∈ (Set.univ : Set A) ∧ d.2 ∈ S} := by
    ext d; simp
  rw [h, OpFrame.chance_prod_mem, Complete.chance_univ, one_mul]

end Sample

namespace Parts
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
  (P : Parts K E)

def Out (out : List (Leaving E)) : Prop := ∀ c ∈ out, c.Holds P.data

noncomputable def tailB (f₁ f : Tab K) (p : ℕ → E) (v : E) (s₂ s₃ : Claim E) (m : Machine E) :
    Prot (List (Leaving E)) :=
  (P.boolean (P.links m) p v).bind fun o =>
  (P.opening f₁ f o.1 (seven s₂ s₃ m)).bind fun _ => ret (o.2.1 :: o.2.2 :: List.ofFn m.wires)

noncomputable def tailM (f₁ f : Tab K) (p : ℕ → E) (v : E) (s₂ s₃ : Claim E) (t : Items K) :
    Prot (List (Leaving E)) :=
  (P.machine t).bind (P.tailB f₁ f p v s₂ s₃)

noncomputable def tail3 (f₁ f₂ : Tab K) (p : ℕ → E) (v : E) (s₂ : Claim E) (t : Items K) :
    Prot (List (Leaving E)) :=
  send (Tab K) fun f₃ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₃ =>
  send E fun v₃ => P.tailM f₁ (joinWords P.ids₂ f₂ f₃) p v s₂ (sample P.g₁ 1 (point p₃) v₃) t

noncomputable def tail2 (f₁ : Tab K) (p : ℕ → E) (v : E) (t₀ : Items K) :
    Prot (List (Leaving E)) :=
  send (Tab K) fun f₂ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₂ =>
  send E fun v₂ => (P.frontB t₀).bind (P.tail3 f₁ f₂ p v (sample P.g₁ 0 (point p₂) v₂))

theorem tree_eq (f₁ : Tab K) : P.tree f₁ =
    draw (Fin (P.n + 17) → E) fun p₁ => send E fun v₁ =>
      P.frontA.bind (P.tail2 f₁ (point p₁) v₁) := rfl

omit [Algebra K E] [Fintype E] in
theorem seven_iff (s₂ s₃ : Claim E) (m : Machine E) (b : Tab K) :
    (∀ i, (seven s₂ s₃ m i).Holds P.β P.g₁ b) ↔ s₂.Holds P.β P.g₁ b ∧ s₃.Holds P.β P.g₁ b ∧
      m.onC2.Holds P.β P.g₁ b ∧ ∀ i, (m.onC3 i).Holds P.β P.g₁ b := by
  unfold seven
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

omit [Algebra K E] [Fintype E] in
theorem out_iff (c c' : Leaving E) (w : Fin 4 → Leaving E) :
    P.Out (c :: c' :: List.ofFn w) ↔ c.Holds P.data ∧ c'.Holds P.data ∧ ∀ i, (w i).Holds P.data := by
  unfold Out
  rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_ofFn_iff]

def DeadA (f₁ : Tab K) (p : ℕ → E) (v : E) (l : Fin 4 → Link E) : Prop :=
  ∀ a ∈ listAt P.cm P.g₀ P.ids₁ f₁, ¬ (P.Circuit a ∧ (∀ q, LinkAt P.β P.n P.lr0 q (l q) a) ∧
    Sample1 P.n P.lr0 p v a)

def DeadB (f : Tab K) (s₂ s₃ : Claim E) (m : Machine E) : Prop :=
  ∀ b ∈ listAt P.cm P.g₁ (P.ids₂ ∪ P.ids₃) f, ¬ ∀ i, (seven s₂ s₃ m i).Holds P.β P.g₁ b

variable {P} {L₀ L₁ : ℕ} {κ₀ κ : ℚ}

theorem tailB_doomed (hL : P.Lists L₀ L₁ κ₀ κ) (hS : P.Sound κ₀ κ) {f₁ f : Tab K} {p : ℕ → E}
    {v : E} {s₂ s₃ : Claim E} {m : Machine E}
    (h : P.DeadA f₁ p v (P.links m) ∨ P.DeadB f s₂ s₃ m ∨ ¬ ∀ i, (m.wires i).Holds P.data) :
    Doomed (ENNReal.ofReal κ) P.Out (P.tailB f₁ f p v s₂ s₃ m) := by
  have hB := hS.boolean
  have hO := hS.opening
  obtain ⟨h0, -, -, -, -, hκ₀, hκ⟩ := hL
  rcases h with h | h | h
  · have hfin := Set.finite_of_encard_le_coe (h0 f₁)
    have hcard : hfin.toFinset.card ≤ L₀ := by
      have := h0 f₁
      rw [hfin.encard_eq_coe_toFinset_card] at this; exact_mod_cast this
    have hl := Doomed.list hfin.toFinset (fun _ => ENNReal.ofReal κ₀)
      (fun a (o : PointClaim E × Leaving E × Leaving E) =>
        o.1.Holds P.β P.g₀ a ∧ o.2.1.Holds P.data ∧ o.2.2.Holds P.data)
      fun a ha => hB (P.links m) p v a (h a (by simpa using ha))
    have hle : ∑ _a ∈ hfin.toFinset, ENNReal.ofReal κ₀ ≤ ENNReal.ofReal κ := by
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (hfin.toFinset.card : ℚ) * κ₀ ≤ κ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hκ₀).trans hκ
      exact_mod_cast this
    refine Doomed.bind (fun o ho => ?_) (hl.mono hle fun _ h => h)
    by_cases h2 : o.2.1.Holds P.data ∧ o.2.2.Holds P.data
    · exact refuse_bind _ (hO _ _ _ _ fun a ha b _ hc => ho ⟨a, by simpa using ha, hc.1, h2⟩)
    · exact all_bind _ fun _ => doomed_ret.2 fun hc =>
        h2 ⟨((P.out_iff _ _ _).1 hc).1, ((P.out_iff _ _ _).1 hc).2.1⟩
  · exact all_bind _ fun o => refuse_bind _ (hO _ _ _ _ fun a _ b hb hc => h b hb hc.2)
  · exact all_bind _ fun o => all_bind _ fun _ => doomed_ret.2 fun hc => h ((P.out_iff _ _ _).1 hc).2.2

omit [Algebra K E] [Fintype E] in
theorem only_mem₂ {f₂ f₃ b : Tab K}
    (hb : b ∈ listAt P.cm P.g₁ (P.ids₂ ∪ P.ids₃) (joinWords P.ids₂ f₂ f₃)) :
    only P.ids₂ b ∈ listAt P.cm P.g₁ P.ids₂ f₂ := by
  refine ⟨fun c k h => ?_, hb.2.trans (Set.ncard_le_ncard fun x hx c hc => ?_)⟩
  · rcases h with h | h
    · simp [only, h]
    · simp [only, hb.1 c k (Or.inr h)]
  · have := hx c (mem_union_left _ hc)
    have e : only P.ids₂ b c = b c := funext fun k => if_pos hc
    rw [e, this]; exact if_pos hc

omit [Algebra K E] [Fintype E] in
theorem not_mem₂ (hl : P.Layout) {c : ℕ} (hc : c ∈ P.ids₃) : c ∉ P.ids₂ := fun h => by
  have h2 := mem_range.1 (hl.2.2.2.2.2.1 h)
  have h3 := (mem_Ico.1 (hl.2.2.2.2.2.2 hc)).1
  omega

omit [Algebra K E] [Fintype E] in
theorem only_mem₃ (hl : P.Layout) {f₂ f₃ b : Tab K}
    (hb : b ∈ listAt P.cm P.g₁ (P.ids₂ ∪ P.ids₃) (joinWords P.ids₂ f₂ f₃)) :
    only P.ids₃ b ∈ listAt P.cm P.g₁ P.ids₃ f₃ := by
  refine ⟨fun c k h => ?_, hb.2.trans (Set.ncard_le_ncard fun x hx c hc => ?_)⟩
  · rcases h with h | h
    · simp [only, h]
    · simp [only, hb.1 c k (Or.inr h)]
  · have := hx c (mem_union_right _ hc)
    have e : only P.ids₃ b c = b c := funext fun k => if_pos hc
    rw [e, this]; exact if_neg (not_mem₂ hl hc)

omit [Algebra K E] [Fintype E] in
theorem top₂ (hl : P.Layout) {c : ℕ} (hc : c ∈ P.ids₂) :
    c < 2 ^ P.g₁.kappa ∧ c.testBit (P.g₁.kappa - 1) = false := by
  have h2 := mem_range.1 (hl.2.2.2.2.2.1 hc)
  exact ⟨h2.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)), Front.testBit_low h2⟩

omit [Algebra K E] [Fintype E] in
theorem top₃ (hl : P.Layout) {c : ℕ} (hc : c ∈ P.ids₃) :
    c < 2 ^ P.g₁.kappa ∧ c.testBit (P.g₁.kappa - 1) = true := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hl.2.2.2.2.2.2 hc)
  have hk := hl.2.2.2.2.1
  have e : 2 ^ P.g₁.kappa = 2 ^ (P.g₁.kappa - 1) + 2 ^ (P.g₁.kappa - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact ⟨h2, Front.testBit_high (by omega)⟩

omit [Algebra K E] [Fintype E] in
theorem val2_only₂ [CharP E 2] (hl : P.Layout) {b : Tab K} (hb : On P.g₁ (P.ids₂ ∪ P.ids₃) b)
    (p : ℕ → E) : val2 P.β P.g₁ 0 (only P.ids₂ b) p = val2 P.β P.g₁ 0 b p :=
  val2_only P.β (ids' := P.ids₃) hl.2.2.2.2.1
    (fun c k h h' => hb c k (Or.inl (by simp [h, h']))) (fun c hc _ => by simp [(top₃ hl hc).2]) p

omit [Algebra K E] [Fintype E] in
theorem val2_only₃ [CharP E 2] (hl : P.Layout) {b : Tab K} (hb : On P.g₁ (P.ids₂ ∪ P.ids₃) b)
    (p : ℕ → E) : val2 P.β P.g₁ 1 (only P.ids₃ b) p = val2 P.β P.g₁ 1 b p :=
  val2_only P.β (ids' := P.ids₂) hl.2.2.2.2.1
    (fun c k h h' => hb c k (Or.inl (by simp [h, h'])))
    (fun c hc _ => by simp [(top₂ hl hc).2, CharTwo.add_self_eq_zero]) p

omit [Algebra K E] [Fintype E] in
theorem eq_of_only {b b' : Tab K} (hb : On P.g₁ (P.ids₂ ∪ P.ids₃) b)
    (hb' : On P.g₁ (P.ids₂ ∪ P.ids₃) b') (h₂ : only P.ids₂ b = only P.ids₂ b')
    (h₃ : only P.ids₃ b = only P.ids₃ b') : b = b' := by
  funext c k
  by_cases c2 : c ∈ P.ids₂
  · simpa [only, c2] using congrFun (congrFun h₂ c) k
  · by_cases c3 : c ∈ P.ids₃
    · simpa [only, c3] using congrFun (congrFun h₃ c) k
    · rw [hb c k (Or.inl (by simp [c2, c3])), hb' c k (Or.inl (by simp [c2, c3]))]

omit [Algebra K E] in
theorem sample_parts [CharP E 2] (hl : P.Layout) (hL : P.Lists L₀ L₁ κ₀ κ) {ids : Finset ℕ} {o : E}
    (hids : ∀ c ∈ ids, c < 2 ^ P.g₁.kappa ∧ (bitsOf c : ℕ → E) (P.g₁.kappa - 1) = o) {f : Tab K}
    (hf : (listAt P.cm P.g₁ ids f).encard ≤ L₁) :
    chance {d : Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E |
      ∃ a ∈ listAt P.cm P.g₁ ids f, ∃ a' ∈ listAt P.cm P.g₁ ids f, a ≠ a' ∧
        val2 P.β P.g₁ o a (point d) = val2 P.β P.g₁ o a' (point d)} ≤ κ := by
  refine (chance_pair_le _ hf (fun a d => val2 P.β P.g₁ o a (point d)) (by positivity)
    fun a ha a' ha' hne => chance_val2 P.β hl.2.2.2.2.1 hids ha.1 ha'.1 hne).trans
      (le_trans ?_ hL.2.2.2.2.1)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega))
    (by positivity)) (by positivity)

variable [CharP E 2]

theorem tail3_doomed (hl : P.Layout) (hL : P.Lists L₀ L₁ κ₀ κ) (hS : P.Sound κ₀ κ)
    {f₁ f₂ a c : Tab K} {p p₂ : ℕ → E} {v v₂ : E} {t : Items K}
    (ha : ∀ a' ∈ listAt P.cm P.g₀ P.ids₁ f₁, Sample1 P.n P.lr0 p v a' → a' = a)
    (hc : ∀ c' ∈ listAt P.cm P.g₁ P.ids₂ f₂, val2 P.β P.g₁ 0 c' p₂ = v₂ → c' = c)
    (h : ¬ P.Checks t a c) :
    Doomed (ENNReal.ofReal κ) P.Out (P.tail3 f₁ f₂ p v (sample P.g₁ 0 p₂ v₂) t) := by
  intro f₃
  refine doomed_draw_of _ (sample_parts hl hL (o := 1)
    (fun c hc => ⟨(top₃ hl hc).1, by simp [bitsOf, (top₃ hl hc).2]⟩) (hL.2.2.1 f₃))
    fun p₃ hp v₃ => ?_
  by_cases hex : ∃ b ∈ listAt P.cm P.g₁ (P.ids₂ ∪ P.ids₃) (joinWords P.ids₂ f₂ f₃),
      val2 P.β P.g₁ 0 b p₂ = v₂ ∧ val2 P.β P.g₁ 1 b (point p₃) = v₃
  · obtain ⟨b, hb, hb2, hb3⟩ := hex
    have hbc : only P.ids₂ b = c := hc _ (only_mem₂ hb) (by rw [val2_only₂ hl hb.1, hb2])
    have hR : ¬ P.Rows t a b := fun hr => h (hbc ▸ hS.step t a b hr)
    refine Doomed.bind (fun m hm => tailB_doomed hL hS ?_) (hS.machine t a b hb.1 hR)
    by_cases h0 : LinkAt P.β P.n P.lr0 0 m.link0 a ∧ LinkAt P.β P.n P.lr0 2 m.link2 a
    · by_cases hw : ∀ i, (m.wires i).Holds P.data
      · refine Or.inr (Or.inl fun b' hb' h9 => ?_)
        obtain ⟨s2, s3, r2, r3⟩ := (P.seven_iff _ _ _ _).1 h9
        rw [sample_holds] at s2 s3
        have e2 : only P.ids₂ b' = only P.ids₂ b :=
          (hc _ (only_mem₂ hb') (by rw [val2_only₂ hl hb'.1, s2])).trans hbc.symm
        have e3 : only P.ids₃ b' = only P.ids₃ b := by
          by_contra hne
          exact hp ⟨_, only_mem₃ hl hb', _, only_mem₃ hl hb, hne, by
            rw [val2_only₃ hl hb'.1, val2_only₃ hl hb.1, s3, hb3]⟩
        obtain rfl := eq_of_only hb'.1 hb.1 e2 e3
        exact hm ⟨h0.1, h0.2, r2, r3, hw⟩
      · exact Or.inr (Or.inr hw)
    · exact Or.inl fun a' ha' hh => h0 (ha a' ha' hh.2.2 ▸ ⟨hh.2.1 0, hh.2.1 2⟩)
  · refine all_bind _ fun m => tailB_doomed hL hS (Or.inr (Or.inl ?_))
    intro b hb h9
    obtain ⟨s2, s3, -⟩ := (P.seven_iff _ _ _ _).1 h9
    exact hex ⟨b, hb, s2, s3⟩

theorem tail2_doomed (hl : P.Layout) (hL : P.Lists L₀ L₁ κ₀ κ) (hS : P.Sound κ₀ κ)
    {f₁ a : Tab K} {p : ℕ → E} {v : E} {t₀ : Items K}
    (ha : ∀ a' ∈ listAt P.cm P.g₀ P.ids₁ f₁, Sample1 P.n P.lr0 p v a' → a' = a)
    (h : ¬ P.Middle t₀ a) : Doomed (ENNReal.ofReal κ) P.Out (P.tail2 f₁ p v t₀) := by
  intro f₂
  refine doomed_draw_of _ (sample_parts hl hL (o := 0)
    (fun c hc => ⟨(top₂ hl hc).1, by simp [bitsOf, (top₂ hl hc).2]⟩) (hL.2.1 f₂))
    fun p₂ hp v₂ => ?_
  by_cases hex : ∃ c ∈ listAt P.cm P.g₁ P.ids₂ f₂, val2 P.β P.g₁ 0 c (point p₂) = v₂
  · obtain ⟨c, hc, hv⟩ := hex
    refine Doomed.bind (fun t ht => tail3_doomed hl hL hS ha (fun c' hc' hv' => ?_) ht)
      (hS.frontB t₀ a c hc.1 h)
    by_contra hne
    exact hp ⟨c', hc', c, hc, hne, hv'.trans hv.symm⟩
  · refine all_bind _ fun t f₃ => all_draw fun p₃ v₃ => all_bind _ fun m =>
      tailB_doomed hL hS (Or.inr (Or.inl fun b hb h9 => ?_))
    have s2 := ((P.seven_iff _ _ _ _).1 h9).1
    exact hex ⟨_, only_mem₂ hb, by rw [val2_only₂ hl hb.1]; exact s2⟩

omit [CharP E 2] in
theorem wait_machine {f₁ : Tab K} {p : ℕ → E} {v : E} {ε : ENNReal}
    (h : ∀ f s₂ s₃ t, Doomed ε P.Out (P.tailM f₁ f p v s₂ s₃ t)) :
    Doomed ε P.Out (P.frontA.bind (P.tail2 f₁ p v)) :=
  all_bind _ fun _ _ => all_draw fun _ _ => all_bind _ fun _ _ => all_draw fun _ _ => h _ _ _ _

end Parts

open Aggregate.Iop.Inner.Any.Parts in
theorem pairs : PairsStmt := by
  intro K E _ _ _ _ _ _ P L₀ L₁ κ₀ κ f₁ hl hL hS hG
  change Doomed _ P.Out _
  rw [tree_eq]
  have hb : chance {d : Fin (P.n + 17) → E | ∃ a ∈ listAt P.cm P.g₀ P.ids₁ f₁,
      ∃ a' ∈ listAt P.cm P.g₀ P.ids₁ f₁, a ≠ a' ∧
        val1 P.n P.lr0 a (point d) = val1 P.n P.lr0 a' (point d)} ≤ κ := by
    refine (chance_pair_le _ (hL.1 f₁) (fun a d => val1 P.n P.lr0 a (point d)) (by positivity)
      fun a ha a' ha' hne => chance_val1 hl.1 hl.2.2.1 (hl.2.1 ▸ hl.2.2.2.1) ha.1 ha'.1 hne).trans
        (le_trans ?_ hL.2.2.2.1)
    have h1 := hl.1
    have h2 := hl.2.1
    have h3 := hl.2.2.1
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega))
      (by positivity)) (by positivity)
  refine doomed_draw_of _ hb fun p₁ hp v₁ => ?_
  by_cases hex : ∃ a ∈ listAt P.cm P.g₀ P.ids₁ f₁, Sample1 P.n P.lr0 (point p₁) v₁ a
  swap
  · exact wait_machine fun f s₂ s₃ t => all_bind _ fun m =>
      tailB_doomed hL hS (Or.inl fun a ha hh => hex ⟨a, ha, hh.2.2⟩)
  obtain ⟨a, ha, hv⟩ := hex
  have hu : ∀ a' ∈ listAt P.cm P.g₀ P.ids₁ f₁, Sample1 P.n P.lr0 (point p₁) v₁ a' → a' = a := by
    intro a' ha' hv'
    by_contra hne
    exact hp ⟨a', ha', a, ha, hne, Eq.trans hv' (Eq.symm hv)⟩
  by_cases hR : P.Ring a
  swap
  · exact Doomed.bind (fun t₀ ht => tail2_doomed hl hL hS hu ht) (hS.frontA a hR)
  by_cases hT : P.Tie a
  swap
  · exact wait_machine fun f s₂ s₃ t => Doomed.bind
      (fun m h1 => tailB_doomed hL hS (Or.inl fun a' ha' hh => h1 (hu a' ha' hh.2.2 ▸ hh.2.1 1)))
      (hS.draws t (fun u _ => LinkAt P.β P.n P.lr0 1 (P.link1 u) a) κ
        ((chance_fst_eq {u | LinkAt P.β P.n P.lr0 1 (P.link1 u) a}).trans_le (hS.one a hT)))
  by_cases hP : P.Pub a
  swap
  · exact wait_machine fun f s₂ s₃ t => Doomed.bind
      (fun m h1 => tailB_doomed hL hS (Or.inl fun a' ha' hh => h1 (hu a' ha' hh.2.2 ▸ hh.2.1 3)))
      (hS.draws t (fun _ u => LinkAt P.β P.n P.lr0 3 (P.link3 u) a) κ
        ((chance_snd_eq {u | LinkAt P.β P.n P.lr0 3 (P.link3 u) a}).trans_le (hS.three a hP)))
  have hc : ¬ P.Circuit a := fun hc => hG a ha (hS.good a hR hT hP hc)
  exact wait_machine fun f s₂ s₃ t => all_bind _ fun m =>
    tailB_doomed hL hS (Or.inl fun a' ha' hh => hc (hu a' ha' hh.2.2 ▸ hh.1))

open Aggregate.Iop.Inner.Any.Parts Aggregate.Iop.Complete in
theorem pairs_live : PairsLiveStmt := by
  intro K E _ _ _ _ _ _ P δ a f₁ hl h0 h1 hLv hf₁
  obtain ⟨hA, hB, hM, hL1, hBo, hO⟩ := hLv
  change ¬ Doomed _ P.Out _
  rw [tree_eq]
  refine nd_draw Set.univ h0 (by rwa [chance_univ]) fun p₁ _ =>
    nd_send (val1 P.n P.lr0 a (point p₁)) (nd_bind (fun t₀ ht₀ => ?_) hA)
  obtain ⟨c, hc, hB⟩ := hB t₀ ht₀
  refine nd_send (fun x i => enc P.g₁.logMsg (c i) (P.cm x))
    (nd_draw Set.univ h0 (by rwa [chance_univ]) fun p₂ _ =>
      nd_send (val2 P.β P.g₁ 0 c (point p₂)) (nd_bind (fun t ht => ?_) hB))
  obtain ⟨b, hb, hbc, hM⟩ := hM t c hc ht
  refine nd_send (fun x i => enc P.g₁.logMsg (b i) (P.cm x))
    (nd_draw Set.univ h0 (by rwa [chance_univ]) fun p₃ _ =>
      nd_send (val2 P.β P.g₁ 1 b (point p₃)) (nd_bind (fun m hm =>
        nd_bind (fun o ho => nd_bind (R := fun _ => True) (fun _ _ => ?_)
          (hO b _ _ _ _ hb hf₁ ?_ ho.1 ?_)) (hBo _ _ _ (fun q => ?_) rfl)) hM))
  · exact fun h => doomed_ret.1 h ((P.out_iff _ _ _).2 ⟨ho.2.1, ho.2.2, hm.2.2.2.2⟩)
  · intro x _ i _
    unfold joinWords
    split_ifs with hi
    · have : c i = b i := by rw [← hbc]; exact funext fun k => if_pos hi
      simp only [this]
    · rfl
  · refine (P.seven_iff _ _ _ _).2 ⟨?_, rfl, hm.2.2.1, hm.2.2.2.1⟩
    rw [sample_holds, ← val2_only₂ hl hb, hbc]
  · fin_cases q
    exacts [hm.1, (hL1 _).1, hm.2.1, (hL1 _).2]

end Aggregate.Iop.Inner.Any
