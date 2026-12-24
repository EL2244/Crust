import Aggregate.Inner.Proof.Verifier.Samples
import Aggregate.Outer.Proof.Opening.Complete
open Compressed

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner

section Frame
variable {S T : Type} {κ : ENNReal}

theorem all_bind {R : T → Prop} (p : Prot S) {q : S → Prot T} (h : ∀ s, Doomed κ R (q s)) :
    Doomed κ R (p.bind q) :=
  Doomed.bind (R := fun _ => False) (fun s _ => h s) (doomed_of_false κ p)

theorem all_draw {R : S → Prop} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S}
    (h : ∀ c, Doomed κ R (k c)) : Doomed κ R (draw C k) :=
  doomed_chal_of_bad ∅ (by simp [Pr]) fun c _ => h c

theorem refuse_bind {R : T → Prop} {p : Prot S} (q : S → Prot T)
    (h : Doomed κ (fun _ => True) p) : Doomed κ R (p.bind q) :=
  Doomed.bind (fun _ hs => (hs trivial).elim) h

end Frame

namespace Parts
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
  (P : Parts K E)

def Out (out : List (Leaving E)) : Prop := ∀ c ∈ out, c.Holds P.data

noncomputable def tailB (f₁ f : Tab K) (p : ℕ → E) (v : E) (s₂ s₃ : Claim E) (m : Machine E)
    (l₁ : Link E) : Prot (List (Leaving E)) :=
  (P.boolean m.link0 l₁ p v).bind fun o =>
  (P.opening f₁ f o.1 (nine s₂ s₃ m)).bind fun _ => ret (o.2 :: List.ofFn m.wires)

noncomputable def tailM (f₁ f : Tab K) (p : ℕ → E) (v : E) (s₂ s₃ : Claim E) (t : Items K) :
    Prot (List (Leaving E)) :=
  (P.machine t).bind fun m => P.link1.bind fun l₁ => P.tailB f₁ f p v s₂ s₃ m l₁

noncomputable def tail3 (f₁ f₂ : Tab K) (p : ℕ → E) (v : E) (s₂ : Claim E) (t : Items K) :
    Prot (List (Leaving E)) :=
  send (Tab K) fun f₃ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₃ =>
  send E fun v₃ => P.tailM f₁ (joinWords P.ids₂ f₂ f₃) p v s₂ (sample P.g₁ 1 (point p₃) v₃) t

noncomputable def tail2 (f₁ : Tab K) (p : ℕ → E) (v : E) (t₀ : Items K) :
    Prot (List (Leaving E)) :=
  send (Tab K) fun f₂ => draw (Fin (P.g₁.logMsg + 6 + (P.g₁.kappa - 1)) → E) fun p₂ =>
  send E fun v₂ => (P.frontB t₀).bind (P.tail3 f₁ f₂ p v (sample P.g₁ 0 (point p₂) v₂))

theorem tree_eq (f₁ : Tab K) : P.tree f₁ =
    draw (Fin (P.n + 13) → E) fun p₁ => send E fun v₁ =>
      P.frontA.bind (P.tail2 f₁ (point p₁) v₁) := rfl

omit [Algebra K E] [Fintype E] in
theorem nine_iff (s₂ s₃ : Claim E) (m : Machine E) (b : Tab K) :
    (∀ i, (nine s₂ s₃ m i).Holds P.β P.g₁ b) ↔ s₂.Holds P.β P.g₁ b ∧ s₃.Holds P.β P.g₁ b ∧
      m.onC2.Holds P.β P.g₁ b ∧ ∀ i, (m.onC3 i).Holds P.β P.g₁ b := by
  unfold nine
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

omit [Algebra K E] [Fintype E] in
theorem out_iff (c : Leaving E) (w : Fin 4 → Leaving E) :
    P.Out (c :: List.ofFn w) ↔ c.Holds P.data ∧ ∀ i, (w i).Holds P.data := by
  unfold Out
  rw [List.forall_mem_cons, List.forall_mem_ofFn_iff]

def DeadA (f₁ : Tab K) (p : ℕ → E) (v : E) (l₀ l₁ : Link E) : Prop :=
  ∀ a ∈ listAt P.cm P.g₀ P.ids₁ f₁, ¬ (P.Circuit a ∧ l₀.Holds P.β P.n P.lr0 10 a ∧
    l₁.Holds P.β P.n P.lr0 9 a ∧ Sample1 P.n P.lr0 p v a)

def DeadB (f : Tab K) (s₂ s₃ : Claim E) (m : Machine E) : Prop :=
  ∀ b ∈ listAt P.cm P.g₁ (P.ids₂ ∪ P.ids₃) f, ¬ ∀ i, (nine s₂ s₃ m i).Holds P.β P.g₁ b

variable {P} {L₀ L₁ : ℕ} {κ₀ κ : ℚ}

theorem tailB_doomed (hL : P.Lists L₀ L₁ κ₀ κ) (hS : P.Sound κ₀ κ) {f₁ f : Tab K} {p : ℕ → E}
    {v : E} {s₂ s₃ : Claim E} {m : Machine E} {l₁ : Link E}
    (h : P.DeadA f₁ p v m.link0 l₁ ∨ P.DeadB f s₂ s₃ m ∨ ¬ ∀ i, (m.wires i).Holds P.data) :
    Doomed (ENNReal.ofReal κ) P.Out (P.tailB f₁ f p v s₂ s₃ m l₁) := by
  obtain ⟨-, -, -, -, -, -, hB, hO, -⟩ := hS
  obtain ⟨h0, -, -, -, -, hκ₀, hκ⟩ := hL
  rcases h with h | h | h
  · have hfin := Set.finite_of_encard_le_coe (h0 f₁)
    have hcard : hfin.toFinset.card ≤ L₀ := by
      have := h0 f₁
      rw [hfin.encard_eq_coe_toFinset_card] at this; exact_mod_cast this
    have hl := Doomed.list hfin.toFinset (fun _ => ENNReal.ofReal κ₀)
      (fun a (o : PointClaim E × Leaving E) => o.1.Holds P.β P.g₀ a ∧ o.2.Holds P.data)
      fun a ha => hB m.link0 l₁ p v a (h a (by simpa using ha))
    have hle : ∑ _a ∈ hfin.toFinset, ENNReal.ofReal κ₀ ≤ ENNReal.ofReal κ := by
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (hfin.toFinset.card : ℚ) * κ₀ ≤ κ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hκ₀).trans hκ
      exact_mod_cast this
    refine Doomed.bind (fun o ho => ?_) (hl.mono hle fun _ h => h)
    by_cases h2 : o.2.Holds P.data
    · exact refuse_bind _ (hO _ _ _ _ fun a ha b _ hc => ho ⟨a, by simpa using ha, hc.1, h2⟩)
    · exact all_bind _ fun _ => doomed_ret.2 fun hc => h2 ((P.out_iff _ _).1 hc).1
  · exact all_bind _ fun o => refuse_bind _ (hO _ _ _ _ fun a _ b hb hc => h b hb hc.2)
  · exact all_bind _ fun o => all_bind _ fun _ => doomed_ret.2 fun hc => h ((P.out_iff _ _).1 hc).2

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

theorem tail3_doomed (hl : P.Layout) (hL : P.Lists L₀ L₁ κ₀ κ) (hS : P.Sound κ₀ κ) (hC : P.Count)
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
    have hR : ¬ P.Rows t a b := fun hr => h (hbc ▸ hS.2.2.1 hC t a b hr)
    refine Doomed.bind (fun m hm => all_bind _ fun l₁ => tailB_doomed hL hS ?_)
      (hS.2.2.2.1 hC t a b hb.1 hR)
    by_cases h0 : m.link0.Holds P.β P.n P.lr0 10 a
    · by_cases hw : ∀ i, (m.wires i).Holds P.data
      · refine Or.inr (Or.inl fun b' hb' h9 => ?_)
        obtain ⟨s2, s3, r2, r3⟩ := (P.nine_iff _ _ _ _).1 h9
        rw [sample_holds] at s2 s3
        have e2 : only P.ids₂ b' = only P.ids₂ b :=
          (hc _ (only_mem₂ hb') (by rw [val2_only₂ hl hb'.1, s2])).trans hbc.symm
        have e3 : only P.ids₃ b' = only P.ids₃ b := by
          by_contra hne
          exact hp ⟨_, only_mem₃ hl hb', _, only_mem₃ hl hb, hne, by
            rw [val2_only₃ hl hb'.1, val2_only₃ hl hb.1, s3, hb3]⟩
        obtain rfl := eq_of_only hb'.1 hb.1 e2 e3
        exact hm ⟨h0, r2, r3, hw⟩
      · exact Or.inr (Or.inr hw)
    · exact Or.inl fun a' ha' hh => h0 (ha a' ha' hh.2.2.2 ▸ hh.2.1)
  · refine all_bind _ fun m => all_bind _ fun l₁ => tailB_doomed hL hS (Or.inr (Or.inl ?_))
    intro b hb h9
    obtain ⟨s2, s3, -⟩ := (P.nine_iff _ _ _ _).1 h9
    exact hex ⟨b, hb, s2, s3⟩

theorem tail2_doomed (hl : P.Layout) (hL : P.Lists L₀ L₁ κ₀ κ) (hS : P.Sound κ₀ κ) (hC : P.Count)
    {f₁ a : Tab K} {p : ℕ → E} {v : E} {t₀ : Items K}
    (ha : ∀ a' ∈ listAt P.cm P.g₀ P.ids₁ f₁, Sample1 P.n P.lr0 p v a' → a' = a)
    (h : ¬ P.Middle t₀ a) : Doomed (ENNReal.ofReal κ) P.Out (P.tail2 f₁ p v t₀) := by
  intro f₂
  refine doomed_draw_of _ (sample_parts hl hL (o := 0)
    (fun c hc => ⟨(top₂ hl hc).1, by simp [bitsOf, (top₂ hl hc).2]⟩) (hL.2.1 f₂))
    fun p₂ hp v₂ => ?_
  by_cases hex : ∃ c ∈ listAt P.cm P.g₁ P.ids₂ f₂, val2 P.β P.g₁ 0 c (point p₂) = v₂
  · obtain ⟨c, hc, hv⟩ := hex
    refine Doomed.bind (fun t ht => tail3_doomed hl hL hS hC ha (fun c' hc' hv' => ?_) ht)
      (hS.2.1 hC t₀ a c hc.1 h)
    by_contra hne
    exact hp ⟨c', hc', c, hc, hne, hv'.trans hv.symm⟩
  · refine all_bind _ fun t f₃ => all_draw fun p₃ v₃ => all_bind _ fun m => all_bind _ fun l₁ =>
      tailB_doomed hL hS (Or.inr (Or.inl fun b hb h9 => ?_))
    have s2 := ((P.nine_iff _ _ _ _).1 h9).1
    exact hex ⟨_, only_mem₂ hb, by rw [val2_only₂ hl hb.1]; exact s2⟩

omit [CharP E 2] in
theorem wait_machine {f₁ : Tab K} {p : ℕ → E} {v : E} {ε : ENNReal}
    (h : ∀ f s₂ s₃ t, Doomed ε P.Out (P.tailM f₁ f p v s₂ s₃ t)) :
    Doomed ε P.Out (P.frontA.bind (P.tail2 f₁ p v)) :=
  all_bind _ fun _ _ => all_draw fun _ _ => all_bind _ fun _ _ => all_draw fun _ _ => h _ _ _ _

end Parts

open Aggregate.Iop.Inner.Parts in
theorem pairs : PairsStmt := by
  intro K E _ _ _ _ _ _ P L₀ L₁ κ₀ κ f₁ hl hL hS hG
  change Doomed _ P.Out _
  rw [tree_eq]
  by_cases hC : P.Count
  swap
  · exact all_draw fun p₁ v₁ => wait_machine fun f s₂ s₃ t => refuse_bind _ (hS.2.2.2.2.1 hC t)
  have hb : chance {d : Fin (P.n + 13) → E | ∃ a ∈ listAt P.cm P.g₀ P.ids₁ f₁,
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
  · exact wait_machine fun f s₂ s₃ t => all_bind _ fun m => all_bind _ fun l₁ =>
      tailB_doomed hL hS (Or.inl fun a ha hh => hex ⟨a, ha, hh.2.2.2⟩)
  obtain ⟨a, ha, hv⟩ := hex
  have hu : ∀ a' ∈ listAt P.cm P.g₀ P.ids₁ f₁, Sample1 P.n P.lr0 (point p₁) v₁ a' → a' = a := by
    intro a' ha' hv'
    by_contra hne
    exact hp ⟨a', ha', a, ha, hne, Eq.trans hv' (Eq.symm hv)⟩
  by_cases hR : P.Ring a
  swap
  · exact Doomed.bind (fun t₀ ht => tail2_doomed hl hL hS hC hu ht) (hS.1 hC a hR)
  by_cases hT : P.Tie a
  swap
  · exact wait_machine fun f s₂ s₃ t => all_bind _ fun m => Doomed.bind
      (fun l₁ h1 => tailB_doomed hL hS (Or.inl fun a' ha' hh => h1 (hu a' ha' hh.2.2.2 ▸ hh.2.2.1)))
      (hS.2.2.2.2.2.1 a hT)
  have hc : ¬ P.Circuit a := fun hc => hG a ha (hS.2.2.2.2.2.2.2.2 hC a hR hT hc)
  exact wait_machine fun f s₂ s₃ t => all_bind _ fun m => all_bind _ fun l₁ =>
    tailB_doomed hL hS (Or.inl fun a' ha' hh => hc (hu a' ha' hh.2.2.2 ▸ hh.1))

open Aggregate.Iop.Inner.Parts Aggregate.Iop.Complete in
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
      nd_send (val2 P.β P.g₁ 1 b (point p₃)) (nd_bind (fun m hm => nd_bind (fun l₁ hl₁ =>
        nd_bind (fun o ho => nd_bind (R := fun _ => True) (fun _ _ => ?_)
          (hO b _ _ _ _ hb hf₁ ?_ ho.1 ?_)) (hBo _ _ _ _ hm.1 hl₁ rfl)) hL1) hM))
  · exact fun h => doomed_ret.1 h ((P.out_iff _ _).2 ⟨ho.2, hm.2.2.2⟩)
  · intro x _ i _
    unfold joinWords
    split_ifs with hi
    · have : c i = b i := by rw [← hbc]; exact funext fun k => if_pos hi
      simp only [this]
    · rfl
  · refine (P.nine_iff _ _ _ _).2 ⟨?_, rfl, hm.2.1, hm.2.2.1⟩
    rw [sample_holds, ← val2_only₂ hl hb, hbc]

end Aggregate.Iop.Inner
