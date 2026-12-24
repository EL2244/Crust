import Model.Smooth.Sum2
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

variable {α β γ : Type} {S S' T : α → Prop} {f g : α → ℝ} {s t B : ℝ}

theorem HasSum.add (h : HasSum S f s) (k : HasSum S g t) : HasSum S (fun a => f a + g a) (s + t) := by
  refine ⟨fun a ha => by have := h.nn a ha; have := k.nn a ha; grind, h.ub.add k.ub,
    fun U hU => le_of_forall_pos (fun ε hε => ?_)⟩
  obtain ⟨l1, n1, m1, a1⟩ := h.approx (ε := ε / 2) (by grind)
  obtain ⟨l2, n2, m2, a2⟩ := k.approx (ε := ε / 2) (by grind)
  obtain ⟨m, hn, hm⟩ := exists_nodup (l1 ++ l2)
  have hS : ∀ a ∈ m, S a := fun a ha => (List.mem_append.1 ((hm a).1 ha)).elim (m1 a) (m2 a)
  have b1 := lsum_le_of_subset (f := f) (m := m) n1 (fun a ha => (hm a).2 (List.mem_append.2 (Or.inl ha)))
    (fun a ha => h.nn a (hS a ha))
  have b2 := lsum_le_of_subset (f := g) (m := m) n2 (fun a ha => (hm a).2 (List.mem_append.2 (Or.inr ha)))
    (fun a ha => k.nn a (hS a ha))
  have b3 := hU m hn hS
  rw [lsum_add] at b3
  grind
theorem HasSum.mul_left (h : HasSum S f s) {c : ℝ} (hc : 0 ≤ c) : HasSum S (fun a => c * f a) (c * s) := by
  refine ⟨fun a ha => Noise.mul_nonneg' hc (h.nn a ha), h.ub.mul_left hc, fun U hU => ?_⟩
  by_cases e : c = 0
  · have := hU.nonneg
    rw [e]; grind
  · have cp : 0 < c := by grind
    have ci := Noise.inv_pos' cp
    have cm : c * c⁻¹ = 1 := Field.mul_inv_cancel e
    have h1 : SumLe S f (c⁻¹ * U) := (hU.mul_left (Std.le_of_lt ci)).mono (fun _ ha => ha) (fun a _ => by
      show f a ≤ c⁻¹ * (c * f a)
      have : c⁻¹ * (c * f a) = f a := by grind
      rw [this]; exact Std.le_refl _)
    have h2 := Noise.mul_le_left hc (h.least _ h1)
    have h3 : c * (c⁻¹ * U) = U := by grind
    rwa [h3] at h2
theorem HasSum.mul_right (h : HasSum S f s) {c : ℝ} (hc : 0 ≤ c) : HasSum S (fun a => f a * c) (s * c) := by
  have := (h.mul_left hc).congr (S' := S) (g := fun a => f a * c) (fun _ => Iff.rfl)
    (fun a _ => CommSemiring.mul_comm _ _)
  rwa [CommSemiring.mul_comm c s] at this
theorem HasSum.sub (h : HasSum S' g t) (hS : ∀ a, S a → S' a) (h0 : ∀ a, S a → 0 ≤ f a)
    (hf : ∀ a, S a → f a ≤ g a) : HasSum S f (tsum S f) := (h.ub.mono hS hf).hasSum h0
theorem HasSum.union (h : HasSum S f s) (k : HasSum S' f t) (hd : ∀ a, S a → ¬ S' a)
    (hT : ∀ a, T a ↔ S a ∨ S' a) : HasSum T f (s + t) := by
  refine ⟨fun a ha => ((hT a).1 ha).elim (h.nn a) (k.nn a), h.ub.union k.ub (fun a ha => (hT a).1 ha),
    fun U hU => le_of_forall_pos (fun ε hε => ?_)⟩
  obtain ⟨l1, n1, m1, a1⟩ := h.approx (ε := ε / 2) (by grind)
  obtain ⟨l2, n2, m2, a2⟩ := k.approx (ε := ε / 2) (by grind)
  have b := hU (l1 ++ l2) (List.nodup_append.2 ⟨n1, n2, fun a ha b hb e => hd a (m1 a ha) (e ▸ m2 b hb)⟩)
    (fun a ha => (hT a).2 ((List.mem_append.1 ha).imp (m1 a) (m2 a)))
  rw [lsum_append] at b
  grind
theorem HasSum.of_supp (h : HasSum S f s) (h1 : ∀ a, S a → S' a ∨ f a = 0) (h2 : ∀ a, S' a → S a ∨ f a = 0) :
    HasSum S' f s :=
  ⟨fun a ha => (h2 a ha).elim (h.nn a) (fun e => by rw [e]; exact Std.le_refl _),
   h.ub.of_supp (fun a ha => (h2 a ha).imp id (fun e => by rw [e]; exact Std.le_refl _)),
   fun U hU => h.least U (hU.of_supp (fun a ha => (h1 a ha).imp id (fun e => by rw [e]; exact Std.le_refl _)))⟩
theorem hasSum_bij {T : β → Prop} (e : β → α) (hS : ∀ b, T b → S (e b))
    (hi : ∀ b b', T b → T b' → e b = e b' → b = b') (hs : ∀ a, S a → ∃ b, T b ∧ e b = a) :
    HasSum T (fun b => f (e b)) s ↔ HasSum S f s :=
  ⟨fun h => ⟨fun a ha => by obtain ⟨b, hb, rfl⟩ := hs a ha; exact h.nn b hb, SumLe.surj e h.ub hs,
      fun U hU => h.least U (hU.inj e hS hi)⟩,
   fun h => ⟨fun b hb => h.nn _ (hS b hb), h.ub.inj e hS hi, fun U hU => h.least U (SumLe.surj e hU hs)⟩⟩

theorem SumLe.of_sigma {T : α → β → Prop} {F : α → β → ℝ} (hF : ∀ a, S a → HasSum (T a) (F a) (g a))
    (h : SumLe (fun p : α × β => S p.1 ∧ T p.1 p.2) (fun p => F p.1 p.2) B) : SumLe S g B := by
  have key : ∀ l : List α, l.Nodup → (∀ a ∈ l, S a) → ∀ ε : ℝ, 0 < ε → ∃ m : List (α × β), m.Nodup ∧
      (∀ p ∈ m, p.1 ∈ l ∧ T p.1 p.2) ∧ lsum l g ≤ lsum m (fun p => F p.1 p.2) + ε := by
    intro l
    induction l with
    | nil =>
      intro _ _ ε hε
      refine ⟨[], List.nodup_nil, fun _ hp => absurd hp List.not_mem_nil, ?_⟩
      rw [lsum_nil, lsum_nil]; grind
    | cons a l ih =>
      intro hl hm ε hε
      have hn := List.nodup_cons.1 hl
      obtain ⟨m, n1, m1, a1⟩ := ih hn.2 (fun b hb => hm b (List.mem_cons_of_mem _ hb)) (ε / 2) (by grind)
      obtain ⟨k, n2, m2, a2⟩ := (hF a (hm a List.mem_cons_self)).approx (ε := ε / 2) (by grind)
      refine ⟨k.map (fun b => (a, b)) ++ m, List.nodup_append.2 ⟨nodup_map_on n2 (fun _ _ _ _ e => congrArg Prod.snd e),
        n1, fun p hp p' hp' e => ?_⟩, fun p hp => ?_, ?_⟩
      · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
        have := (m1 p' hp').1
        rw [← e] at this
        exact hn.1 this
      · rcases List.mem_append.1 hp with h1 | h1
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1
          exact ⟨List.mem_cons_self, m2 b hb⟩
        · exact ⟨List.mem_cons_of_mem _ (m1 p h1).1, (m1 p h1).2⟩
      · rw [lsum_append, lsum_map, lsum_cons]
        have e : lsum k (fun b => F (a, b).1 (a, b).2) = lsum k (F a) := rfl
        rw [e]; grind
  intro l hl hm
  apply le_of_forall_pos; intro ε hε
  obtain ⟨m, n1, m1, a1⟩ := key l hl hm ε hε
  have := h m n1 (fun p hp => ⟨hm _ (m1 p hp).1, (m1 p hp).2⟩)
  grind
theorem hasSum_sigma {T : α → β → Prop} {F : α → β → ℝ} (hF : ∀ a, S a → HasSum (T a) (F a) (g a)) :
    HasSum (fun p : α × β => S p.1 ∧ T p.1 p.2) (fun p => F p.1 p.2) s ↔ HasSum S g s :=
  ⟨fun h => ⟨fun a ha => (hF a ha).nonneg, SumLe.of_sigma hF h.ub,
      fun U hU => h.least U (SumLe.sigma (fun a ha => (hF a ha).ub) hU)⟩,
   fun h => ⟨fun p hp => (hF p.1 hp.1).nn p.2 hp.2, SumLe.sigma (fun a ha => (hF a ha).ub) h.ub,
      fun U hU => h.least U (SumLe.of_sigma hF hU)⟩⟩
theorem HasSum.fibre {C : γ → Prop} (h : HasSum S f s) (π : α → γ) (hC : ∀ a, S a → C (π a)) :
    HasSum C (fun c => tsum (fun a => S a ∧ π a = c) f) s := by
  refine (hasSum_sigma (S := C) (T := fun c a => S a ∧ π a = c) (F := fun _ a => f a)
    (fun c _ => h.sub (fun _ ha => ha.1) (fun a ha => h.nn a ha.1) (fun _ _ => Std.le_refl _))).1 ?_
  refine (hasSum_bij (T := S) (S := fun p : γ × α => C p.1 ∧ (S p.2 ∧ π p.2 = p.1)) (f := fun p => f p.2)
    (fun a => (π a, a)) (fun a ha => ⟨hC a ha, ha, rfl⟩) (fun _ _ _ _ e => congrArg Prod.snd e)
    (fun p hp => ⟨p.2, hp.2.1, Prod.ext hp.2.2 rfl⟩)).1 h
theorem hasSum_swap {T : β → Prop} {F : α → β → ℝ} {g : α → ℝ} {g' : β → ℝ}
    (h1 : ∀ a, S a → HasSum T (F a) (g a)) (h2 : ∀ b, T b → HasSum S (fun a => F a b) (g' b))
    (h : HasSum S g s) : HasSum T g' s := by
  have a := (hasSum_sigma (T := fun _ => T) h1).2 h
  refine (hasSum_sigma (S := T) (T := fun _ => S) (F := fun b a => F a b) h2).1 ?_
  exact (hasSum_bij (T := fun p : β × α => T p.1 ∧ S p.2) (S := fun p : α × β => S p.1 ∧ T p.2)
    (f := fun p => F p.1 p.2) (fun p => (p.2, p.1)) (fun _ hp => ⟨hp.2, hp.1⟩)
    (fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
    (fun p hp => ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, rfl⟩)).2 a
theorem HasSum.prod {T : β → Prop} {g : β → ℝ} (h : HasSum S f s) (k : HasSum T g t) :
    HasSum (fun p : α × β => S p.1 ∧ T p.2) (fun p => f p.1 * g p.2) (s * t) :=
  (hasSum_sigma (T := fun _ => T) (F := fun a b => f a * g b) (g := fun a => f a * t)
    (fun a ha => k.mul_left (h.nn a ha))).2 (h.mul_right k.nonneg)
theorem hasSum_list {l : List α} (hl : l.Nodup) (hS : ∀ a, S a ↔ a ∈ l) (h0 : ∀ a ∈ l, 0 ≤ f a) :
    HasSum S f (lsum l f) :=
  ⟨fun a ha => h0 a ((hS a).1 ha), fun _ hn hm => lsum_le_of_subset hn (fun a ha => (hS a).1 (hm a ha)) h0,
   fun _ hU => hU l hl (fun a ha => (hS a).2 ha)⟩
theorem hasSum_range (n : Nat) {f : Nat → ℝ} (h0 : ∀ i, i < n → 0 ≤ f i) :
    HasSum (fun i => i < n) f (sumTo n f) := by
  rw [← lsum_range]
  exact hasSum_list List.nodup_range (fun _ => List.mem_range.symm) (fun a ha => h0 a (List.mem_range.1 ha))
theorem hasSum_single (a : α) (h0 : 0 ≤ f a) : HasSum (fun b => b = a) f (f a) := by
  have := hasSum_list (S := fun b => b = a) (f := f) (l := [a])
    (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) (fun _ => List.mem_singleton.symm)
    (fun b hb => by rw [List.mem_singleton.1 hb]; exact h0)
  rwa [lsum_cons, lsum_nil, show f a + 0 = f a by grind] at this
theorem hasSum_empty (h : ∀ a, ¬ S a) : HasSum S f 0 :=
  hasSum_list (l := []) List.nodup_nil (fun a => ⟨fun ha => absurd ha (h a), fun ha => absurd ha List.not_mem_nil⟩)
    (fun _ ha => absurd ha List.not_mem_nil)
theorem hasSum_zero (S : α → Prop) : HasSum S (fun _ => (0 : ℝ)) 0 :=
  ⟨fun _ _ => Std.le_refl _, fun l _ _ => by rw [lsum_zero]; exact Std.le_refl _, fun _ hU => hU.nonneg⟩
theorem hasSum_sumTo (n : Nat) {F : Nat → α → ℝ} {v : Nat → ℝ} (h : ∀ i, i < n → HasSum S (F i) (v i)) :
    HasSum S (fun a => sumTo n (fun i => F i a)) (sumTo n v) := by
  induction n with
  | zero =>
    rw [sumTo_zero]
    exact (hasSum_zero S).congr (fun _ => Iff.rfl) (fun _ _ => (sumTo_zero _).symm)
  | succ n ih =>
    rw [sumTo_succ]
    exact ((ih (fun i hi => h i (by omega))).add (h n (by omega))).congr (fun _ => Iff.rfl)
      (fun a _ => (sumTo_succ n (fun i => F i a)).symm)
theorem SumLe.symSum_le {f : Int → ℝ} (h : SumLe All f B) (N : Nat) : symSum N f ≤ B := by
  rw [← lsum_symList]; exact h _ (symList_nodup N) (fun _ _ => trivial)
theorem SumLe.sumTo_le {f : Nat → ℝ} (h : SumLe All f B) (N : Nat) : sumTo N f ≤ B := by
  rw [← lsum_range]; exact h _ List.nodup_range (fun _ _ => trivial)
theorem hasSum_int {f : Int → ℝ} (h : HasSum All (fun n : Nat => f n) s)
    (k : HasSum All (fun n : Nat => f (-((n : Int) + 1))) t) : HasSum All f (s + t) := by
  have h' := (hasSum_bij (S := fun a : Int => 0 ≤ a) (T := All) (f := f) (fun n : Nat => (n : Int))
    (fun _ _ => by show (0 : Int) ≤ _; omega) (fun _ _ _ _ e => by omega)
    (fun a ha => ⟨a.toNat, trivial, by have : 0 ≤ a := ha; omega⟩)).1 h
  have k' := (hasSum_bij (S := fun a : Int => a < 0) (T := All) (f := f) (fun n : Nat => -((n : Int) + 1))
    (fun _ _ => by show _ < (0 : Int); omega) (fun _ _ _ _ e => by omega)
    (fun a ha => ⟨(-a - 1).toNat, trivial, by have : a < 0 := ha; omega⟩)).1 k
  exact h'.union k' (fun a ha hb => by have : 0 ≤ a := ha; have : a < 0 := hb; omega)
    (fun a => ⟨fun _ => by show 0 ≤ a ∨ a < 0; omega, fun _ => trivial⟩)

theorem IsLim.add {x x' : Nat → ℝ} {y y' : ℝ} (h : IsLim x y) (h' : IsLim x' y') :
    IsLim (fun n => x n + x' n) (y + y') := fun ε hε => by
  obtain ⟨N, hN⟩ := h (ε / 2) (by grind)
  obtain ⟨M, hM⟩ := h' (ε / 2) (by grind)
  refine ⟨N + M, fun n hn => ?_⟩
  have := hN n (by omega); have := hM n (by omega)
  show x n + x' n - (y + y') ≤ ε ∧ y + y' - (x n + x' n) ≤ ε
  constructor <;> grind
theorem IsLim.const (c : ℝ) : IsLim (fun _ => c) c := fun ε hε =>
  ⟨0, fun _ _ => by show c - c ≤ ε ∧ c - c ≤ ε; constructor <;> grind⟩
theorem IsLim.smul {x : Nat → ℝ} {y : ℝ} (c : ℝ) (h : IsLim x y) : IsLim (fun n => c * x n) (c * y) :=
  Exp.IsLim.mul (IsLim.const c) h
theorem small_of_mul (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → 0 < n ∧ ∀ d : ℝ, (n : ℝ) * d ≤ C → d ≤ ε := by
  obtain ⟨N, hN⟩ := small_gap C hε
  refine ⟨N + 1, fun n hn => ⟨by omega, fun d hd => hN (n - 1) (by omega) d ?_⟩⟩
  have e : (n : ℝ) = ((n - 1 : Nat) : ℝ) + 1 := by
    rw [← Noise.cast_one, ← Noise.cast_add, show n - 1 + 1 = n by omega]
  rwa [← e]
theorem isLim_of_near {x : Nat → ℝ} {y C : ℝ} (h : ∀ n : Nat, 0 < n → (n : ℝ) * (x n - y) ≤ C ∧ (n : ℝ) * (y - x n) ≤ C) :
    IsLim x y := fun ε hε => by
  obtain ⟨N, hN⟩ := small_of_mul C hε
  exact ⟨N, fun n hn => ⟨(hN n hn).2 _ (h n (hN n hn).1).1, (hN n hn).2 _ (h n (hN n hn).1).2⟩⟩
theorem le_of_forall_nat {a b C : ℝ} (h : ∀ n : Nat, 0 < n → (n : ℝ) * a ≤ (n : ℝ) * b + C) : a ≤ b :=
  le_of_forall_pos (fun ε hε => by
    obtain ⟨N, hN⟩ := small_of_mul C hε
    have k := hN N (Nat.le_refl N)
    have := h N k.1
    exact k.2 _ (by grind))

end Sm
