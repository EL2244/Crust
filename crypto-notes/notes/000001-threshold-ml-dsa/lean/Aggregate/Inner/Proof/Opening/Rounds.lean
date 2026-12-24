import Aggregate.Inner.Proof.Opening.Alg
import Aggregate.Inner.Proof.Opening.CodeA
import Aggregate.Inner.Proof.Verifier.Mass
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

variable [Fintype E] {S : Type} {R : S → Prop} {κ : ℚ}

attribute [local irreducible] chance

omit [CharP E 2] in
theorem Qpos : (0 : ℚ) < Fintype.card E := by exact_mod_cast Fintype.card_pos

theorem chance_le_of_none {Ω : Type} [Fintype Ω] {P : Ω → Prop} {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ x, P x) : chance {x | ¬ P x} ≤ ε := by
  have : {x | ¬ P x} = (∅ : Set Ω) := by ext x; simp [h x]
  rw [this, chance_empty]; exact hε

theorem chance_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (U : Set A) (P : A → B → Prop)
    {a ε : ℚ} (hU : chance U ≤ a) (hε : 0 ≤ ε) (hV : ∀ y, y ∉ U → chance {x | P y x} ≤ ε) :
    chance {d : A × B | P d.1 d.2} ≤ a + ε := by
  refine le_trans (chance_mono ?_) (chance_fst_or_snd_le U (fun y => {x | P y x}) hU hε hV)
  intro d hd
  exact Or.inr hd

theorem draw_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (k : A → B → Prot S) (U : Set A) {a ε : ℚ} (hU : chance U ≤ a) (hε : 0 ≤ ε) (hκ : a + ε ≤ κ)
    (hV : ∀ y, y ∉ U → chance {x | ¬ Doomed (ENNReal.ofReal κ) R (k y x)} ≤ ε) :
    Doomed (ENNReal.ofReal κ) R (draw (A × B) fun d => k d.1 d.2) :=
  doomed_draw_of {d : A × B | ¬ Doomed (ENNReal.ofReal κ) R (k d.1 d.2)}
    ((chance_pair U (fun y x => ¬ Doomed (ENNReal.ofReal κ) R (k y x)) hU hε hV).trans hκ)
    fun _ hc => not_not.mp hc

omit [CharP E 2] in
theorem rounds_step {low m : ℕ} {h x : E} {pt : ℕ → E} {k : E → (ℕ → E) → E → Prot S} {a ε : ℚ}
    (hε : 0 ≤ ε) (hκ : a + ε ≤ κ)
    (H : ∀ c₀ c₂ : E, ∃ U : Set E, chance U ≤ a ∧ ∀ y, y ∉ U →
      chance {x' | ¬ Doomed (ENNReal.ofReal κ) R (rounds low m (c₀ + y * (h + c₂ + y * c₂))
        (Function.update pt (low + m) y) x' k)} ≤ ε) :
    Doomed (ENNReal.ofReal κ) R (rounds low (m + 1) h pt x k) := by
  rw [rounds, doomed_send]
  intro c
  obtain ⟨U, hU, hV⟩ := H c.1 c.2
  exact draw_pair (fun y x' => rounds low m (c.1 + y * (h + c.2 + y * c.2))
    (Function.update pt (low + m) y) x' k) U hU hε hκ hV

theorem chance_family {Ω ι : Type} [Fintype Ω] (I : Set ι) {L : ℕ} (hI : I.encard ≤ L)
    (A : ι → Set Ω) {p : ℚ} (hp0 : 0 ≤ p) (hp : ∀ i ∈ I, chance (A i) ≤ p) :
    chance {x | ∃ i ∈ I, x ∈ A i} ≤ L * p := by
  have hfin : I.Finite := Set.finite_of_encard_le_coe hI
  have hc : hfin.toFinset.card ≤ L := by
    have := hI
    rw [hfin.encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  refine (chance_le_card_mul hfin.toFinset A (p := p) ?_ ?_).trans ?_
  · rintro x ⟨i, hi, hx⟩
    exact ⟨i, by simpa using hi, hx⟩
  · intro i hi
    exact hp i (by simpa using hi)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp0

theorem chance_round {s : Set ℕ} {w : (ℕ → E) → E} (hw : AffOn s w) (k : ℕ) (pt T : ℕ → E)
    (h c₀ c₂ : E) (hne : val (k + 1) (fun r => w (mix (k + 1) r pt)) T ≠ h) :
    chance {y : E | val k (fun r => w (mix k r (Function.update pt k y))) (foldT k y T) =
      c₀ + y * (h + c₂ + y * c₂)} ≤ 2 / (Fintype.card E : ℚ) := by
  obtain ⟨p, hd, hev, h01⟩ := val_round hw k pt T
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hq : p - (C c₀ + C (h + c₂) * X + C c₂ * X ^ 2) ≠ 0 := by
    intro e
    apply hne
    have e' := sub_eq_zero.mp e
    rw [← h01, e']
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linear_combination (c₀ + c₂) * h2
  have hdeg : (p - (C c₀ + C (h + c₂) * X + C c₂ * X ^ 2)).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le hd ?_)
    compute_degree
  refine le_trans (chance_mono ?_) (chance_roots _ hq hdeg)
  intro y hy
  have hy' : _ = _ := hy
  show eval y _ = 0
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  rw [hev y, hy']
  ring

theorem family_round {ι : Type} (I : Set ι) {L : ℕ} (hI : I.encard ≤ L) (T : ι → ℕ → E)
    {s : Set ℕ} {w : (ℕ → E) → E} (hw : AffOn s w) (k : ℕ) (pt : ℕ → E) (h c₀ c₂ : E)
    (hne : ∀ i ∈ I, val (k + 1) (fun r => w (mix (k + 1) r pt)) (T i) ≠ h) :
    chance {y : E | ∃ i ∈ I, val k (fun r => w (mix k r (Function.update pt k y)))
      (foldT k y (T i)) = c₀ + y * (h + c₂ + y * c₂)} ≤ L * (2 / (Fintype.card E : ℚ)) :=
  chance_family I hI _ (by positivity) fun i hi => chance_round hw k pt (T i) h c₀ c₂ (hne i hi)

omit [CharP E 2] [Fintype E] in
theorem inL_congr {ω : ℕ → E} {c : Code} {m : ℕ} {F F' : ℕ → ℕ → E}
    (h : ∀ x j, j < 2 ^ m → F x j = F' x j) {T : ℕ → E} (hT : InL ω c m F T) : InL ω c m F' T := by
  refine ⟨hT.1, hT.2.trans (le_of_eq ?_)⟩
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact forall₂_congr fun j hj => by rw [h x j hj]

theorem rounds_free (low : ℕ) {k : E → (ℕ → E) → E → Prot S} {ε : ℚ} (hε : 0 ≤ ε) (hκ : ε ≤ κ)
    (hk : ∀ h pt, chance {x | ¬ Doomed (ENNReal.ofReal κ) R (k h pt x)} ≤ ε) :
    ∀ m h pt, chance {x | ¬ Doomed (ENNReal.ofReal κ) R (rounds low m h pt x k)} ≤ ε ∧
      (1 ≤ m → ∀ x, Doomed (ENNReal.ofReal κ) R (rounds low m h pt x k))
  | 0, h, pt => ⟨hk h pt, fun h => absurd h (by omega)⟩
  | m + 1, h, pt => by
    have key : ∀ x, Doomed (ENNReal.ofReal κ) R (rounds low (m + 1) h pt x k) := fun x =>
      rounds_step (a := 0) hε (by simpa using hκ) fun c₀ c₂ =>
        ⟨∅, le_of_eq chance_empty, fun y _ => (rounds_free low hε hκ hk m _ _).1⟩
    exact ⟨chance_le_of_none hε key, fun _ => key⟩

theorem rounds_all (low : ℕ) {k : E → (ℕ → E) → E → Prot S} (hκ : 0 ≤ κ)
    (hk : ∀ h pt x, Doomed (ENNReal.ofReal κ) R (k h pt x)) :
    ∀ m h pt x, Doomed (ENNReal.ofReal κ) R (rounds low m h pt x k)
  | 0, h, pt, x => hk h pt x
  | m + 1, h, pt, x =>
    (rounds_free low le_rfl hκ (fun h pt => chance_le_of_none le_rfl (hk h pt)) (m + 1) h pt).2
      (by omega) x

theorem rounds_plain {ι : Type} (I : Set ι) {L : ℕ} (hI : I.encard ≤ L) {s : Set ℕ}
    {w : (ℕ → E) → E} (hw : AffOn s w) (hκ : L * (2 / (Fintype.card E : ℚ)) ≤ κ)
    {k : E → (ℕ → E) → E → Prot S} :
    ∀ (m : ℕ) (T : ι → ℕ → E) (h : E) (pt : ℕ → E) (x : E),
      (∀ i ∈ I, val m (fun r => w (mix m r pt)) (T i) ≠ h) →
      (∀ h' pt' x', (∀ b, m ≤ b → pt' b = pt b) → (∀ i ∈ I, w pt' * ext m (T i) pt' ≠ h') →
        Doomed (ENNReal.ofReal κ) R (k h' pt' x')) →
      Doomed (ENNReal.ofReal κ) R (rounds 0 m h pt x k)
  | 0, T, h, pt, x, hd, hk => hk h pt x (fun _ _ => rfl) fun i hi => by
      rw [← val_zero]; exact hd i hi
  | m + 1, T, h, pt, x, hd, hk => by
    refine rounds_step (ε := 0) le_rfl (by simpa using hκ) fun c₀ c₂ =>
      ⟨_, family_round I hI T hw m pt h c₀ c₂ hd, fun y hy =>
        chance_le_of_none le_rfl fun x' => ?_⟩
    simp only [Nat.zero_add]
    refine rounds_plain I hI hw hκ m (fun i => foldT m y (T i)) _ _ x'
      (fun i hi e => hy ⟨i, hi, e⟩) fun h' pt' x'' hpt hne => ?_
    have hy' : pt' m = y := by rw [hpt m le_rfl, Function.update_self]
    refine hk h' pt' x'' (fun b hb => ?_) fun i hi => ?_
    · rw [hpt b (by omega), Function.update_of_ne (by omega)]
    · have := hne i hi
      rwa [← hy', ext_foldT] at this

theorem rounds_fold {cm : ℕ → K} (hcm : Cantor cm) {c : Code} (hc : c.Ok) {s : Set ℕ}
    {w : (ℕ → E) → E} (hw : AffOn s w) {ε : ℚ} (hε : 0 ≤ ε)
    (hκ : c.fold (Fintype.card E) + ε ≤ κ) {k : E → (ℕ → E) → E → Prot S} :
    ∀ (m : ℕ) (F : ℕ → ℕ → E) (h : E) (pt : ℕ → E),
      Dead (pts E cm) c m F h (fun r => w (mix (c.n + m) r pt)) →
      (∀ h' pt', (∀ b, c.n + m ≤ b → pt' b = pt b) →
        Dead (pts E cm) c 0 (fun x _ => ext m (F x) (drop c.n pt')) h'
          (fun r => w (mix c.n r pt')) →
        chance {x | ¬ Doomed (ENNReal.ofReal κ) R (k h' pt' x)} ≤ ε) →
      chance {x | ¬ Doomed (ENNReal.ofReal κ) R (rounds c.n m h pt x k)} ≤ ε ∧
        (1 ≤ m → ∀ x, Doomed (ENNReal.ofReal κ) R (rounds c.n m h pt x k))
  | 0, F, h, pt, hd, hk => by
    refine ⟨hk h pt (fun _ _ => rfl) fun T hT => hd T (inL_congr (fun x j hj => ?_) hT),
      fun h => absurd h (by omega)⟩
    have : j = 0 := by simpa using hj
    simp [ext, eqv, this]
  | m + 1, F, h, pt, hd, hk => by
    have key : ∀ x, Doomed (ENNReal.ofReal κ) R (rounds c.n (m + 1) h pt x k) := fun x => by
      refine rounds_step hε hκ fun c₀ c₂ => ?_
      have h1 := inL_fold (E := E) hcm hc m F
      have h2 := family_round {T | InL (pts E cm) c (m + 1) F T} (inL_encard hcm hc (m + 1) F)
        (fun T => T) hw (c.n + m) pt h c₀ c₂ (fun T hT => hd T hT)
      refine ⟨_, (chance_union_le _ _).trans ((add_le_add h1 h2).trans ?_), fun y hy => ?_⟩
      · refine le_of_eq ?_
        rw [Code.fold]; ring
      · refine (rounds_fold hcm hc hw hε hκ m (foldW m y F) _ _ (fun T' hT' e => ?_)
          fun h' pt' hpt hD => ?_).1
        · by_cases hex : ∃ T, InL (pts E cm) c (m + 1) F T ∧ T' = foldT (c.n + m) y T
          · obtain ⟨T, hT, rfl⟩ := hex
            exact hy (Or.inr ⟨T, hT, e⟩)
          · exact hy (Or.inl ⟨T', hT', hex⟩)
        · have hy' : drop c.n pt' m = y := by
            show pt' (c.n + m) = y
            rw [hpt _ le_rfl, Function.update_self]
          refine hk h' pt' (fun b hb => ?_) ?_
          · rw [hpt b (by omega), Function.update_of_ne (by omega)]
          · have e : (fun x (_ : ℕ) => ext m (foldW m y F x) (drop c.n pt')) =
                fun x _ => ext (m + 1) (F x) (drop c.n pt') := by
              funext x _
              rw [← hy', ext_foldW]
            rwa [e] at hD
    exact ⟨chance_le_of_none hε key, fun _ => key⟩

end Aggregate.Iop.Inner.Open
