import Glaze.Finer.Game.Proof.Generated.PlantWritesDefs
import Glaze.Finer.Game.Proof.Seeded.Hidden
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesTools` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: programs that follow each other, and what guesses cost -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal

/-! ## Programs that follow each other -/
section Tracks
variable {Q Q' α β α' β' τ τ' ι : Type} {A : Q → Type} {A' : Q' → Type}
/-- Under every host, the two programs make the same calls and end with results in the relation `L`. -/
def Tracks (L : α → β → Prop) (c : Prog Q A α) (c' : Prog Q A β) : Prop :=
  ∀ (σ : Type) (H : (x : Q) → σ → PMF (A x × σ)) (h : σ) (F : α × σ → ℝ≥0∞) (G : β × σ → ℝ≥0∞),
    (∀ a b s, L a b → F (a, s) ≤ G (b, s)) → mean (lawWith H c h) F ≤ mean (lawWith H c' h) G
namespace Tracks
variable {L : α → β → Prop} {L' : α' → β' → Prop} {c : Prog Q A α} {c' : Prog Q A β}
theorem pure {a b} (h : L a b) : Tracks L (pure a : Prog Q A α) (pure b) := fun _ _ _ _ _ e => by
  simpa only [mean_lawWith_pure] using e _ _ _ h
theorem bind (h : Tracks L c c') {f : α → Prog Q A α'} {f' : β → Prog Q A β'} (h' : ∀ a b, L a b → Tracks L' (f a) (f' b)) :
    Tracks L' (c >>= f) (c' >>= f') := fun σ H s F G e => by
  simp only [mean_lawWith_seq]
  exact h σ H s _ _ fun a b s l => h' a b l σ H s F G e
theorem map (h : Tracks L c c') {f : α → α'} {f' : β → β'} (h' : ∀ a b, L a b → L' (f a) (f' b)) : Tracks L' (f <$> c) (f' <$> c') :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun b => Pure.pure (f' b)) fun a b l => pure (h' a b l)
theorem mono {L' : α → β → Prop} (h : Tracks L c c') (h' : ∀ a b, L a b → L' a b) : Tracks L' c c' :=
  fun σ H s F G e => h σ H s F G fun a b s l => e a b s (h' a b l)
theorem refl (c : Prog Q A α) : Tracks Eq c c := fun _ _ _ _ _ e => mean_mono _ fun r _ => e r.1 r.1 r.2 rfl
/-- One program under two readings of its result. -/
theorem both (c : Prog Q A τ) {f : τ → α} {f' : τ → β} (h : ∀ a, L (f a) (f' a)) : Tracks L (f <$> c) (f' <$> c) :=
  (refl c).map fun a _ e => e ▸ h a
theorem seq (c : Prog Q A τ) {f : τ → Prog Q A α} {f' : τ → Prog Q A β} (h : ∀ a, Tracks L (f a) (f' a)) : Tracks L (c >>= f) (c >>= f') :=
  (refl c).bind fun a _ e => e ▸ h a
/-- A property of the results of the second program. -/
theorem leaves (h : Tracks L c c') {P : β → Prop} (l : Leaves P c') : Tracks (fun a b => L a b ∧ P b) c c' := fun σ H s F G e =>
  (h σ H s F (fun r => if P r.1 then G r else ⊤) fun a b s x => by
    dsimp only; split
    · next p => exact e a b s ⟨x, p⟩
    · exact le_top).trans (mean_mono _ fun r hr => (if_pos (lawWith_leaves l s r hr)).le)
end Tracks
/-- Equal results, and states in the relation `I`. -/
def Both (I : τ → τ' → Prop) (r : α × τ) (r' : α × τ') : Prop := r.1 = r'.1 ∧ I r.2 r'.2
/-- Two programs under two hosts whose states stay in the relation `I`. -/
def Runs (k : (x : Q) → τ → Prog Q' A' (A x × τ)) (k' : (x : Q) → τ' → Prog Q' A' (A x × τ')) (I : τ → τ' → Prop) (c c' : Prog Q A α) : Prop :=
  ∀ m u, I m u → Tracks (Both I) (c.serve k m) (c'.serve k' u)
namespace Runs
variable {k : (x : Q) → τ → Prog Q' A' (A x × τ)} {k' : (x : Q) → τ' → Prog Q' A' (A x × τ')} {I : τ → τ' → Prop} {c c' : Prog Q A α}
theorem pure (a : α) : Runs k k' I (pure a) (pure a) := fun _ _ h => .pure ⟨rfl, h⟩
theorem bind (h : Runs k k' I c c') {f f' : α → Prog Q A β} (h' : ∀ a, Runs k k' I (f a) (f' a)) : Runs k k' I (c >>= f) (c' >>= f') :=
  fun m u i => by
  simp only [serve_seq]
  exact (h m u i).bind fun r r' e => e.1 ▸ h' r.1 r.2 r'.2 e.2
theorem map (h : Runs k k' I c c') (f : α → β) : Runs k k' I (f <$> c) (f <$> c') :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f a)) fun _ => pure _
theorem sample (p : PMF α) : Runs k k' I (sample p) (sample p) := fun _ _ h => .both (Common.sample p) fun _ => ⟨rfl, h⟩
theorem call {x : Q} (h : ∀ m u, I m u → Tracks (Both I) (k x m) (k' x u)) : Runs k k' I (call x) (call x) := fun m u i => by
  simpa only [serve_call] using h m u i
theorem ite {p : Prop} [Decidable p] {d d' : Prog Q A α} (h : p → Runs k k' I c c') (h' : ¬ p → Runs k k' I d d') :
    Runs k k' I (if p then c else d) (if p then c' else d') := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem each {l : ℕ} {f f' : Fin l → Prog Q A α} (h : ∀ j, Runs k k' I (f j) (f' j)) : Runs k k' I (each l f) (each l f') := by
  induction l with
  | zero => exact pure _
  | succ l ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure _
theorem across [Fintype ι] {f f' : ι → Prog Q A α} (h : ∀ j, Runs k k' I (f j) (f' j)) : Runs k k' I (across f) (across f') :=
  (each fun _ => h _).map _
/-- One program that makes no call of the kind `o`. -/
theorem quiet {o : Q → Bool} (h : ∀ x, ¬ o x → ∀ m u, I m u → Tracks (Both I) (k x m) (k' x u)) (hc : c.Calls o 0) : Runs k k' I c c := by
  induction c with
  | ret a => exact pure a
  | draw l f ih => exact (sample l).bind fun b => ih b (hc b)
  | ask x f ih =>
    have e : ¬ o x := fun e => by simpa [e] using hc.1
    exact (call (h x e)).bind fun r => ih r (by simpa using hc.2 r)
end Runs
end Tracks

/-! ## What guesses cost -/
section Cost
variable {V S X : Type} [Fintype S] {R₀ q q' : ℕ} {A A' : Set (V × S)} {K K' : Set (S × B32)} {ν : PMF (V × S → B32)}
/-- The views on which a slot holds a secret. -/
def views (A : Set (V × S)) (s : S) : ℕ∞ := {v | (v, s) ∈ A}.encard
/-- Calls to come may meet all secrets of a slot, and secrets to come the strings in `K`. -/
def pot (R₀ q : ℕ) (A : Set (V × S)) (K : Set (S × B32)) : ℝ≥0∞ :=
  (q * R₀ + ∑ s, {x | (s, x) ∈ K}.encard * (R₀ - views A s) : ℕ∞) * (2 ^ 256)⁻¹
/-- Each secret is hard to guess. -/
def Flat (ν : PMF (V × S → B32)) (A : Set (V × S)) : Prop := ∀ c ∈ A, ∀ x, mean ν (fun ω => ind (ω c = x)) ≤ (2 ^ 256)⁻¹
theorem pot_mono (h : q ≤ q') (h' : K ⊆ K') : pot R₀ q A K ≤ pot R₀ q' A K' := by
  unfold pot
  gcongr
theorem pot_empty : pot R₀ q A (∅ : Set (S × B32)) = q * R₀ * (2 ^ 256)⁻¹ := by simp [pot]
theorem mean_exists_le {Ω ι : Type} (p : PMF Ω) (s : Set ι) (E : ι → Ω → Prop) {ε : ℝ≥0∞} (h : ∀ i ∈ s, mean p (fun a => ind (E i a)) ≤ ε)
    (pos : ε ≠ 0) : mean p (fun a => ind (∃ i ∈ s, E i a)) ≤ s.encard * ε := by
  by_cases f : s.Finite
  · lift s to Finset ι using f
    refine (mean_ind_exists_le s p E).trans ((sum_le_card_nsmul _ _ ε h).trans ?_)
    simp
  · simp [Set.Infinite.encard_eq f, ENNReal.top_mul pos]
/-- A public call may meet a secret of its slot. -/
theorem pay_read (flat : Flat ν A) (few : ∀ s, views A s ≤ R₀) (k : S × B32) :
    mean ν (fun ω => ind (∃ v, (v, k.1) ∈ A ∧ ω (v, k.1) = k.2)) + pot R₀ q A (insert k K) ≤ pot R₀ (q + 1) A K := by
  refine (add_le_add_left (mean_exists_le ν {v | (v, k.1) ∈ A} (fun v ω => ω (v, k.1) = k.2) (fun v hv => flat _ hv _) (by simp)) _).trans ?_
  unfold pot
  rw [← add_mul, ← ENat.toENNReal_add]
  refine mul_le_mul_left (ENat.toENNReal_le.2 ?_) _
  have step (s : S) : {x | (s, x) ∈ insert k K}.encard * (R₀ - views A s) ≤
      {x | (s, x) ∈ K}.encard * (R₀ - views A s) + if s = k.1 then R₀ - views A k.1 else 0 := by
    split
    · next e =>
      subst e
      rw [← add_one_mul]
      refine mul_le_mul_left ((Set.encard_le_encard (t := insert k.2 {x | (k.1, x) ∈ K}) fun x hx => ?_).trans (Set.encard_insert_le ..)) _
      exact hx.imp_left fun e => congrArg Prod.snd e
    · next e =>
      refine le_trans (mul_le_mul_left (Set.encard_le_encard fun x hx => ?_) _) le_self_add
      exact hx.resolve_left fun c => e (congrArg Prod.fst c)
  refine (add_le_add_right (add_le_add_right (sum_le_sum fun s _ => step s) _) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), Nat.cast_add_one, add_one_mul]
  have := add_tsub_cancel_of_le (few k.1)
  rw [show {v | (v, k.1) ∈ A}.encard = views A k.1 from rfl]
  conv_rhs => rw [add_assoc]; enter [2, 1]; rw [← this]
  ring
/-- The secrets after the slots `N` of the view `v` get the values `x`. -/
def fresh (ω : V × S → B32) (v : V) (N : Finset S) (x : S → B32) : V × S → B32 := fun c => if c.1 = v ∧ c.2 ∈ N then x c.2 else ω c
/-- A new secret meets a string that was asked, or an earlier secret of its slot. -/
def Meets (A : Set (V × S)) (K : Set (S × B32)) (ω : V × S → B32) (N : Finset S) (x : S → B32) : Prop :=
  ∃ s ∈ N, (s, x s) ∈ K ∨ ∃ v, (v, s) ∈ A ∧ ω (v, s) = x s
variable {ξ : PMF X} {val : X → S → B32} {v : V} {N : Finset S}
theorem flat_fresh (flat : Flat ν A) (new : ∀ s ∈ N, ∀ b, mean ξ (fun x => ind (val x s = b)) ≤ (2 ^ 256)⁻¹) :
    Flat (ν.bind fun ω => ξ.map fun x => fresh ω v N (val x)) (A ∪ {c | c.1 = v ∧ c.2 ∈ N}) := fun c hc b => by
  simp only [mean_bind, mean_map, fresh]
  by_cases e : c.1 = v ∧ c.2 ∈ N
  · simp only [if_pos e, mean_const]; exact new _ e.2 b
  · simp only [if_neg e, mean_const]; exact flat c (hc.resolve_right e) b
theorem pay_fresh (new : ∀ s ∈ N, ∀ b, mean ξ (fun x => ind (val x s = b)) ≤ (2 ^ 256)⁻¹) (free : ∀ s ∈ N, (v, s) ∉ A)
    (few : ∀ s ∈ N, views (A ∪ {c | c.1 = v ∧ c.2 ∈ N}) s ≤ R₀) (ν : PMF (V × S → B32)) :
    mean ν (fun ω => mean ξ fun x => ind (Meets A K ω N (val x))) + pot R₀ q (A ∪ {c | c.1 = v ∧ c.2 ∈ N}) K ≤ pot R₀ (q + #N) A K := by
  have more (s) (hs : s ∈ N) : views (A ∪ {c | c.1 = v ∧ c.2 ∈ N}) s = views A s + 1 := by
    rw [views, views, ← Set.encard_insert_of_notMem (s := {v | (v, s) ∈ A}) (free s hs)]
    exact congrArg _ (Set.ext fun w => by simp [hs, or_comm])
  have same (s) (hs : s ∉ N) : views (A ∪ {c | c.1 = v ∧ c.2 ∈ N}) s = views A s := congrArg _ (Set.ext fun w => by simp [hs])
  have one (ω : V × S → B32) : mean ξ (fun x => ind (Meets A K ω N (val x))) ≤
      (∑ s ∈ N, ({x | (s, x) ∈ K}.encard + R₀) : ℕ∞) * (2 ^ 256)⁻¹ := by
    refine (mean_ind_exists_le N ξ _).trans ?_
    rw [show ((∑ s ∈ N, ({x | (s, x) ∈ K}.encard + R₀) : ℕ∞) : ℝ≥0∞) = ∑ s ∈ N, (({x | (s, x) ∈ K}.encard + R₀ : ℕ∞) : ℝ≥0∞) from
      map_sum ENat.toENNRealRingHom .., sum_mul]
    refine sum_le_sum fun s hs => (mean_ind_or_le ..).trans ?_
    rw [ENat.toENNReal_add, add_mul]
    refine add_le_add ?_ ?_
    · refine le_trans (le_of_eq ?_) (mean_exists_le ξ {x | (s, x) ∈ K} (fun b x => val x s = b) (fun b _ => new s hs b) (by simp))
      simp
    · refine le_trans (le_of_eq ?_) ((mean_exists_le ξ {w | (w, s) ∈ A} (fun w x => val x s = ω (w, s)) (fun w _ => new s hs _) (by simp)).trans ?_)
      · simp only [eq_comm, Set.mem_setOf_eq]
      · gcongr
        exact le_self_add.trans ((more s hs).ge.trans (few s hs))
  refine (add_le_add_left (mean_le ν fun ω _ => one ω) _).trans ?_
  unfold pot
  rw [← add_mul, ← ENat.toENNReal_add]
  refine mul_le_mul_left (ENat.toENNReal_le.2 ?_) _
  have step (s : S) : (if s ∈ N then {x | (s, x) ∈ K}.encard else 0) + {x | (s, x) ∈ K}.encard * (R₀ - views (A ∪ {c | c.1 = v ∧ c.2 ∈ N}) s) =
      {x | (s, x) ∈ K}.encard * (R₀ - views A s) := by
    split
    · next hs =>
      have l := few s hs
      rw [more s hs] at l ⊢
      rw [← mul_one_add]
      refine congrArg _ ?_
      have fin : views A s ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) (le_self_add.trans l)
      lift views A s to ℕ using fin with a
      norm_cast at l ⊢
      omega
    · next hs => rw [same s hs, zero_add]
  simp only [← step, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Nat.cast_add]
  exact le_of_eq (by ring)
end Cost

end Glaze.Game.Generated.Plant.Hiding
