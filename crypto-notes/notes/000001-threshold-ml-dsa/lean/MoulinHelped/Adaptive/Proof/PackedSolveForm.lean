import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSemCoins
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeAll
/-! # The form of the noise outputs of a packed batch -/
open Moulin MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {α β : Type}

/-- If the program ends with its round number s + 1, the replies of that round and the result meet last. -/
def Program.Closes (last : List (Fp × Affine) → β → Prop) : Program Affine β → ℕ → Prop
  | .step c k, 0 => ∀ r : List (Fp × Affine), r.length = c.length → ∀ b, k r = .done b → last r b
  | .step c k, s + 1 => ∀ r : List (Fp × Affine), r.length = c.length → (k r).Closes last s
  | _, _ => True
theorem Program.Prof.closes {p : Program Affine α} {f : α → Program Affine β} {P : Option α → Prop} {last : List (Fp × Affine) → β → Prop}
    {s₁ s₂ : ℕ} {F : ℕ → List (Option Bool) × ℕ} (h : p.Prof P s₁ F) (hf : ∀ a, (f a).Closes last s₂) :
    (p.bind f).Closes last (s₂ + s₁) := by
  induction p generalizing s₁ F with
  | done a =>
    cases s₁ with
    | zero => exact hf a
    | succ s => simp only [Prof] at h
  | fail => simp only [Program.bind, Program.Closes]
  | step c k ih =>
    cases s₁ with
    | zero => simp only [Prof] at h
    | succ s => exact fun r hr => ih r (h.2.2 r hr)

/-- Masked openings side by side, as one round. -/
theorem fold_masked (v : ℕ → ℕ → Affine) (L : List ℕ) (hL : L ≠ []) : ∃ (c : List (Relation Affine)) (k : _), c.length = 121 * L.length ∧
    ((L.map fun k => maskedOpen true 121 [] (v k)).foldr (fun (x : Program Affine (ℕ → Affine)) (y : Program Affine (List (ℕ → Affine))) =>
      (fun z : (ℕ → Affine) × List (ℕ → Affine) => z.1 :: z.2) <$> x.par y) (pure [])) = .step c k ∧
    ∀ r : List (Fp × Affine), r.length = c.length → ∃ b, k r = .done b ∧ ∀ i < L.length, ∀ n,
      b.getD i 0 n = if n < 121 then (r.getD (121 * i + n) 0).2 else 0 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    let c₀ : List (Relation Affine) := (List.range 121).map fun i => ⟨([] : Pairs Affine).map fun x => (x.1 i, x.2 i), v a i, some true⟩
    have l₀ : c₀.length = 121 := by simp [c₀]
    by_cases h : L = []
    · subst h
      refine ⟨c₀, _, by simp [l₀], rfl, fun r hr => ⟨[fun i => (r.getD i 0).2], rfl, fun i hi n => ?_⟩⟩
      obtain rfl : i = 0 := by simpa using hi
      rw [List.getD_cons_zero, Nat.mul_zero, Nat.zero_add]
      split_ifs with lt
      · rfl
      · rw [List.getD_eq_default _ _ (by omega)]; rfl
    obtain ⟨c, k, len, e, ho⟩ := ih h
    rw [List.map_cons, List.foldr_cons, e]
    refine ⟨c₀ ++ c, _, by simp [l₀, len]; ring, rfl, fun r hr => ?_⟩
    rw [List.length_append, l₀] at hr
    obtain ⟨b, hb, hb'⟩ := ho (r.drop 121) (by simp; omega)
    refine ⟨(fun i => ((r.take 121).getD i 0).2) :: b, ?_, fun i hi n => ?_⟩
    · show (Program.par (.done fun i => ((r.take c₀.length).getD i 0).2) (k (r.drop c₀.length))).bind _ = _
      rw [l₀, hb]; rfl
    cases i with
    | zero =>
      rw [List.getD_cons_zero, Nat.mul_zero, Nat.zero_add]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
      split_ifs <;> rfl
    | succ i =>
      rw [List.getD_cons_succ, hb' i (by simpa using hi)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [show 121 + (121 * i + n) = 121 * (i + 1) + n by ring]
/-- Each output is one of two blocks of 121 results of the last round. -/
def Tied (K : ℕ) (r : List (Fp × Affine)) (o : ℕ → Option (ℕ → Affine)) : Prop := ∀ g f, o g = some f →
  g < K ∧ ∃ k, k / 2 = g ∧ ∀ n, f n = if n < 121 then (r.getD (2 * K + (121 * k + n)) 0).2 else 0
theorem closes_last (K : ℕ) (hK : 0 < K) (lt : ℕ → Affine) (v : ℕ → ℕ → Affine) :
    (((revealBits (2 * K) lt).par (all (2 * K) fun k => maskedOpen true 121 [] (v k))).bind fun z =>
      .done fun i => if i < K then ([2 * i, 2 * i + 1].find? (z.1 · = 1)).map z.2 else none).Closes (Tied K) 0 := by
  obtain ⟨c, k, len, e, ho⟩ := fold_masked v (List.range (2 * K)) (by simp; omega)
  unfold all
  rw [e]
  let c₀ : List (Relation Affine) := (List.range (2 * K)).map fun i => ⟨([] : Pairs Affine).map fun x => (x.1 i, x.2 i), lt i, none⟩
  have l₀ : c₀.length = 2 * K := by simp [c₀]
  intro r hr o h
  change r.length = (c₀ ++ c).length at hr
  rw [List.length_append, l₀] at hr
  obtain ⟨b, hb, hb'⟩ := ho (r.drop (2 * K)) (by simp; omega)
  change (Program.par (((need (∀ i < 2 * K, ((r.take c₀.length).getD i 0).1 = 0 ∨ ((r.take c₀.length).getD i 0).1 = 1) : Program Affine Unit)).bind
    fun _ => .done fun i => ((r.take c₀.length).getD i 0).1) ((k (r.drop c₀.length)).bind _)).bind _ = _ at h
  rw [l₀, hb] at h
  unfold need at h
  split_ifs at h
  · injection h with h
    subst h
    intro g f hf
    dsimp only at hf
    split_ifs at hf with hg
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hf
    have mem := List.mem_of_find?_eq_some hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    refine ⟨hg, x, by omega, fun n => ?_⟩
    rw [hb' x (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  · cases h
set_option maxHeartbeats 1000000 in
theorem closes_coins (K : ℕ) (hK : 0 < K) (b : ℕ → ℕ → Affine) : (noiseAndMasks K b).Closes (Tied K) 6 := by
  unfold noiseAndMasks
  refine Program.Prof.closes (s₁ := 1) (s₂ := 5) (prof_all (P := fun _ o => o.isSome) (F := fun _ => oneProf (List.replicate 320 (some false), 320)) hK
      (fun i _ => prof_paired) (fun i _ => quiet_one _) (fun i _ => by simp)) fun p => ?_
  dsimp only
  refine Program.Prof.closes (s₁ := 5) (s₂ := 0) (prof_middle K hK _ _ (fun n => ?_) (fun k => prof_hot _)) fun z => ?_
  · split
    · exact prof_test _ _ _ (by simp [*])
    · exact prof_test _ _ _ (by simp [*])
  obtain ⟨lt, hot⟩ := z
  exact closes_last K hK _ _
namespace Packed
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G}
theorem closes_prog (hS : Sized t) (m : ℕ) (h : m ≤ 6) : (prog t (m + 1)).Closes (Tied (attemptGroups t)) (6 - m) := by
  induction m with
  | zero => rw [Nat.zero_add, prog_one]; exact closes_coins _ hS.units.2.2.1 _
  | succ m ih =>
    have ih := ih (by omega)
    rw [show 6 - m = 6 - (m + 1) + 1 by omega] at ih
    rw [prog.eq_2]
    generalize prog t (m + 1) = p at ih
    generalize 6 - (m + 1) = s at ih
    cases p with
    | step c k => exact ih _ (by simp)
    | done b => cases s <;> trivial
    | fail => cases s <;> trivial
/-- The noise of an attempt is a block of kept values under tied covers, up to constants. -/
theorem coin_form (hS : Sized t) (sh : Shaped t γ) {τ : ℕ} {f : ℕ → Affine} (h : coinOf t γ τ = some f) : τ < t.attempts ∧ ∃ k, k / 2 = τ / t.slots ∧
    k < 2 * attemptGroups t ∧ ∀ n, ∃ y : Fp, f n = if n < 121 then
      cell true (tieAt t (11 * polysPerUnit t * t.candidates + (121 * k + n)) (τ % t.slots)) + y • 1 else 0 := by
  unfold coinOf at h
  split_ifs at h with lt
  obtain ⟨o, ho, hf⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨k, e⟩ := sh.steps 7 (by decide)
  have c := closes_prog hS 6 le_rfl
  have len : (claimsAt t (7 + 4)).length = 244 * attemptGroups t := (Prog.length_claimsAt sh).2
  rw [ends, e] at ho
  rw [e] at c
  dsimp only at ho
  split at ho
  swap
  · cases ho
  rename_i x hx
  obtain rfl := Option.some.inj ho
  obtain ⟨hg, j, hj, hn⟩ := c _ (by simp) _ hx _ _ hf
  refine ⟨lt, j, hj, by omega, fun n => ?_⟩
  rw [hn]
  split_ifs with l
  · refine ⟨((γ 11).word (t.slots * (2 * attemptGroups t + (121 * j + n)) + τ % t.slots)).1, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [len]; omega)]
    simp only [List.getElem_map, List.getElem_range, got, tiedOf]
    rw [if_neg (by omega), if_neg (by decide)]
    congr 3; omega
  · exact ⟨0, rfl⟩
end Packed
end MoulinHelped.Adaptive
