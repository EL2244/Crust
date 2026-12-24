import LowerBounds.Copies.Proof.Sched
import LowerBounds.Copies.Proof.Twin
import LowerBounds.Copies.Proof.Rules
/-! # Witnesses and controls

Each hypothesis that matters is dropped once, and the conclusion is seen to fail. -/
noncomputable section
namespace LowerBounds.Copies.Controls
open Classical Common Finset

/-- Without the tie nothing is blocked: if every set of `T` parties can finish, the first batch finishes. -/
theorem untied (N T : ℕ) (R : ℕ → Finset (Fin N)) (h : Live T R) : ¬ Blocks (fun _ => {E | #E = T}) R 1 := fun hB => by
  obtain ⟨E, hE, hc⟩ := exists_subset_card_eq (h 0)
  exact hB 0 one_pos E hc (by simpa using hE)

/-- At `N = 25` and `T = 17` that rule is tied against 8 corrupt parties, and not against 9 or more. -/
theorem eight_not_nine : Tied 8 1 {E : Finset (Fin 25) | #E = 17} ∧ ¬ Tied 9 1 {E : Finset (Fin 25) | #E = 17} :=
  ⟨(allQuorums 25 17 8 (by norm_num)).2 (by norm_num), fun h => absurd ((allQuorums 25 17 9 (by norm_num)).1 h) (by norm_num)⟩

/-- With 16 corrupt parties of 25 and bounded delays the value is 3. -/
theorem clocked_three : (∀ rule : Rule (Fin 25), (∀ h, Tied 16 1 (rule h)) →
      ∃ R, Live 17 R ∧ Antitone R ∧ Blocks rule R 3) ∧
    ∃ rule : Rule (Fin 25), (∀ h, Tied 16 1 (rule h)) ∧ ∀ R, Live 17 R → Antitone R → ¬ Blocks rule R 4 := by
  obtain ⟨h1, h2, h3⟩ := clocked 25 17 16 1 (by norm_num) (by norm_num) one_pos
  exact ⟨fun r hr => h1 r hr 3 (by norm_num), _, h2, fun R hL hA hB => absurd (h3 R 4 hL hA hB) (by norm_num)⟩

/-- With unbounded delays the value is 4. -/
theorem unclocked_four : (∀ rule : Rule (Fin 25), (∀ h, Tied 16 1 (rule h)) → ∃ R, Live 17 R ∧ Blocks rule R 4) ∧
    ∃ rule : Rule (Fin 25), (∀ h, Tied 16 1 (rule h)) ∧ ∀ R, Live 17 R → ¬ Blocks rule R 5 := by
  obtain ⟨h2, h3⟩ := unclockedUpper 25 17 16 (by norm_num)
  exact ⟨unclockedLower.1 25 16 4 (by norm_num) unclockedLower.2.1, _, h2,
    fun R hL hB => absurd (h3 R 4 hL hB) (by norm_num)⟩

/-- A long secret is not fixed by responses modulo `q`: the secrets 0 and `q` give the same ones. -/
theorem long_secret (n : ℕ) (c : Fin 256 → ℤ) :
    scale c (modq (fun _ => (q : ℤ) : Vec n ℤ)) = scale c (modq (0 : Vec n ℤ)) := by
  congr 1; funext i; simp only [modq, Int.cast_natCast, ZMod.natCast_self, Pi.zero_apply, Int.cast_zero]

/-- Two processes in one world are not independent. One process tosses a coin, and both views show the same coin. -/
theorem same_world : ∃ (N : Net Unit Unit Unit Bool) (π : Worlds Unit Unit) (B : Unit → List (Option Bool) → Unit),
    (N.run (π.merged N.who B) 1 (fun _ => (), [])).map (fun x => (π.view N.who () x, π.view N.who () x)) ≠
      both ((N.run (π.alone N.who B () ()) 1 (fun _ => (), [])).map (π.view N.who ()))
        ((N.run (π.alone N.who B () ()) 1 (fun _ => (), [])).map (π.view N.who ())) := by
  refine ⟨⟨fun _ => (), fun _ _ _ => (PMF.uniformOfFintype Bool).map fun b => ((), b)⟩, ⟨fun _ _ => (), by simp⟩,
    fun _ _ => (), fun h => ?_⟩
  have h1 := congrArg (fun p => ((fun _ => some (), [some true]), (fun _ => some (), [some false])) ∈ p.support) h
  simp [both, Net.run, Net.tick, Worlds.view, Worlds.heard] at h1

/-- A witness for twin runs: two copies of a process whose record fixes its nonce. Each responds to the challenge that
it is sent, so both respond, and the bound says that the key is found. -/
def stored (ℓ : ℕ) (s : Vec ℓ ℤ) (y : Vec ℓ Fq) :
    Prepared Unit Unit Bool Unit (Fin 256 → ℤ) (Response ℓ) ℓ where
  start := PMF.pure ()
  net := ⟨fun t => t = 1, fun _ _ c => PMF.pure ((), c, y + scale c (modq s))⟩
  first _ _ := ()
  record _ := ()
  key _ := s
  nonce _ := y
  read _ _ l := l.findSome? id

/-- Each copy alone signs under the challenge of its world. -/
theorem stored_lone (ℓ : ℕ) (s : Vec ℓ ℤ) (y : Vec ℓ Fq) (c : Bool → Fin 256 → ℤ) (i : Bool) :
    (stored ℓ s y).lone ⟨fun _ i => i, fun _ _ _ h => h⟩ (fun _ w _ => c w) 0 2 i () =
      PMF.pure (some (c i, y + scale (c i) (modq s))) := by
  cases i <;> simp [Prepared.lone, stored, Net.run, Net.tick, PMF.pure_map, Worlds.heard, Worlds.alone]

/-- The premises of `Twin` hold, the challenges never clash, and the bound is 1. -/
theorem stored_falls (ℓ : ℕ) (s : Vec ℓ ℤ) (y : Vec ℓ Fq) (c : Bool → Fin 256 → ℤ) (hc : c false ≠ c true)
    (h1 : ∀ b, ∑ k, |c b k| ≤ 49) (hs : size s ≤ 42757) :
    1 ≤ (stored ℓ s y).win ⟨fun _ i => i, fun _ _ _ h => h⟩ (fun _ w _ => c w) 2 false true := by
  have uses : ∀ i, (stored ℓ s y).Uses ⟨fun _ i => i, fun _ _ _ h => h⟩ (fun _ w _ => c w) 0 2 i := by
    intro i ω c' z h
    rw [stored_lone, PMF.mem_support_pure_iff] at h
    cases h; exact ⟨h1 i, rfl⟩
  have := twin _ _ _ _ _ _ _ ℓ 2 (stored ℓ s y) _ _ 0 false true (by simp) (fun _ => hs) (uses _) (uses _)
  rw [Prepared.clash, show (stored ℓ s y).start = PMF.pure () from rfl, mean_pure, mean_pure] at this
  simp only [stored_lone, both, PMF.pure_bind, PMF.pure_map, PMF.toOuterMeasure_pure_apply] at this
  rw [if_pos (by simp), if_pos (by simp), if_neg, mul_one, add_zero] at this
  · exact this
  · rintro ⟨c', z, z', h⟩
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact hc (h.1.1.trans h.2.1.symm)

/-- The marks are needed: without their rule two sessions of one process on one interval leak twice the budget. -/
theorem no_marks : ¬ ∀ (n k m B : ℕ) (U : Fin m → Finset (Fin (n + k))) (d a len : Fin m → ℕ) (χ : ℕ → ℝ),
    (∀ s : Multiset ℕ, 0 ∉ s → s.sum ≤ n → (s.map χ).sum ≤ 1) →
    (∀ r, 0 < d r ∧ d r + k ≤ #(U r) ∧ a r + len r ≤ B) → ∑ r, χ (d r) * len r ≤ B := fun h => by
  have := h 1 0 2 1 (fun _ => univ) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun s h0 h1 => by
    have := Multiset.card_nsmul_le_sum (s := s) (a := 1) fun x hx => Nat.pos_of_ne_zero fun e => h0 (e ▸ hx)
    simp at this ⊢
    omega) (by simp)
  norm_num at this

/-- With `2 f < N` no coalition holds half of all parties. -/
theorem minority : #{C ∈ powersetCard 1 (univ : Finset (Fin 3)) | #(univ : Finset (Fin 3)) ≤ 2 * #(C ∩ univ)} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro C hC
  simp [(mem_powersetCard.1 hC).2]
end LowerBounds.Copies.Controls
