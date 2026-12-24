import LowerBounds.Aggregate.Quantum.Proof.Hedged
import LowerBounds.Aggregate.Witness.Tight
/-! # The premises of `Size65` can be met, and the bound fails without the premise on framing

Classical parties are quantum parties with no register. The scheme that sends each `w₁` and the sum of the values `c~` meets
all premises with `N` classical calls and `6144 N + 384` bits, where the bound asks for `6138 N - 2`. The scheme that sends
nothing meets all premises but the one on framing, and the conclusion is false for it. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum.Witness
open Classical Function Finset _root_.Quantum Common MLDSA
open _root_.Quantum.Textbook (pr ind pr_eq)
set_option linter.constructorNameAsVariable false

/-- Registers with one basis state. -/
abbrev bare : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
theorem mass_bare : mass (S := bare) (fun _ => 1) = 1 := by simp [mass]
theorem pr_pure {α : Type} (a : α) (E : α → Prop) : pr (.pure a) E = if E a then 1 else 0 := by
  rw [pr_eq, avg_pure, ind]; split_ifs <;> rfl

section
variable {X C U B V Y O O' : Type}
/-- A classical program as a quantum one. -/
def toTree : Alg3 X C U B V Y O → Tree bare (X ⊕ U ⊕ V) (Two (fun _ => C) (Side U B V Y)) O
  | .ret o => .ret o
  | .hash x k => .ask (.inl x) fun c => toTree (k c)
  | .seed u k => .ask (.inr (.inl u)) fun b => toTree (k b)
  | .mask v k => .ask (.inr (.inr v)) fun y => toTree (k y)
theorem law_toTree (H : X → C) (tb : (U → B) × (V → Y)) (p : Alg3 X C U B V Y O) (f : O → O') (ψ) :
    law (both H (side tb)) (andThen (toTree p) fun o => .ret (f o)) ψ = .pure (f (p.eval H tb)) := by
  induction p with
  | ret o => rfl
  | hash x k ih => exact ih _
  | seed u k ih => exact ih _
  | mask v k ih => exact ih _
end

variable {N L : ℕ} {M : Type} [Fintype M] (msg : Fin N → M) (agg : (Fin N → Pub) → (Fin N → Option Signature) → List Bool)
  (ver : (Fin N → Dig) → List Bool → Prog3 L Bool)
/-- The parties of a classical design. -/
def plain : Parties3 (Dig × W1) Seed (Rho × Rho × Dig) Dig (Dig × Fin L) Nonce (design L msg agg ver).Ω (Fin N → Option Signature) N where
  St := (Fin N → Pub) × (Fin N → Dig)
  Pub := Fin N → Pub
  S := bare
  S' := bare
  start _ := 1
  start' _ := 1
  setup ω := .ret (fun j => (ω.1.key j).pub, fun j => ω.1.digest j (msg j))
  shown := Prod.fst
  agg p σ := .ret (agg p σ)
  ver st a := toTree (ver st.2 a)
  named _ _ := univ
theorem run_plain (H H' ω σ) : (tabled (plain msg agg ver)).run H H' ω σ = .pure ⟨agg (fun j => (ω.1.1.key j).pub) σ, univ,
    (ver (fun j => ω.1.1.digest j (msg j)) (agg (fun j => (ω.1.1.key j).pub) σ)).eval H ω.2⟩ :=
  (run_tabled ..).trans ((PMF.pure_bind _ _).trans (law_toTree H ω.2 _ _ _))
theorem counts_plain {n : ℕ} (h : ∀ mu a, Fits (toTree (ver mu a)) 0 0 n) : (plain msg agg ver).Counts n 0 0 n :=
  ⟨⟨mass_bare, mass_bare⟩, ⟨le_rfl, fun _ _ => h _ _⟩, 0, 0, by omega, fun _ => ⟨0, 0, le_rfl, trivial⟩,
    fun _ _ => ⟨0, 0, le_rfl, trivial⟩⟩
theorem le_succeeds {len : ℕ} (hl : ∀ p σ, (agg p σ).length ≤ len) (z : Coins (design L msg agg ver).scheme.Ω (Dig × W1) Seed
    (design L msg agg ver).scheme.R Nonce Rho N L) (h : (design L msg agg ver).scheme.Accepts signer z) :
    1 ≤ succeeds signer (design L msg agg ver).scheme (tabled (plain msg agg ver)) N len z := by
  have := (accepts_iff msg agg ver z).1 h
  exact (if_pos ⟨this.2, this.1, hl .., (card_fin N).ge⟩).ge.trans
    ((pr_pure _ _).ge.trans (congrArg (pr · _) (run_plain msg agg ver z.H z.H z.ω _)).ge)
theorem frames_le (pick : Rho → M) (j : Fin N) (z : Coins (design L msg agg ver).scheme.Ω (Dig × W1) Seed
    (design L msg agg ver).scheme.R Nonce Rho N L) : frames signer (design L msg agg ver).scheme (tabled (plain msg agg ver)) pick j z ≤
      if (design L msg agg ver).scheme.Framed signer pick j z then 1 else 0 := by
  unfold frames
  split
  · split_ifs <;> norm_num
  · rename_i s hs
    refine ((congrArg (pr · _) (run_plain msg agg ver z.H _ z.ω _)).trans (pr_pure _ _)).trans_le ?_
    split_ifs with a b
    exacts [le_rfl, (b ⟨s, hs, a.1, (Alg3.run_fix z.H z.ω.2 id _).trans a.2.1, mem_univ j⟩).elim, zero_le_one, le_rfl]

omit [Fintype M] in
theorem fits_check (c : Seed) : ∀ (xs : List (Dig × W1)) (s : Seed), Fits (toTree (check (L := L) c xs s)) 0 0 xs.length
  | [], _ => trivial
  | _ :: xs, _ => ⟨Nat.succ_pos _, fun _ => fits_check c xs _⟩

/-- **Witness.** The premises of `Size65` hold with `p ≥ 1/2`, `N` classical calls and `6144 N + 384` bits. -/
theorem points_meets (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) :
    Stock (points msg 13107) (Equiv.refl _) ∧ (plain (L := 13107) msg send receive).Counts N 0 0 N ∧
      HedgedSound signer (points msg 13107) (plain msg send receive) pick N (6144 * N + 384) (N / 2 ^ 53) (1 / 2 ^ 170) ∧
      (1 : ℝ) / 2 ≤ 1 - 4 * (N / 2 ^ 53) - 4 * N * (1 / 2 ^ 170) - 1 / 2 ^ 14 := by
  obtain ⟨h1, -, h2, -⟩ := MLDSA.points_meets msg (hN.trans (by norm_num)) hp
  refine ⟨h1, counts_plain msg _ _ fun mu a => ?_, ⟨h2.complete.trans ?_, fun j => le_trans ?_ (h2.unframed j)⟩, ?_⟩
  · unfold receive
    split_ifs
    · exact (fits_check _ _ _).mono (fun _ e => e) le_rfl le_rfl List.length_ofFn.le
    · trivial
  · rw [Pr_eq_Ex]
    refine Ex_mono fun p => ?_
    split_ifs with a
    exacts [le_succeeds msg send receive send_length _ a.1, ENNReal.toReal_nonneg]
  · rw [Pr_eq_Ex]
    exact Ex_mono fun p => frames_le msg send receive pick j _
  · have n1 : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
    have : (4 : ℝ) * (2 ^ 20 / 2 ^ 53) + 4 * 2 ^ 20 * (1 / 2 ^ 170) + 1 / 2 ^ 14 ≤ 1 / 2 := by norm_num
    linarith

/-- The theorem applies to this scheme, and prices a signer at `6140 - log₂ 4` bits. -/
theorem points_long (msg : Fin N → M) (h0 : 0 < N) (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) :
    Long N (16 * 0 * 0 + 4 * N) (6144 * N + 384) 6140 (1 / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := points_meets msg hN hp
  exact Long.mono (size65_holds _ _ _ pick N N 0 0 N _ _ _ h0 le_rfl hN (hN.trans (by norm_num)) hp h1 h2 h3
    (lt_of_lt_of_le one_half_pos h4)).1 one_half_pos h4

/-- **Control.** Without the premise on framing, a complete scheme makes no call and sends no bit. -/
theorem blind_fails (hN : N ≤ 2 ^ 20) (h0 : 0 < N) (p : ℝ) :
    Stock (blind msg 13107) (Equiv.refl _) ∧ (plain (L := 13107) msg (fun _ _ => []) fun _ _ => .ret true).Counts 0 0 0 0 ∧
      (1 - N / 2 ^ 53 ≤ Mean fun p : Coins (blind msg 13107).scheme.Ω (Dig × W1) Seed (blind msg 13107).scheme.R Nonce Rho N 13107 ×
        (Fin N → Rho) => succeeds signer (blind msg 13107).scheme (tabled (plain msg (fun _ _ => []) fun _ _ => .ret true)) N 0
          ((blind msg 13107).derive p.1 p.2 ((blind msg 13107).scheme.mu p.1.ω))) ∧
      ¬ Long N (16 * 0 * 0 + 4 * 0) 0 6140 p := by
  obtain ⟨h1, -, h2, h3⟩ := MLDSA.blind_fails msg (hN.trans (by norm_num)) h0 p
  refine ⟨h1, counts_plain msg _ _ fun _ _ => trivial, h2.trans ?_, h3⟩
  rw [Pr_eq_Ex]
  refine Ex_mono fun p => ?_
  split_ifs with a
  exacts [le_succeeds msg _ _ (fun _ _ => le_rfl) _ a.1, ENNReal.toReal_nonneg]
end LowerBounds.Aggregate.Quantum.Witness
