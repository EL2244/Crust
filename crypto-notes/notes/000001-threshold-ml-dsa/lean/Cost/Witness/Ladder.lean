import Cost.Main
import Common.Ladder.Witness.Forgery
import Common.Ladder.Proof.Verify
import Common.Hops.Main
/-! # Witnesses for the counted ladder

The premises are met together at real numbers, and the programs that the theorems give do solve something. -/
noncomputable section
namespace Cost.Ladder.Witness
open Classical Common Common.Ladder Common.Ladder.Witness
open Data (code)

instance : Data Empty := ⟨Empty.elim⟩
/-- The hash alone, at `2^20` steps for a permutation. -/
def hashOnly : Oracles := ⟨Empty, fun _ => Unit, fun x => x.elim, fun x => x.elim, 2050, 2 ^ 20, le_rfl, fun x => x.elim⟩
/-- The random oracle model over it. -/
abbrev rom : World := World.romWith (V := hashOnly.V) fun _ => .pure ()
/-- The two programs bound each forger with short outputs, under keys of each distribution. -/
def Solve (M₁ M₂ : Reduction) : Prop := ∀ (B : KeyOnly rom) w χ, hashOnly.Brief B w →
  rom.nma true χ 55 B ≤ rom.mlwe χ (fun a t => hashOnly.run Prop M₁ B (a, t)) + rom.stmsis65 fun a t => hashOnly.run _ M₂ B (a, t)
/-- Under the zero key one forger always wins, with outputs of under `2^16` bits. Two programs of `2^15` symbols meet `Solve` and run in
under `2^30` steps around it. For each pair that meets `Solve`, the advantages around it sum to at least 1. -/
def KeyOnlyLives : Prop := let B := zeroForger rom
  rom.nma true (pure 0) 55 B = 1 ∧ hashOnly.Brief B (2 ^ 16) ∧
  (∃ M₁ M₂ : Reduction, M₁.size ≤ 2 ^ 15 ∧ M₂.size ≤ 2 ^ 15 ∧ Solve M₁ M₂ ∧
    ∃ T ≤ 2 ^ 30, hashOnly.Runs Instance Prop M₁ B T ∧ hashOnly.Runs Instance World.Target M₂ B T) ∧
  ∀ M₁ M₂, Solve M₁ M₂ →
    1 ≤ rom.mlwe (pure 0) (fun a t => hashOnly.run Prop M₁ B (a, t)) + rom.stmsis65 fun a t => hashOnly.run _ M₂ B (a, t)
/-- A forger that queries the hash, asks for a signature and outputs what it got meets the caps of the claim on stock ML-DSA-65. -/
def replay : Chosen (V := hashOnly.V) := fun _ =>
  .ask (.inl (.inl [])) fun _ => .ask (.inr [7]) fun s => .ret ([7], if (code s).size ≤ 2 ^ 16 then s.getD ⟨[], 0, fun _ => false⟩ else ⟨[], 0, fun _ => false⟩)
def CapsMet : Prop := Sends Sum.isLeft replay 1 ∧ (Gains.counted 1).Bounds Sum.isLeft replay ∧ hashOnly.Short replay (2 ^ 17) ∧
  ¬ Sends Sum.isLeft replay 0
/-- Each world with fixed functions as oracles has a consistent hash. These are the worlds in which a quantum adversary's shadow runs. -/
def FixedWorlds : Prop := ∀ (O : Oracles) (g : (x : O.Q) → O.R x) matrix, (O.world (.fixed g) matrix).Consistent

theorem fixedWorlds : FixedWorlds := fun O g matrix x b s r hr => by
  have one {s} {r : Out × Unit} (h : r ∈ (lawWith (Env.fixed g).answer (O.hash x) s).support) : r.1 = g (.inl x) := by
    exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 (Ladder.lawWith_call (Env.fixed g).answer (.inl x) s ▸ h))
  obtain ⟨a, ha, hr⟩ := mem_bind.1 hr
  obtain ⟨b, hb, hr⟩ := mem_bind.1 hr
  obtain ⟨c, hc, hr⟩ := mem_bind.1 hr
  rw [mem_pure.1 hr]
  exact (one ha).trans (one hc).symm
theorem size_sig (s : Sig) : (code s).size ≤ (code s.ct).size + 36612 := by
  have a : (code s.z).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
  have b : (code s.h).size ≤ 4609 := (Small.out _).trans (by decide +kernel)
  change (code s.ct).size + ((code s.z).size + (code s.h).size + 1) + 1 ≤ _; omega
theorem spends_all {Q α β : Type} {R : Q → Type} {F : β → Prop} {f : α → Prog Q R β}
    (h : ∀ a, Law.Spends (fun _ => false) (f a) 0 fun b _ => F b) : ∀ p : Prog Q R α, Law.Spends (fun _ => false) (p.bind f) 0 fun b _ => F b
  | .ret a => h a | .draw _ k => fun x _ => spends_all h (k x) | .ask _ k => ⟨le_rfl, fun r => spends_all h (k r)⟩
theorem keyOnlyLives : KeyOnlyLives := by
  obtain ⟨M₁, M₂, s₁, s₂, h⟩ := Cost.keyOnlyForgery true 55 (by decide)
  have brief : hashOnly.Brief (zeroForger rom) (2 ^ 16) := fun k => spends_all (fun mu => spends_all (fun o => by
    have := size_sig ⟨take 48 o, 0, fun _ => false⟩
    have e : (code (take 48 o)).size = 386 := by rw [bytes_size, take, List.length_take, List.length_ofFn]; rfl
    change (code ([] : Bytes)).size + (code (⟨take 48 o, 0, fun _ => false⟩ : Sig)).size + 1 ≤ _
    rw [bytes_size]; simp only [e] at this; simp only [List.length_nil]; omega) _) _
  have cons : rom.Consistent := (worlds.2.1 _ _ _).1
  obtain ⟨r₁, r₂, -⟩ := h hashOnly rom.env rom.matrix (zeroForger rom) (2 ^ 16) brief
  exact ⟨zeroKeyFalls rom true cons, brief, ⟨M₁, M₂, s₁, s₂, fun B w χ hB => (h hashOnly rom.env rom.matrix B w hB).2.2 cons χ, _,
    by decide +kernel, r₁, r₂⟩, fun _ _ s => (zeroKeyFalls rom true cons).ge.trans (s _ _ _ brief)⟩
theorem capsMet : CapsMet := by
  refine ⟨fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    (Hop.meets _ _ _ _ _).1 _ 1 fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun k => ⟨⟨by simp, fun _ => ⟨?_, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun s => ?_⟩⟩⟩,
    fun h => absurd ((h ((0, 0), 0)).2 0).1 (by decide)⟩
  · have : (code (.inr [7] : hashOnly.Call)).size = 13 := by
      change Nat.size 1 + 1 + (code ([7] : Bytes)).size + 1 = _; rw [bytes_size]; rfl
    simp [this]
  · have z := size_sig ⟨[], 0, fun _ => false⟩
    rw [bytes_size] at z
    change (code ([7] : Bytes)).size + (code (ite _ _ _ : Sig)).size + 1 ≤ _
    rw [bytes_size]
    split_ifs with e
    · cases s with
      | none => simp only [Option.getD, List.length_nil, List.length_singleton] at z ⊢; omega
      | some s =>
        change _ + (code s).size + 1 ≤ _ at e
        simp only [Option.getD, List.length_singleton]; omega
    · simp only [List.length_nil, List.length_singleton] at z ⊢; omega
end Cost.Ladder.Witness
