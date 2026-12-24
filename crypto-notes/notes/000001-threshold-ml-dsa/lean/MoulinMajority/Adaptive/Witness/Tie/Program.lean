import MoulinMajority.Adaptive.Witness.Tie.Values
/-! # The arithmetic programs of the copy -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {S α β α' β' : Type}

theorem program_map {f : β → β'} {g : α → α'} {p : MoulinMajority.Program S α} {p' : Program S α'} {k : α → β} {k' : α' → β'}
    (hp : p.up g = p') (hk : ∀ a, f (k a) = k' (g a)) : (k <$> p).up f = k' <$> p' :=
  program_then hp fun a => congrArg Program.done (hk a)
/-- The translation that keeps the result. -/
abbrev upProgram (p : MoulinMajority.Program S α) : Program S α := p.up id
theorem lift_bind (p : MoulinMajority.Program S α) (k : α → MoulinMajority.Program S β) : upProgram (p >>= k) = upProgram p >>= fun a => upProgram (k a) :=
  program_bind (k := k) (k' := fun a => upProgram (k a)) id (fun _ => rfl) p
theorem lift_map (p : MoulinMajority.Program S α) (k : α → β) : upProgram (k <$> p) = k <$> upProgram p := program_map rfl fun _ => rfl
theorem lift_pure (a : α) : upProgram (pure a : MoulinMajority.Program S α) = pure a := rfl
theorem lift_par : ∀ (p : MoulinMajority.Program S α) (q : MoulinMajority.Program S β), upProgram (p.par q) = (upProgram p).par (upProgram q)
  | .done a, q => lift_map _ _
  | .fail, _ => rfl
  | .step c k, .done b => lift_map (.step c k) _
  | .step _ _, .fail => rfl
  | .step c k, .step c' k' => by
    simp only [upProgram, MoulinMajority.Program.par, MoulinMajority.Program.up, Program.par, List.map_append, List.length_map]
    congr; funext r; exact lift_par _ _
theorem lift_all (n : ℕ) (p : ℕ → MoulinMajority.Program S α) [Zero α] : upProgram (MoulinMajority.all n p) = all n fun i => upProgram (p i) := by
  unfold MoulinMajority.all all; rw [lift_map]; congr 1
  induction List.range n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, lift_map, lift_par, ih]
theorem lift_need (p : Prop) : upProgram (MoulinMajority.need p : MoulinMajority.Program S Unit) = need p := by
  unfold MoulinMajority.need need; split_ifs <;> rfl
theorem lift_open [AddCommGroup S] (mask n) (p : MoulinMajority.Pairs S) (v) : upProgram (MoulinMajority.openRelations mask n p v) = openRelations mask n p v := by
  simp only [upProgram, MoulinMajority.openRelations, openRelations, MoulinMajority.Program.up, List.map_map]; rfl
theorem lift_reveal [AddCommGroup S] (n) (p : MoulinMajority.Pairs S) (v) : upProgram (MoulinMajority.reveal n p v) = reveal n p v := by
  unfold MoulinMajority.reveal reveal; rw [lift_map, lift_open]
theorem lift_masked [AddCommGroup S] (b n) (p : MoulinMajority.Pairs S) (v) : upProgram (MoulinMajority.maskedOpen b n p v) = maskedOpen b n p v := by
  unfold MoulinMajority.maskedOpen maskedOpen; rw [lift_map, lift_open]
theorem lift_mul [AddCommGroup S] (n) (x y : ℕ → S) : upProgram (MoulinMajority.mulShared n x y) = mulShared n x y := lift_masked ..
theorem lift_mergeRound [AddCommGroup S] : ∀ l : List (S × S), upProgram (MoulinMajority.mergeRound l) = mergeRound l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by simp only [MoulinMajority.mergeRound, mergeRound, lift_map, lift_par, lift_mul, lift_mergeRound l]
theorem lift_mergeRounds [AddCommGroup S] : ∀ n (l : List (S × S)), upProgram (MoulinMajority.mergeRounds n l) = mergeRounds n l
  | 0, _ => rfl
  | n + 1, l => by simp only [MoulinMajority.mergeRounds, mergeRounds, lift_bind, lift_mergeRound, lift_mergeRounds n]
variable [AddCommGroup S] [Module Moulin.Fp S] [One S]
theorem lift_less (g) (x y : ℕ → S) (k) : upProgram (MoulinMajority.Num.less ⟨g, x, y⟩ k) = Num.less ⟨g, x, y⟩ k := by
  unfold MoulinMajority.Num.less Num.less; rw [lift_map, lift_mergeRounds]; rfl
theorem lift_revealBits (n) (x : ℕ → S) : upProgram (MoulinMajority.revealBits n x) = revealBits n x := by
  simp only [MoulinMajority.revealBits, revealBits, lift_bind, lift_reveal, lift_need, lift_pure]
theorem lift_paired (n) (x : ℕ → S) : upProgram (MoulinMajority.paired n x) = paired n x := lift_mul ..
theorem lift_monomials (l) (x : ℕ → S) : upProgram (MoulinMajority.monomials l x) = monomials l x := by
  simp only [MoulinMajority.monomials, monomials, lift_bind, lift_mul, lift_pure]
theorem lift_oneHot (g) (x y : ℕ → S) : upProgram (MoulinMajority.Num.oneHot ⟨g, x, y⟩) = Num.oneHot ⟨g, x, y⟩ := by
  simp only [MoulinMajority.Num.oneHot, Num.oneHot, lift_bind, lift_monomials, lift_pure]
theorem lift_noise (K) (b : ℕ → ℕ → S) : upProgram (MoulinMajority.noiseAndMasks K b) = noiseAndMasks K b := by
  simp only [MoulinMajority.noiseAndMasks, noiseAndMasks, lift_bind, lift_all, lift_paired, lift_par, lift_oneHot, apply_ite upProgram, lift_less,
    lift_revealBits, lift_masked, lift_pure]
  rfl
theorem lift_nonceBlock (e cx : ℕ → S) : upProgram (MoulinMajority.nonceBlock e cx) = nonceBlock e cx := by
  simp only [MoulinMajority.nonceBlock, nonceBlock, lift_bind, lift_mul, lift_reveal]; rfl
theorem up_batch (r) (kept e : ℕ → S) (K live) : (MoulinMajority.batchProgram r kept e K live).up (·.up) = batchProgram r kept e K live := by
  unfold MoulinMajority.batchProgram batchProgram
  refine program_then (g := id) ?_ fun a => congrArg Program.done ?_
  · show upProgram _ = _
    simp only [lift_bind, lift_all, lift_par, lift_nonceBlock, lift_masked, lift_noise, lift_pure]; rfl
  · simp only [MoulinMajority.Outputs.up, id]; congr 1; funext x; cases x <;> rfl
theorem lift_gram (r) (s : ℕ → S) : upProgram (MoulinMajority.gram r s) = gram r s := by
  simp only [MoulinMajority.gram, gram, lift_bind, lift_masked, lift_pure]; rfl
theorem lift_keyTest (r) (g : ℕ → ℕ) (x y : ℕ → ℕ → S) (v : ℕ → S) : upProgram (MoulinMajority.keyTest r (fun i => ⟨g i, x i, y i⟩) v) = keyTest r (fun i => ⟨g i, x i, y i⟩) v := by
  simp only [MoulinMajority.keyTest, keyTest, lift_bind, lift_reveal, lift_all, lift_map, lift_mergeRounds, lift_masked]; rfl
theorem lift_trits (n) (a : ℕ → S) : upProgram (MoulinMajority.trits n a) = trits n a := by
  simp only [MoulinMajority.trits, trits, lift_bind, lift_mul, lift_reveal, lift_need, lift_pure]; rfl
theorem up_keygen (r) (kept e : ℕ → S) : (MoulinMajority.keygenProgram r kept e).up (·.up) = keygenProgram r kept e := by
  unfold MoulinMajority.keygenProgram keygenProgram
  refine program_then (g := id) ?_ fun a => program_then (lift_need _) fun _ => program_then (lift_keyTest ..) fun _ => congrArg Program.done ?_
  · show upProgram _ = _
    simp only [lift_bind, lift_all, lift_par, lift_trits, lift_masked, lift_gram, lift_paired, lift_less, lift_revealBits, lift_pure]; rfl
  · simp only [MoulinMajority.Outputs.up, id]; congr 1; funext x; cases x <;> rfl
theorem up_plan (t : MoulinMajority.Task (G.static C)) : t.up.plan = t.plan.up := by
  cases t <;> simp only [MoulinMajority.Task.up, Task.plan, MoulinMajority.Task.plan, MoulinMajority.Plan.up, up_batch, up_keygen] <;> rfl
end MoulinMajority.Adaptive
