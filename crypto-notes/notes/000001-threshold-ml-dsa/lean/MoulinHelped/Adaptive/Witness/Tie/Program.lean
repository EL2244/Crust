import MoulinHelped.Adaptive.Witness.Tie.Values
/-! # The arithmetic programs of the copy -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {S α β α' β' : Type}

theorem program_map {f : β → β'} {g : α → α'} {p : MoulinHelped.Program S α} {p' : Program S α'} {k : α → β} {k' : α' → β'}
    (hp : p.up g = p') (hk : ∀ a, f (k a) = k' (g a)) : (k <$> p).up f = k' <$> p' :=
  program_then hp fun a => congrArg Program.done (hk a)
/-- The translation that keeps the result. -/
abbrev upProgram (p : MoulinHelped.Program S α) : Program S α := p.up id
theorem lift_bind (p : MoulinHelped.Program S α) (k : α → MoulinHelped.Program S β) : upProgram (p >>= k) = upProgram p >>= fun a => upProgram (k a) :=
  program_bind (k := k) (k' := fun a => upProgram (k a)) id (fun _ => rfl) p
theorem lift_map (p : MoulinHelped.Program S α) (k : α → β) : upProgram (k <$> p) = k <$> upProgram p := program_map rfl fun _ => rfl
theorem lift_pure (a : α) : upProgram (pure a : MoulinHelped.Program S α) = pure a := rfl
theorem lift_par : ∀ (p : MoulinHelped.Program S α) (q : MoulinHelped.Program S β), upProgram (p.par q) = (upProgram p).par (upProgram q)
  | .done a, q => lift_map _ _
  | .fail, _ => rfl
  | .step c k, .done b => lift_map (.step c k) _
  | .step _ _, .fail => rfl
  | .step c k, .step c' k' => by
    simp only [upProgram, MoulinHelped.Program.par, MoulinHelped.Program.up, Program.par, List.map_append, List.length_map]
    congr; funext r; exact lift_par _ _
theorem lift_all (n : ℕ) (p : ℕ → MoulinHelped.Program S α) [Zero α] : upProgram (MoulinHelped.all n p) = all n fun i => upProgram (p i) := by
  unfold MoulinHelped.all all; rw [lift_map]; congr 1
  induction List.range n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, lift_map, lift_par, ih]
theorem lift_need (p : Prop) : upProgram (MoulinHelped.need p : MoulinHelped.Program S Unit) = need p := by
  unfold MoulinHelped.need need; split_ifs <;> rfl
theorem lift_open [AddCommGroup S] (mask n) (p : MoulinHelped.Pairs S) (v) : upProgram (MoulinHelped.openRelations mask n p v) = openRelations mask n p v := by
  simp only [upProgram, MoulinHelped.openRelations, openRelations, MoulinHelped.Program.up, List.map_map]; rfl
theorem lift_reveal [AddCommGroup S] (n) (p : MoulinHelped.Pairs S) (v) : upProgram (MoulinHelped.reveal n p v) = reveal n p v := by
  unfold MoulinHelped.reveal reveal; rw [lift_map, lift_open]
theorem lift_masked [AddCommGroup S] (b n) (p : MoulinHelped.Pairs S) (v) : upProgram (MoulinHelped.maskedOpen b n p v) = maskedOpen b n p v := by
  unfold MoulinHelped.maskedOpen maskedOpen; rw [lift_map, lift_open]
theorem lift_mul [AddCommGroup S] (n) (x y : ℕ → S) : upProgram (MoulinHelped.mulShared n x y) = mulShared n x y := lift_masked ..
theorem lift_mergeRound [AddCommGroup S] : ∀ l : List (S × S), upProgram (MoulinHelped.mergeRound l) = mergeRound l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by simp only [MoulinHelped.mergeRound, mergeRound, lift_map, lift_par, lift_mul, lift_mergeRound l]
theorem lift_mergeRounds [AddCommGroup S] : ∀ n (l : List (S × S)), upProgram (MoulinHelped.mergeRounds n l) = mergeRounds n l
  | 0, _ => rfl
  | n + 1, l => by simp only [MoulinHelped.mergeRounds, mergeRounds, lift_bind, lift_mergeRound, lift_mergeRounds n]
variable [AddCommGroup S] [Module Moulin.Fp S] [One S]
theorem lift_less (g) (x y : ℕ → S) (k) : upProgram (MoulinHelped.Num.less ⟨g, x, y⟩ k) = Num.less ⟨g, x, y⟩ k := by
  unfold MoulinHelped.Num.less Num.less; rw [lift_map, lift_mergeRounds]; rfl
theorem lift_revealBits (n) (x : ℕ → S) : upProgram (MoulinHelped.revealBits n x) = revealBits n x := by
  simp only [MoulinHelped.revealBits, revealBits, lift_bind, lift_reveal, lift_need, lift_pure]
theorem lift_paired (n) (x : ℕ → S) : upProgram (MoulinHelped.paired n x) = paired n x := lift_mul ..
theorem lift_monomials (l) (x : ℕ → S) : upProgram (MoulinHelped.monomials l x) = monomials l x := by
  simp only [MoulinHelped.monomials, monomials, lift_bind, lift_mul, lift_pure]
theorem lift_oneHot (g) (x y : ℕ → S) : upProgram (MoulinHelped.Num.oneHot ⟨g, x, y⟩) = Num.oneHot ⟨g, x, y⟩ := by
  simp only [MoulinHelped.Num.oneHot, Num.oneHot, lift_bind, lift_monomials, lift_pure]
theorem lift_noise (K) (b : ℕ → ℕ → S) : upProgram (MoulinHelped.noiseAndMasks K b) = noiseAndMasks K b := by
  simp only [MoulinHelped.noiseAndMasks, noiseAndMasks, lift_bind, lift_all, lift_paired, lift_par, lift_oneHot, apply_ite upProgram, lift_less,
    lift_revealBits, lift_masked, lift_pure]
  rfl
theorem lift_nonceBlock (e cx : ℕ → S) : upProgram (MoulinHelped.nonceBlock e cx) = nonceBlock e cx := by
  simp only [MoulinHelped.nonceBlock, nonceBlock, lift_bind, lift_mul, lift_reveal]; rfl
theorem up_batch (r) (kept e : ℕ → S) (K live) : (MoulinHelped.batchProgram r kept e K live).up (·.up) = batchProgram r kept e K live := by
  unfold MoulinHelped.batchProgram batchProgram
  refine program_then (g := id) ?_ fun a => congrArg Program.done ?_
  · show upProgram _ = _
    simp only [lift_bind, lift_all, lift_par, lift_nonceBlock, lift_masked, lift_noise, lift_pure]; rfl
  · simp only [MoulinHelped.Outputs.up, id]; congr 1; funext x; cases x <;> rfl
theorem lift_gram (r) (s : ℕ → S) : upProgram (MoulinHelped.gram r s) = gram r s := by
  simp only [MoulinHelped.gram, gram, lift_bind, lift_masked, lift_pure]; rfl
theorem lift_keyTest (r) (g : ℕ → ℕ) (x y : ℕ → ℕ → S) (v : ℕ → S) : upProgram (MoulinHelped.keyTest r (fun i => ⟨g i, x i, y i⟩) v) = keyTest r (fun i => ⟨g i, x i, y i⟩) v := by
  simp only [MoulinHelped.keyTest, keyTest, lift_bind, lift_reveal, lift_all, lift_map, lift_mergeRounds, lift_masked]; rfl
theorem lift_trits (n) (a : ℕ → S) : upProgram (MoulinHelped.trits n a) = trits n a := by
  simp only [MoulinHelped.trits, trits, lift_bind, lift_mul, lift_reveal, lift_need, lift_pure]; rfl
theorem up_keygen (r) (kept e : ℕ → S) : (MoulinHelped.keygenProgram r kept e).up (·.up) = keygenProgram r kept e := by
  unfold MoulinHelped.keygenProgram keygenProgram
  refine program_then (g := id) ?_ fun a => program_then (lift_need _) fun _ => program_then (lift_keyTest ..) fun _ => congrArg Program.done ?_
  · show upProgram _ = _
    simp only [lift_bind, lift_all, lift_par, lift_trits, lift_masked, lift_gram, lift_paired, lift_less, lift_revealBits, lift_pure]; rfl
  · simp only [MoulinHelped.Outputs.up, id]; congr 1; funext x; cases x <;> rfl
theorem up_plan (t : MoulinHelped.Task (G.static C)) : t.up.plan = t.plan.up := by
  have e := up_macCount t
  cases t <;> simp only [MoulinHelped.Task.up] at e <;> simp only [e, MoulinHelped.Task.up, Task.plan, MoulinHelped.Task.plan, MoulinHelped.Plan.up, up_batch, up_keygen] <;> rfl
end MoulinHelped.Adaptive
