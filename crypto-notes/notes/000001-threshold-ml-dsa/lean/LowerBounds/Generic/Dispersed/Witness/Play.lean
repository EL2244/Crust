import LowerBounds.Generic.Dispersed.Witness.Wrap
/-! # The game is played: an honest coordinator gets the one given pair, and any other valid pair wins -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Witness
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal

section Serve
variable {Q Q' β σ γ : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}
theorem serve_each_grow {h : (x : Q) → List γ → Prog Q' R' (R x × List γ)} {f : Fin n → Prog Q R β} {v : Fin n → β}
    {a : Fin n → List γ} (e : ∀ i s, (f i).serve h s = pure (v i, a i ++ s)) (s : List γ) :
    ∃ s', (each n f).serve h s = pure (v, s') ∧ ∀ x, x ∈ s' ↔ x ∈ s ∨ ∃ i, x ∈ a i := by
  induction n generalizing s with
  | zero => exact ⟨s, by rw [each_zero, Subsingleton.elim v Fin.elim0]; rfl, by simp⟩
  | succ n ih =>
    obtain ⟨s', h1, h2⟩ := ih (f := fun i => f i.succ) (v := fun i => v i.succ) (a := fun i => a i.succ) (fun i => e i.succ) (a 0 ++ s)
    refine ⟨s', ?_, fun x => by rw [h2, List.mem_append, Fin.exists_fin_succ]; tauto⟩
    rw [each_succ, Exact.serve_bind, e 0, prog_pure_bind, Exact.serve_bind, h1, prog_pure_bind]
    exact congrArg (fun w => Prog.ret (w, s')) (Fin.cons_self_tail v)
end Serve

section Run
variable (ρ : Params (toy (Key Byte) id) Byte) (E : ρ.Enc) (φ : Format) (a : Fin φ.np → Fin (ρ.f + φ.g) → Fin ρ.N)
/-- The coordinator corrupts nobody. It asks all holders for an answer, asks the parties in `A` for a token, runs Combine on
the answers of the parties `a`, and hands in the output moved by `δ`. -/
def coordinator (A : Finset (Fin ρ.N)) (δ : Key Byte) : ρ.Forger E where
  corrupt := ∅
  run _ := do
    let y ← each (β := Option (Fin φ.np → ℕ)) ρ.N fun i => call (R := ρ.Response) (.inl ((i, [], ∅), φ))
    let t ← each (β := Option (Key Byte)) ρ.N fun i => if i ∈ A then call (R := ρ.Response) (.inr (i, [], ∅)) else pure none
    pure ([], front ((ρ.combine E φ [] a (fun i => (y i).getD 0) A fun i => (t i).getD 0).getD 0) + δ)

theorem coordinator_run (hn : ρ.named = false) (hf : ρ.formed []) (hφ : φ ∈ ρ.formats) (A : Finset (Fin ρ.N)) (δ) :
    ∀ r ∈ (law (ρ.game E (coordinator ρ E φ a A δ))).support, ∃ (d : ρ.Public E) (dk : _) (key : Key Byte) (sh e : _) (given : List ρ.Ask),
      (d.pub, dk) ∈ E.keygen.support ∧ d.ct ∈ (E.enc d.pub ((), key)).support ∧ sh ∈ (ρ.deal E dk).support ∧
      (∀ i, (i, [], ∅) ∈ given ↔ i ∈ A) ∧
      (r ↔ ¬ (ρ.Signed ∅ given [] ∧ ρ.sigAt ((), key) [] = some (front ((ρ.honest E φ d key sh [] a e A).getD 0) + δ))) := by
  intro r hr
  simp only [Params.game, Params.withNoise, via_bind, via_sample, via_via, via_serve, law_bind, law_sample,
    PMF.mem_support_bind_iff] at hr
  obtain ⟨kn, -, k, -, key, -, eta, -, ⟨pub, dk⟩, hk, ct, hct, sh, hsh, out, hout, hr⟩ := hr
  let d : ρ.Public E := ⟨k.1, pub, ct, eta⟩
  let e : Fin ρ.N → Fin φ.np → Fin (2 * φ.Bsm + 1) := fun i => ρ.noise (kn i) (Params.slot φ d i [] ∅)
  have names : ρ.Names ∅ := by simp [Wrap.Names, hn]
  simp only [coordinator, Exact.serve_bind] at hout
  generalize hh : (fun x s => Prog.via _ _) = h at hout
  obtain ⟨s1, h1, m1⟩ := serve_each_grow (h := h) (f := fun i => call (R := ρ.Response) (.inl ((i, [], ∅), φ))) (a := fun _ => [])
    (v := fun i => some (Params.send φ (Params.value φ d [] ∅ (sh i)) (e i))) (fun i s => by
      refine (serve_call _ _ _).trans ?_
      have : ρ.Answers ∅ ((i, [], ∅), φ) := ⟨notMem_empty _, hf, hφ, names⟩
      subst hh
      exact congrArg (Prog.via _) (if_pos this)) []
  erw [h1, prog_pure_bind] at hout
  obtain ⟨s2, h2, m2⟩ := serve_each_grow (h := h) (β := Option (Key Byte))
    (f := fun i => if i ∈ A then call (R := ρ.Response) (.inr (i, [], ∅)) else pure none)
    (a := fun i => if i ∈ A then [(i, [], ∅)] else [])
    (v := fun i => if i ∈ A then some (ρ.token (ρ.master key (.key eta i)) ([], ∅)) else none) (fun i s => by
      by_cases hi : i ∈ A
      · simp only [if_pos hi]
        refine (serve_call _ _ _).trans ?_
        have : ρ.Gives ∅ (i, [], ∅) := ⟨notMem_empty _, hf, names, by simp [hn]⟩
        simp only [← hh, Wrap.approve, if_pos this]; rfl
      · simp only [if_neg hi]; rfl) s1
  erw [h2, prog_pure_bind] at hout
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 (law_pure _ ▸ hout)
  have same : ρ.combine E φ [] a (fun i => (some (Params.send φ (Params.value φ d [] ∅ (sh i)) (e i))).getD 0) A
      (fun i => (if i ∈ A then some (ρ.token (ρ.master key (.key eta i)) ([], ∅)) else none).getD 0) =
      ρ.honest E φ d key sh [] a e A := by
    have u : ∀ y, ρ.unwrap A (fun i => (if i ∈ A then some (ρ.token (ρ.master key (.key eta i)) ([], ∅)) else none).getD 0) y =
        ρ.unwrap A (fun i => ρ.token (ρ.master key (.key eta i)) ([], ∅)) y := fun y => by
      simp only [Params.unwrap, hn, Bool.false_eq_true, if_false]
      funext b
      rw [Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi => by simp only [if_pos hi, Option.getD_some]; rfl]
    simp only [Params.honest, Params.combine, Option.getD_some, hn, Bool.false_eq_true, if_false, u]
    rfl
  refine ⟨d, dk, key, sh, e, s2, hk, hct, hsh, fun i => ?_, ?_⟩
  · simp only [m2, m1, List.not_mem_nil, exists_false, or_self, false_or]
    exact ⟨fun ⟨j, hj⟩ => by split_ifs at hj with hjA <;> simp_all, fun hi => ⟨i, by simp [hi]⟩⟩
  · have hr' : r ∈ (law (pure _ : Game Prop)).support := hr
    rw [law_pure, PMF.mem_support_pure_iff] at hr'
    rw [← same, hr']
    exact ⟨fun h => h.2, fun h => ⟨⟨trivial, hf⟩, h⟩⟩
end Run

/-- The first printed row, for the scheme whose signature is its coins and whose verifier accepts all. -/
def crew (B' : ℕ) (master : Key Byte → Use Byte 25 → Key Byte) (token : Key Byte → Bytes × Finset (Fin 25) → Key Byte)
    (stream : Key Byte → Bytes × Fin 25 → Fin 136 → Byte) (noise : Key Byte → (x : Slot 25) → x.Noise) (hash : List ℕ → Bytes) :
    Params (toy (Key Byte) id) Byte :=
  { N := 25, T := 17, named := false, byte := naming, coins := Equiv.refl _, encode := filled, formed := fun _ => True,
    master := master, token := token, stream := stream, f := 8, gmax := 9, formats := {row false B'}, noise := noise,
    hash := hash, blank := ((), 0) }
variable (B' : ℕ) (master token stream noise hash)
/-- The first 17 parties. -/
def firstOf (_ : Fin (row false B').np) : Fin (8 + (row false B').g) → Fin 25 := Fin.castLE (by simp [row])

/-- **The game is played.** At the first printed row, under a verifier that accepts all and a signature that is its coins:
with all answers and 17 or more tokens the coordinator's output never wins, so it is the given signature on each path,
and each other string wins surely. -/
theorem played (hB : 1 ≤ B') (A : Finset (Fin 25)) (hA : 17 ≤ #A) :
    let ρ := crew B' master token stream noise hash
    ∃ E : ρ.Enc, Env.closed.Pr (ρ.game E (coordinator ρ E (row false B') (firstOf B') A 0)) = 0 ∧
      ∀ δ ≠ 0, Env.closed.Pr (ρ.game E (coordinator ρ E (row false B') (firstOf B') A δ)) = 1 := by
  intro ρ
  obtain ⟨P, _, -, hd⟩ := decodes ρ false B' hB rfl rfl rfl rfl
  have v : ∀ δ, ∀ r ∈ (law (ρ.game (inClear ρ P B') (coordinator ρ _ (row false B') (firstOf B') A δ))).support, r ↔ δ ≠ 0 := by
    intro δ r hr
    obtain ⟨d, dk, key, sh, e, given, hk, hct, hsh, hg, hr⟩ :=
      coordinator_run ρ _ _ _ rfl trivial (mem_singleton_self _) A δ r hr
    have sign := signs _ _ ρ _ _ B' _ ⟨by show 17 ≤ 25; omega, by show 25 ≤ 255; omega, naming_zero⟩ hd d dk () key
      (inClear_correct ρ P B' _ dk hk ((), ()) (by simp) key _ hct) sh hsh [] trivial (firstOf B')
      (fun _ => Fin.strictMono_castLE _) e A hA
    have signed : ρ.Signed ∅ given [] := ⟨A, hA, fun i hi => .inr ((hg i).2 hi)⟩
    rw [hr, sign]
    show ¬ (_ ∧ some _ = some (front (filled (some _)) + δ)) ↔ _
    simp [signed, front_filled]
  refine ⟨inClear _ P B', ?_, fun δ hδ => ?_⟩
  · rw [pr_closed, lawWith_nil, mean_map, mean_congr _ fun r hr => ind_neg (by rw [v 0 r hr]; simp), mean_const, ENNReal.toReal_zero]
  · rw [pr_closed, lawWith_nil, mean_map, mean_congr _ fun r hr => ind_pos ((v δ r hr).2 hδ), mean_const, ENNReal.toReal_one]

/-- **Control on the winning rule alone.** With fewer than 17 tokens the message does not count as signed, so under this
verifier each output wins, for each encryption. -/
theorem short (A : Finset (Fin 25)) (hA : #A < 17) (δ) :
    let ρ := crew B' master token stream noise hash
    ∀ E : ρ.Enc, Env.closed.Pr (ρ.game E (coordinator ρ E (row false B') (firstOf B') A δ)) = 1 := by
  intro ρ E
  rw [pr_closed, lawWith_nil, mean_map, mean_congr _ fun r hr => ind_pos ?_, mean_const, ENNReal.toReal_one]
  obtain ⟨d, dk, key, sh, e, given, -, -, -, hg, hr⟩ := coordinator_run ρ _ _ _ rfl trivial (mem_singleton_self _) A δ r hr
  refine hr.2 fun ⟨⟨A', hA', h⟩, _⟩ => ?_
  have : A' ⊆ A := fun i hi => (hg i).1 ((h i hi).resolve_left (notMem_empty _))
  exact absurd (hA'.trans (card_le_card this)) (not_le.2 hA)

end LowerBounds.Generic.Dispersed.Witness
