import SeedEngine.Proof.Game.MidRun
import SeedEngine.Proof.Game.ToIdealDrop
import Common.Tools.Given
/-! From the protocol to the middle game. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The value of a run of the middle game, with one at bad states. -/
def worth (X : G.Profile) (M : G.Program → G.Matching) {α : Type} (g : α → ℝ≥0∞) (A : Prog G.Call (Call.Ans G) α) (m : Mid G) :
    ℝ≥0∞ := mean (lawWith (mid X M true) A m) fun r => if Bad X r.2.2 then 1 else g r.1

theorem worth_bad {α : Type} {g : α → ℝ≥0∞} (A : Prog G.Call (Call.Ans G) α) {m : Mid G} (hb : Bad X m.2) :
    1 ≤ worth X M g A m :=
  le_mean _ fun r hr => by
    rw [if_pos (lawWith_inv (h := mid X M true) (Inv := fun m => Bad X m.2) (fun c _ h => Bad.mid h c) A hb r hr)]

theorem run_le (ok : G.Ok) (hX : X.Ok M) {k : ℕ} (hk : 1 ≤ k) (hk' : ∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) {α : Type}
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (A : Prog G.Call (Call.Ans G) α) {n : ℕ} (hn : A.Calls tests n) {m : Mid G} {Γ : Ghost G}
    (hs : Backed X M m Γ none) :
    mean (post X m Γ) (fun u => mean (lawWith (realHost X) A (realOf m Γ u)) fun r => g r.1) ≤
      worth X M g A m + n * (1 / Fintype.card G.Mac + 1 / k) := by
  induction A generalizing n m Γ with
  | ret a =>
    simp only [worth, lawWith, mean_pure, mean_const]
    refine le_trans ?_ le_self_add
    split_ifs; exacts [hg a, le_rfl]
  | draw p f ih =>
    simp only [worth, lawWith, mean_bind]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) hs
  | ask c f ih =>
    by_cases hb : Bad X m.2
    · exact (mean_le_one _ fun u => mean_le_one _ fun r => hg _).trans ((worth_bad _ hb).trans le_self_add)
    have := links ok hX hk hk' hs hb c (fun a s => mean (lawWith (realHost X) (f a) s) fun r => g r.1)
      (fun a m' => worth X M g (f a) m' + (n - (tests c).toNat : ℕ) * (1 / Fintype.card G.Mac + 1 / k))
      (fun a s => mean_le_one _ fun r => hg _) (fun a m' h => (worth_bad _ h).trans le_self_add)
      (fun a m' Γ' h => ih a (hn.2 a) h)
    simp only [worth, lawWith, mean_bind] at this ⊢
    refine this.trans (le_of_eq ?_)
    rw [mean_add_const, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hn.1]

theorem engine_drop (c : G.Call) (s : G.Real × Tape G) :
    (realHost X c s).map (fun r => (r.1, (r.2.1, r.2.2.tab))) = (real X).answer c (s.1, s.2.tab) := by
  have e : lawWith ToIdeal.low (engine₀ X c s.1) s.2.tab = lawWith (ro (Hash.law G)) (engine X c s.1) s.2.tab := by
    cases c with
    | draw i =>
      simp only [engine₀, engine]
      split_ifs
      · simp only [lawWith_map, lawWith_call, lawWith_sample]; rfl
      · rfl
    | fix k => simp only [engine₀, engine, lawWith_seq, ToIdeal.low_lift, lawWith_pure, PMF.pure_bind, lawWith_call]; simp [ToIdeal.low]
    | _ => exact ToIdeal.low_lift _ _
  show _ = (lawWith (ro (Hash.law G)) (engine X c s.1) s.2.tab).map _
  rw [← e, ← ToIdeal.tape_low (X := X), realHost, under]
  refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
  rfl

/-- The hidden streams and the links make a uniform table. -/
theorem mean_glue (φ : G.Table → ℝ≥0∞) :
    mean (unif (Omega G)) (fun ω => mean (unif G.Table) fun u => φ (glue (Vault.first ω) u)) = mean (unif G.Table) φ := by
  let e : Omega G × G.Table ≃ Omega G × G.Table :=
    { toFun := fun p => ((fun n => p.2.src n G.plus, fun n => p.2.side n G.plus), glue (Vault.first p.1) p.2)
      invFun := fun p => ((fun n => p.2.src n G.plus, fun n => p.2.side n G.plus), glue (Vault.first p.1) p.2)
      left_inv := fun p => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext n; simp [glue, pick, Vault.first]
        · funext n; simp [glue, pick, Vault.first]
        · simp only [glue, Vault.first]
          congr 1 <;> funext n U <;> by_cases h : U = G.plus <;> simp [pick, h]
      right_inv := fun p => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext n; simp [glue, pick, Vault.first]
        · funext n; simp [glue, pick, Vault.first]
        · simp only [glue, Vault.first]
          congr 1 <;> funext n U <;> by_cases h : U = G.plus <;> simp [pick, h] }
  have h := mean_unif_equiv e fun p => φ p.2
  rw [mean_unif_prod, mean_unif_prod (fun p : Omega G × G.Table => φ p.2)] at h
  simp only [mean_const] at h
  exact h

theorem given_all {β : Type} (p : PMF β) {t : β → Prop} (h : ∀ b, t b) : given p t = p := by
  have : {x | t x} = Set.univ := Set.eq_univ_of_forall h
  have one : p.toOuterMeasure {x | t x} = 1 := by
    rw [this]; exact (PMF.toOuterMeasure_apply_eq_one_iff p _).2 (Set.subset_univ _)
  ext b
  rw [given_apply (by simp [one])]
  rw [one]; simp [h]

theorem toMid (ok : G.Ok) (hX : X.Ok M) {k : ℕ} (hk : 1 ≤ k) (hk' : ∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) {α : Type}
    (A : Prog G.Call (Call.Ans G) α) {n : ℕ} (hn : A.Calls (fun | .join .. | .verdict .. => true | _ => false) n)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean ((real X).law A) g ≤ mean (runMid X M true A) (fun r => if Bad X r.2.2 then 1 else g r.1) +
      n * (1 / Fintype.card G.Mac + 1 / k) := by
  have hn' : A.Calls tests n := hn.of_le fun c => by cases c <;> simp [tests]
  have free (ω : Omega G) (u : G.Table) : Matches X (Sim₀, Vault.first ω, Tape.first) Ghost.first u := fun _ _ _ h => nomatch h
  rw [runMid, mean_bind, ← mean_add_const]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun ω _ => run_le ok hX hk hk' hg A hn' ⟨Inv.first ω, Classical.arbitrary _, free ω _⟩)
  have drop (s : G.Real) : mean (lawWith (realHost X) A (s, Tape.first)) (fun r => g r.1) =
      mean (lawWith (real X).answer A (s, fun _ => none)) fun r => g r.1 := by
    have := lawWith_abs (h := realHost X) (fun s : G.Real × Tape G => (s.1, s.2.tab)) (h' := (real X).answer)
      (fun c s => engine_drop c s) A (s, Tape.first)
    exact (mean_map _ _ (fun r : α × (real X).σ => g r.1)).symm.trans (congrArg (mean · fun r => g r.1) this)
  simp only [post, given_all _ (free _)]
  rw [Env.mean_law]
  refine Eq.trans ?_ (mean_congr _ fun ω _ => mean_congr _ fun u _ => (drop _).symm)
  refine Eq.trans ?_ (mean_glue fun t => mean (lawWith (real X).answer A
    (⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩, fun _ => none))
      fun r => g r.1).symm
  refine (mean_bind _ _ _).trans (mean_congr _ fun t _ => ?_)
  exact (mean_map _ _ _).trans (mean_pure _ _)

end SeedEngine.Proof.Game
