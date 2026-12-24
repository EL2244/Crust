import ExactSeeds.SlotBatch.Proof.Joined.Plan
import ExactSeeds.SlotRuns.Proof.TopReduces
import Common.Tools.Coupled
/-! # The reduction to the game with ideal batches, from its steps -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (Ends front parties Mem)
open SeedEngine.Setting (Call real)
open scoped ENNReal

/-- A program against the parties on slots, with the hidden streams `hid`. -/
def shared {Γ : Profile} (G : Engine Γ) (ρ : Rule) (W : World) (C : Finset G.H) (cap : ℕ) {α : Type} (a : Rho × Mat) (s : Pair)
    (hid : G.Streams) (B : G.Caller ρ W α) : W.Prog (Engine.Ends α) :=
  let up (y : W.Q) := call (R := Two W.R (Engine.Hash.Ans (G := G))) (Sum.inl y)
  let hash (x : Bytes) := (W.hash x).via up
  aside G.uniform ((fun y => (y.1, y.2.2.signed, y.2.2.given)) <$>
    B.serve (front up (fun z => call (R := Two W.R Engine.Hash.Ans) (Sum.inr z)) hash (a, image a.2 s)
      (parties ρ C cap hash a s hid)) (Mem.start G ρ, Protocol.State.start (Held.empty ρ)))

/-- Until a mark is set or too many attempts went on, both games give one result, and what the ideal game counts as signed or given
is so in the game on the engine. -/
def Couples : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (C : Finset G.H) (cap k : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (α : Type)
    (B : (J a.2).Caller α), (J a.2).Fits a.2 C k → G.Fits C k →
  Coupled (fun r r' => (r.2.2.clash ∨ r.2.2.missed ∨ cap < r.1.2.attempts C) ∨
      (r.1.1 = r'.1 ∧ (∀ m ∈ r'.2.1, r.1.2.Signed C m) ∧ ∀ y ∈ r'.2.2, r.1.2.Given H C a s y.1 y.2)) 1 0
    (ran (J a.2) (h a.2) (plays H C a s (moved C hid) B))
    ((World.plain H expandA).env.law
      (shared G (rule J h) (.plain H expandA) C cap a s hid (through J h (.plain H expandA) a.2 B)))

theorem mean_watched {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {α : Type} (E : Prog J.E.Call (Call.Ans J.E) α)
    (φ : α → ℝ≥0∞) : mean ((watched J h).law E) φ = mean (ran J h E) fun r => φ r.1 :=
  (Env.mean_law _ E φ).trans (mean_pure _ _)

theorem term_nonneg {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (n : Counts) (k : ℕ) : 0 ≤ J.term n k := by
  unfold term SeedEngine.Setting.bound SeedEngine.Setting.Profile.perCall SeedEngine.Setting.perLink
  positivity

section Key
variable (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel) (h₇ : Couples)
include h₁ h₂ h₃ h₄ h₅ h₆ h₇
/-- The step for one seed and key, for a test `F` of the game on the engine and a test `F'` of the ideal game that dominates it. -/
theorem key_le {H : Bytes → Out} {expandA : Rho → Mat} {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G}
    (h : ∀ A, (J A).D.Sound) {C : Finset G.H} (cap : ℕ) {k : ℕ} (a : Rho × Mat) (s : Pair) {α : Type} {B : (J a.2).Caller α}
    {n : Counts} (f : (J a.2).Fits a.2 C k) (g : G.Fits C k) (keeps : Keeps B n) {F : α × (J a.2).State → ℝ≥0∞}
    {F' : Engine.Ends α → ℝ≥0∞} (one : ∀ r, F r ≤ 1) (lost : ∀ r, cap < r.2.attempts C → F r = 0)
    (dom : ∀ r r', r.1 = r'.1 → (∀ m ∈ r'.2.1, r.2.Signed C m) → (∀ y ∈ r'.2.2, r.2.Given H C a s y.1 y.2) → F r ≤ F' r') :
    mean ((real (J a.2).X).law (play H C a s B)) F ≤
      mean ((World.plain H expandA).env.law (G.onShares (rule J h) _ C cap a s (through J h _ a.2 B))) F' +
        .ofReal ((J a.2).term n k) := by
  have pc (t) := h₅ H Γ G (J a.2) C a s t α B n keeps
  have d := h₁ Γ G (J a.2) (h _) a.2 C k f _ (play H C a s B) n.batch
    ⟨fun b => (pc _).1, fun b => (pc _).2.1, fun b => (pc _).2.2.1, fun b => (pc _).2.2.2.1, fun b => (pc _).2.2.2.2⟩
  have b0 := (statDist_nonneg _ _).trans d
  refine ((mean_le_add_excess _ _ one).trans (add_le_add le_rfl (excess_le_ofReal d))).trans ?_
  have e₁ : mean ((watched (J a.2) (h _)).law (play H C a s B)) F =
      mean (unif G.Streams) fun hid => mean (ran (J a.2) (h _) (plays H C a s (moved C hid) B)) fun r => F r.1 := by
    rw [← h₆ H Γ G (J a.2) (h _) C a s α B fun r => F r.1]
    refine (congrArg (mean · F) (Env.law_sample_seq _ _ _)).trans ((mean_bind _ _ _).trans ?_)
    exact congrArg _ (funext fun hid => mean_watched _ _)
  have e₂ : mean ((World.plain H expandA).env.law (G.onShares (rule J h) _ C cap a s (through J h _ a.2 B))) F' =
      mean (unif G.Streams) fun hid => mean ((World.plain H expandA).env.law
        (shared G (rule J h) _ C cap a s hid (through J h _ a.2 B))) F' :=
    (congrArg (mean · F') (Env.law_sample_seq _ _ _)).trans (mean_bind _ _ _)
  rw [e₁, e₂, term, add_assoc, ENNReal.ofReal_add b0 (by positivity), add_comm (ENNReal.ofReal _), ← add_assoc,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ le_rfl
  rw [← mean_add_const]
  refine mean_mono _ fun hid _ => ?_
  have c := h₇ H expandA Γ G J h C cap k a s hid α B f g (fun r => if r.2.2.clash ∨ r.2.2.missed then 0 else F r.1) F'
    (fun r => by split; exacts [zero_le_one, one _]) (fun r r' rel => by
      split
      · exact zero_le
      · rename_i no
        rcases rel with (x | x | x) | x
        exacts [absurd (.inl x) no, absurd (.inr x) no, (lost _ x).trans_le zero_le, dom _ _ x.1 x.2.1 x.2.2])
  rw [one_mul, add_zero] at c
  refine (mean_le_add_bad (ran (J a.2) (h _) (plays H C a s (moved C hid) B)) (B := fun r => r.2.2.clash ∨ r.2.2.missed)
    (fun r => one r.1) fun r _ no => (if_neg no).ge).trans (add_le_add c ?_)
  have miss := mean_ind_mono (E := fun r => r.2.2.clash ∨ r.2.2.missed) (ran (J a.2) (h _) (plays H C a s (moved C hid) B))
    fun r hr x => x.elim .inl (h₄ Γ G (J a.2) (h _) a.2 C k f (SlotRuns.Proof.card_le g) _ _ r hr)
  exact miss.trans ((mean_ind_or_le _ _ _).trans (add_le_add (h₂ Γ G _ _ _ _ n (pc _)) (h₃ Γ G _ _ _ _ n.batch (pc _))))

theorem reduces_of_couples : Reduces := by
  intro H E Γ G J h C cap k strong B n ε fits W
  choose ok eq using fun pk m σ => show ∃ P : Prop, accepts (World.plain H E).hash 55 pk m σ = pure P from ⟨_, rfl⟩
  have e (k : Rho × Mat → W.Prog Prop) : W.matrix >>= k = sample (unif Rho) >>= fun rho => k (rho, E rho) := rfl
  have step (a : Rho × Mat) (s : Pair) := key_le h₁ h₂ h₃ h₄ h₅ h₆ h₇ (expandA := E) h cap a s (fits.batches a.2) fits.runs
    (fits.keeps (a, image a.2 s))
    (F := fun r => ind (ok (.of a (image a.2 s)) r.1.1 r.1.2 ∧ r.2.attempts C ≤ cap ∧
      if strong then ¬ r.2.Given H C a s r.1.1 r.1.2 else ¬ r.2.Signed C r.1.1))
    (F' := fun r => ind (ok (.of a (image a.2 s)) r.1.1 r.1.2 ∧ if strong then r.1 ∉ r.2.2 else r.1.1 ∉ r.2.1))
    (fun _ => ind_le_one _) (fun r x => ind_neg fun y => x.not_ge y.2.1) fun r r' same signed given => ind_mono fun y =>
      ⟨same ▸ y.1, by
        have := y.2.2
        rw [← same]
        cases strong
        exacts [fun m => this (signed _ m), fun m => this (given _ m)]⟩
  have t0 : 0 ≤ ε := (term_nonneg _ n k).trans (fits.term 0)
  have := Env.pr_le_of_law W.env W.env zero_le_one t0 (p := game J H E C cap strong B)
    (p' := G.game (rule J h) W C cap strong (toShares J h W B)) (by
      simp only [game, Engine.game, toShares, W, e, eq, map_pure, bind_pure_comp, Env.law_sample_seq, Env.law_map, Env.law_sample,
        ← mean_ind_true, mean_bind, mean_map, ENNReal.ofReal_one, one_mul]
      rw [← mean_add_const]
      refine mean_mono _ fun rho _ => ?_
      rw [← mean_add_const]
      refine mean_mono _ fun s _ => ?_
      exact (step (rho, E rho) s).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (fits.term _))))
  rwa [one_mul] at this
end Key
end ExactSeeds.SlotBatch.Joined.Proof
