import ExactSeeds.Robust.Proof.Join.Plan
import Common.Tools.Coupled
import Common.Tools.StatDist
import Common.Tools.Law
/-! # The reduction to the game with ideal batches, from its steps -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Top
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Engine (Ends front parties Mem)
open scoped ENNReal

/-- A program against the parties on points, with the hidden streams `hid`. -/
def shared {Γ : Profile} (G : Engine Γ) (ρ : Rule) (W : World) (cap : ℕ) {α : Type} (a : Rho × Mat) (s : Pair)
    (hid : G.Streams) (B : G.Caller ρ W α) : W.Prog (Ends ρ α) :=
  let up (y : W.Q) := call (R := Two W.R (Engine.Hash.Ans (G := G))) (Sum.inl y)
  let oracle (z : G.Hash) := call (R := Two W.R Engine.Hash.Ans) (Sum.inr z)
  let hash (x : Bytes) := (W.hash x).via up
  aside G.uniform ((fun y => (y.1, y.2.2.1.signed, y.2.2.1.given, y.2.2.1.values)) <$>
    B.serve (front up oracle hash (a, image a.2 s) (parties ρ cap oracle hash a s hid))
      (Mem.start G ρ, Robust.State.start (Held.empty ρ), .start _))

/-- Until a mark is set or too many attempts went on, both games give one result, and what the ideal game counts as signed or given is so in
the game on the engine. -/
def Couples : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (α : Type)
    (B : (J a.2).Caller α), (J a.2).Fits a.2 → G.Fits →
  Coupled (fun r r' => (r.2.2.clash ∨ r.2.2.missed ∨ cap < r.1.2.attempts) ∨
      (r.1.1 = r'.1 ∧ (∀ m ∈ r'.2.1, r.1.2.Signed m) ∧ ∀ y ∈ r'.2.2.1, r.1.2.Given H a s y.1 y.2)) 1 0
    (ran (J a.2) (h a.2) (plays H a s (moved hid) B))
    ((World.plain H expandA).env.law
      (shared G (rule J h) (.plain H expandA) cap a s hid (through J h (.plain H expandA) (a, image a.2 s) B)))
/-- Until a mark is set, no party is ready on two batches with one last digest. -/
def Single : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (a : Rho × Mat)
    (s : Pair) (hid : G.Streams) (α : Type) (B : (J a.2).Caller α), (J a.2).Fits a.2 → G.Fits →
  ∀ r ∈ (ran (J a.2) (h a.2) (plays H a s (moved hid) B)).support, ¬ (r.2.2.clash ∨ r.2.2.missed) → ¬ Twice r.1.2

theorem mean_watched {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {α : Type}
    (E : Prog J.extra.Call (Extra.Call.Ans J.extra) α) (φ : α → ℝ≥0∞) : mean ((watched J h).law E) φ = mean (ran J h E) fun r => φ r.1 :=
  (Env.mean_law _ E φ).trans (mean_pure _ _)

theorem bound_nonneg {G : SeedEngine.Setting} [G.Chosen] (E : Extra G) (X : G.Profile) (n : Extra.Counts) (link : ℕ) : 0 ≤ E.bound X n link := by
  unfold Extra.bound SeedEngine.Setting.bound SeedEngine.Setting.Profile.perCall SeedEngine.Setting.perLink
  positivity
theorem term_nonneg {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (n : Counts) : 0 ≤ J.term n := by
  have := bound_nonneg J.extra J.X n.batch 1
  unfold term
  positivity

/-- Each value in the support of the left side of a coupling with no error has a partner. -/
theorem partner {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') {a : α} (ha : a ∈ p.support) :
    ∃ b, Rel a b := by
  by_contra no
  have := c (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x b r => (ind_neg fun e : x = a => no ⟨b, e ▸ r⟩).le
  rw [mean_ind_eq, mean_const, mul_zero, add_zero] at this
  exact ha (le_zero_iff.1 this)

/-- The term for equal digests of summaries, and the three terms of the batches. -/
def asked {Γ : Profile} (G : Engine Γ) (n : Counts) : ℝ := ((n.summaries + n.accounts + n.answers : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg
def later {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (n : Counts) : ℝ :=
  let e := n.batch.engine J.E
  3 * ((J.offers n + e.steps + e.salts : ℕ) : ℝ) ^ 2 / Fintype.card J.E.Dg + ((e.hashes + e.steps : ℕ) : ℝ) / Fintype.card J.E.K.Λ +
    J.extra.bound J.X n.batch 1
theorem term_eq {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (n : Counts) : J.term n = later J n + asked G n := by
  unfold term later asked
  ring
theorem later_nonneg {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (n : Counts) : 0 ≤ later J n := by
  have := bound_nonneg J.extra J.X n.batch 1
  unfold later
  positivity
theorem asked_nonneg {Γ : Profile} (G : Engine Γ) (n : Counts) : 0 ≤ asked G n := by
  unfold asked
  positivity

section Key
variable (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel) (h₇ : Couples)
include h₁ h₂ h₃ h₄ h₅ h₆ h₇
/-- The step for one seed and key, once accounts are simulated. The test `F'` of the ideal game dominates `F`, and `F` dominates `F₁` until a mark
is set. -/
theorem quiet_le {H : Bytes → Out} {expandA : Rho → Mat} {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G}
    (h : ∀ A, (J A).D.Sound) (cap : ℕ) (a : Rho × Mat) (s : Pair) {α : Type} {B : (J a.2).Caller α}
    {n : Counts} (f : (J a.2).Fits a.2) (g : G.Fits) (keeps : Keeps B n) {F F₁ : α × (J a.2).State → ℝ≥0∞}
    {F' : Ends (rule J h) α → ℝ≥0∞} (one : ∀ r, F r ≤ 1) (one₁ : ∀ r, F₁ r ≤ 1) (lost : ∀ r, cap < r.2.attempts → F r = 0)
    (near : ∀ hid, ∀ r ∈ (ran (J a.2) (h a.2) (plays H a s (moved hid) B)).support, ¬ (r.2.2.clash ∨ r.2.2.missed) → F₁ r.1 ≤ F r.1)
    (dom : ∀ r r', r.1 = r'.1 → (∀ m ∈ r'.2.1, r.2.Signed m) → (∀ y ∈ r'.2.2.1, r.2.Given H a s y.1 y.2) → F r ≤ F' r') :
    mean (unif G.Streams) (fun hid => mean ((J a.2).extra.real (J a.2).X (plays H a s (reads hid) B)) F₁) ≤
      mean ((World.plain H expandA).env.law (G.onPoints (rule J h) _ cap a s (through J h _ (a, image a.2 s) B))) F' +
        .ofReal (later (J a.2) n) := by
  have pc (t) := h₅ H Γ G (J a.2) a s t α B n keeps
  have b0 := bound_nonneg (J a.2).extra (J a.2).X n.batch 1
  have e₀ : mean (unif G.Streams) (fun hid => mean ((J a.2).extra.real (J a.2).X (plays H a s (reads hid) B)) F₁) ≤
      mean (unif G.Streams) (fun hid => mean (ran (J a.2) (h _) (plays H a s (reads hid) B)) fun r => F₁ r.1) +
        .ofReal ((J a.2).extra.bound (J a.2).X n.batch 1) := by
    rw [← mean_add_const]
    refine mean_mono _ fun hid _ => (mean_le_add_excess _ _ one₁).trans (add_le_add (mean_watched _ _).le ?_)
    exact excess_le_ofReal (h₁ Γ G (J a.2) (h _) a.2 f _ _ n.batch (pc _))
  have e₂ : mean ((World.plain H expandA).env.law (G.onPoints (rule J h) _ cap a s (through J h _ (a, image a.2 s) B))) F' =
      mean (unif G.Streams) fun hid => mean ((World.plain H expandA).env.law
        (shared G (rule J h) _ cap a s hid (through J h _ (a, image a.2 s) B))) F' :=
    (congrArg (mean · F') (Env.law_sample_seq _ _ _)).trans (mean_bind _ _ _)
  refine e₀.trans ?_
  rw [h₆ H Γ G (J a.2) (h _) a s α B fun r => F₁ r.1, e₂, later, ENNReal.ofReal_add (by positivity) b0, ← add_assoc,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ le_rfl
  rw [← mean_add_const]
  refine mean_mono _ fun hid _ => ?_
  have c := h₇ H expandA Γ G J h cap a s hid α B f g (fun r => if r.2.2.clash ∨ r.2.2.missed then 0 else F r.1) F'
    (fun r => by split; exacts [zero_le_one, one _]) (fun r r' rel => by
      split
      · exact zero_le
      · rename_i no
        rcases rel with (x | x | x) | x
        exacts [absurd (.inl x) no, absurd (.inr x) no, (lost _ x).trans_le zero_le, dom _ _ x.1 x.2.1 x.2.2])
  rw [one_mul, add_zero] at c
  refine (mean_le_add_bad (ran (J a.2) (h _) (plays H a s (moved hid) B)) (B := fun r => r.2.2.clash ∨ r.2.2.missed)
    (fun r => one₁ r.1) fun r hr no => (near hid r hr no).trans (if_neg no).ge).trans (add_le_add c ?_)
  have miss := mean_ind_mono (E := fun r => r.2.2.clash ∨ r.2.2.missed) (ran (J a.2) (h _) (plays H a s (moved hid) B))
    fun r hr x => x.elim .inl (h₄ Γ G (J a.2) (h _) a.2 f g _ _ r hr)
  exact miss.trans ((mean_ind_or_le _ _ _).trans (add_le_add (h₂ Γ G _ _ _ _ n (pc _)) (h₃ Γ G _ _ _ _ n.batch (pc _))))

/-- The tests of a forgery in both games. -/
theorem forged_le {H : Bytes → Out} {E : Rho → Mat} {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} (h : ∀ A, (J A).D.Sound) (cap : ℕ)
    (strong : Bool) {B : Forger J} {n : Counts} {ε ε' : ℝ} (fits : Fits J B n ε ε') (a : Rho × Mat) (s : Pair) (ok : Bytes → Sig → Prop)
    {F₁ : (Bytes × Sig) × (J a.2).State → ℝ≥0∞} (one₁ : ∀ r, F₁ r ≤ 1)
    (near : ∀ hid, ∀ r ∈ (ran (J a.2) (h a.2) (plays H a s (moved hid) (B (a, image a.2 s)))).support, ¬ (r.2.2.clash ∨ r.2.2.missed) →
      F₁ r.1 ≤ ind (ok r.1.1.1 r.1.1.2 ∧ r.1.2.attempts ≤ cap ∧
        if strong then ¬ r.1.2.Given H a s r.1.1.1 r.1.1.2 else ¬ r.1.2.Signed r.1.1.1)) :
    mean (unif G.Streams) (fun hid => mean ((J a.2).extra.real (J a.2).X (plays H a s (reads hid) (B (a, image a.2 s)))) F₁) ≤
      mean ((World.plain H E).env.law (G.onPoints (rule J h) _ cap a s (through J h _ (a, image a.2 s) (B (a, image a.2 s)))))
        (fun r => ind (ok r.1.1 r.1.2 ∧ if strong then r.1 ∉ r.2.2.1 else r.1.1 ∉ r.2.1)) + .ofReal (later (J a.2) n) :=
  quiet_le h₁ h₂ h₃ h₄ h₅ h₆ h₇ h cap a s (fits.batches a.2) fits.runs (fits.keeps (a, image a.2 s))
    (F := fun r => ind (ok r.1.1 r.1.2 ∧ r.2.attempts ≤ cap ∧ if strong then ¬ r.2.Given H a s r.1.1 r.1.2 else ¬ r.2.Signed r.1.1))
    (fun _ => ind_le_one _) one₁ (fun r x => ind_neg fun y => x.not_ge y.2.1) near fun r r' same signed given => ind_mono fun y =>
      ⟨same ▸ y.1, by
        have := y.2.2
        rw [← same]
        cases strong
        exacts [fun m => this (signed _ m), fun m => this (given _ m)]⟩

theorem quietReduces_of_couples : QuietReduces := by
  intro H E Γ G J h cap strong B n ε ε' fits W
  choose ok eq using fun pk m σ => show ∃ P : Prop, accepts (World.plain H E).hash 55 pk m σ = pure P from ⟨_, rfl⟩
  have e (k : Rho × Mat → W.Prog Prop) : W.matrix >>= k = sample (unif Rho) >>= fun rho => k (rho, E rho) := rfl
  have t0 : 0 ≤ ε := (term_nonneg _ n).trans (fits.term 0).1
  have := Env.pr_le_of_law W.env W.env zero_le_one t0 (p := quietGame J H E cap strong B)
    (p' := G.game (rule J h) W cap strong (toPoints J h W B)) (by
      simp only [quietGame, Engine.game, toPoints, W, e, eq, map_pure, bind_pure_comp, Env.law_sample_seq, Env.law_map, Env.law_sample,
        ← mean_ind_true, mean_bind, mean_map, ENNReal.ofReal_one, one_mul]
      rw [← mean_add_const]
      refine mean_mono _ fun rho _ => ?_
      rw [← mean_add_const]
      refine mean_mono _ fun s _ => ?_
      refine (forged_le h₁ h₂ h₃ h₄ h₅ h₆ h₇ (E := E) h cap strong fits (rho, E rho) s (ok (.of (rho, E rho) (image (E rho) s)))
        (fun _ => ind_le_one _) fun _ _ _ _ => le_rfl).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_trans ?_ (fits.term (E rho)).1)))
      rw [term_eq]
      exact le_add_of_nonneg_right (asked_nonneg G n))
  rwa [one_mul] at this

theorem reduces_of_couples (h₀ : HopAccounts) (h₈ : Single) : Reduces := by
  intro H E Γ G J h cap strong B n ε ε' fits W
  choose ok eq using fun pk m σ => show ∃ P : Prop, accepts (World.plain H E).hash 55 pk m σ = pure P from ⟨_, rfl⟩
  have e (k : Rho × Mat → W.Prog Prop) : W.matrix >>= k = sample (unif Rho) >>= fun rho => k (rho, E rho) := rfl
  have t0 : 0 ≤ ε := (term_nonneg _ n).trans (fits.term 0).1
  have := Env.pr_le_of_law W.env W.env zero_le_one t0 (p := game J H E cap strong B)
    (p' := G.game (rule J h) W cap strong (toPoints J h W B)) (by
      simp only [game, Engine.game, toPoints, W, e, eq, map_pure, bind_pure_comp, Env.law_sample_seq, Env.law_map, Env.law_sample,
        ← mean_ind_true, mean_bind, mean_map, ENNReal.ofReal_one, one_mul]
      rw [← mean_add_const]
      refine mean_mono _ fun rho _ => ?_
      rw [← mean_add_const]
      refine mean_mono _ fun s _ => ?_
      refine (h₀ H Γ G _ (rho, E rho) s _ _ n (fun r => ind (ok (.of (rho, E rho) (image (E rho) s)) r.1.1 r.1.2 ∧ r.2.attempts ≤ cap ∧
        if strong then ¬ r.2.Given H (rho, E rho) s r.1.1 r.1.2 else ¬ r.2.Signed r.1.1)) (fits.batches _) fits.runs
        (fits.keeps (_, image (E rho) s)) (fun _ => ind_le_one _) fun _ _ _ => rfl).trans ?_
      refine (add_le_add (forged_le h₁ h₂ h₃ h₄ h₅ h₆ h₇ (E := E) h cap strong fits (rho, E rho) s (ok (.of (rho, E rho) (image (E rho) s)))
        (fun _ => by split; exacts [le_rfl, ind_le_one _]) fun hid r hr no =>
          (if_neg (h₈ H Γ G J h _ s hid _ _ (fits.batches _) fits.runs r hr no)).le) le_rfl).trans ?_
      rw [add_assoc]
      refine add_le_add le_rfl ((ENNReal.ofReal_add (later_nonneg _ n) (asked_nonneg G n)).ge.trans (ENNReal.ofReal_le_ofReal ?_))
      exact (term_eq _ n).ge.trans (fits.term _).1)
  rwa [one_mul] at this
end Key
end ExactSeeds.Robust.Join.Proof.Top
