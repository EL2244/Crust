import SeedEngine.Specified.Proof.JoinNamed
import SeedEngine.Setup.Witness.Gate
/-! # The claim on the ideal step for other code between the levels and other premises -/
noncomputable section
namespace SeedEngine.Specified.Witness.Joining
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (Has hiddenKeys)
open Setup.Setting (Serves Gate Look Draw idealWith hiddenSets naming)
open Setup.Proof Setup.Proof.Stored
open Setup.Proof.Feed (run_along ByName readM value bothNamed mix admitted beside Reader)
open Setup.Witness.Serving (Direct direct passes tellAll)
open Setup.Witness.Gating (low_direct)
open Proof.Join
open Keyed (answering mixed prf)
open scoped ENNReal

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn) {B α : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets)

variable (S P B RB) in
/-- Code between the levels. -/
abbrev Code := (c : (B ⊕ P.Look) ⊕ Top S P) → Gate E P → Between S P B RB (Two (Two RB Look.Ans) Top.Ans c × Gate E P)

/-- The environment behind such code. -/
def gatedWith (V : Code S P B RB) (A : Joint S P B RB α) : Between S P B RB α := Prod.fst <$> A.serve V ⟨none, fun _ => none, fun _ => False⟩
/-- It runs with the honest parties on stored keys. -/
def aboveOf (b : Between S P B RB α) : Prog (B ⊕ P.Look) (Two RB Look.Ans) α :=
  aside Y.law (Prod.fst <$> b.serve (onRuns T X I F) (.first (Classical.arbitrary _)))
/-- It names keys to the engine. -/
def beneathOf (b : Between S P B RB α) : S.Holder α :=
  sample Z.first >>= fun z => aside (Draw.law P) (Prod.fst <$> b.serve (onNames T F opens Z) (z, blank P))
/-- It runs with answers under hidden keys of sets as calls. -/
def revealedOf (b : Between S P B RB α) : Solving S P α := sample Z.first >>= fun z =>
  aside (Draw.law P) (Prod.fst <$> b.serve (onBoth T X I F opens Z C) ((z, blank P), .first (Classical.arbitrary _)))
/-- The terms of the solvers that run it. -/
def termsOf (b : Between S P B RB Prop) : ℝ := ∑ a ∈ hiddenSets C, prf Y.oracle (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2)
  (Keyed.toKey (fun k z => F z.1 k z.2) (fun z => S.short.keyOf z.2) ∅ (hiddenSets C) a (revealedOf T X I F opens Z C b))

/-- The claim `OnStep` for the code `V` and the premise `fit` on the sets with hidden seeds. -/
def OnStepWith (V : ∀ {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting}, Serves E S.short P →
    ∀ {B : Type} {RB : B → Type}, Code S P B RB) (fit : ∀ E : Setting, Finset E.Sets → Prop) : Prop :=
  ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (M C z), Premises S X M C z → fit E C → ∀ (I : Intake E) (F : P.Dg → S.short.Fn)
  (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (A : Joint S P B RB Prop) (N p m),
  Counted A N p m → |(idealWith opens Z).Pr (aboveOf T X I F (gatedWith (V T) A)) -
      (ideal X I C (Classical.arbitrary _) M (beneathOf T F opens Z (gatedWith (V T) A)) True).toReal| ≤
    price Y X z N p m + |termsOf T X I F opens Z C (gatedWith (V T) A)|

/-- Each set with a hidden seed holds all corrupt holders. -/
def Within (E : Setting) (C : Finset E.Sets) : Prop := ∀ U ∈ C, E.corrupt ⊆ U.1

/-- For the true code and premise it is the claim of the theorem. -/
theorem onStepWith_gate : OnStepWith (fun T => gate T) Within ↔ OnStep := Iff.rfl

/-! ## The three games on fixed tables -/
variable (φ : α → ℝ≥0∞) (b : Between S P B RB α)

theorem mean_aboveOf : mean ((idealWith opens Z).law (aboveOf T X I F b)) φ = mean Z.first fun s => mean (tables (Draw.Ans P)) fun u =>
    mean (lawWith (midL X I opens Z (fun s => value T F (seen u s)) u) b (start Y Z s).2) fun r => φ r.1 := by
  rw [mean_ideal]
  refine mean_congr _ fun s _ => mean_congr _ fun u _ => ?_
  rw [aboveOf, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, onRuns_eq]; rfl

theorem mean_revealedOf (G : ByName S.short P) : mean (Y.oracle.law ((revealedOf T X I F opens Z C b).via (answering G))) φ =
    mean Z.first fun s => mean (tables (Draw.Ans P)) fun u =>
      mean (lawWith (midL X I opens Z (readM T F C G u) u) b (start Y Z s).2) fun r => φ r.1 := by
  rw [Env.mean_law]
  refine (mean_pure ..).trans ?_
  show mean (lawWith (ro Y.law) _ fun _ => none) (fun r : α × Tab Y.Ans => φ r.1) = _
  rw [lawWith_via, revealedOf, mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [law_eq, aside_tables]
  refine mean_congr _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve]
  exact (run_along (I := fun _ => True) (embM Z) (fun c x _ => onBoth_eq T X I F opens Z C u x G c) (fun _ _ _ _ _ => trivial) _
    φ (s := (start Y Z s).2) trivial).symm

/-- The terms are small if the chance of a true result lies between `lo` and `hi` with keys and with random functions. -/
theorem terms_le (b : Between S P B RB Prop) {lo hi : ℝ≥0∞} (fin : hi ≠ ⊤) (h : ∀ D, D = ∅ ∨ D = hiddenSets C →
    mean (bothNamed S.short P) (fun a => mean (Y.oracle.law ((revealedOf T X I F opens Z C b).via (answering (mix F D a)))) ind) ∈
      Set.Icc lo hi) : |termsOf T X I F opens Z C b| ≤ hi.toReal - lo.toReal := by
  have a := Keyed.Proof.eachKey _ _ _ _ _ (fun z : P.Dg × S.short.Label => S.short.Ans z.2) Y.oracle (fun k z => F z.1 k z.2)
    (fun z => S.short.keyOf z.2) ∅ (hiddenSets C) (revealedOf T X I F opens Z C b) (empty_subset _)
  have c : termsOf T X I F opens Z C b = _ := (sum_congr (by ext; simp) fun _ _ => rfl).trans a.symm
  have d (D) (hD : D = ∅ ∨ D = hiddenSets C) : Y.oracle.Pr (mixed (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2)
      (fun z => S.short.keyOf z.2) D (revealedOf T X I F opens Z C b)) ∈ Set.Icc lo.toReal hi.toReal := by
    rw [Env.Pr, ← mean_ind_true, mixed_drawn]
    exact ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top fin (h D hD).2) (h D hD).1, ENNReal.toReal_mono fin (h D hD).2⟩
  have e := d _ (.inl rfl)
  have f := d _ (.inr rfl)
  rw [c, abs_le]
  exact ⟨by linarith [e.1, f.2], by linarith [e.2, f.1]⟩

section Ideal
variable {σ : Type} (h : (a : S.Act) → σ → PMF (a.Ans × σ)) (u : Draws P)
/-- The ideal step beside any host for the engine. -/
def midH := under (fun x t => lawWith h (answering u x) t) (onNames T F opens Z)
theorem midH_low (c s y) : midH T F opens Z h u (.inl c) (s, y) = (Stored.low opens Z u c s).map fun r => (r.1, r.2, y) := by
  simp only [midH, under, onNames, lawWith_map]
  rw [lawWith_via_still (g := u) fun z => Still.ask (h := fun x t => lawWith h (answering u x) t) rfl id]
  simp only [Stored.low, PMF.map_comp]; rfl
theorem midH_act {d : Down S P} {a : S.Act} (f : a.Ans → d.Ans) {s} (e : onNames T F opens Z (.inr d) s = .ask (.inl a) fun r => .ret (f r, s))
    (y) : midH T F opens Z h u (.inr d) (s, y) = (h a y).map fun r => (f r.1, s, r.2) := by
  simp only [midH, under, e, lawWith, answering, lawWith_call, PMF.map_bind, PMF.pure_map]; rfl

variable (F₀ : S.short.Fn) (M : E.Program → E.Matching)
/-- The ideal world of the engine on fixed pages and streams. -/
def hostI (τ : Y.Book) (g : S.long.Streams) :=
  under (under (Setting.func X M).answer (keeps fun z : Y.Other => unif z.Ans)) (simulator X I C F₀ M τ g)

theorem ideal_le (ψ : S.long.Streams → ℝ≥0∞) (k : ∀ τ g u, ∀ s ∈ Z.first.support, ∀ y,
    mean (lawWith (midH T F opens Z (hostI X I C F₀ M τ g) u) b ((s, empty P), y)) (fun r => φ r.1) ≤ ψ g) :
    mean (ideal X I C F₀ M (beneathOf T F opens Z b)) φ ≤ mean (unif S.long.Streams) ψ := by
  rw [ideal, mean_bind]
  refine mean_le _ fun τ _ => (mean_bind ..).trans_le (mean_mono _ fun g _ => ?_)
  rw [Env.mean_law]
  refine mean_le _ fun y _ => ?_
  rw [simulated, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, beneathOf, mean_lawWith_sample_seq]
  refine mean_le _ fun s hs => ?_
  rw [law_eq, aside_tables]
  refine mean_le _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve]
  exact k τ g u s hs _
end Ideal

/-! ## Messages, and then an admission -/

/-- After the messages of a list, party `i` admits the run `m`, and the environment goes on as `k`. -/
def admitting (l : List (Direct P)) (i : E.H) (m : P.Id) (k : Joint S P (Direct P) (fun _ => Unit) α) :
    Joint S P (Direct P) (fun _ => Unit) α :=
  l.foldr (fun c p => .ask (.inl (.inl c)) fun _ => p) (.ask (.inr (.admit i m)) fun _ => k)

/-- The state of the code after this admission. -/
abbrev once (i : E.H) (m : P.Id) (n : P.Dg) : Gate E P := admitted ⟨none, fun _ => none, fun _ => False⟩ i m n

theorem mean_admitting {σ : Type} {h} {V : Code S P (Direct P) fun _ => Unit} (v₁ : ∀ c t, V (.inl (.inl c)) t = gate T (.inl (.inl c)) t)
    (v₂ : ∀ i m t, V (.inr (.admit i m)) t = gate T (.inr (.admit i m)) t) (e : P.Func → σ) (u : Draws P)
    (told : ∀ c s, h (.inl (.inl c)) (e s) = .pure ((), e (Promise.next (direct c) s)))
    (look : ∀ s c, h (.inl (.inr c)) (e s) = .pure (seen u s c, e s)) {l : List (Direct P)} {i m τ n v} (s₀ : P.Func)
    (ke : (l.foldl (fun s c => Promise.next (direct c) s) s₀).kept m = some (⟨T.same i, τ, n⟩, v)) (fit : T.fits τ)
    (k : Joint S P (Direct P) (fun _ => Unit) α) :
    mean (lawWith h (gatedWith V (admitting l i m k)) (e s₀)) (fun r => φ r.1) =
      mean (h (.inr (.fix n)) (e (l.foldl (fun s c => Promise.next (direct c) s) s₀))) fun y =>
        mean (lawWith (under h V) k (once i m n, y.2)) fun r => φ r.1 := by
  rw [gatedWith, mean_lawWith_map, mean_lawWith_serve]
  induction l generalizing s₀ with
  | nil =>
    have a : under h V (.inr (.admit i m)) (⟨none, fun _ => none, fun _ => False⟩, e s₀) =
        (h (.inr (.fix n)) (e s₀)).map fun r => (r.1, once i m n, r.2) := by
      rw [under, v₂, ← under, gate_admit T _ (look s₀)]
      simp only [seen, show s₀.kept m = _ from ke, Option.map_some, Option.elim]
      exact if_pos ⟨rfl, fit, .inr ⟨rfl, id⟩⟩
    simp only [admitting, List.foldr, List.foldl, lawWith, mean_bind, a, mean_map]
  | cons c l ih =>
    have a : under h V (.inl (.inl c)) (⟨none, fun _ => none, fun _ => False⟩, e s₀) =
        .pure ((), ⟨none, fun _ => none, fun _ => False⟩, e (Promise.next (direct c) s₀)) := by
      rw [under, v₁, ← under, gate_message, told, PMF.pure_map]
    simp only [admitting, List.foldr, lawWith, mean_bind, a, mean_pure]
    exact ih _ ke

variable {T} in
/-- The same where parties read from their runs. -/
theorem admitting_left {V : Code S P (Direct P) fun _ => Unit} (v₁ : ∀ c t, V (.inl (.inl c)) t = gate T (.inl (.inl c)) t)
    (v₂ : ∀ i m t, V (.inr (.admit i m)) t = gate T (.inr (.admit i m)) t) (rd : Reader E S.short P) (u : Draws P)
    {l : List (Direct P)} {i m τ n v} (ke : (l.foldl (fun s c => Promise.next (direct c) s) (empty P)).kept m = some (⟨T.same i, τ, n⟩, v))
    (fit : T.fits τ) (k : Joint S P (Direct P) (fun _ => Unit) α) :
    mean (lawWith (midL X I Sum.getLeft? (passes P) rd u) (gatedWith V (admitting l i m k)) (start Y (passes P) ()).2) (fun r => φ r.1) =
      mean (lawWith (under (midL X I Sum.getLeft? (passes P) rd u) V) k (once i m n,
        { Setting.Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ }, fun _ => none, (),
        l.foldl (fun s c => Promise.next (direct c) s) (empty P))) fun r => φ r.1 := by
  refine (mean_admitting T φ v₁ v₂ (fun s => ((.first (Classical.arbitrary _), fun _ => none, (), s) : Below Y (passes P))) u
    (fun c s => (midL_low ..).trans (by rw [low_direct, PMF.pure_map])) (fun s c => lookedL ..) _ ke fit k).trans ?_
  rw [midL_fix, mean_pure]; rfl

variable {T} in
/-- The same in the ideal world. -/
theorem admitting_ideal {σ : Type} (h : (a : S.Act) → σ → PMF (a.Ans × σ)) {V : Code S P (Direct P) fun _ => Unit}
    (v₁ : ∀ c t, V (.inl (.inl c)) t = gate T (.inl (.inl c)) t)
    (v₂ : ∀ i m t, V (.inr (.admit i m)) t = gate T (.inr (.admit i m)) t) (u : Draws P)
    {l : List (Direct P)} {i m τ n v} (ke : (l.foldl (fun s c => Promise.next (direct c) s) (empty P)).kept m = some (⟨T.same i, τ, n⟩, v))
    (fit : T.fits τ) (k : Joint S P (Direct P) (fun _ => Unit) α) {ε : ℝ≥0∞}
    (hk : ∀ s y, mean (lawWith (under (midH T F Sum.getLeft? (passes P) h u) V) k (once i m n, s, y)) (fun r => φ r.1) ≤ ε) (y) :
    mean (lawWith (midH T F Sum.getLeft? (passes P) h u) (gatedWith V (admitting l i m k)) (((), empty P), y)) (fun r => φ r.1) ≤ ε :=
  (mean_admitting T φ v₁ v₂ (fun s => (((), s), y)) u (fun c s => (midH_low ..).trans (by rw [low_direct, PMF.pure_map]))
    (fun s c => (midH_low ..).trans (by rw [low_look, PMF.pure_map])) _ ke fit k).trans_le (mean_le _ fun _ _ => hk _ _)

omit [E.Chosen] in
/-- Messages and an admission count in no class of calls of the engine. -/
theorem counted_admitting {l : List (Direct P)} {i m} {k : Joint S P (Direct P) (fun _ => Unit) α} {N p n} (h : Counted k N p n) :
    Counted (admitting l i m k) N p n := by
  induction l with
  | nil => exact ⟨⟨⟨Nat.zero_le _, fun _ => h.1.1⟩, ⟨Nat.zero_le _, fun _ => h.1.2.1⟩, ⟨Nat.zero_le _, fun _ => h.1.2.2.1⟩,
      ⟨Nat.zero_le _, fun _ => h.1.2.2.2.1⟩, fun _ => h.1.2.2.2.2⟩, ⟨Nat.zero_le _, fun _ => h.2.1⟩, Nat.zero_le _, fun _ => h.2.2⟩
  | cons c l h => exact ⟨⟨⟨Nat.zero_le _, fun _ => h.1.1⟩, ⟨Nat.zero_le _, fun _ => h.1.2.1⟩, ⟨Nat.zero_le _, fun _ => h.1.2.2.1⟩,
      ⟨Nat.zero_le _, fun _ => h.1.2.2.2.1⟩, fun _ => h.1.2.2.2.2⟩, ⟨Nat.zero_le _, fun _ => h.2.1⟩, Nat.zero_le _, fun _ => h.2.2⟩

/-! ## Tools -/

/-- One entry of a uniform table meets a fixed value by chance alone. -/
theorem point_le {L K : Type} {V : L → Type} [Fintype L] [∀ l, Fintype (V l)] [∀ l, Nonempty (V l)] [Fintype K] [Nonempty K] (c : L)
    (f : V c → K) (hf : (unif (V c)).map f = unif K) (κ : K) : mean (tables V) (fun t => ind (f (t c) = κ)) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [tables, mean_update c]
  simp only [update_self, mean_const]
  rw [← mean_map (f := f) (g := fun x => ind (x = κ)), hf, mean_ind_eq, unif_apply]

section Points
variable {K : E.Keying} {A : Type} [Fintype A] [Nonempty A]
omit [E.Chosen]
theorem streams_point (l : K.Label) (f : K.Ans l → A) (hf : (unif (K.Ans l)).map f = unif A) (a : A) :
    mean (unif K.Streams) (fun g => ind (f (g l) = a)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  rw [Feed.unif_tables (V := K.Ans)]; exact point_le l f hf a
theorem named_point (z : P.Dg × K.Label) (f : K.Ans z.2 → A) (hf : (unif (K.Ans z.2)).map f = unif A) (a : A) :
    mean (bothNamed K P) (fun y => ind (f (y.2 z) = a)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  simp only [bothNamed, mean_bind, mean_map, mean_const]; exact point_le (V := fun z : P.Dg × K.Label => K.Ans z.2) z f hf a
theorem key_point (n : E.KeyName) (κ : K.Key) : mean (bothNamed K P) (fun y => ind (y.1 n = κ)) = (Fintype.card K.Key : ℝ≥0∞)⁻¹ := by
  simp only [bothNamed, mean_bind, mean_map, mean_const]; exact point_le (V := fun _ : E.KeyName => K.Key) n id (PMF.map_id _) κ
end Points

theorem beside_leaves {Q L β : Type} {R : Q → Type} {V : L → Type} {ν : (z : Q) → PMF (R z)} {a : (l : L) → V l} {Z : β → Prop}
    {p : Prog (Q ⊕ L) (Two R V) β} (hp : Common.Leaves Z (p.via (answering a))) (t) : ∀ r ∈ (lawWith (beside ν a) p t).support, Z r.1 := by
  induction p generalizing t with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]; exact hp
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) t r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases x with z | l
    · exact ih y.1 (hp _) _ r hb
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ih _ hp _ r hb

end SeedEngine.Specified.Witness.Joining
