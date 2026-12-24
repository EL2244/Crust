import RobustTables.Proof.Luck.Base

/-! # Few attempts that are not clean: the plan

Keys, noise and pads are fixed as functions, and leaves, roots and the weights of (A2) are drawn as they are read. The attempts that are not clean are then
fixed when the roots stand. A potential counts them, with a price for each cheater that is still active. -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {X : Firm p}

/-! ## Cells -/
/-- The cells that are fixed as functions: all but leaves, roots and the weights of (A2). -/
def Firmly : Cell X → Prop | .inr (.inl (.leaf ..)) | .inr (.inl (.root ..)) | .inr (.inl (.blend ..)) => False | _ => True
abbrev ahead (H : Bytes → Out) (ν : Shares → PMF Pair) (g : X.Fixed) : Host X := mixed (cellLaw H ν) Firmly g
/-- A leaf or a root of a cheater. -/
def Mine (C : Finset p.Party) : X.Early → Prop | .leaf _ j .. => j ∈ C | .root _ j _ => j ∈ C | _ => False
def MineCell (C : Finset p.Party) (z : Cell X) : Prop := ∃ e, z = fore e ∧ Mine C e
/-- The batch of a leaf or a root. -/
def home : X.Early → Name | .leaf a .. => X.batch (.attempt a) | .root b .. => b | _ => 0
/-- Weights of (A2) for an attempt of a batch in `D`. -/
def BlendCell (D : Set Name) (z : Cell X) : Prop := ∃ a K s, z = fore (.blend a K s) ∧ X.batch (.attempt a) ∈ D
abbrev Roots (X : Firm p) := Name → (p.Party → Option Dig) × X.Asked
/-- A root that a cheater has sent, or a leaf under a root that it had called, is met by a call that it had not made when the roots stood. -/
def Late (C : Finset p.Party) (R : Roots X) (T : Tabs X) : Prop := ∃ b, ∃ j ∈ C,
  (∃ l r, (R b).1 j = some r ∧ T (fore (.root b j l)) = some r ∧ (R b).2 (.root b j l) = none) ∨
  ∃ l a d salt m, (R b).2 (.root b j l) ≠ none ∧ (a, d) ∈ (X.leaves b j).zip l ∧ T (fore (.leaf a j salt m)) = some d ∧ (R b).2 (.leaf a j salt m) = none
/-- The table holds what the record of calls holds on leaves and roots of cheaters. -/
def Holds (C : Finset p.Party) (A : X.Asked) (T : Tabs X) : Prop := ∀ z v, Mine C z → A z = some v → T (fore z) = some v
/-- What is left of the chance of `Late`, with at most `h'` such cells. -/
def lateCost (C : Finset p.Party) (h' : ℕ) (R : Roots X) (T : Tabs X) : ℝ≥0∞ :=
  if (h' : ℕ∞) < filled (MineCell C) T then 0 else ind (Late C R T) + (h' + 1) / 2 ^ 512 * (h' - (filled (MineCell C) T : ℝ≥0∞))
/-- What is left of the chance that the bytes of (A2) meet an earlier call, with at most `n` such cells. -/
def staleCost (n : ℕ) (D : Set Name) (T : Tabs X) : ℝ≥0∞ := (n - (filled (BlendCell D) T : ℝ≥0∞)) / 2 ^ 256
def Over (C : Finset p.Party) (h' n : ℕ) (T : Tabs X) : Prop := (h' : ℕ∞) < filled (MineCell C) T ∨ (n : ℕ∞) < filled (BlendCell Set.univ) T

/-! ## States -/
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key) (Z : X.Cheats) (g : X.Fixed)
abbrev St := X.Net Z.σ × X.State × Tabs X
variable {Z}
def Foul (σ : St Z) (a : Name) : Prop := ¬ Clean C σ.1 a (g.honest C' key σ.2.1.1 σ.2.1.2.2 a)
def foul (l : List Stock) (σ : St Z) : ℕ := l.countP fun y => decide (Foul C C' key g σ y.attempt)
/-- Each batch that has failed ended with an event on cheaters among its preparers. -/
def Good (X : Firm p) (B : Books p) : Prop := ∀ b e, (b, .inl e) ∈ B.batches → e.all.Nonempty ∧ e.all ⊆ X.crew b ∩ C
def begun (B : Books p) : Set Name := {b | b ∈ B.batches.map (·.1)}
/-- The facts that all orders keep. -/
structure Fit (σ : St Z) : Prop where
  sane : Sane C key σ.2.1
  keyed : σ.2.1.2.1.desk.book.key ≠ none
  asked : Holds C σ.1.asked σ.2.2
  stood : ∀ b, Holds C (σ.1.roots b).2 σ.2.2
/-- The facts between two steps of the coordinator. -/
structure Kept (B : Books p) (σ : St Z) : Prop extends Fit C key σ where
  unnamed : ∀ y, X.batch y ∉ begun B → σ.2.1.1.names (some y) = none
  unchosen : ∀ b ∉ begun B, σ.2.1.1.chosen b = none
  unlocked : ∀ b ∉ begun B, σ.1.roots b = (fun _ => none, fun _ => none)
  known : ∀ z, Mine C z → home z ∉ begun B → σ.2.2 (fore z) ≠ none → σ.1.asked z ≠ none
  given : ∀ y ∈ B.given, X.batch (.attempt y.attempt) ∈ begun B ∧ σ.2.1.1.names (some (.attempt y.attempt)) ≠ none
  count : B.given.length ≤ B.tries ∧ B.tries ≤ Q
/-- What an order may do to a batch: name points, choose `K`, lock roots, or form a leaf or a root. -/
inductive Act | names | chooses | locks | forms
/-- What stays in a step that does each act on the batches `D` alone. -/
structure Beside (D : Act → Name → Prop) (σ σ' : St Z) : Prop where
  later : Later σ.2.1 σ'.2.1
  grown : Grown σ.2.2 σ'.2.2
  heard : ∀ z, σ.1.asked z ≠ none → σ'.1.asked z ≠ none
  names : ∀ y, ¬ D .names (X.batch y) → σ'.2.1.1.names (some y) = σ.2.1.1.names (some y)
  chosen : ∀ b, ¬ D .chooses b → σ'.2.1.1.chosen b = σ.2.1.1.chosen b
  roots : ∀ b, ¬ D .locks b → σ'.1.roots b = σ.1.roots b
  known : ∀ z, Mine C z → ¬ D .forms (home z) → σ'.2.2 (fore z) ≠ none → σ.2.2 (fore z) ≠ none ∨ σ'.1.asked z ≠ none
/-- The acts of an order. -/
def Touches : Bytes ⊕ X.Order → Act → Name → Prop
  | .inr (.make b), .names, b' | .inr (.round _ (.opens b _)), .chooses, b' | .inr (.round _ (.lock b)), .locks, b' => b' = b
  | .inr (.early z), .forms, b' => (z matches .leaf .. | .root ..) ∧ b' = home z
  | _, _, _ => False
/-- All orders of the code meet `ok`. -/
def Only {α : Type} (ok : Bytes ⊕ X.Order → Prop) (c : X.Office α) : Prop := c.Calls (fun x => decide (¬ ok x)) 0
/-- The potential, with the price `c` of an active cheater. -/
def worth (h' n : ℕ) (c : ℝ≥0∞) (B : Books p) (σ : St Z) : ℝ≥0∞ := if Over C h' n σ.2.2 then 0 else
  min Q (Q * lateCost C h' σ.1.roots σ.2.2 + Q * staleCost n (begun B) σ.2.2 +
    if Good C X B ∧ ¬ Late C σ.1.roots σ.2.2 then foul C C' key g B.given σ + c * #(C ∩ B.active) else 0)

/-! ## A batch in three parts -/
/-- Up to the roots. -/
def before (b : Name) : X.Work ((Name → X.R.Slot) × (p.Party → Dig)) := do
  let slot : Name → X.R.Slot ← orders (.make b)
  settle b none
  let roots : p.Party → Dig ← round (X.crew b) (.lock b)
  orders (.notice (X.crew b) (.ready b))
  pure (slot, roots)
abbrev Opened (X : Firm p) := p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed)
/-- From `K` up to the claims of (A1). -/
def between (b : Name) (K : Finset Name) : X.Work (Opened X) := do settle b (some K); round (X.crew b) (.opens b K)
/-- The test of the roots, and the stock. -/
def closing (A : Mat) (b : Name) (K : Finset Name) (roots : p.Party → Dig) (o : Opened X) : X.Work (List Stock) := do
  let again : p.Party → Dig ← does (each p.N fun j => rootOf A b K j (o j))
  raise { named := {j ∈ X.crew b | again j ≠ roots j} }
  ((X.attempts b).filter (· ∉ K)).mapM fun a => do
    let x := X.stocked A a fun j => ((o j).1 a).2
    orders (.notice (X.crew b) (.take a x.w)); pure x
/-- The tests of (A2). -/
def testing (b : Name) (K : Finset Name) (slot : Name → X.R.Slot) (o : Opened X) (s : Salt) : X.Work Unit := do
  let y : p.Party → Name → X.Sums ← round (X.crew b) (.sums K s)
  K.toList.forM fun a => examine (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)
/-- The roots of the batch stand, and its attempts are named. -/
structure Locked (b : Name) (slot : Name → X.R.Slot) (roots : p.Party → Dig) (σ : St Z) : Prop extends Fit C key σ where
  named : ∀ a ∈ X.attempts b, ∃ m, σ.2.1.1.names (some (.attempt a)) = some m ∧ slot a = m.slot
  sent : ∀ j ∈ X.crew b, (σ.1.roots b).1 j = some (roots j)
/-- The claims of all members are the true values. -/
def Agrees (a : Name) (c t : p.Party → X.Claimed) : Prop := ∀ j ∈ members a,
  (c j).η = (t j).η ∧ (∀ l ∈ (members a).erase j, (c j).keys l = (t j).keys l) ∧ (c j).shares = (t j).shares ∧ (c j).μ = (t j).μ
/-- The claims have the sums of the true values under the weights. Here `k` holds the true keys. -/
def Passes (a : Name) (c t : p.Party → X.Claimed) (k : X.Keys) (w : X.Blend) : Prop :=
  (∀ j ∈ members a, (∀ n, ∑ i, w.1 n i * (c j).shares.1 i = ∑ i, w.1 n i * (t j).shares.1 i) ∧
    (∀ n, ∑ i, w.2.1 n i * (c j).shares.2 i = ∑ i, w.2.1 n i * (t j).shares.2 i) ∧
    ∑ i, w.2.2.1 i * X.emb ((c j).μ i) = ∑ i, w.2.2.1 i * X.emb ((t j).μ i)) ∧
  ((∀ j ∈ members a, (c j).η = k (.inl j) ∧ ∀ l ∈ (members a).erase j, (c j).keys l = k (.inr s(j, l))) ∨
    ((∀ j ∈ members a, ∀ l ∈ (members a).erase j, (c j).keys l = (c l).keys j) ∧
      ∑ o ∈ owners a, w.2.2.2 o * k o = ∑ o ∈ owners a, w.2.2.2 o * Sum.elim (fun j => (c j).η) (fun e => (c e.out.1).keys e.out.2) o))

/-! ## The steps -/
/-- A claim for all profiles, sets, keys, cheaters and functions. -/
def Each (P : (p : Profile) → (X : Firm p) → (C C' : Finset p.Party) → (Q : ℕ) → ℝ → Key → (Z : X.Cheats) → X.Fixed →
    ((x : Bytes ⊕ X.Order) → St Z → PMF (Two (fun _ => Out) Order.Reply x × St Z)) → Prop) : Prop :=
  ∀ p X C C' Q ε key Z g H ν, X.Fine C C' ε → P p X C C' Q ε key Z g (onOrder C C' Q key Z (ahead H ν g))
/-- Each order keeps the facts, and works on the batches that it touches alone. -/
def Frames : Prop := Each fun _ _ C _ _ _ key _ _ net => ∀ x σ, Fit C key σ → ∀ r ∈ (net x σ).support, Fit C key r.2 ∧ Beside C (Touches x) σ r.2 ∧
  (∀ S b K, x = .inr (.round S (.opens b K)) → r.2.2.1.1.chosen b = σ.2.1.1.chosen b ∨ r.2.2.1.1.chosen b = some K) ∧
  ∀ S b, x = .inr (.round S (.lock b)) → (r.2.1.roots b).2 = r.2.1.asked
/-- The first order gives the key and the facts. -/
def Start : Prop := Each fun _ _ C _ Q _ key Z _ net => ∀ r ∈ (net (.inr .key) ({ own := Z.start }, ({}, {}, {}), fun _ => none)).support,
  ∀ k : Public, r.1 = some k → k = key.pub ∧ Kept C Q key {} r.2
/-- The claim `Frames` for code. -/
def FramesRun : Prop := Each fun _ X C _ _ _ key _ _ net => ∀ (α : Type) (c : X.Office α) (D : Act → Name → Prop) σ, Only (fun x => ∀ a b, Touches x a b → D a b) c → Fit C key σ →
  ∀ r ∈ (lawWith net c σ).support, Fit C key r.2 ∧ Beside C D σ r.2
/-- A list touches no batch, a batch touches no other one, and each part of a batch has its own acts. -/
def Apart : Prop := ∀ (p : Profile) (X : Firm p) (ε : ℝ), X.Ok ε → (∀ k e l plan, Only (fun x => ∀ a b, Touches x a b → False) (serve (X := X) k e l plan)) ∧
  ∀ b K, (∀ A size, Only (fun x => ∀ a b', Touches x a b' → b' = b) (prepare (X := X) A b size).run) ∧
    Only (fun x => ∀ a b', Touches x a b' → (a = .names ∨ a = .locks) ∧ b' = b) (before (X := X) b).run ∧
    Only (fun x => ∀ a b', Touches x a b' → a = .chooses ∧ b' = b) (between (X := X) b K).run ∧
    (∀ slot o s, Only (fun x => ∀ a b', Touches x a b' → False) (testing (X := X) b K slot o s).run) ∧
    ∀ A roots o, Only (fun x => ∀ a b', Touches x a b' → a = .forms ∧ b' = b) (closing (X := X) A b K roots o).run
def Split : Prop := ∀ (p : Profile) (X : Firm p) (A : Mat) (b : Name) (size : ℕ), prepare (X := X) A b size = do
  let r ← before b
  let K ← does (sample (subsets (X.attempts b).toFinset size))
  let o ← between b K
  let s ← does (sample (unif Salt))
  testing b K r.1 o s
  closing A b K r.2 o
def Before : Prop := Each fun _ _ C _ Q _ key _ _ net => ∀ B b σ, Kept C Q key B σ → b ∉ begun B → ∀ r ∈ (lawWith net (before b).run σ).support,
  ∀ x, r.1 = .ok x → Locked C key b x.1 x.2 r.2 ∧ r.2.2.1.1.chosen b = none
def Between : Prop := Each fun _ _ C _ _ _ key _ _ net => ∀ b K slot roots σ, Locked C key b slot roots σ → σ.2.1.1.chosen b = none →
  ∀ r ∈ (lawWith net (between b K).run σ).support, Locked C key b slot roots r.2 ∧ Later σ.2.1 r.2.2.1 ∧ Grown σ.2.2 r.2.2.2 ∧ r.2.1.roots = σ.1.roots ∧
    ∀ K' ∈ r.2.2.1.1.chosen b, K' = K
/-- If the tests of (A2) end with no event, the claims pass the weights. -/
def Testing : Prop := Each fun _ X C C' _ _ key _ g net => ∀ b K slot roots o s σ a w, Locked C key b slot roots σ → (∀ K' ∈ σ.2.1.1.chosen b, K' = K) →
  a ∈ K → a ∈ X.attempts b → σ.2.2 (fore (.blend a K s)) = some w → ∀ r ∈ (lawWith net (testing b K slot o s).run σ).support, r.1 = .ok () →
    Passes a (fun j => ((o j).2 a).2) (g.truth C' σ.2.1.1 σ.2.1.2.2 a) (g.keys a) w
/-- If the roots are formed again on true claims, the attempt is clean, or a call came late. -/
def Closing : Prop := Each fun _ X C C' _ _ key _ g net => ∀ b K slot roots o σ, Locked C key b slot roots σ →
  ∀ r ∈ (lawWith net (closing key.1.2 b K roots o).run σ).support, ∀ x, r.1 = .ok x → x.map (·.attempt) = (X.attempts b).filter (· ∉ K) ∧
    ∀ a ∈ K, a ∈ X.attempts b → Agrees a (fun j => ((o j).2 a).2) (g.truth C' σ.2.1.1 σ.2.1.2.2 a) → Foul C C' key g σ a → Late C r.2.1.roots r.2.2.2
/-- A false claim passes uniform weights with a small chance. -/
def Mass : Prop := ∀ (p : Profile) (X : Firm p) (ε : ℝ) (C' : Finset p.Party) (m : Named X.R) (a : Name) (x : Pair) (μ : Vec 5 Fq) (k : X.Keys) (c : p.Party → X.Claimed),
  X.Ok ε → ¬ Agrees a c (claimed C' m a x μ k) → mean (unif X.Blend) (fun w => ind (Passes a c (claimed C' m a x μ k) k w)) ≤ .ofReal (X.luck ε)
/-- While the roots stay, no code raises the mean of `lateCost`. -/
def LateFalls : Prop := ∀ (p : Profile) (X : Firm p) (ε : ℝ) (C : Finset p.Party) (g : X.Fixed) H ν (h' : ℕ) (R : Roots X) (α : Type) (c : X.Whole α) (T : Tabs X),
  X.Ok ε → (∀ b, Holds C (R b).2 T) → mean (lawWith (ahead H ν g) c T) (fun r => lateCost C h' R r.2) ≤ lateCost C h' R T
/-- A batch does not raise it either. -/
def LateBatch : Prop := Each fun _ _ C _ Q _ key _ _ net => ∀ B b size σ h', Kept C Q key B σ → b ∉ begun B →
  mean (lawWith net (prepare key.1.2 b size).run σ) (fun r => lateCost C h' r.2.1.roots r.2.2.2) ≤ lateCost C h' σ.1.roots σ.2.2
/-- The audit. The mean of the number of foul attempts that are given, plus the price if no event follows, is at most the price. -/
def Audit : Prop := Each fun _ X C C' Q ε key _ g net => ∀ B b size σ (n β : ℕ) (ρ : ℝ) (c : ℝ≥0∞), Kept C Q key B σ → b ∉ begun B → X.luck ε < 1 → 0 ≤ ρ →
  c = .ofReal ((ρ + β * X.luck ε) / (1 - X.luck ε)) → size ≤ (X.attempts b).length → (X.attempts b).length ≤ β → ((X.attempts b).length = 0 ∨ 1 ≤ size) →
  ((X.attempts b).length - size : ℝ) ≤ ρ * size →
  mean (lawWith net (prepare key.1.2 b size).run σ) (fun r => if (n : ℕ∞) < filled (BlendCell Set.univ) r.2.2.2 then 0 else
    min Q (Q * staleCost n (insert b (begun B)) r.2.2.2 + match r.1 with
      | .ok x => ind (¬ Late C r.2.1.roots r.2.2.2) * (foul C C' key g x r.2 + c) | .error _ => 0)) ≤ Q * staleCost n (begun B) σ.2.2 + c
/-- A batch keeps the facts. -/
def BatchKeeps : Prop := Each fun _ X C _ Q _ key _ _ net => ∀ B b size σ, Kept C Q key B σ → B.Admits X Q (.batch b size) →
  ∀ r ∈ (lawWith net (prepare key.1.2 b size).run σ).support, Kept C Q key (B.afterBatch X b r.1) r.2 ∧ ∀ x, r.1 = .ok x → ∀ y ∈ x, y.attempt ∈ X.attempts b
/-- One batch does not raise the mean of the potential. -/
def BatchStep : Prop := Each fun _ X C C' Q ε key _ g net => ∀ B b size σ (h' n β : ℕ) (ρ : ℝ) (c : ℝ≥0∞), Kept C Q key B σ → B.Admits X Q (.batch b size) →
  X.luck ε < 1 → 0 ≤ ρ → c = .ofReal ((ρ + β * X.luck ε) / (1 - X.luck ε)) → (X.attempts b).length ≤ β → ((X.attempts b).length = 0 ∨ 1 ≤ size) →
  ((X.attempts b).length - size : ℝ) ≤ ρ * size →
  mean (lawWith net (prepare key.1.2 b size).run σ) (fun r => worth C C' Q key g h' n c (B.afterBatch X b r.1) r.2) ≤ worth C C' Q key g h' n c B σ
/-- One list keeps the facts and does not raise it. -/
def ListStep : Prop := Each fun _ _ C C' Q _ key _ g net => ∀ B k l plan σ (h' n : ℕ) (c : ℝ≥0∞), Kept C Q key B σ →
  (∀ r ∈ (lawWith net (serve k B.sum l plan) σ).support, Kept C Q key (B.afterList l r.1) r.2) ∧
  mean (lawWith net (serve k B.sum l plan) σ) (fun r => worth C C' Q key g h' n c (B.afterList l r.1) r.2) ≤ worth C C' Q key g h' n c B σ
/-- The counts of calls bound the cells. -/
def Within : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : X.Fixed) H ν (α : Type) (A : X.Player α) (h h' m : ℕ), A.Calls h h' m →
  ∀ r ∈ (lawWith (ahead H ν g) (played C C' Q key A) fun _ => none).support, ¬ Over C h' (h' + m) r.2
/-- The count of foul attempts, on the ends at which failed batches have named cheaters. -/
def Few : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε ρ : ℝ) (β : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair)
  (key : Key) (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → X.luck ε < 1 → 0 ≤ ρ →
  (∀ B b a, next B = .batch b a → let n := (X.attempts b).length; n ≤ β ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ ρ * a) →
  (∀ r ∈ (ends C Z C' Q H ν key next n).support, r.1.1.given.length ≤ Q) ∧
  mean (ends C Z C' Q H ν key next n) (fun r => ind (Good C X r.1.1) *
      (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ)) ≤
    .ofReal (p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) + Q * ((h' + m) * ε + (h' + 1) ^ 2 * bits 511))

end RobustTables.Luck
