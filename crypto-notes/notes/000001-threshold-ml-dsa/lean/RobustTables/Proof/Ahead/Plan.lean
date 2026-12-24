import RobustTables.Proof.Ahead.Defs

/-! # Ahead of the message: the invariants, the steps and their join -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} (C : Finset p.Party)

/-! ## What each move keeps -/
def Busy (s : Firm.Stage) : Prop := s = .locked ∨ s = .ready ∨ s = .passed
/-- The set `K` of the batch is fixed and does not hold the attempt. -/
def Outside (F : X.Front) (a : Name) : Prop := ∃ K ∈ F.chosen (X.batch (.attempt a)), a ∉ K
structure Base (F : X.Front) (W : X.Held) : Prop where
  locked : ∀ j b, Busy (F.stage j b) → j ∈ X.crew b \ C ∧ F.names none ≠ none ∧ ∀ y ∈ X.items b, F.names (some y) ≠ none
  made : ∀ y, F.names (some y) ≠ none → y ∈ W.desk.book.made
  live : ∀ j b, F.stage j b = .ready ∨ F.stage j b = .passed → b ∈ F.live
  apart : ∀ b ∈ F.spoiled, b ∉ F.live
  chosen : ∀ j b, F.stage j b = .passed → F.chosen b ≠ none
  committed : ∀ y ∈ W.desk.committed, Outside F y.2
/-- What the move `x` leaves as it was. -/
structure Grows (x : X.Move) (G : X.Grove) (W : X.Held) (V : Vault p) (G' : X.Grove) (W' : X.Held) (V' : Vault p) : Prop where
  names : ∀ y m, G.front.names y = some m → G'.front.names y = some m
  points : ∀ a, G.front.names (some (.attempt a)) ≠ none → G'.front.points a = G.front.points a
  chosen : ∀ b K, G.front.chosen b = some K → G'.front.chosen b = some K
  fresh : ∀ j b, G'.front.stage j b = .fresh → G.front.stage j b = .fresh
  busy : ∀ j b, Busy (G'.front.stage j b) → Busy (G.front.stage j b) ∨ x = .lock j b ∧ G.front.MayLock C j b
  live : G.front.live ⊆ G'.front.live
  spoiled : G.front.spoiled ⊆ G'.front.spoiled
  formed : ∀ j a, x ≠ .lock j (X.batch (.attempt a)) ∨ G.front.stage j (X.batch (.attempt a)) ≠ .fresh →
    G'.front.formed j a = G.front.formed j a ∧ G'.leaf j a = G.leaf j a
  set : (∀ j a, x ≠ .commit j a ∧ x ≠ .audit j a) → G'.set = G.set
  made : W.desk.book.made ⊆ W'.desk.book.made
  nonces : ∀ a, .attempt a ∈ W.desk.book.made → V'.nonces a = V.nonces a
  committed : W.desk.committed ⊆ W'.desk.committed
  stays : (∀ j a, x ≠ .commit j a) → W'.desk.committed = W.desk.committed

/-- Each move keeps the invariant. -/
def Keeps : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (τ : Type) (h : (x : Bytes) → τ → PMF (Out × τ)) (mode : Mode)
  (key : Key) (x : X.Move) (s : St X τ), X.Fine C C' ε → Base C s.1.front s.2.1 →
  Ends (fun r => Base C r.2.1.front r.2.2.1 ∧ Grows C x s.1 s.2.1 s.2.2.1 r.2.1 r.2.2.1 r.2.2.2.1) (host C C' Q h mode key x s)

/-! ## The games on cells -/
section Flat
variable (C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ))
/-- The oracles of Frazil on messages. With `wired` the pads of Commit lie in cells of their own. -/
def lowCell (wired : Bool) : (z : Table X.R) → Code X z.Val
  | .pads (.commit a) => if wired then every fun e => cell .pad (.wire a e) else cell (.base (.inl (.pads (.commit a)))) .unit
  | z => cell (.base (.inl z)) .unit
/-- Code of the game on cells, with `H` answered by the host `h`. -/
def spread (wired : Bool) {β : Type} (c : X.Whole β) (t : τ) : Code X (β × τ) := c.serve (fun
  | .inl (.inl (.inl x)), t => sample (h x t)
  | .inl (.inl (.inr z)), t => (·, t) <$> lowCell wired z
  | .inl (.inr z), t => (·, t) <$> cell (.base (.inr z)) .unit
  | .inr (.inl z), t => (·, t) <$> table z
  | .inr (.inr a), t => (·, t) <$> allKeys a) t
/-- The code of the simulation inside the middle game. -/
def inside (key : Key) {β : Type} (c : X.AheadCode β) (s : Spare × X.Held × Vault p) : X.Whole (β × Spare × X.Held × Vault p) := c.serve (fun
  | .inl (.inl x), s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl x)))
  | .inl (.inr y), s => lift (midMove C C' Q ν key y s)
  | .inr z, s => (·, s) <$> own (V := Firm.Ahead.Val) z) s
/-- A run of the simulation inside the middle game. -/
def feignedRun {α : Type} (key : Key) (A : X.Player α) : X.Whole (α × X.Grove × Spare × X.Held × Vault p) := A.serve (fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z)))
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> inside C C' Q ν key (aheadMove C C' x s.1) s.2) ({}, {}, {}, {})
end Flat
/-- All oracles beside `H` may be read from cells. -/
def Flat : Prop := ∀ (p : Profile) (X : Firm p) (ν : Shares → PMF Pair) (τ β : Type) (h : (x : Bytes) → τ → PMF (Out × τ)) (wired : Bool) (c : X.Whole β)
  (t : τ), lawWith h (closed ν c) t = drawn ν (spread h wired c t)
/-- The oracles of the simulation may stand beside those of the middle game. -/
def Nest : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (α τ : Type) (A : X.Player α)
  (h : (x : Bytes) → τ → PMF (Out × τ)) (t : τ),
  lawWith h (midRun C C' Q ν key (ahead C C' ν A)) t = lawWith h ((fun r => (r.1, r.2.2)) <$> closed ν (feignedRun C C' Q ν key A)) t

/-! ## The steps -/
/-- The two hosts agree until a guess is true. -/
def Swap : Prop := ∀ (p : Profile) (X : Firm p) (ν : Shares → PMF Pair) (C : Finset p.Party) (D : Ops X Prop),
  win ν C D ≤ good ν C false false D + lose ν C D ∧ good ν C false false D ≤ win ν C D
/-- Each call on a key or salt that is shut adds at most `ε`. -/
def Rare : Prop := ∀ (p : Profile) (X : Firm p) (ν : Shares → PMF Pair) (C C' : Finset p.Party) (ε : ℝ) (D : Ops X Prop) (n : ℕ), X.Fine C C' ε →
  Law.Calls placed D n → lose ν C D ≤ n * .ofReal ε
/-- A claim on the caller in all settings. -/
def All (P : (p : Profile) → (X : Firm p) → (ν : Shares → PMF Pair) → (C : Finset p.Party) → (Mode → Ops X Prop) → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : X.Player α) (test : X.Test α)
    (τ : Type) (h : (x : Bytes) → τ → PMF (Out × τ)) (t : τ), X.Fine C C' ε → P p X ν C fun mode => caller C C' Q h mode key A test t
/-- A leaf that was set is the value at its true point. -/
def Opens : Prop := All fun _ _ ν C D => good ν C false false (D .real) ≤ good ν C true true (D .early)
/-- A leaf is read once before it is set, so it is a draw. -/
def Leafs : Prop := All fun _ _ ν C D => good ν C true true (D .early) ≤ good ν C true false (D .early)
/-- A Commit may be formed when it leaves. -/
def Later : Prop := All fun _ _ ν C D => good ν C true false (D .early) ≤ good ν C true false (D .late)
/-- An attempt is opened or held and never both, so its noise and pads may come from cells apart. -/
def Merge : Prop := All fun _ _ ν C D => good ν C true false (D .late) ≤ good ν C false false (D .late)
/-- The real game is the caller in the third mode on tables. -/
def Real : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : X.Player α)
  (test : X.Test α) (τ : Type) (h : (x : Bytes) → τ → PMF (Out × τ)) (t : τ), X.Fine C C' ε →
  mean (lawWith h (do let r ← closed ν (played C C' Q key A); test r.1 r.2.2.1.toCore r.2.2.2) t) (fun r => ind r.1) ≤
    win ν C (caller C C' Q h .real key A test t)
/-- The simulation in the middle game is the caller in the first mode on tables. -/
def Feigned : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : X.Player α)
  (test : X.Test α) (τ : Type) (h : (x : Bytes) → τ → PMF (Out × τ)) (t : τ), X.Fine C C' ε →
  win ν C (caller C C' Q h .late key A test t) ≤
    mean (lawWith h (do let r ← midRun C C' Q ν key (ahead C C' ν A); test r.1 r.2.2.1.toCore r.2.2.2) t) fun r => ind r.1
/-- The counts of calls. -/
def Counts : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : X.Player α)
  (h h' m : ℕ), A.Calls h h' m → (ahead C C' ν A).Calls h h' m ∧
    ∀ (test : X.Test α) (τ : Type) (k : (x : Bytes) → τ → PMF (Out × τ)) (t : τ), Law.Calls placed (caller C C' Q k .real key A test t) h'

theorem aheadStep_of (s : Swap) (r : Rare) (o : Opens) (l : Leafs) (e : Later) (g : Merge) (a : Real) (f : Feigned) (c : Counts) : AheadStep := by
  intro p X C C' Q ε ν key α A test E h h' m F calls
  obtain ⟨c₁, c₂⟩ := c p X C C' Q ν key α A h h' m calls
  refine ⟨?_, c₁⟩
  have pos : 0 ≤ ε := le_trans (by positivity) F.ok.rings.large.1
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add_ofReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_ind_le_one _ _)) (by positivity) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun t _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (a p X C C' Q ε ν key α A test _ E.answer t F).trans ((s p X ν C _).1.trans (add_le_add ?_ (r p X ν C C' ε _ _ F (c₂ test _ E.answer t))))
  exact (o p X C C' Q ε ν key α A test _ E.answer t F).trans <| (l p X C C' Q ε ν key α A test _ E.answer t F).trans <|
    (e p X C C' Q ε ν key α A test _ E.answer t F).trans <| (g p X C C' Q ε ν key α A test _ E.answer t F).trans <|
    (s p X ν C _).2.trans (f p X C C' Q ε ν key α A test _ E.answer t F)

end RobustTables.Ahead
