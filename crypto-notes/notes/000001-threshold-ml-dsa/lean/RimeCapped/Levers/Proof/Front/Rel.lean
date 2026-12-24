import RimeCapped.Levers.Proof.Front.Mid
/-! # The relation between the game and the middle game

Each run of Commit has a secret: its fresh bytes, token, seeds, nonces and pads. The secrets are independent of the state of the middle game. Given
them, the party's state is a function of that state, and the two tables agree at all cells that no secret names. -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} (D : Draws ρ) {α β : Type}

/-! ## Secrets -/
structure Secret (ρ : Row) where (fresh : Seed) (tk : Dig) (sd sd' : Seed) (y : Fin ρ.K → Pair) (fine : Fin ρ.K → ρ.Fine)
def secret (A : Mat) : PMF (Secret ρ) := do
  let fresh ← unif Seed; let tk ← unif Dig; let sd ← unif Seed; let sd' ← unif Seed
  let y ← each ρ.K fun _ => D.laws.nonce A; let fine ← unif (Fin ρ.K → ρ.Fine)
  pure ⟨fresh, tk, sd, sd', y, fine⟩
abbrev Hidden (ρ : Row) := ℕ → Secret ρ
/-- The secrets of the first c runs of Commit. -/
def hidden (A : Mat) : ℕ → PMF (Hidden ρ)
  | 0 => pure fun _ => ⟨0, 0, 0, 0, 0, 0⟩
  | c + 1 => (hidden A c).bind fun ω => (secret D A).map (update ω c)
variable {D}
def Rec.fill (σ : Secret ρ) : Rec ρ → Session ρ
  | committed cm cm' _ => .committed ⟨σ.tk, σ.sd, σ.sd', cm, cm', σ.fine, σ.y⟩
  | opened u .. => .opened { u with tk := σ.tk, sd' := σ.sd', fine := σ.fine }
  | refined u _ => .refined { u with tk := σ.tk, sd' := σ.sd', fine := fines u σ.fine }
  | revealed u .. => .revealed { u with tk := σ.tk }
  | flagged f r => .flagged f r
  | gone .. => .gone
/-- The party's state. -/
def St.real (t : St ρ) (ω : Hidden ρ) : State ρ :=
  ⟨t.key, t.gid, t.handles.map fun k => (t.log k).fill (ω k), t.books, t.approved, t.flagged⟩
/-- Two secrets agree on all that the record leaves hidden. -/
def Rec.Same (u : Rec ρ) (σ σ' : Secret ρ) : Prop :=
  σ.fresh = σ'.fresh ∧ σ.tk = σ'.tk ∧ (u.shown = false → σ.sd = σ'.sd) ∧ (u.shown' = false → σ.sd' = σ'.sd') ∧ match u with
    | committed .. => σ.y = σ'.y ∧ σ.fine = σ'.fine | opened .. => σ.fine = σ'.fine | refined u _ => fines u σ.fine = fines u σ'.fine | _ => True
def Agree (t : St ρ) (ω ω' : Hidden ρ) : Prop := ∀ k < t.count, (t.log k).Same (ω k) (ω' k)

/-! ## Cells that a secret names -/
variable (i : Fin ρ.T) (a : Rho × Mat)
def Hides (gid : Option Dig) (σ : Secret ρ) (u : Rec ρ) : Spot ρ → Prop
  | .inr (.inl (.token _ _ x)) => x = σ.fresh
  | .inr (.inl (.seeds tk)) | .inr (.inl (.draw tk _ _)) => tk = σ.tk
  | .inr (.inl (.low g l x)) => gid = some g ∧ l = i ∧ x = σ.sd ∧ u.shown = false
  | .inr (.inl (.order _ sds _)) => sds i = σ.sd ∧ u.shown = false
  | .inr (.inl (.high g l x)) => gid = some g ∧ l = i ∧ x = σ.sd' ∧ u.shown' = false
  | .inr (.inl (.rank _ sds _)) => sds i = σ.sd' ∧ u.shown' = false
  | _ => False
/-- A cell of F, or one that a secret names. -/
def Keyed (t : St ρ) (ω : Hidden ρ) (z : Spot ρ) : Prop := (∃ d, z = .inr (.inr d)) ∨ ∃ k < t.count, Hides i t.gid (ω k) (t.log k) z
/-- The uses of draws that are still to come. -/
def Rec.pending : Rec ρ → Fin 3 → Prop
  | committed .., n | opened .., n => n ≠ 0 | refined .., n | revealed .., n => n = 2 | _, _ => False
/-- Hidden cells that nobody has read. -/
def Unread (σ : Secret ρ) (u : Rec ρ) : Spot ρ → Prop
  | .inr (.inl (.order _ sds _)) => sds i = σ.sd ∧ u.shown = false
  | .inr (.inl (.draw tk n _)) => tk = σ.tk ∧ u.pending n
  | .inr (.inl (.rank _ sds _)) => sds i = σ.sd' ∧ u.shown' = false
  | _ => False

/-! ## Digests -/
/-- The 64 bytes of a value that must not collide, and those that a new cell must avoid for a record. -/
def mark : (z : Spot ρ) → Val D z → Option Bytes
  | .inl _, o => some (Common.take 64 o)
  | .inr (.inl (.low ..)), v | .inr (.inl (.high ..)), v => some (List.ofFn v.1)
  | _, _ => none
def Rec.watch : Rec ρ → Spot ρ → Option Bytes
  | opened u .., .inr (.inl (.low _ l _)) => some (List.ofFn (u.list l).1)
  | revealed u .., .inr (.inl (.high _ l _)) => some (List.ofFn (u.list l).2)
  | _, _ => none
def Clean (T : Table D) : Prop := ∀ z z' v v' m, T z = some v → T z' = some v' → mark z v = some m → mark z' v' = some m → z = z'
/-- The value v at the new cell z meets an old digest or a listed one. -/
def Hits (t : St ρ) (T : Table D) (z : Spot ρ) (v : Val D z) : Prop := ∃ m, mark z v = some m ∧
  ((∃ z' v', T z' = some v' ∧ mark z' v' = some m) ∨ ∃ k < t.count, (t.log k).watch z = some m)
def Grows (T T' : Table D) : Prop := ∀ z v, T z = some v → T' z = some v
/-- The table gives μ for the message, and the challenge c for μ and w₁. -/
def Digests (T : Table D) (k : PK) (msg mu : Bytes) : Prop :=
  ∃ o o', T.hash k.encode = some o ∧ T.hash (Common.take 64 o ++ msg) = some o' ∧ mu = Common.take 64 o'
def Challenged (T : Table D) (input : Bytes) (c : Challenge) : Prop :=
  ∃ o o', T.hash input = some o ∧ T.hash (Common.take 48 o) = some o' ∧ c = sampleInBall o'
/-- What Sign computes for the attempt j from the pads, up to the test. -/
def Aimed (T : Table D) (u : Revealed ρ) (pads : Fin ρ.T → HighPads ρ) (j : Fin ρ.K) (n : Fin ρ.k) (v : Option (Ready ρ)) : Prop :=
  (∀ S' b, u.live j = some S' → u.kept j = some b →
    let w := position b.o b.I (u.S j - ∑ l, pad (u.lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2)
    ∃ cs, (∀ m, Challenged T (u.mu ++ w1Encode (candidate b.I w m)) (cs m)) ∧ v = chosen u.pk u.mu b w cs n) ∧
  (u.live j = none ∨ u.kept j = none → v = none)

/-! ## The facts on a record -/
/-- Facts that stay as the table grows. -/
def Holds (g : Dig) (σ : Secret ρ) (T : Table D) : Rec ρ → Prop
  | .committed cm cm' sent => T.low g i σ.sd = some (cm, some (lowPads a.2 sent σ.y)) ∧
    T.high g i σ.sd' = some (cm', some (highPads a.2 sent σ.y σ.fine))
  | .opened u sent others keys => u.list i = (u.cm, u.cm') ∧ T.low g i u.sd = some (u.cm, some (lowPads a.2 sent u.y)) ∧
    T.high g i σ.sd' = some (u.cm', some (highPads a.2 sent u.y σ.fine)) ∧ ∀ o, others = some o → o i = (u.sd, 0) ∧
      (∀ l, l ≠ i → T.low g l (o l).1 = some ((u.list l).1, some (o l).2)) ∧ ∀ j, T.order u.vw (fun l => (o l).1) j = some (keys j)
  | .refined u sent => (u.list i).2 = u.cm' ∧ u.lows i = lowPads a.2 sent u.y ∧
    T.high g i σ.sd' = some (u.cm', some (highPads a.2 sent u.y (fines u σ.fine)))
  | .revealed u seeds aimed => ∀ sds, seeds = some sds → ∃ (pads : Fin ρ.T → HighPads ρ) (ns : Fin ρ.K → Fin ρ.k),
    (∀ l, T.high g l (sds l) = some ((u.list l).2, some (pads l))) ∧ ∀ j, T.rank u.vw sds j = some (ns j) ∧ Aimed T u pads j (ns j) (aimed j)
  | _ => True
/-- A list of seeds that passes is the one that was read off the table. -/
def Guard (g : Dig) (T : Table D) : Rec ρ → Prop
  | .opened u _ others _ => ∀ sds : Fin ρ.T → Seed, (∀ l, ∃ p, T.low g l (sds l) = some ((u.list l).1, some p)) →
    others.map (fun o l => (o l).1) = some sds
  | .revealed u seeds _ => ∀ sds : Fin ρ.T → Seed, (∀ l, ∃ p, T.high g l (sds l) = some ((u.list l).2, some p)) → seeds = some sds
  | _ => True
structure St.Shape (t : St ρ) : Prop where
  nodup : t.handles.Nodup
  lt : ∀ k ∈ t.handles, k < t.count
  gid : 0 < t.count → t.gid.isSome
/-- The table T of the game, of at most b cells, beside the table T' of the middle game. -/
structure Tabs (b : ℕ) (t : St ρ) (ω : Hidden ρ) (T T' : Table D) : Prop where
  same : ∀ z, ¬ Keyed i t ω z → T z = T' z
  blank : ∀ z, Keyed i t ω z → T' z = none
  apart : ∀ k < t.count, ∀ k' < t.count, ∀ z, Hides i t.gid (ω k) (t.log k) z → Hides i t.gid (ω k') (t.log k') z → k = k'
  size : Tab.size T ≤ b
  clean : Clean T
  holds : ∀ g, t.gid = some g → ∀ k < t.count, Holds i a g (ω k) T (t.log k)
  guard : ∀ g, t.gid = some g → ∀ k < t.count, Guard g T (t.log k)
  unread : ∀ k < t.count, ∀ z, Unread i (ω k) (t.log k) z → T z = none
  aimed : ∀ mu ∈ t.aimed, ∃ msg ∈ t.approved, ∃ v, t.key = some v ∧ Digests T (.of a v) msg mu
  shape : t.Shape

/-! ## Bounds by steps -/
/-- A value of the result and the table that does not change if a cell is drawn early. -/
def Nice (G : α × Table D → ℝ≥0∞) : Prop := ∀ v T z, T z = none → G (v, T) = mean (oracle D z) fun o => G (v, update T z (some o))
/-- The code d on the table T lies below the law q along post, up to the error e. -/
def Below (post : α × Table D → β → Prop) (e : ℝ≥0∞) (d : Code D α) (T : Table D) (q : PMF β) : Prop :=
  ∀ (G : α × Table D → ℝ≥0∞) (Φ : β → ℝ≥0∞), (∀ r, G r ≤ 1) → Nice G → (∀ r r', post r r' → G r ≤ Φ r') → mean (run d T) G ≤ mean q Φ + e
/-- The largest value over the tables that the relation allows. -/
def worst (b : ℕ) (t : St ρ) (T' : Table D) (G : State ρ → Table D → ℝ≥0∞) (ω : Hidden ρ) : ℝ≥0∞ :=
  ⨆ T, ⨆ _ : Tabs i a b t ω T T', G (t.real ω) T
def cost (m : Move ρ) : ℕ := if m.isOracle then 1 else ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2)
/-- The errors for a collision or late preimage at one new cell, for a guess at one call, and for old cells at one Commit, with at most Q cells and N
runs of Commit. -/
def clash (Q N : ℕ) : ℝ≥0∞ := (Q + N) / 2 ^ 512
def guess (N : ℕ) : ℝ≥0∞ := N / 2 ^ 384
def stale (Q : ℕ) : ℝ≥0∞ := 3 * Q / 2 ^ 384 + 2 * Q / 2 ^ 512
/-- One step: the game's code d against the law q of the middle game. -/
def Matches (b b' : ℕ) (t : St ρ) (T' : Table D) (e : ℝ≥0∞) (d : State ρ → Code D (α × State ρ)) (q : PMF (α × St ρ × Table D)) : Prop :=
  ∀ G : (α × State ρ) × Table D → ℝ≥0∞, (∀ r, G r ≤ 1) → Nice G →
    mean (hidden D a.2 t.count) (worst i a b t T' fun s T => mean (run (d s) T) G) ≤
      mean q (fun r => mean (hidden D a.2 r.2.1.count) (worst i a b' r.2.1 r.2.2 fun s T => G ((r.1, s), T))) + e
variable (D) (x : Pair)
def StepAt (m : Move ρ) : Prop := ∀ t T' b Q N, b + cost m ≤ Q → t.count + (!m.isOracle).toNat ≤ N →
  Matches i a b (b + cost m) t T' (cost m * (guess N + clash Q N) + (!m.isOracle).toNat * stale Q) (Levers.answer D i a x m)
    (answer D i a x m (t, T'))
/-- The test of the forgery. -/
def EndAt (w : Win) : Prop := ∀ (o : Forgery) t ω T T' b Q N, b + 7 ≤ Q → t.count ≤ N → Tabs i a b t ω T T' →
  mean (run (judge D a w o (t.real ω)) T) (fun r => ind r.1) ≤ mean (run (judge' D a w o t) T') (fun r => ind r.1) + 7 * clash Q N
variable {D}
/-- The end of a step on the session of run k. -/
def Ends (b : ℕ) (t : St ρ) (k : ℕ) (ω : Hidden ρ) (r : Option (β × State ρ) × Table D) (r' : Done D β) : Prop :=
  r'.1.elim (r.1 = none ∧ Tabs i a b (t.lose k) ω r.2 r'.2) fun v => r.1 = some (v.1, v.2.real ω) ∧ Tabs i a b v.2 ω r.2 r'.2
/-- A value that reads only what is still hidden. -/
def Stable (Φ : Done D β → Hidden ρ → ℝ≥0∞) : Prop := ∀ v T ω ω', Agree v.2 ω ω' → Φ (some v, T) ω = Φ (some v, T) ω'
end RimeCapped.Levers.Mid
