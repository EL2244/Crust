import Flurry.Proof.PlanGames
import Flurry.Proof.Tool
import Flurry.Proof.PoolClaims
import Flurry.Statement.Ideal
import Common.MLDSA
import Common.Prog
import Common.Basic
import Common.Oracle
import Common.Dist
import Common.OracleGames.Statement.Relay
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Statement.Base
import Common.Hardness
/-! # The plan of the proof of the bound with ideal set-up: the steps

Each step is a proposition with modules of its own, proved from other steps taken as hypotheses. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q σ : Type} {R : Q → Type}

/-! ## Chances -/
def Kept.Apart (K : Kept G) : Prop := ∀ a ∈ K.log, ∀ b ∈ K.log, a.2 = b.2 → a.1 = b.1
/-- The chance of E on a good run of a code that reads no pair key. -/
def mid (c : Mat → MidCode G) (E : Event G) (𝒜 : Attacker G) : ℝ≥0∞ :=
  chance (game c (pure (.empty 0)) (fun f ok _ m K => K.Good ∧ E f ok m) 𝒜)
/-- The same for the guarded code. -/
abbrev safe (c : Mat → MidCode G) (E : Event G) (𝒜 : Attacker G) : ℝ≥0∞ := mid (fun A => guard (c A)) E 𝒜
def keyedGame (W : Forgery G → Prop → Read → Mem G → Mid G → Prop) (𝒜 : Attacker G) : ℝ≥0∞ :=
  chance (game logged (Mid.empty <$> unif _) W 𝒜)
/-- No two honest parties hold one key p_ii. -/
def Mid.Apart (K : Mid G) : Prop := ∀ i ∉ G.C, ∀ j ∉ G.C, K.pair i i = K.pair j j → i = j
def clash (𝒜 : Attacker G) : ℝ≥0∞ := keyedGame (fun _ _ _ _ K => ¬ K.toKept.Apart) 𝒜
def sharp (E : Event G) (𝒜 : Attacker G) : ℝ≥0∞ := keyedGame (fun f ok _ m K => K.Good ∧ K.Apart ∧ E f ok m) 𝒜
/-- E, on a run whose invitations differ. -/
def newly (E : Event G) : Event G := fun f ok m => m.invited.Nodup ∧ E f ok m
/-- The chance of W against the simulator with its own keys. -/
def alone (make : Mat → Maker) (W : Forgery G → Prop → Read → Mem G → Kept G → Prop) (𝒜 : Attacker G) : ℝ≥0∞ :=
  chance (game (fun A => guard (sim A (solo (make A)))) (pure .empty) W 𝒜)
/-- The last opener of the key with the number τ shows the vector t. -/
def fixedAt (t : Vec 6 Fq) (τ : ℕ) (A : Mat) : Maker := fun i _ s => pure (if i = τ then t else image A s)
def framedBy {φ : Type} (𝒜 : Player G φ) := framed fun i : (Fin 32 → Fin 256) × Mat => 𝒜 i.1 i.2
/-- The rules on p, for hosts with m own calls. -/
def Resists (o : Q → Bool) (p : Prog Q R Bool) (m n qD v : ℕ) (b : Losses) : Prop :=
  Collide.Resists o p 1 m (1 / 2 ^ 512) b.collide ∧ Hide.ResistsBy o p 1 m (1 / 2 ^ 256) b.pairX b.pairE ∧
  Hide.ResistsBy o p 1 m (qD / 2 ^ 384) b.seedX b.seedE ∧ SmallRange.Resists o p 1 m (2 ^ 512) b.factorX b.factorE ∧
  Reprogram.Resists o p 2 m v (16 * (n + 1) * v / 2 ^ 1000) b.point
abbrev rowOf (G : Setting) : Slot G → Row := fun i => G.row i.2
abbrev marks (G : Setting) := Frame.mark (α := Forgery G) (Call.isHash (G := G))

/-! ## What holds of the history in every run of a guarded code -/
/-- The fields of a key, or of a vouched string with grp and the d_j, are those of the request that opened its kid. -/
def Opening.Gives (e : Opening G) (grp : Bytes) (D : Finset (Party G)) (terms : Bytes) (ds : Party G → Dig) : Prop :=
  e.grp = grp ∧ e.D = D ∧ e.terms = terms ∧ e.ds = ds
structure Mem.Inv (s : Mem G) : Prop where
  offers : ∀ o a, s.offers o = some a → o < s.next ∧ a.i ∉ G.C ∧ s.keys o = none ∧ s.tokens o = none
  keys : ∀ κ k, s.keys κ = some k → κ < s.next ∧ k.i ∉ G.C ∧ k.i ∈ k.D ∧ G.T ≤ #k.D ∧ s.tokens κ = none ∧
    (k.checked → k.done ≠ none) ∧ (∃ e, (k.i, k.kid, e) ∈ s.opened ∧ e.Gives k.grp k.D k.terms k.ds ∧
      (k.done = none → e = k.toOpening)) ∧ ∀ d, k.done = some d → (k.i, k.grp, k.vouch d.1, k.ds) ∈ s.finished
  tokens : ∀ τ a, s.tokens τ = some a → τ < s.next ∧ ∃ k, s.keys a.key = some k ∧ ∀ ct, a.bound = some ct →
    ct.kid = k.kid ∧ G.T ≤ #ct.S ∧ ct.S ⊆ k.D ∧ k.i ∈ ct.S ∧ a.cm = ct.L k.i ∧ s.Bound ct k.i ∧ (k.i, ct) ∉ s.answered ∧
    ∀ τ' a' k', s.tokens τ' = some a' → a'.bound = some ct → s.keys a'.key = some k' → k'.i = k.i → τ' = τ
  opened : s.opened.length ≤ G.U ∧ (s.opened.map fun e => (e.1, e.2.1)).Nodup ∧
    (∀ e ∈ s.opened, ∀ e' ∈ s.opened, e.2.1 = e'.2.1 → e.2.2 = e'.2.2) ∧
    ∀ e ∈ s.opened, e.1 ∉ G.C ∧ e.1 ∈ e.2.2.D ∧ G.T ≤ #e.2.2.D
  finished : ∀ i grp r ds, (i, grp, r, ds) ∈ s.finished → ∃ e, (i, r.kid, e) ∈ s.opened ∧ e.Gives grp r.D r.terms ds
  vouched : ∀ i r, (i, r) ∈ s.vouched → ∃ grp ds, (i, grp, r, ds) ∈ s.finished
  revealed : (s.revealed.map fun e => (e.1, e.2.2.2)).Nodup ∧ ∀ i r msg ct, (i, r, msg, ct) ∈ s.revealed →
    ct.kid = r.kid ∧ G.T ≤ #ct.S ∧ ct.S ⊆ r.D ∧ i ∈ ct.S ∧ i ∉ G.C ∧ (∃ grp ds, (i, grp, r, ds) ∈ s.finished) ∧
    ∀ j ∈ r.D \ G.C, s.Opened r.kid j
  answered : s.answered.Nodup ∧ ∀ i ct, (i, ct) ∈ s.answered → s.Bound ct i
  invited : s.invited.Nodup
  whole : ∀ κ k l, s.keys κ = some k → k.checked → 0 < k.budget l → ∀ j ∈ k.D \ G.C, s.Opened k.kid j
  sums : s.sums.map (fun e => (e.1, e.2.1)) = s.opened.map fun e => (e.1, e.2.1)
  made : ∀ κ k, s.keys κ = some k → (k.done = none → k.made) ∧ (k.made → (k.i, k.kid, k.sum) ∈ s.sums ∧
    (k.checked → ∀ j ∈ k.D \ G.C, (j, k.kid, k.sum) ∈ s.sums))
  agreed : ∀ kid i j x, (kid, i, j, .agree x) ∈ s.given → (i, kid, x) ∈ s.sums
  backed : ∀ i r, (i, r) ∈ s.vouched → ∃ x, ∀ j ∈ r.D \ G.C, (j, r.kid, x) ∈ s.sums
  charged : s.charged.map (fun e => (e.1, e.2.1)) = s.answered
  safe : ¬ Broken s
/-- A property of the history that starts true, that each step of each guarded code keeps on every path, and that gives
Inv (modules Keep, from the budget machine). -/
structure Lasting (I : Mem G → Prop) : Prop where
  start : I .empty
  step : ∀ (Q σ : Type) (R : Q → Type) (c : Code G σ R) rho A x (s : Mem G × σ), I s.1 →
    Leaves (fun r => I r.2.1) ((step (guard c) rho A x).run s)
  inv : ∀ s, I s → s.Inv
def Keeping : Prop := ∀ G : Setting, #G.C < G.T → 0 < G.P → ∃ I : Mem G → Prop, Lasting I

/-! ## The steps -/
/-- A relay runs game, and it fits if hash calls are plain and the acts keep to the counts (modules Base). -/
def Relays : Prop := ∀ (G : Setting) (Gm Z σ : Type) (RG : Gm → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z))
  (c : Mat → Code G σ (Two RG V)) (start : PMF σ) W (𝒜 : Attacker G),
  (relay ν c start W).run (framedBy 𝒜) = aside ν ((fun p : Prop => decide p) <$> game c start W 𝒜) ∧
  ∀ (a b : Gm → Bool) (k qS qD v : ℕ), Sends 𝒜 qS qD v → let a' := Sum.elim a fun _ : Z => true
    let b' := Sum.elim b fun _ : Z => false
    (∀ A, (∀ x s, Law.Plain a' ((c A).g x s) k) ∧ (∀ y s, Law.Plain a' ((c A).h y s) k) ∧
      (∀ y s, Law.Calls b' ((c A).h y s) 1) ∧
      ∀ rho x s, x.isHash = false → Law.Calls b' ((step (c A) rho A x).run s) (2 * G.N + 8)) →
    (relay ν c start W).Fits (marks G) a b (framedBy 𝒜) k (mine G qS)
/-- Modules Split. -/
def Split : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) qS qD v, Sends 𝒜 qS qD v →
  odds 𝒜 E ≤ (clash 𝒜).toReal + (qD ^ 2 / 2 ^ 384 + G.N ^ 2 / 2 ^ 256) + (sharp (newly E) 𝒜).toReal
/-- Modules Collide. -/
def Collides : Prop := ∀ (G : Setting) (𝒜 : Attacker G) qS qD v (e : ℝ), Sends 𝒜 qS qD v →
  Collide.Resists (marks G) (framedBy 𝒜) 1 (mine G qS) (1 / 2 ^ 512) e → (clash 𝒜).toReal ≤ e
/-- Modules Hide. -/
def Pairs : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) qS qD v (x e : ℝ), Sends 𝒜 qS qD v →
  Hide.ResistsBy (marks G) (framedBy 𝒜) 1 (mine G qS) (1 / 2 ^ 256) x e →
  Near (sharp E 𝒜).toReal (mid hiddenKeys E 𝒜).toReal x e
/-- Modules Rebase. -/
def Rebases : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G), mid hiddenKeys E 𝒜 ≤ mid (based · False) E 𝒜
/-- Modules Tag. -/
def Tags : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) qS qD v, Sends 𝒜 qS qD v →
  (mid (based · False) E 𝒜).toReal ≤ (mid (based · True) E 𝒜).toReal + G.N * qS / 2 ^ 256
/-- Modules Guard. -/
def Guards : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G),
  mid (based · True) (newly E) 𝒜 ≤ safe (based · True) E 𝒜
/-- Modules Deal. -/
def Dealing : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G), #G.C < G.T ∧ G.T ≤ G.N ∧ G.N < q → 0 < G.P →
  safe (based · True) E 𝒜 ≤ safe dealing E 𝒜
/-- Modules Settle. -/
def Masking : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G), #G.C < G.T → 0 < G.P → safe dealing E 𝒜 ≤ safe masked E 𝒜
/-- Modules Veil. -/
def Veils : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) qS qD v (x e : ℝ), #G.C < G.T → 0 < G.P → 0 ≤ x → 0 ≤ e →
  Sends 𝒜 qS qD v → Hide.ResistsBy (marks G) (framedBy 𝒜) 1 (mine G qS) (qD / 2 ^ 384) x e →
  Near (safe masked E 𝒜).toReal (safe (opened · False) E 𝒜).toReal x (qD ^ 2 / 2 ^ 385 + e)
/-- Modules Unread. -/
def Unread : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) qS qD v, #G.C < G.T → 0 < G.P → Sends 𝒜 qS qD v →
  (safe (opened · False) E 𝒜).toReal ≤ (safe (opened · True) E 𝒜).toReal + mine G qS * qS / 2 ^ 384
/-- Modules Redraw. -/
def Redraws : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G), #G.C < G.T → 0 < G.P →
  safe (opened · True) E 𝒜 ≤ safe (sampled · false) E 𝒜
/-- Modules Factor. -/
def Factors : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) qS qD v (x e : ℝ), Sends 𝒜 qS qD v →
  SmallRange.Resists (marks G) (framedBy 𝒜) 1 (mine G qS) (2 ^ 512) x e →
  Near (safe (sampled · false) E 𝒜).toReal (safe (sampled · true) E 𝒜).toReal x e
/-- Modules Law. -/
def Laws : Prop := ∀ (G : Setting) eS, G.Fit eS → ∀ (E : Event G) (𝒜 : Attacker G) qS qD v, Sends 𝒜 qS qD v →
  safe (sampled · true) E 𝒜 ≤ .ofReal (1 + eS) ^ (G.U + v) * safe gaussian E 𝒜
/-- Modules Store. -/
def Stores : Prop := ∀ (G : Setting) eS, G.Fit eS → ∀ (E : Event G) (𝒜 : Attacker G),
  safe gaussian E 𝒜 ≤ safe (ahead · false) E 𝒜
/-- Modules Set. -/
def Sets : Prop := ∀ (G : Setting) eS, G.Fit eS → ∀ (E : Event G) (𝒜 : Attacker G) qS qD v (e : ℝ),
  Sends 𝒜 qS qD v → Reprogram.Resists (marks G) (framedBy 𝒜) 2 (mine G qS) v (16 * (G.N + 1) * v / 2 ^ 1000) e →
  (safe (ahead · false) E 𝒜).toReal ≤ (safe (ahead · true) E 𝒜).toReal + e
/-- Modules ToPool. The second part counts early calls, and the third reads the world with all nonces put off. -/
def Pools : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) qS qD v, #G.C < G.T → 0 < G.P → Sends 𝒜 qS qD v →
  (safe (ahead · true) E 𝒜).toReal ≤ Pool.chance (rowOf G) 0 (toPool E 𝒜) ∧
  (∀ A, Law.Calls Pool.isEarly (toPool E 𝒜 A) v) ∧
  Pool.chance (rowOf G) v (toPool E 𝒜) ≤ (alone trueKey (won E) 𝒜).toReal
/-- Modules Pick. A key for which an honest party vouched has a hidden piece, with a number under U. -/
def Guesses : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G), #G.C < G.T → 0 < G.P →
  (∀ f ok m, E f ok m → m.Backs f.r) → alone trueKey (won E) 𝒜 ≤ ∑ τ ∈ range G.U, alone trueKey (wonAt E τ) 𝒜
/-- Modules Clock. On true keys the machine refuses no call, since budgets bound the loads. On an ideal key a refusal
loses. The reduction asks for at most v hints. -/
def Leaks : Prop := ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 →
  ∀ (E : Event G) (𝒜 : Attacker G) qS qD v τ, Sends 𝒜 qS qD v →
  (alone trueKey (wonAt E τ) 𝒜).toReal ≤ (G.machine a1 a2).chance True (toLeak E 𝒜 τ) ∧
  (∀ A t, Law.Calls Sum.isRight (toLeak E 𝒜 τ A t) v) ∧
  (G.machine a1 a2).chance False (toLeak E 𝒜 τ) ≤ (mean (unif (Vec 6 Fq)) fun t => alone (fixedAt t τ) (wonAt E τ) 𝒜).toReal
/-- Modules Shift. A uniform vector that one number alone reads may be moved by the rest of the key. -/
def Plants : Prop := ∀ (G : Setting) (E : Event G) (𝒜 : Attacker G) τ,
  (mean (unif (Vec 6 Fq)) fun t => alone (fixedAt t τ) (wonAt E τ) 𝒜) =
    mean (unif (Vec 6 Fq)) fun t => alone (target · t τ) (wonAt E τ) 𝒜
/-- Modules End. -/
def Ends : Prop := ∀ (G : Setting) (𝒜 : Attacker G) τ, #G.C < G.T → 0 < G.P → 64 ≤ G.π1 →
  (mean (unif (Vec 6 Fq)) fun t => alone (target · t τ) (wonAt Forged τ) 𝒜).toReal ≤
    World.rom.stmsis65 (toSis 𝒜 τ) + G.U ^ 2 / 2 ^ 1000
end Flurry
