import Glaze.Game.Statement.Pool
import Glaze.Game.Statement.Continuous

/-! # Glaze with its pool: the pool realizes the ideal check

`realize` turns an adversary of Glaze with its pool into one of Glaze over the ideal check, and runs it once. It runs the steps of each
pool by their code, on coins that it deals itself and with a private table for the pads of honest pairs. When the last honest secret of a
common list opens, it reads the cheaters' secrets from its table and their entries from the board, enters these in the check, and
writes the tag of the toss as the toss seed. It passes the steps of a session on, and shifts scores so that they fit the cheaters'
share of the coin. Its search for preimages is a look-up in its own table.

The claims bound forgery alone, under static corruption, counted at approval. They are no simulation theorem for other goals.

What stays ideal: all that `Statement` lists but the check, and the coins and the board of `Pool`. So these terms of the theorem in proofs/glaze.md are
absent. The error `ε_P` of the argument (`Q_h 2^-191.9`, the largest statistical term from `Q_h = 2^126` on) enters in `Argues` of `Statement/Extract`,
which replaces the board. `Statement/Engine` adds the engine at the counts of its own model, and the terms of that theorem for it enter in no claim of this file: its soundness error
`Q_run 2^-130.7` (apart from the term `2 Qr/P³` of the same size below), the factor `η`, `5 Q_run` times ring-LWE, `2 m Q_run` and `32 (T - 1)` times
two instances of MLWE, all times `R`, three uses of the PRF, and clashes of the names of pools. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-- What the simulator keeps beside the states of the parties: its oracles, private pads and resources, the pool of each tag, the complete lists,
the padded shares of `E` that it gave to honest parties, and the scores that the parties over the check sent. -/
structure Stand (Γ : Setting) where
  (table hidden : (z : Ora₂ Γ) → Option z.Ans := fun _ => none) (ideal : Ideal Γ := {})
  (tossed : Dig → Option B32 := fun _ => none) (lists : B32 → Option (Party Γ.ρ → Line) := fun _ => none)
  (held : B32 × Party Γ.ρ → ℕ → Score := 0)
  (scores : B32 × ℕ × Party Γ.ρ → Option (Block Γ Score) := fun _ => none)
/-- A program that makes moves in the game over the check. -/
abbrev OnCheck (Γ : Setting) := Prog (Move (scheme Γ)) Move.Reply
def move (x : Move (scheme Γ)) : OnCheck Γ x.Reply := call x
/-- A step of party `i` over the check, and what it says. -/
def stepping (i : Party Γ.ρ) (run : ℕ) (x : In Γ) : OnCheck Γ (Said Γ) := (·.elim .refused (·.1)) <$> move (.step i run (.inr x))
namespace Stand
/-- An oracle of the pool, from the table. -/
def read (z : Ora₂ Γ) (g : Stand Γ) : OnCheck Γ (z.Ans × Stand Γ) :=
  (g.table z).elim ((fun v => (v, { g with table := update g.table z (some v) })) <$> sample z.law) fun v => pure (v, g)
/-- A pad of an honest pair, from the private table. -/
def readHidden (z : Ora₂ Γ) (g : Stand Γ) : OnCheck Γ (z.Ans × Stand Γ) :=
  (g.hidden z).elim ((fun v => (v, { g with hidden := update g.hidden z (some v) })) <$> sample z.law) fun v => pure (v, g)
/-- What the root of `l` in the complete list binds for attempt `n`. -/
def leaf (g : Stand Γ) (id : B32) (l : Party Γ.ρ) (n : ℕ) : Option Leaf := do
  (← (← g.ideal.bound (id, l, ((← g.lists id) l).1))).2 n
end Stand
variable (C : Finset (Party Γ.ρ))
/-- Answers calls of oracles and resources. Under a tag, `tossOut` reads the toss of the check. An honest caller reads the pads of
honest pairs from the private table. -/
def below (caller : Option (Party Γ.ρ)) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Stand Γ →
    OnCheck Γ (Two (Hashes₂ Γ) Ask₂.Ans y × Stand Γ)
  | .inl (.inl x), g => (·, g) <$> move (.oracle (.inl x))
  | .inl (.inr (.inl z)), g => (·, g) <$> move (.oracle (.inr z))
  | .inl (.inr (.inr (.tossOut seed l n))), g => do
    let ω ← (g.tossed seed).elim (pure none) fun id => Option.join <$> move (.ideal none (.twist id n))
    ω.elim (g.read (.tossOut seed l n)) fun ω => pure (ω l, g)
  | .inl (.inr (.inr (.pads key id a b n))), g =>
    if caller ≠ none ∧ a ∉ C ∧ b ∉ C then g.readHidden (.pads 0 id a b n) else g.read (.pads key id a b n)
  | .inl (.inr (.inr (.checkPad key id v a b))), g =>
    if caller ≠ none ∧ a ∉ C ∧ b ∉ C then g.readHidden (.checkPad 0 id v a b) else g.read (.checkPad key id v a b)
  | .inl (.inr (.inr z)), g => g.read z
  | .inr x, g => (fun r => (r.1, { g with ideal := r.2 })) <$> sample (ideal₂ (· ∈ C) caller x g.ideal)
/-- What is added to each score on its way to the check. The sum is zero if the set holds a cheater. A cheater's score moves from the share that it entered to
the share that the check gave it. The cheaters' share `due` is the coin less the padded shares of the honest members. The first honest
member makes up for the gap between it and the shares of the check, and the first cheater for the gap to the entered shares. -/
def offsets (id : B32) (S : Finset (Party Γ.ρ)) (n : ℕ) (g : Stand Γ) : OnCheck Γ (Party Γ.ρ → Score) := do
  let E ← forMembers (S ∩ C) 0 fun l => (·.join.getD 0) <$> move (.ideal (some l) (.share id n))
  let coin : Score := (g.ideal.coins id).elim 0 fun p => p.shares.elim 0 fun u => (p.named n p.last).1 + ∑ l ∈ S, (u n l).1
  let due := coin - ∑ l ∈ S \ C, g.held (id, l) n
  let entered (l) : Score := (g.leaf id l n).elim 0 (·.2.1)
  pure fun l => if l ∈ C then E l - entered l + if (S ∩ C).min = l then ∑ m ∈ S ∩ C, entered m - due else 0
    else if (S \ C).min = l then due - ∑ m ∈ S ∩ C, E m else 0
/-- The sum of the offsets, put on a member other than `i`, so that the listed scores keep their sum. It is not zero only if the coordinator's share
of the coin is not zero and the set holds no cheater. No Answer passes then, but for a false total. -/
def gap (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (t : Party Γ.ρ → Score) (l : Party Γ.ρ) : Score := if (S.erase i).min = l then ∑ m ∈ S, t m else 0
/-- How the simulator answers the operations of the honest party `i` in a step on the input `x`. -/
def relay (i : Party Γ.ρ) (run : ℕ) (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four) (x : Command (types Γ) ⊕ In Γ) :
    (y : Op Γ) → Rounds Γ × Stand Γ → OnCheck Γ (y.Ans × Rounds Γ × Stand Γ) :=
  let own (y : Ask Γ) (s : Rounds Γ × Stand Γ) : OnCheck Γ (y.Ans × Rounds Γ × Stand Γ) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (adapt i pair sent (.inr y) s.1).serve (below C (some i)) s.2
  fun
  | .hash y, s => (·, s) <$> move (.oracle (.inl y))
  | .ora z, s => (·, s) <$> move (.oracle (.inr z))
  | .join id S B, s => do
    let (ok, s) ← own (.join id S B) s
    let s := if ok then (s.1, { s.2 with held := update s.2.held (id, i) fun n => (s.1 id).elim 0 fun p => (p.coins n).1 }) else s
    let y ← if ok then stepping i run (.join id S B) else pure .refused
    if y = .done then (fun r => (true, r.2)) <$> own (.enter id fun _ => none) s else pure (false, s)
  | .tag id, s => do
    let (t, s) ← own (.tag id) s
    if t ≠ none then let _ ← stepping i run (.ready id)
    pure (t, s)
  | .commit id _ b, s => (fun | .commit cm padded => ((cm, padded), s) | _ => (0, s)) <$> stepping i run (.commit id b)
  | .«open» id b v, s => (fun | .seed sd => (sd, s) | _ => (0, s)) <$> stepping i run (.reveal id b v.cms v.sums)
  | .score id S n _, s => match x with
    | .inr (.score _ b _) => do
      let t ← offsets C id S n s.2
      pure ((if h : ∃ k, number b k = n then (s.2.scores (id, b, i)).elim 0 (· h.choose) else 0) - t i, s)
    | _ => pure (0, s)
  | .prove id n ct c o, s => match x, s.1 id with
    | .inr (.prove _ b k os), some p => do
      let t ← offsets C id p.set n s.2
      if (← stepping i run (.prove id b k (os + t - gap p.set i t))) = .refused then pure (false, s) else
        let (w, g) ← below C none (.inl (.inr (.inr (.tossOut p.seed i n)))) s.2
        let claim : FullClaim Γ := ⟨n, ct, c, w, p.lam, o, (p.coins n).link p.lam⟩
        pure (true, s.1, { g with ideal := { g.ideal with proved := update g.ideal.proved ((id, i, p.own.1), claim.shown) (some 0) } })
    | _, _ => pure (false, s)
  | .check id y, s => own (.check id y) s
  | .respond id S n ct c os, s => match x, s.1 id with
    | .inr (.answer _ b), some p => do
      let t ← offsets C id S n s.2
      let _ ← forMembers (S ∩ C) none fun l => do
        let (w, _) ← below C none (.inl (.inr (.inr (.tossOut p.seed l n)))) s.2
        let claim : FullClaim Γ := ⟨n, ct, c, w, p.lam, os l, (sent l).getD 0⟩
        let r := s.2.ideal.proved ((id, l, (p.lines l).1), claim.shown)
        move (.ideal (some l) (.prove id n ct c (os l + t l) (r.getD 0)))
      (fun | .response z => (z, s) | _ => (0, s)) <$> stepping i run (.answer id b)
    | _, _ => pure (0, s)
/-- After step 2 of a pool: if all honest members now hold the list of `p` and each commitment to a secret has a preimage in the table,
the simulator enters the cheaters in the check, asks for the toss and writes its tag. -/
def complete (k : Public) (st : Party Γ.ρ → State₂ Γ) (id : B32) (p : Round Γ) (g : Stand Γ) : OnCheck Γ (Stand Γ) :=
  if h : g.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ (st l).2 id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, g.table (.tossCommit id l (sd l)) = some (p.lines l).2.1 then do
    let g := { g with lists := update g.lists id (some p.lines) }
    let _ ← forMembers (p.set ∩ C) none fun l => do
      let _ ← move (.ideal (some l) (.join id p.set ((g.ideal.coins id).elim 0 (·.blocks))))
      move (.ideal (some l) (.enter id fun n => (g.leaf id l n).map (·.1)))
    let _ ← move (.ideal none (.toss id))
    let tag := (← move (.ideal none (.tag id))).join.getD 0
    let tr := take 64 (← move (.oracle (.inl k.pk.encode)))
    let z := Ora₂.toss tr id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, h.2.2.choose l))
    pure { g with table := update g.table z (some tag), tossed := update g.tossed tag (some id) }
  else pure g
/-- Before its own run of `control`, the simulator passes a command on, and it asks for the scores of a block. -/
def ahead (i : Party Γ.ρ) (run : ℕ) : Command (types Γ) ⊕ In Γ → Stand Γ → OnCheck Γ (Stand Γ)
  | .inl t, g => (fun _ => g) <$> move (.step i run (.inl t))
  | .inr (.score id b seeds), g => (fun | .scores o => { g with scores := update g.scores (id, b, i) (some o) } | _ => g) <$>
      stepping i run (.score id b seeds)
  | _, g => pure g
/-- How the simulator answers the moves of the adversary. -/
def standing (Qa Qs Qr : ℕ) (k : Public) : (x : Move (scheme₂ Γ)) → Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ →
    OnCheck Γ (x.Reply × Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ)
  | .oracle y, g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> below C none (.inl y) g.2.2
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, g.1, g.2.1, r.2)) <$> below C c (.inr x) g.2.2 else pure (none, g)
  | .step i run x, g => if i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then do
      let ((y, s), z) ← (outer i x (g.2.1 i)).serve (fun
        | .inl y, z => below C (some i) y z
        | .inr (sent, x, s), z => do
          let z ← ahead i run x z
          (fun r => ((r.1.1, (s.1.1, r.1.2, s.1.2.2), r.2.1), r.2.2)) <$>
            (control k i run x s.1.2.1).serve (relay C i run s.1.2.2.pair sent x) (s.2, z)) g.2.2
      let st := update g.2.1 i s
      let z ← match x with
        | .inr (.pool2 id _) => (s.2 id).elim (pure z) fun p => complete C k st id p z
        | _ => pure z
      pure (some (y, []), g.1.add (.step i run x y []), st, z)
    else pure (none, g)
/-- The adversary of the game over the check. -/
def realize {α : Type} (Qa Qs Qr : ℕ) (A : Adversary (scheme₂ Γ) α) : Adversary (scheme Γ) α := fun (pub, st) =>
  let pair (i l) := if l ∈ C then (st l).elim 0 (·.2.2.pair i) else 0
  Prod.fst <$> (A (pub, fun i => (st i).map (·, fun _ => none))).serve (standing C Qa Qs Qr pub.1)
    (⟨pub, C.toList.map .corrupt⟩, fun i => ((pub.1, {}, { key := ⟨0, 0⟩, pair := pair i }), fun _ => none), {})

/-! ## The claims -/
variable (n : Numbers) (Qr : ℕ) (A : Adversary (scheme₂ Γ) (Forgery (types Γ)))
/-- The chance of a forgery against Glaze with its pool. -/
def advantage₂ : ℝ := let M := model₂ Γ n.Qa n.Qs Qr; M.adv (world₂ Γ).env C (M.unapproved 0) A
/-- The adversary makes at most `q` oracle calls and `qM` other moves on each path. -/
def Counted₂ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
/-- The counts of the adversary over the check. -/
def Numbers.realized : Numbers := { n with q := n.q + 2 ^ 16 * n.qM, qM := 2 * n.qM }
/-- What the pool costs: collisions and late preimages, guessed secrets, salts and pair keys, false links or split views that pass,
and false totals. `Q` bounds all calls of the pool's oracles. -/
def poolLoss (N : ℕ) : ℝ := let Q : ℝ := n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * N ^ 2
  12 * Q ^ 2 / 2 ^ 513 + (3 * N + 2 * N.choose 2) * Q / 2 ^ 256 + 2 * Qr / (prime : ℝ) ^ 3 + n.Qa / (prime : ℝ) ^ 4
/-- **The pool realizes the check.** -/
def Realizes : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr A, Γ.ρ ∈ rows → #C < Γ.ρ.T → Counted₂ n A →
  advantage₂ C n Qr A ≤ advantage n C (realize C n.Qa n.Qs Qr A) + poolLoss n Qr Γ.ρ.N ∧
  Counted n.realized (realize C n.Qa n.Qs Qr A)
/-- A claim on the two layers joined, for the key-only forger `B` that runs both simulators. -/
def Joined (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : PieceSet Γ.ρ) (_B : Deal Γ.ρ → Public → P (Bytes × Sig))
    (_Bound : ℝ → Prop), Prop) : Prop :=
  ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A, Γ.Fits n → C ⊆ U.1 → Counted₂ n A →
    claim Γ n U (forger n.realized C U j (realize C n.Qa n.Qs Qr A))
      fun x => advantage₂ C n Qr A ≤ poolLoss n Qr Γ.ρ.N + n.realized.bound Γ.ρ.m x
/-- **Forgery against Glaze with its pool reduces to key-only forgery.** -/
def PoolToKeyOnly : Prop := Joined fun _ _ U B Bound => Bound (keyOnly (shownDeal U) B)
/-- **At `T = N` it reduces to MLWE and SelfTargetMSIS**, as in `ToLattices`. -/
def PoolToLattices : Prop := Joined fun Γ _ U B Bound => Γ.ρ.T = Γ.ρ.N → let known := (shownDeal U).map (·.1)
  Bound (World.rom.mlwe (gauss₂ 7.2 1.475) (fun a t => do
    let o ← sample known; accepting B o a (t + image a.2 o.secret)) + World.rom.stmsis65 (solving known B))
/-- **At `T < N` it reduces to grid MLWE and SelfTargetMSIS**, as in `ToGrid`. -/
def PoolToGrid : Prop := Joined fun Γ _ U B Bound => Γ.ρ.T < Γ.ρ.N → let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  Bound ((1 + 2⁻¹ ^ 16) * (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
    World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)))
/-- **At `T < N` it also reduces to MLWE with continuous errors and SelfTargetMSIS**, as in `ToContinuous`. -/
def PoolToContinuous : Prop := Joined fun Γ _ U B Bound => Γ.ρ.T < Γ.ρ.N → Bound (hardnessContinuous U B)
/-- The hash calls of the forger, `q + 3 · 2^16 qM + 2^16 + (64 (L + 1) + 2) Qa`. The two solvers add the few calls of one verification. -/
def PoolForgerCounts : Prop := Joined fun _ n _ B _ =>
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)

end Glaze.Game
