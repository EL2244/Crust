import Ml87.Glaze.Joined.Statement.Protocol
-- A copy of `Glaze.Joined.Statement.Pool` at the constants of ML-DSA-87.
/-! # The joined form with its pool: List, Toss, Link and Check over an ideal session and an ideal board

Section 6 of specs/glaze-joined.md. The parties run the same `control` and `operate` as over the ideal check. Each call of the check is now answered by the party itself (`adapt`). Two ideal resources remain.

* **The session** stands for the engine, and is a parameter (`Session`). For each quartet it deals four coins and four plain values `μ` in shares, and its final check passes on one view (lists,
  secrets, columns, links and ties) with true links. `early` deals at List: the adversary names every share but those of one honest member, and a share for the coordinator, and the values are drawn after
  that. `late` is the form that the engine's theorem gives: the adversary names the links and, before the last honest secret opens, the part of each value that honest members do not hold. The coins are
  drawn at the pass, and a member takes its shares only then. `Statement/Early` takes `early` to `late`. `Statement/Engine` has the engine itself, and takes it to `late`.
* **The board** stands for the argument, in the form that lemma A3 gives it. A node binds the values of one block, and a digest those of a key block. The board draws the nodes of a party that commits, and the
  network may bind nodes of its own. A node that binds nothing when a party accepts it binds nothing ever after. The board takes a proof from the caller that bound the node if the relation holds, and tells
  anyone which statements were proved. On a node that the network put at the place of an honest party it takes any statement. For the proof of an honest party it runs the test of shortness by the
  rule `τ` and shows the kept trial (`Statement/Trials`).

The network names each pool, and a name serves once. A refused step of a pool changes nothing, where the specification ends the session. The hedge, the count of starts and the refusal of the last name are
outside, since honest draws are fresh. The toss hashes the key digest `tr`, the steering name, the name of the pool, the lists and the secrets, where the specification hashes `g`, the steering
name, the digest of the session and the secrets. So members with one list and unlike digests get one toss here, and such a pool does not pass. `turn` stands for three hashes of the specification, and an
answer holds the words and coins that its streams keep. The start test on pair keys is left out. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
variable {Γ : Setting}

/-! ## Values -/
/-- The four coins of a quartet and `μ`, or shares of them. -/
abbrev Quartet := Four × Four
def Line.quartet (L : Line) : PMF Quartet := do pure (← each 4 fun _ => L.coin.map fun E => (E.1 : Score), ← Common.unif Four)
/-- `ζ_j = ψ^(2j + 1)` for `ψ` of order 512, and `κ̂`, the values of `κ` at 128 of these roots. -/
def zeta (j : ℕ) : Score := (148483674554 ^ 256) ^ (2 * j + 1)
def hat (κ : Fin 128 → ℤ) (j : Fin 128) : Score := ∑ t, selfAdjoint κ t * zeta j ^ t.val
/-- The matrix `Υ` of a tie. -/
abbrev Tie := Matrix (Fin 4) (Fin 128) Score
/-- What a member lists: the nodes of its blocks, the digest of its key block, and the commitment to its secret. -/
structure Listed where (nodes : List Seed) (key : Seed) (commit : Dig)
instance : Zero Listed := ⟨⟨[], 0, 0⟩⟩
/-- What a node binds: `κ̂` and `ν` as residues, and a leaf for each attempt. The field `κ` of a leaf is not read. -/
structure Sheet where (hat : Fin 128 → Score) (ν : Four) (leaf : ℕ → Option Leaf)
/-- The statement of a proof on a block. -/
structure FullClaim (Γ : Setting) where (n : ℕ) (ct : Dig) (pick : Dig × Chal) (w : Twist Γ.R) (lam : Columns) (Υ : Tie) (t : Four) (o : Score) (link : Four) (row : ℕ)
/-- What a proof hashes of its statement. The rounded matrix stands for the rotation, and the number of the row for its record. -/
structure Shown where
  (n : ℕ) (ct : Dig) (pick : Dig × Chal) (O : Fin 257 → Fin 257 → ℤ) (shifts : Shifts) (lam : Columns) (Υ : Tie) (t : Four) (o : Score) (link : Four) (row : ℕ)
def FullClaim.shown (s : FullClaim Γ) : Shown := ⟨s.n, s.ct, s.pick, s.w.1.rounded, s.w.2, s.lam, s.Υ, s.t, s.o, s.link, s.row⟩
/-- The relation on a block. The direction is short, link and tie hold, and if `κ̂` comes from a `κ` in range, the score meets the relation in integers. -/
def Sheet.Proves (y : Sheet) (x : Leaf) (s : FullClaim Γ) (r : ℤ) : Prop :=
  y.leaf s.n = some x ∧ ∑ t, x.entry.a t ^ 2 ≤ (x.entry.d * 4101) ^ 2 ∧ s.link = linkOf s.lam x.E x.μ ∧ s.t = y.ν + s.Υ *ᵥ y.hat ∧
  ∀ κ, Short κ → Joined.hat κ = y.hat → { x.entry with κ }.Proves (Γ.line s.row) s.w s.pick.2 r (s.o - x.E (Fin.ofNat _ s.n))
/-- The statement of a proof on a key block, and its relation. -/
structure KeyClaim where (seed : Dig) (Υ : Tie) (t : Four)
def KeyClaim.Holds (s : KeyClaim) (x : (Fin 128 → ℤ) × Four) : Prop := Short x.1 ∧ s.t = x.2 + s.Υ *ᵥ hat x.1
/-- What the test of shortness shows: the count of trials, and the matrix `G` and the vector `z` of the kept one. -/
abbrev Trial := ℕ × Matrix (Fin 70) (Fin 257) ℤ × (Fin 70 → ℤ)
/-- How the test runs on a direction. It gives nothing if no trial is kept. -/
abbrev Testing := (Fin 257 → ℤ) → PMF (Option Trial)

/-! ## Oracles of the pool -/
inductive Ora₂ (Γ : Setting)
  | tossCommit (id : Sid) (i : Party Γ.ρ) (s : B32)
  | toss (tr : Bytes) (sn : ℕ × Dig) (id : Sid) (lines : Party Γ.ρ → Option Listed) (secrets : Party Γ.ρ → Option B32)
  | link (seed : Dig) | tie (seed : Dig) (i : Party Γ.ρ) | turn (seed : Dig) (i : Party Γ.ρ) (b : ℕ) | shifts (seed : Dig) (i : Party Γ.ρ) (n : ℕ)
  | pads (key : B32) (id : Sid) (i l : Party Γ.ρ) (g : ℕ)
abbrev Ora₂.Ans : Ora₂ Γ → Type
  | tossCommit .. | toss .. => Dig | link _ => Columns | tie .. => Tie | turn .. => Turn Γ.R | shifts .. => Shifts | pads .. => Quartet
def Ora₂.law : (z : Ora₂ Γ) → PMF z.Ans
  | tossCommit .. | toss .. => Common.unif Dig | link _ => Common.unif Columns | tie .. => Common.unif (Fin 4 → Fin 128 → Score) | turn .. => turning Γ.R
  | shifts .. => Common.unif Shifts | pads .. => Common.unif Quartet
/-- All typed oracles. -/
abbrev Typed (Γ : Setting) : Ora Γ ⊕ Ora₂ Γ → Type := Two Ora.Ans Ora₂.Ans
abbrev world₂ (Γ : Setting) : World := .romWith (V := Typed Γ) fun | .inl z => z.law | .inr z => z.law
abbrev Hashes₂ (Γ : Setting) : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Type := Two (fun _ => Out) (Typed Γ)
/-- The steering name: the number of the row and a digest. -/
def Order.sn (B : Order Γ) : ℕ × Dig := (B.row, B.name)
/-- The order without its file, as a session reads it. -/
def Order.bare (B : Order Γ) : Order Γ := { B with file := [] }

/-! ## The session -/
/-- What the last digest of a session fixes beside its name. -/
structure Transcript (Γ : Setting) where
  (lines : Party Γ.ρ → Option Listed) (secrets : Party Γ.ρ → Option B32) (lam : Columns) (links : List Four) (ties : Party Γ.ρ → Option Four)
/-- The calls of a member: at List, Toss, Link and Check, and at the end of the final check. -/
inductive Run (Γ : Setting)
  | take (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) | «seal» (id : Sid) (lines : Party Γ.ρ → Option Listed)
  | «open» (id : Sid) (secrets : Party Γ.ρ → Option B32) (lam : Columns) | vouch (id : Sid) (v : Transcript Γ) | passed (id : Sid)
abbrev Run.Ans : Run Γ → Type | take .. | passed _ => Option (ℕ → Quartet) | «seal» .. | «open» .. | vouch .. => Unit
def Run.refuse : (x : Run Γ) → x.Ans | take .. | passed _ => none | «seal» .. | «open» .. | vouch .. => ()
/-- What deals the coins: a state, the calls of the network and those of members, where `bad` holds of the corrupt parties. If `late` holds, a member uses the shares that it gets at the pass, and else
those that it took at List. -/
structure Session (Γ : Setting) where
  (State Net : Type) (Reply : Net → Type) (start : PMF State) (late : Bool)
  net : (Party Γ.ρ → Prop) → (x : Net) → State → PMF (Reply x × State)
  own : (Party Γ.ρ → Prop) → Party Γ.ρ → (x : Run Γ) → State → PMF (x.Ans × State)
/-- One session that deals at List, with the member `last` whose shares are not named, and the view on which each member ran the final check. -/
structure Coins (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (last : Party Γ.ρ) (named : ℕ → Party Γ.ρ → Quartet)
  (taken : Finset (Party Γ.ρ) := ∅) (values : Option (ℕ → Quartet) := none) (vouched : Party Γ.ρ → Option (Transcript Γ) := fun _ => none)
/-- The values of all quartets, and the share of a member. The named entry at `last` is the share of the coordinator, which no member holds. -/
def Coins.deal (p : Coins Γ) : PMF (ℕ → Quartet) := padWith 0 <$> each p.order.quartets fun _ => p.order.line.quartet
def Coins.share (p : Coins Γ) (x : ℕ → Quartet) (i : Party Γ.ρ) (g : ℕ) : Quartet := if i = p.last then x g - ∑ l ∈ p.set, p.named g l else p.named g i
/-- The network may make a session for a set of the size of its row, fewer than `2¹⁷` attempts, and an honest member `last`. -/
def Makes (bad : Party Γ.ρ → Prop) (S : Finset (Party Γ.ρ)) (B : Order Γ) (last : Party Γ.ρ) : Prop := #S = B.line.T' ∧ B.size < 2 ^ 17 ∧ last ∈ S ∧ ¬ bad last
/-- **The session that deals at List.** The network makes it under a new name. -/
abbrev early (Γ : Setting) : Session Γ where
  State := Sid → Option (Coins Γ)
  Net := Sid × Finset (Party Γ.ρ) × Order Γ × Party Γ.ρ × (ℕ → Party Γ.ρ → Quartet)
  Reply _ := Unit
  start := pure fun _ => none
  late := false
  net bad | (id, S, B, last, named), z => pure ((), if z id = none ∧ Makes bad S B last then update z id (some { set := S, order := B, last, named }) else z)
  own bad i
    | .take id S B, z => (z id).elim (pure (none, z)) fun p => if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken then
        (p.values.elim p.deal pure).map fun x => (some (p.share x i), update z id (some { p with taken := insert i p.taken, values := some x })) else pure (none, z)
    | .vouch id v, z => pure ((), update z id ((z id).map fun p => { p with vouched := update p.vouched i ((p.vouched i).or (some v)) }))
    | .passed id, z => pure (do
        let p ← z id; let v ← p.vouched i; let x ← p.values
        if (∀ l ∈ p.set, ¬ bad l → p.vouched l = some v) ∧ v.links = (List.range p.order.quartets).map fun g => linkOf v.lam (x g).1 (x g).2 then some (p.share x i) else none, z)
    | x, z => pure (x.refuse, z)
/-- One session that deals at the pass. `due` is the part of each value that the honest members do not hold. The network admits members, and it may read what each member said to the session. -/
structure Late (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (last : Party Γ.ρ) (admitted taken sealed : Finset (Party Γ.ρ) := ∅) (due : Option (ℕ → Quartet) := none)
  (lines : Party Γ.ρ → Option (Party Γ.ρ → Option Listed) := fun _ => none) (opened : Party Γ.ρ → Option ((Party Γ.ρ → Option B32) × Columns) := fun _ => none)
  (vouched : Party Γ.ρ → Option (Transcript Γ) := fun _ => none) (shares : Option (Party Γ.ρ → ℕ → Quartet) := none)
inductive Late.Net (Γ : Setting)
  | make (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (last : Party Γ.ρ) | admit (id : Sid) (A : Finset (Party Γ.ρ)) | name (id : Sid) (due : ℕ → Quartet)
  | look (id : Sid) | finish (id : Sid) (named : Party Γ.ρ → ℕ → Quartet)
abbrev Late.Net.Reply : Late.Net Γ → Type | .look _ => Option (Late Γ) | .make .. | .admit .. | .name .. | .finish .. => Unit
/-- The values at the pass: the coins are drawn, and each link gives its mask. -/
def Late.values (p : Late Γ) (v : Transcript Γ) : PMF (ℕ → Quartet) :=
  padWith 0 <$> each p.order.quartets fun g => p.order.line.quartet.map fun x => (x.1, v.links.getD g 0 - linkOf v.lam x.1 0)
/-- The shares at the pass. The member `last` gets each value less `due` and the named shares of the other honest members. -/
def Late.dealt (p : Late Γ) (bad : Party Γ.ρ → Prop) (due : ℕ → Quartet) (named : Party Γ.ρ → ℕ → Quartet) (x : ℕ → Quartet) (i : Party Γ.ρ) (g : ℕ) : Quartet :=
  if i = p.last then x g - due g - ∑ l ∈ p.set.erase i with ¬ bad l, named l g else named i g
/-- **The session that deals at the pass.** -/
abbrev late (Γ : Setting) : Session Γ where
  State := Sid → Option (Late Γ)
  Net := Late.Net Γ
  Reply := Late.Net.Reply
  start := pure fun _ => none
  late := true
  net bad
    | .make id S B last, z => pure ((), if z id = none ∧ Makes bad S B last then update z id (some { set := S, order := B, last }) else z)
    | .admit id A, z => pure ((), update z id ((z id).map fun p => { p with admitted := p.admitted ∪ A }))
    | .look id, z => pure ((z id).map fun p => { p with shares := none }, z)
    | .name id due, z => pure ((), update z id ((z id).map fun p => if ∃ l ∈ p.set, ¬ bad l ∧ l ∉ p.sealed then { p with due := some due } else p))
    | .finish id named, z => (do pure (← z id, ← (← z id).due, ← (← z id).vouched (← z id).last) : Option _).elim (pure ((), z)) fun (p, due, v) =>
        if p.shares = none ∧ ∀ l ∈ p.set, ¬ bad l → p.vouched l = some v then
          (p.values v).map fun x => ((), update z id (some { p with shares := some (p.dealt bad due named x) }))
        else pure ((), z)
  own _ i
    | .take id S B, z => pure ((z id).elim (none, z) fun p => if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∈ p.admitted ∧ i ∉ p.taken then
        (some 0, update z id (some { p with taken := insert i p.taken })) else (none, z))
    | .seal id lines, z => pure ((), update z id ((z id).map fun p => if i ∈ p.taken then
        { p with sealed := insert i p.sealed, lines := update p.lines i ((p.lines i).or (some lines)) } else p))
    | .open id secrets lam, z => pure ((), update z id ((z id).map fun p => if i ∈ p.sealed then { p with opened := update p.opened i ((p.opened i).or (some (secrets, lam))) } else p))
    | .vouch id v, z => pure ((), update z id ((z id).map fun p => if (p.opened i).map (·.2) = some v.lam ∧ v.links.length = p.order.quartets then
        { p with vouched := update p.vouched i ((p.vouched i).or (some v)) } else p))
    | .passed id, z => pure ((z id).bind fun p => (p.vouched i).bind fun _ => p.shares.map (· i), z)

/-! ## The board -/
/-- A node under its name (pool, party and block), and the digest of a key block under its name. -/
abbrev Node (Γ : Setting) := Sid × Party Γ.ρ × ℕ × Seed
abbrev KeyRoot (Γ : Setting) := Sid × Party Γ.ρ × Seed
/-- For each string, who bound it and to what, or `some none` if it binds nothing, and the statements that were proved. -/
structure Board (Γ : Setting) where
  bound : Node Γ → Option (Option (Option (Party Γ.ρ) × Sheet)) := fun _ => none
  keyed : KeyRoot Γ → Option (Option (Option (Party Γ.ρ) × (Fin 128 → ℤ) × Four)) := fun _ => none
  proved : Node Γ × Shown → Option ℤ := fun _ => none
  tied : Set (KeyRoot Γ × KeyClaim) := ∅
inductive Post (Γ : Setting)
  | commit (id : Sid) (blocks : ℕ) (κ : Fin 128 → ℤ) (ν : Four) (e : ℕ → Option Leaf)
  | bind (id : Sid) (l : Party Γ.ρ) (x : Listed) (y : ℕ → Option Sheet) (k : Option ((Fin 128 → ℤ) × Four))
  | accept (id : Sid) (l : Party Γ.ρ) (x : Listed) | prove (r : Node Γ) (s : FullClaim Γ) (radius : ℤ) (mine : Option Quartet) | verify (r : Node Γ) (s : FullClaim Γ)
  | proveKey (r : KeyRoot Γ) (s : KeyClaim) | verifyKey (r : KeyRoot Γ) (s : KeyClaim)
abbrev Post.Ans : Post Γ → Type
  | commit .. => List Seed × Seed | bind .. | accept .. => Unit | prove .. => Option Trial | verify .. | proveKey .. | verifyKey .. => Bool
/-- The sheet with the shares `u` in all leaves. -/
def Sheet.holding (y : Sheet) (u : Quartet) : Sheet := { y with leaf := fun n => (y.leaf n).map fun x => { x with E := u.1, μ := u.2 } }
/-- The board. A party commits to whole directions. Only the proofs of honest parties run the test, and over a late session such a party hands in its shares with the proof. -/
def board (τ : Testing) (bad : Party Γ.ρ → Prop) : Option (Party Γ.ρ) → (x : Post Γ) → Board Γ → PMF (x.Ans × Board Γ)
  | c, .commit id B κ ν e, z => c.elim (pure (([], 0), z)) fun i => (Common.unif ((Fin B → Seed) × Seed)).map fun x =>
      let y : Sheet := ⟨hat κ, ν, fun n => (e n).map fun l => { l with entry.d := 1 }⟩
      ((List.ofFn x.1, x.2), { z with
        bound := fun r => if r.1 = id ∧ r.2.1 = i ∧ (List.ofFn x.1)[r.2.2.1]? = some r.2.2.2 then (z.bound r).or (some (some (c, y))) else z.bound r
        keyed := update z.keyed (id, i, x.2) ((z.keyed (id, i, x.2)).or (some (some (c, κ, ν)))) })
  | c, .bind id l x y k, z => pure ((), if c = none then { z with
      bound := fun r => if r.1 = id ∧ r.2.1 = l ∧ x.nodes[r.2.2.1]? = some r.2.2.2 then (z.bound r).or ((y r.2.2.1).map fun y => some (c, y)) else z.bound r
      keyed := update z.keyed (id, l, x.key) ((z.keyed (id, l, x.key)).or (k.map fun k => some (c, k))) } else z)
  | _, .accept id l x, z => pure ((), { z with
      bound := fun r => if r.1 = id ∧ r.2.1 = l ∧ x.nodes[r.2.2.1]? = some r.2.2.2 then (z.bound r).or (some none) else z.bound r
      keyed := update z.keyed (id, l, x.key) ((z.keyed (id, l, x.key)).or (some none)) })
  | c, .prove r s radius mine, z =>
    let note (t : Option Trial) := (t, if t = none then z else { z with proved := update z.proved (r, s.shown) (some radius) })
    if h : ∃ x, ∃ y, z.bound r = some (some (c, y)) ∧ (if ∃ i ∈ c, ¬ bad i then mine.elim y y.holding else y).Proves x s radius then
      (if ∃ i ∈ c, ¬ bad i then τ h.choose.entry.a else pure (some 0)).map note
    else pure (note (if c = none ∧ ¬ bad r.2.1 ∧ ∀ i y, z.bound r ≠ some (some (some i, y)) then some 0 else none))
  | _, .verify r s, z => pure (z.proved (r, s.shown) ≠ none, z)
  | c, .proveKey r s, z =>
    let ok := (∃ x, z.keyed r = some (some (c, x)) ∧ s.Holds x) ∨ c = none ∧ ¬ bad r.2.1 ∧ ∀ i x, z.keyed r ≠ some (some (some i, x))
    pure (ok, if ok then { z with tied := insert (r, s) z.tied } else z)
  | _, .verifyKey r s, z => pure ((r, s) ∈ z.tied, z)
/-- The calls of a party's code, and all calls of the two resources. -/
abbrev Ask₂ (Γ : Setting) := Run Γ ⊕ Post Γ
abbrev Ask₂.Ans : Ask₂ Γ → Type := Two Run.Ans Post.Ans
abbrev Session.Ans (S : Session Γ) : S.Net ⊕ Ask₂ Γ → Type := Two S.Reply Ask₂.Ans
abbrev Ideal (S : Session Γ) := S.State × Board Γ
/-- The two resources side by side. -/
def ideal₂ (τ : Testing) (S : Session Γ) (bad : Party Γ.ρ → Prop) (c : Option (Party Γ.ρ)) : (x : S.Net ⊕ Ask₂ Γ) → Ideal S → PMF (S.Ans x × Ideal S)
  | .inl x, z => (S.net bad x z.1).map fun r => (r.1, r.2, z.2)
  | .inr (.inl x), z => c.elim (pure (x.refuse, z)) fun i => (S.own bad i x z.1).map fun r => (r.1, r.2, z.2)
  | .inr (.inr x), z => (board τ bad c x z.2).map fun r => (r.1, z.1, r.2)

/-! ## The steps of a pool -/
/-- A pool at a party. `step` is the number of the last step that it took, `coins` holds the padded shares, `pads` their pads, and `trial` what the test of its last proof showed. -/
structure Round (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (order : Order Γ) (coins : ℕ → Quartet) (pads : ℕ → Quartet := 0) (late : Bool := false) (step : ℕ := 0) (κ : Fin 128 → ℤ := 0) (ν : Four := 0)
  (own : Listed := 0) (secret : B32 := 0) (lines : Party Γ.ρ → Listed := 0) (secrets : Party Γ.ρ → B32 := 0) (seed : Dig := 0) (lam : Columns := 0)
  (tie : Four := 0) (links : List Four := []) (ties : Party Γ.ρ → Four := 0) (trial : Trial := 0)
/-- The share of the link of quartet `g`, and the node of member `l` for attempt `n`. -/
def Round.link (p : Round Γ) (g : ℕ) : Four := linkOf p.lam (p.coins g).1 (p.coins g).2
def Round.node (p : Round Γ) (id : Sid) (l : Party Γ.ρ) (n : ℕ) : Node Γ := (id, l, n / p.order.K, (p.lines l).nodes.getD (n / p.order.K) 0)
/-- The requests. At Check and Answer the network may mark the proofs of some members as failed. -/
inductive In₂ (Γ : Setting)
  | list (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) | toss (id : Sid) (lines : Party Γ.ρ → Listed) | link (id : Sid) (secrets : Party Γ.ρ → B32)
  | check (id : Sid) (links : List Four) (ties : Party Γ.ρ → Four) (marked : Party Γ.ρ → Bool) | ready (id : Sid)
  | commit (id : Sid) (b : ℕ) | reveal (id : Sid) (b : ℕ) (e : Dig) | score (id : Sid) (b : ℕ) (picks : Block Γ Dig)
  | prove (id : Sid) (b k : ℕ) (sum : Pad 11) (path : List Dig) (seeds : Party Γ.ρ → B32) (os : Party Γ.ρ → Score)
  | answer (id : Sid) (b : ℕ) (ls : Party Γ.ρ → Four) (marked : Party Γ.ρ → Bool)
inductive Said₂ (Γ : Setting)
  | inner (y : Said Γ) | listed (x : Listed) | secret (s : B32) | links (l : List Four) (tie : Four) | proved (link : Four) (trial : Trial)
abbrev Calls₂ (Γ : Setting) := Prog ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) (Two (Hashes₂ Γ) Ask₂.Ans)
def ora₂ (z : Ora₂ Γ) : Calls₂ Γ z.Ans := call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inr (.inr z)))
def run₂ (x : Run Γ) : Calls₂ Γ x.Ans := call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inr (.inl x))
def post₂ (x : Post Γ) : Calls₂ Γ x.Ans := call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inr (.inr x))
abbrev Rounds (Γ : Setting) := Sid → Option (Round Γ)
/-- The statement `x` in the view of the pool `p`, with the tie that the party kept. -/
def Round.claim {M : Type → Type 1} [Monad M] (ora : (z : Ora₂ Γ) → M z.Ans) (p : Round Γ) (x : Claimed Γ) : M (FullClaim Γ) := do
  pure ⟨x.n, x.ct, x.pick, (← ora (.turn p.seed x.who (x.n / p.order.K)), ← ora (.shifts p.seed x.who x.n)), p.lam, ← ora (.tie p.seed x.who), p.ties x.who, x.o, x.link, p.order.row⟩
/-- How party `i` with the pair keys `pair` answers a call of the check. -/
def adapt (late : Bool) (i : Party Γ.ρ) (pair : Party Γ.ρ → B32) (marked : Party Γ.ρ → Bool) :
    (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Rounds Γ → Calls₂ Γ (Two (Hashes Γ) Ask.Ans x × Rounds Γ)
  | .inl (.inl x), s => (·, s) <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl x))
  | .inl (.inr z), s => (·, s) <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inr (.inl z)))
  | .inr (.join id S B), s => do
    let some u ← run₂ (.take id S B.bare) | pure (false, s)
    let r ← each B.quartets fun g => forMembers (S.erase i) 0 fun l => ora₂ (.pads (pair l) id (min i l) (max i l) g)
    let pads := padWith 0 fun g => signed S i (r g)
    pure (true, update s id (some { set := S, order := B, coins := u + pads, pads, late }))
  | .inr x, s => match x, s x.pool with
    | .enter id e, some p => do
      let κ := (e 0).elim 0 (·.entry.κ); let ν ← sample (Common.unif Four)
      let (nodes, key) ← post₂ (.commit id p.order.blocks κ ν fun n => (e n).map fun x => ⟨x.entry, (p.coins (n / 4)).1, (p.coins (n / 4)).2⟩)
      let secret ← sample (Common.unif B32)
      pure ((), update s id (some { p with step := 1, κ, ν, secret, own := ⟨nodes, key, ← ora₂ (.tossCommit id i secret)⟩ }))
    | .tag _, some p => pure (if p.step = 5 then some (p.seed, p.lam) else none, s)
    | .spin _ b, some p => do
      let w ← ora₂ (.turn p.seed i b); let δ ← each p.order.K fun k => ora₂ (.shifts p.seed i (p.order.number b k))
      pure (some fun _ => (w, padWith 0 δ), s)
    | .share _ n, some p => pure (some ((p.coins (n / 4)).1 (Fin.ofNat _ n)), s)
    | .link _ g, some p => pure (p.links[g]?.map (·, fun _ => p.link g), s)
    | .prove id x r, some p => do
      let t ← post₂ (.prove (p.node id i x.n) (← p.claim ora₂ x) r (if p.late then some (p.coins (x.n / 4)) else none))
      pure (t.isSome, update s id (some { p with trial := t.getD 0 }))
    | .check id x, some p => if marked x.who then pure (false, s) else do (·, s) <$> post₂ (.verify (p.node id x.who x.n) (← p.claim ora₂ x))
    | x, _ => pure (x.refuse, s)
/-- Toss, Link, Check and the end of the final check at party `i`, with the key hash `tr`. A refused step gives `none`. -/
def Round.next (tr : Bytes) (i : Party Γ.ρ) (p : Round Γ) : In₂ Γ → Calls₂ Γ (Option (Said₂ Γ × Round Γ))
  | .toss id lines => if p.step = 1 ∧ lines i = p.own ∧ ∀ l ∈ p.set, (lines l).nodes.length = p.order.blocks then do
      let _ ← forMembers p.set () fun l => post₂ (.accept id l (lines l))
      run₂ (.seal id (onSet p.set lines))
      pure (some (.secret p.secret, { p with step := 2, lines }))
    else pure none
  | .link id secrets => do
    let cms ← forMembers p.set 0 fun l => ora₂ (.tossCommit id l (secrets l))
    if p.step = 2 ∧ ∀ l ∈ p.set, cms l = (p.lines l).commit then
      let seed ← ora₂ (.toss tr p.order.sn id (onSet p.set p.lines) (onSet p.set secrets)); let lam ← ora₂ (.link seed)
      let Υ : Tie ← ora₂ (.tie seed i); let tie := p.ν + Υ *ᵥ hat p.κ
      let p := { p with step := 3, secrets, seed, lam, tie }
      if ← post₂ (.proveKey (id, i, p.own.key) ⟨seed, Υ, tie⟩) then
        run₂ (.open id (onSet p.set secrets) lam)
        pure (some (.links ((List.range p.order.quartets).map p.link) tie, p))
      else pure none
    else pure none
  | .check id links ties marked => if p.step = 3 ∧ ties i = p.tie ∧ links.length = p.order.quartets then do
      let ok ← forMembers (before p.set i) true fun l => if marked l then pure false else do
        post₂ (.verifyKey (id, l, (p.lines l).key) ⟨p.seed, ← ora₂ (.tie p.seed l), ties l⟩)
      if ∀ l, ok l then
        run₂ (.vouch id ⟨onSet p.set p.lines, onSet p.set p.secrets, p.lam, links, onSet p.set ties⟩)
        pure (some (.inner .done, { p with step := 4, links, ties }))
      else pure none
    else pure none
  | .ready id => if p.step = 4 then (·.map fun u => (.inner .done, { p with step := 5, coins := if p.late then u + p.pads else p.coins })) <$> run₂ (.passed id)
    else pure none
  | _ => pure none
abbrev State₂ (Γ : Setting) := (scheme Γ).State × Rounds Γ
/-- A step of the protocol over the check, with the party's own answers to the calls of the check. -/
def inner (late : Bool) (i : Party Γ.ρ) (run : ℕ) (marked : Party Γ.ρ → Bool) (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) : Calls₂ Γ (Said Γ × State₂ Γ) :=
  (fun r => (r.1.1.1, r.1.2, r.2)) <$> ((scheme Γ).step i run x () s.1).serve (adapt late i s.1.2.2.pair marked) s.2
/-- A call of a step over the check: the marked proofs, the input and the state. -/
abbrev Inner (Γ : Setting) := (Party Γ.ρ → Bool) × (Command (types Γ) ⊕ In Γ) × State₂ Γ
abbrev Steps.Ans (Γ : Setting) : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → Type := Two (Two (Hashes₂ Γ) Ask₂.Ans) fun _ => Said Γ × State₂ Γ
/-- The steps of party `i`, which call the steps over the check. A pool with no block, on a set of another size than its row's, or of `2¹⁷` attempts or more is refused. -/
def outer (i : Party Γ.ρ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Prog _ (Steps.Ans Γ) (Said₂ Γ × State₂ Γ) :=
  let inner (marked x s) : Prog _ (Steps.Ans Γ) (Said Γ × State₂ Γ) := call (R := Steps.Ans Γ) (.inr (marked, x, s))
  let plain (x s) := (fun r => (Said₂.inner r.1, r.2)) <$> inner (fun _ => true) x s
  let pool (id : Sid) (x : In₂ Γ) : Prog _ (Steps.Ans Γ) (Said₂ Γ × State₂ Γ) :=
    Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <| (s.2 id).elim (pure (.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr i x
  match x with
  | .inl t => plain (.inl t) s
  | .inr (.list id S B) => if B.blocks = 0 ∨ #S ≠ B.line.T' ∨ 2 ^ 17 ≤ B.size then pure (.inner .refused, s) else
      (fun r => (if r.1 = .done then .listed ((r.2.2 id).elim 0 (·.own)) else .inner .refused, r.2)) <$> inner (fun _ => true) (.inr (.join id S B)) s
  | .inr (.toss id x) => pool id (.toss id x) | .inr (.link id x) => pool id (.link id x) | .inr (.check id x y z) => pool id (.check id x y z)
  | .inr (.ready id) => do plain (.inr (.ready id)) (← pool id (.ready id)).2
  | .inr (.commit id b) => plain (.inr (.commit id b)) s
  | .inr (.reveal id b e) => plain (.inr (.reveal id b e)) s
  | .inr (.score id b picks) => plain (.inr (.score id b picks)) s
  | .inr (.prove id b k sum path seeds os) => (fun r => (match r.1 with | .proved ℓ => .proved ℓ ((r.2.2 id).elim 0 (·.trial)) | y => .inner y, r.2)) <$>
      inner (fun _ => true) (.inr (.prove id b k sum path seeds os)) s
  | .inr (.answer id b ls marked) => (fun r => (.inner r.1, r.2)) <$> inner marked (.inr (.answer id b ls)) s
def step₂ (late : Bool) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (outer i x s).via fun | .inl y => call y | .inr y => inner late i run y.1 y.2.1 y.2.2

/-- The joined form over the session `S` and an ideal board, whose test runs by the rule `τ`. -/
abbrev scheme₂ (Γ : Setting) (τ : Testing) (S : Session Γ) : Scheme (types Γ) (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ) where
  In := In₂ Γ
  Out := Said₂ Γ
  State := State₂ Γ
  Shared := Ideal S
  Ask := S.Net ⊕ Ask₂ Γ
  Ans := S.Ans
  setup := do let r ← dealing; pure (r.1, fun i => (r.2 i, fun _ => none), ← sample S.start, {})
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s := (fun r => ((r.1, []), r.2)) <$> (step₂ S.late i run x s).via fun
    | .inl y => call (R := Two (Hashes₂ Γ) S.Ans) (.inl y) | .inr y => call (R := Two (Hashes₂ Γ) S.Ans) (.inr (.inr y))
  ideal bad c x z := sample (ideal₂ τ S bad c x z)
  verify _ key M σ := accepts (world₂ Γ).hash 75 key M σ
/-- The same caps as over the check. The cap `Qa` counts the attempts of each pool that an honest party was asked to join, once for each identifier and order, refused requests too. All requests under one steering name give one file, which `Statement/Names` pays for. -/
def model₂ (Γ : Setting) (τ : Testing) (S : Session Γ) (Qa Qs : ℕ) : Model (scheme₂ Γ τ S) :=
  let joins (w : Log (scheme₂ Γ τ S)) := w.events.filterMap fun | .step _ _ (.inr (.list id _ B)) _ _ => some (id, B) | _ => none
  let answers (w : Log (scheme₂ Γ τ S)) := w.events.filterMap fun | .step _ _ (.inr (.answer id b ..)) (.inner (.response _)) _ => some (id, b) | _ => none
  { Model.static fun c => c.T - 1 with
    allows w _ _
      | .inr (.list id _ B) => ∑ p ∈ insert (id, B) (joins w).toFinset, p.2.size ≤ Qa ∧ ∀ p ∈ joins w, p.2.sn = B.sn → p.2.file = B.file
      | .inr (.answer id b ..) => #(insert (id, b) (answers w).toFinset) ≤ Qs
      | _ => True }

end Glaze.Game.Joined
