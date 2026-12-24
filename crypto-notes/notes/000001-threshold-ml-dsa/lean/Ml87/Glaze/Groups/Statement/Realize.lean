import Ml87.Glaze.Groups.Statement.Numbers
-- A copy of `Ml87.Glaze.Joined.Statement.Realize` for keys on small groups.
/-! # The joined form with its pool: the pool realizes the ideal check

Lemma A7 of proofs/glaze-joined.md over the session that deals at the pass (`late`) and the ideal board. `realize` turns an adversary of the protocol with its pool into one over the ideal check, and runs it
once. It runs the steps of each pool by their code, on coins and pads of its own and with no `κ`. When the last honest secret of a common list opens, it reads the cheaters' secrets from its table and their
values from the board, enters these in the check, asks for the toss, and writes tag and columns as the toss seed and its columns. At the pass it names the shares of the links, which read no coin. It passes
the steps after the pool on unchanged. Its search for preimages is a look-up in its own table.

The claim holds for each test of shortness that reads no direction. It bounds forgery alone, under static corruption. A false total costs nothing here, since the check takes the shares that cheaters enter. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-- What the simulator keeps beside the states of the parties: its oracles (`hidden` has the pads of honest pairs) and resources, the pool of each tag, the complete lists, and the scores that the parties
over the check sent. -/
structure Stand (Γ : Setting) where
  (table hidden : (z : Ora₂ Γ) → Option z.Ans := fun _ => none) (ideal : Ideal (late Γ) := (fun _ => none, {}))
  (tossed : Dig → Option Sid := fun _ => none) (lists : Sid → Option (Party Γ.ρ → Listed) := fun _ => none)
  (scores : Sid × ℕ × Party Γ.ρ → Option (Block Γ Score) := fun _ => none)
/-- A program that makes moves in the game over the check. -/
abbrev OnCheck (Γ : Setting) := Prog (Move (scheme Γ)) Move.Reply
def move (x : Move (scheme Γ)) : OnCheck Γ x.Reply := call x
/-- A step of party `i` over the check, and what it says. -/
def stepping (i : Party Γ.ρ) (run : ℕ) (x : In Γ) : OnCheck Γ (Said Γ) := (·.elim .refused (·.1)) <$> move (.step i run (.inr x))
variable (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))
namespace Stand
/-- An oracle of the pool, from the public or the hidden table. -/
def read (secret : Prop) (z : Ora₂ Γ) (g : Stand Γ) : OnCheck Γ (z.Ans × Stand Γ) :=
  ((if secret then g.hidden else g.table) z).elim ((fun v => (v, if secret then { g with hidden := update g.hidden z (some v) }
    else { g with table := update g.table z (some v) })) <$> sample z.law) fun v => pure (v, g)
variable (g : Stand Γ)
/-- What member `l` of the list `L` has bound for attempt `n`: its leaf, with the `κ` of its key block if the block holds the values of this `κ`. -/
def leaf (id : Sid) (B : Order Γ) (L : Party Γ.ρ → Listed) (l : Party Γ.ρ) (n : ℕ) : Option Leaf := do
  let y ← (g.ideal.2.bound (id, l, n / B.K, (L l).nodes.getD (n / B.K) 0)).join; let x ← (g.ideal.2.keyed (id, l, (L l).key)).join
  let e ← y.2.leaf n
  if hat x.2.1 = y.2.hat then some { e with entry.κ := x.2.1 } else none
/-- If the seed is the tag of a pool: the length `K` of its blocks, and what the check tossed for block `b K`. -/
def spin (seed : Dig) (b : ℕ → ℕ) : OnCheck Γ (Option (ℕ × (Party Γ.ρ → Spin Γ.R))) :=
  ((g.tossed seed).bind fun id => (g.ideal.1 id).map fun p => (id, p.order.K)).elim (pure none) fun x =>
    (·.join.map (x.2, ·)) <$> move (.ideal none (.spin x.1 (b x.2)))
/-- A call of the simulator's session or board. -/
def call (caller : Option (Party Γ.ρ)) (x : Late.Net Γ ⊕ Ask₂ Γ) : OnCheck Γ ((late Γ).Ans x × Stand Γ) :=
  (fun r => (r.1, { g with ideal := r.2 })) <$> sample (ideal₂ (fun _ => ν) (late Γ) (· ∈ C) caller x g.ideal)
end Stand
/-- Answers calls of oracles and resources. Under a tag, rotations and shifts are those of the check. An honest caller reads hidden pads with an honest partner, commits to nothing, and proves each
statement on its own key block. -/
def below (caller : Option (Party Γ.ρ)) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Stand Γ → OnCheck Γ (Two (Hashes₂ Γ) Ask₂.Ans y × Stand Γ) :=
  let honest := ∃ i ∈ caller, i ∉ C
  fun
  | .inl (.inl x), g => (·, g) <$> move (.oracle (.inl x))
  | .inl (.inr (.inl z)), g => (·, g) <$> move (.oracle (.inr z))
  | .inl (.inr (.inr (.turn seed l b))), g => do (← g.spin seed fun _ => b).elim (g.read False (.turn seed l b)) fun ω => pure ((ω.2 l).1, g)
  | .inl (.inr (.inr (.shifts seed l n))), g => do (← g.spin seed (n / ·)).elim (g.read False (.shifts seed l n)) fun ω => pure ((ω.2 l).2 (n % ω.1), g)
  | .inl (.inr (.inr (.pads key id a b q))), g => let secret := honest ∧ a ∉ C ∧ b ∉ C; g.read secret (.pads (if secret then 0 else key) id a b q)
  | .inl (.inr (.inr z)), g => g.read False z
  | .inr (.inr (.commit id B κ t e)), g => if honest then g.call ν C caller (.inr (.inr (.commit id B 0 0 fun _ => none))) else g.call ν C caller (.inr (.inr (.commit id B κ t e)))
  | .inr (.inr (.proveKey r s)), g => if honest ∧ ∃ x, g.ideal.2.keyed r = some (some (caller, x)) then
      pure (true, { g with ideal := (g.ideal.1, { g.ideal.2 with tied := insert (r, s) g.ideal.2.tied }) }) else g.call ν C caller (.inr (.inr (.proveKey r s)))
  | .inr x, g => g.call ν C caller (.inr x)
/-- The statement `x` in the view of the pool `p`. -/
def claiming (p : Round Γ) (x : Claimed Γ) (g : Stand Γ) : OnCheck Γ (FullClaim Γ × Stand Γ) :=
  (p.claim (M := Prog (Ora₂ Γ) Ora₂.Ans) call x).serve (fun z => below ν C none (.inl (.inr (.inr z)))) g
/-- How the simulator answers the operations of the honest party `i` in a step on the input `x`. -/
def relay (i : Party Γ.ρ) (run : ℕ) (pair : Party Γ.ρ → B32) (marked : Party Γ.ρ → Bool) (x : Command (types Γ) ⊕ In Γ) :
    (y : Op Γ) → Rounds Γ × Stand Γ → OnCheck Γ (y.Ans × Rounds Γ × Stand Γ) :=
  let own (y : Ask Γ) (s : Rounds Γ × Stand Γ) : OnCheck Γ (y.Ans × Rounds Γ × Stand Γ) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (adapt true i pair marked (.inr y) s.1).serve (below ν C (some i)) s.2
  fun
  | .hash y, s => (·, s) <$> move (.oracle (.inl y))
  | .ora z, s => (·, s) <$> move (.oracle (.inr z))
  | .join id S B, s => do
    let (ok, s) ← own (.join id S B) s
    let y ← if ok then stepping i run (.join id S B) else pure .refused
    if y = .done then (fun r => (true, r.2)) <$> own (.enter id fun _ => none) s else pure (false, s)
  | .tag id, s => do
    let (t, s) ← own (.tag id) s
    if t ≠ none then let _ ← stepping i run (.ready id)
    pure (t.map (·.1), s)
  | .commit id _ _ b, s => (fun | .commit cm padded => ((cm, padded), s) | _ => (0, s)) <$> stepping i run (.commit id b)
  | .«open» id b _ e, s => (fun | .seed sd => (sd, s) | _ => (0, s)) <$> stepping i run (.reveal id b e)
  | .score id _ B n _, s => pure (match x with | .inr (.score _ b _) => (s.2.scores (id, b, i)).elim 0 (· (n - B.number b 0)) | _ => 0, s)
  | .prove id n ct pick o, s => match x, s.1 id with
    | .inr (.prove id' b k sum path seeds os), some p => do
      let .proved ℓ ← stepping i run (.prove id' b k sum path seeds os) | pure (none, update s.1 id (some { p with trial := 0 }), s.2)
      let (claim, g) ← claiming ν C p ⟨n, i, ct, pick, o, ℓ⟩ s.2
      let some t ← sample ν | pure (none, update s.1 id (some { p with trial := 0 }), g)
      pure (some ℓ, update s.1 id (some { p with trial := t }),
        { g with ideal := (g.ideal.1, { g.ideal.2 with proved := update g.ideal.2.proved (p.node id i n, claim.shown) (some 0) }) })
    | _, _ => pure (none, s)
  | .link id q, s => pure ((s.1 id).bind (·.links[q]?), s)
  | .check id y, s => own (.check id y) s
  | .respond id S n ct _ pick os ls, s => match x, s.1 id with
    | .inr (.answer _ b _), some p => do
      let _ ← forMembers (before S i ∩ C) none fun l => do
        let y : Claimed Γ := ⟨n, l, ct, pick, os l, ls l⟩; let (claim, _) ← claiming ν C p y s.2
        move (.ideal (some l) (.prove id y ((s.2.ideal.2.proved (p.node id l n, claim.shown)).getD 0)))
      (fun | .response z => (z, s) | _ => (0, s)) <$> stepping i run (.answer id b ls)
    | _, _ => pure (0, s)
/-- The pads of party `l` in the pool `id`. -/
def padsOf (st : Party Γ.ρ → State₂ Γ) (id : Sid) (l : Party Γ.ρ) : ℕ → Quartet := ((st l).2 id).elim 0 (·.pads)
/-- After Toss: if all honest members now hold the list of `p` and each commitment to a secret has a preimage in the table, the simulator enters the cheaters in the check, asks for the toss and writes
its tag and columns. The part that honest members do not hold is the part that the network named, less their pads. -/
def complete (k : Public) (st : Party Γ.ρ → State₂ Γ) (id : Sid) (p : Round Γ) (g : Stand Γ) : OnCheck Γ (Stand Γ) :=
  if h : g.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ (st l).2 id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, g.table (.tossCommit id l (sd l)) = some (p.lines l).commit then do
    let _ ← forMembers (p.set ∩ C) none fun l => move (.ideal (some l) (.enter id (g.leaf id p.order p.lines l)))
    let due := ((g.ideal.1 id).bind (·.due)).getD 0 - ∑ l ∈ p.set \ C, padsOf st id l
    let _ ← move (.ideal none (.toss id (fun n => (due (n / 4)).1 (Fin.ofNat _ n)) fun q => (due q).2))
    let (tag, lam) := (← move (.ideal none (.tag id))).join.getD 0
    let tr := take 64 (← move (.oracle (.inl k.pk.encode)))
    let z := Ora₂.toss tr p.order.sn id (onSet p.set p.lines) (onSet p.set h.2.2.choose)
    pure { g with table := update (update g.table z (some tag)) (.link tag) (some lam), tossed := update g.tossed tag (some id), lists := update g.lists id (some p.lines) }
  else pure g
/-- After the pass: the simulator names the share of each link, from its own shares and pads. -/
def naming (st : Party Γ.ρ → State₂ Γ) (g : Stand Γ) : Late.Net Γ ⊕ Ask₂ Γ → OnCheck Γ Unit
  | .inl (.finish id _) => (do let p ← g.ideal.1 id; pure (← p.shares, ← p.vouched p.last) : Option _).elim (pure ()) fun (u, v) =>
      (fun _ => ()) <$> move (.ideal none (.name id fun q l => let x := u l q + padsOf st id l q; linkOf v.lam x.1 x.2))
  | _ => pure ()
/-- Before its own run of `control`, the simulator passes a command on, and it asks for the scores of a block. -/
def ahead (i : Party Γ.ρ) (run : ℕ) : Command (types Γ) ⊕ In Γ → Stand Γ → OnCheck Γ (Stand Γ)
  | .inl t, g => (fun _ => g) <$> move (.step i run (.inl t))
  | .inr (.score id b picks), g => (fun | .scores o => { g with scores := update g.scores (id, b, i) (some o) } | _ => g) <$> stepping i run (.score id b picks)
  | _, g => pure g
/-- The protocol with its pool, for the test `ν` that reads no direction. -/
abbrev pooled (Γ : Setting) (ν : PMF (Option Trial)) := scheme₂ Γ (fun _ => ν) (late Γ)
/-- How the simulator answers the moves of the adversary. -/
def standing (Qa Qs : ℕ) (k : Public) : (x : Move (pooled Γ ν)) → Log (pooled Γ ν) × (Party Γ.ρ → State₂ Γ) × Stand Γ →
    OnCheck Γ (x.Reply × Log (pooled Γ ν) × (Party Γ.ρ → State₂ Γ) × Stand Γ)
  | .oracle y, g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> below ν C none (.inl y) g.2.2
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then do let r ← g.2.2.call ν C c x; naming g.2.1 r.2 x; pure (some r.1, g.1, g.2.1, r.2) else pure (none, g)
  | .step i run x, g => if i ∉ C ∧ (model₂ Γ _ _ Qa Qs).allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then do
      let ((y, s), z) ← (outer i x (g.2.1 i)).serve (fun
        | .inl y, z => below ν C (some i) y z
        | .inr (marked, x, s), z => do
          let z ← ahead i run x z
          (fun r => ((r.1.1, (s.1.1, r.1.2, s.1.2.2), r.2.1), r.2.2)) <$> (control k i run x s.1.2.1).serve (relay ν C i run s.1.2.2.pair marked x) (s.2, z)) g.2.2
      let st := update g.2.1 i s
      let z ← match x with
        | .inr (.toss id _) => (s.2 id).elim (pure z) fun p => complete C k st id p z
        | _ => pure z
      pure (some (y, []), g.1.add (.step i run x y []), st, z)
    else pure (none, g)
/-- The adversary of the game over the check. -/
def realize {α : Type} (Qa Qs : ℕ) (A : Adversary (pooled Γ ν) α) : Adversary (scheme Γ) α := fun (pub, st) =>
  let pair (i l) := if l ∈ C then (st l).elim 0 (·.2.2.pair i) else 0
  Prod.fst <$> (A (pub, fun i => (st i).map (·, fun _ => none))).serve (standing ν C Qa Qs pub.1)
    (⟨pub, C.toList.map .corrupt⟩, fun i => ((pub.1, {}, { key := ⟨0, 0, 0⟩, pair := pair i }), fun _ => none), {})

/-! ## The claim -/
variable (n : Numbers)
/-- The counts of the adversary over the check. -/
def Numbers.realized : Numbers := { n with q := n.q + 2 ^ 12 * n.qM, qM := 2 * n.qM }
/-- What the pool costs: nodes that were bound before, collisions and late preimages, guessed secrets and pair keys, and false ties. `Q` bounds all calls of the pool's oracles. A block has two
attempts or more. -/
def poolLoss (ρ : Row) : ℝ := let Q : ℝ := n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * ρ.N ^ 2
  Q ^ 2 / 2 ^ 384 + 8 * Q ^ 2 / 2 ^ 513 + (3 * ρ.N + 2 * ρ.N.choose 2) * Q / 2 ^ 256 + ρ.T * n.Qa / (2 * (prime : ℝ) ^ 4)
/-- **The pool realizes the check.** -/
def Realizes : Prop := ∀ (Γ : Setting) ν (C : Finset (Party Γ.ρ)) (n : Numbers) (A : Adversary (pooled Γ ν) _), Γ.OnLines → Γ.Sound n.R → #C < Γ.ρ.T → Counted₂ n A →
  advantage₂ n C A ≤ advantage n C (realize ν C n.Qa n.Qs A) + poolLoss n Γ.ρ ∧ Counted n.realized (realize ν C n.Qa n.Qs A)

end Glaze.Game.Joined
