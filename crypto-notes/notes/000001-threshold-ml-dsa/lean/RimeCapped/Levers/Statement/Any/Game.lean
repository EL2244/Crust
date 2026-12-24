import RimeCapped.Levers.Statement.Game
import RimeCapped.Statement.Any.Game
import Common.Lattice
/-! # Any T of N with levers: pieces, rests and the forgery game

The model is that of RimeCapped/Statement/Any/Game: an ideal key of replicated pieces, T - 1 corrupt parties fixed at the start, rests, tags and masks. The
levers change Open, Refine and Sign as in Levers/Statement/Game. The first view hashes the name of the file, the rank of the pick reads the last view and all second seeds,
and the label of a mask reads c~ and c' of the pick. All holders run one Off, one score and one list of moves, and hold all of t. Open carries the bytes of the file and the
state keeps them, where the specification sends the name and looks the file up. Cues, echoes and the further inputs of a token in the specification are left
out. In comments, g is the number of holders where it stands
beside Q_a or Π, and the number of fit candidates of the pick in g/k. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common Levers.Row

/-- A row for the sessions, whose widths σ are those of a rest, with the sharing: the number N of parties, the widths σ₁ and σ₂ of the proof, the variance γ
of pieces, the sizes of groups with their variances v, the weights, the check on one rest, the corrupt set, and for h nonces the bounds on the
normalisers of both coarse grids at the shares 0 and η. -/
structure Sharing where
  (ρ : Row) (N : ℕ) (stock : Bool) (σ1 σ2 γ : ℝ) (sizes : Finset ℕ) (v : ℕ → ℝ) (weight : ℕ → ℕ → ℝ)
  (check : Centre → ρ.Samples → Prop) (C : {U : Finset (Fin N) // #U = ρ.T - 1}) (bound bound' : ℕ → ℝ × ℝ)
def Sharing.Ns (G : Sharing) (h : ℕ) : Place → ℝ := G.ρ.byRow (G.bound h).1 (G.bound h).2
def Sharing.Ns' (G : Sharing) (h : ℕ) : Place → ℝ := G.ρ.byRow (G.bound' h).1 (G.bound' h).2

namespace Any
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing}
abbrev Party (G : Sharing) := Fin G.N
abbrev PieceSet (G : Sharing) := {U : Finset (Party G) // #U = G.ρ.T - 1}
abbrev Group (G : Sharing) := {X : Finset (Party G) // #X ∈ G.sizes}
abbrev Signers (G : Sharing) := {S : Finset (Party G) // #S = G.ρ.T}
/-- The party at a place of a signer set, in rising order, and the honest signers S°. -/
def Signers.at (S : Signers G) : Fin G.ρ.T → Party G := S.1.orderEmbOfFin S.2
def Signers.honest (S : Signers G) : Finset (Party G) := S.1 \ G.C.1
/-- All pieces and all estimates, as integer vectors 2^10 times the values. -/
structure Key (G : Sharing) where (piece : PieceSet G → Pair) (estimate : Group G → Pair)
/-- The key with the given pieces and noises. -/
def Key.of (x : PieceSet G → Pair) (ξ : Group G → Pair) : Key G := ⟨x, fun X => ∑ U with Disjoint U.1 X.1, x U + ξ X⟩
/-- What the adversary gets: the key with 0 for the hidden piece. -/
def Key.shown (k : Key G) : Key G := { k with piece := update k.piece G.C 0 }
def Key.rest (k : Key G) (i : Party G) (S : Signers G) : Centre := ∑ U with i ∉ U.1, (1 / #(S.1 \ U.1) : ℝ) • real (k.piece U) -
  ∑ X : Group G with i ∈ X.1, G.weight #X.1 #(X.1 ∩ S.1) • real (k.estimate X)
/-- The first part of the answering share. -/
def Key.answering (k : Key G) (i : Party G) (S : Signers G) : Vec 5 ℤ :=
  ∑ U with i ∈ S.1 \ U.1 ∧ ∀ l ∈ S.1 \ U.1, i ≤ l, (nearest (k.piece U)).1
abbrev Checks (G : Sharing) := Party G → G.ρ.Samples
/-- Each holder passes the check on all its rests. -/
def Key.Passes (k : Key G) (s : Checks G) : Prop := ∀ i ∉ G.C.1, ∀ S : Signers G, i ∈ S.1 → G.check (k.rest i S) (s i)
/-- The samplers, with one for the noise of each size of group. -/
structure Draws (G : Sharing) extends Levers.Draws G.ρ where (noise : ℕ → PMF (Option Pair))
variable (D : Draws G)
/-- Independent pieces and noises. A failed draw ends key generation, so the draws are taken given no failure. -/
def keys (piece : PieceSet G → PMF Pair) (noise : Group G → PMF Pair) : PMF (Key G) := do pure (.of (← indep piece) (← indep noise))
def Draws.key : PMF (Key G) := keys (fun _ => sure D.piece) fun X => sure (D.noise #X.1)
def Draws.checks : PMF (Checks G) := each _ fun _ => D.samples

/-! ## Oracles -/
inductive Cell (G : Sharing)
  | token (gid : Dig) (l : Party G) (fresh : Seed) | seeds (tk : Dig) | low (gid : Dig) (l : Party G) (sd : Seed)
  | high (gid : Dig) (l : Party G) (sd : Seed)
  | view (gid fd : Dig) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index)
  | order (vw : Dig) (sds : Fin G.ρ.T → Seed) (j : Fin G.ρ.K) | draw (tk : Dig) (use : Fin 3) (j : Fin G.ρ.K)
  | view2 (vw : Dig) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J))
  | view3 (vw : Dig) (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) | tag (vw : Dig) (i l : Party G)
  | mask (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) | file (gid : Dig) (F : Bytes) | rank (vw : Dig) (sds : Fin G.ρ.T → Seed) (j : Fin G.ρ.K)
abbrev Cell.Ans : Cell G → Type
  | token .. | view .. | view2 .. | view3 .. | tag .. | mask .. | file .. => Dig | seeds _ => Seed × Seed | low .. => Dig × Option (LowPads G.ρ)
  | high .. => Dig × Option (HighPads G.ρ) | order .. => G.ρ.Keys | draw .. => D.Coins | rank .. => Fin G.ρ.k
def Cell.law : (c : Cell G) → PMF (c.Ans D)
  | token .. | view .. | view2 .. | view3 .. | tag .. | mask .. | file .. | seeds _ | order .. => unif _ | low .. => padded D.short _
  | high .. => padded D.short' _ | draw .. => D.coins | rank .. => residue G.ρ.k
/-- F under the key of a holder, and under the key of the holders i < l for tags and for masks. -/
inductive Keyed (G : Sharing) | own (i : Party G) (label : Dig) | tag (i l : Party G) (label : Dig) | mask (i l : Party G) (label : Dig)
abbrev Keyed.Ans : Keyed G → Type | own .. => Dig | tag .. => Tag | mask .. => Masked
def Keyed.law : (c : Keyed G) → PMF c.Ans | own .. | tag .. | mask .. => unif _
abbrev Code := Prog (Bytes ⊕ Cell G ⊕ Keyed G) (Two (fun _ => Out) (Two (Cell.Ans D) Keyed.Ans))
abbrev Step := OptionT (Code D)
def Code.hash (y : Bytes) : Code D Out := call (Sum.inl y)
def Code.ask (c : Cell G) : Code D (c.Ans D) := call (R := Two (fun _ => Out) (Two (Cell.Ans D) Keyed.Ans)) (.inr (.inl c))
def Code.keyed (c : Keyed G) : Code D c.Ans := call (R := Two (fun _ => Out) (Two (Cell.Ans D) Keyed.Ans)) (.inr (.inr c))
/-- The tag from i to l on a view. -/
def Code.tag (vw : Dig) (i l : Party G) : Code D Tag := do Code.keyed D (.tag (min i l) (max i l) (← Code.ask D (.tag vw i l)))

/-! ## The steps of a holder -/
structure Opened (G : Sharing) extends Committed G.ρ where
  (first : ℕ) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (vw : Dig) (pk : Public) (file : Bytes)
/-- From here on vw is the newest view. -/
structure Refined (G : Sharing) extends Opened G where (lows : Fin G.ρ.T → LowPads G.ρ) (kept : Fin G.ρ.K → Option (Kept G.ρ))
structure Revealed (G : Sharing) extends Refined G where (mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine)
inductive Session (G : Sharing)
  | committed (s : Committed G.ρ) | opened (s : Opened G) | refined (s : Refined G) | revealed (s : Revealed G)
  | flagged (s : Opened G) (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) | gone
def Session.slots : Session G → Finset ℕ
  | opened s | flagged s _ => Ico s.first (s.first + G.ρ.ns) | refined s => Ico s.first (s.first + G.ρ.ns)
  | revealed s => Ico s.first (s.first + G.ρ.ns) | _ => ∅
section Steps
variable (i : Party G) (A : Mat) (gid : Dig)
def commit : Step D ((Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) × Committed G.ρ) := do
  let label ← Code.ask D (.token gid i (← (sample (unif Seed) : Code D _)))
  let tk : Dig ← Code.keyed D (.own i label)
  let y ← need (every (← (each _ fun j => D.nonce A <$> Code.ask D (.draw tk 0 j) : Code D _)))
  let (sd, sd') ← Code.ask D (.seeds tk)
  let (cm, p) ← Code.ask D (.low gid i sd); let (cm', p') ← Code.ask D (.high gid i sd')
  let p ← need p; let p' ← need p'
  pure ((cm, cm', fun j => index (image A (y j)) + pad (p j) (p' j).1), ⟨tk, sd, sd', cm, cm', fun j => (p' j).2, y⟩)
def «open» (pk : Public) (b : Books G.ρ) (s : Committed G.ρ) (F : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig)
    (sums : Fin G.ρ.K → G.ρ.Index) : Step D (Opened G) := do
  test ((∃ n, S.at n = i ∧ list n = (s.cm, s.cm')) ∧ b.att + G.ρ.K ≤ G.ρ.Qa ∧ b.Holds G.ρ.ns)
  let fd : Dig ← Code.ask D (.file gid F)
  pure ⟨s, b.next, S, list, sums, ← Code.ask D (.view gid fd S list sums), pk, F⟩
def refine (s : Opened G) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) :
    Step D ((Fin G.ρ.K → Option G.ρ.Fine) × Refined G) := do
  let lows ← each _ fun n => do let x ← Code.ask D (.low gid (s.S.at n) (sds n)); test (x.1 = (s.list n).1); need x.2
  let r ← (each _ fun j => OptionT.run do
    let e ← need (es j)
    let v ← need (offer (G.ρ.offsets s.pk s.file) (low (s.sums j) - ∑ n, lows n j) (← Code.ask D (.order s.vw sds j)) e)
    let r ← need (D.finer A (s.y j) v.2 (← Code.ask D (.draw s.tk 1 j)))
    pure (steps v.2 r + s.fine j, (⟨v.1, v.2, (s.y j).1, (s.y j).2 + r⟩ : Kept G.ρ)) : Code D _)
  pure (fun j => (r j).map (·.1), ⟨{ s with vw := ← Code.ask D (.view2 s.vw sds es) }, lows, fun j => (r j).map (·.2)⟩)
/-- The reply holds a tag for each other holder among the signers. -/
def reveal (k : PK) (s : Refined G) (msg : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) : Step D ((Party G → Tag) × Revealed G) := do
  test (∀ j, (live j).isSome → (s.kept j).isSome)
  let mu ← (digest (Code.hash D) k msg : Code D _); let vw ← Code.ask D (.view3 s.vw mu live)
  pure (← (each _ fun l => if l ∈ s.S.honest.erase i then Code.tag D vw i l else pure 0 : Code D _), ⟨{ s with vw := vw }, mu, live⟩)
/-- (C7), (C9), the candidates, the pick and the flags. -/
def sign (key : Key G) (s : Revealed G) (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) :
    Step D (Fin G.ρ.K → Option (Ready G.ρ × Bytes)) := do
  let pads ← each _ fun n => do let x ← Code.ask D (.high gid (s.S.at n) (sds n)); test (x.1 = (s.list n).2); need x.2
  discard (each _ fun l => if l ∈ s.S.honest.erase i then do test (tags l = (← Code.tag D s.vw l i)) else pure ())
  (each _ fun j => OptionT.run do
    let S' ← need (s.live j); let b ← need (s.kept j)
    let a := position b.o b.I (s.sums j - ∑ n, pad (s.lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2)
    let hs ← (each _ fun n => challengeOf (Code.hash D) s.mu (candidate b.I a n) : Code D _); let cs n := (hs n).2
    let n ← need (pick cs (G.ρ.rate s.pk b.I a cs) (← Code.ask D (.rank s.vw sds j))); let c := cs n - G.ρ.fixed
    test (G.ρ.admits b.I c ∧ D.accept (theta b.I c (key.rest i s.S) b.y) (← Code.ask D (.draw s.tk 2 j)))
    pure ((⟨b.I, b.y, s.mu ++ w1Encode (candidate b.I a n), c⟩ : Ready G.ρ), (hs n).1) : Code D _)
/-- The response under the masks that i shares with the other holders among the signers. -/
def respond (key : Key G) (s : Opened G) (j : Fin G.ρ.K) (r : Ready G.ρ × Bytes) : Code D Masked := do
  let label ← Code.ask D (.mask s.vw j r.2 r.1.c)
  let m ← each _ fun l => if l ∈ s.S.honest.erase i then Code.keyed D (.mask (min i l) (max i l) label) else pure 0
  pure ((fun p => Int.cast ((r.1.y.1 + scale r.1.c (key.answering i s.S)) p)) + ∑ l, if i < l then m l else -m l)
end Steps

/-! ## The game -/
inductive Move (G : Sharing)
  | hash (y : Bytes) | ask (c : Cell G) | deal (rest : Vec 6 Fq) | name (gid : Dig) | commit (i : Party G)
  | «open» (h : ℕ) (F : Bytes) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index)
  | refine (h : ℕ) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J))
  | reveal (h : ℕ) (msg : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) | sign (h : ℕ) (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag)
  | respond (h : ℕ) (j : Fin G.ρ.K) | expire (h : ℕ)
abbrev Move.Reply : Move G → Type
  | hash _ => Out | ask c => c.Ans D | deal _ => Option (Vec 6 Fq) | name _ | expire _ => Unit
  | commit _ => Option (Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) | «open» .. => Option Seed | reveal .. => Option (Seed × (Party G → Tag))
  | refine .. => Option (Fin G.ρ.K → Option G.ρ.Fine) | sign .. => Option (Fin G.ρ.K → Bool) | respond .. => Option Masked
def Move.isOracle : Move G → Bool | hash _ | ask _ => true | _ => false
/-- The seed ρ with its matrix, the shown key and the samples of the checks. -/
abbrev Input (G : Sharing) := (Rho × Mat) × Key G × Checks G
abbrev Adversary := Input G → Prog (Move G) (Move.Reply D) Forgery
/-- A flag that was sent set: the holder, the signers, the view, the attempt and the challenge input. -/
abbrev Flag (G : Sharing) := Party G × Signers G × Dig × Fin G.ρ.K × Bytes
structure State (G : Sharing) where
  (key : Option (Vec 6 Fq)) (gid : Option Dig) (sessions : List (Party G × Session G)) (books : Party G → Books G.ρ)
  (approved : List Bytes) (flags : List (Flag G))
def State.put (s : State G) (h : ℕ) (i : Party G) (u : Session G) (b : Books G.ρ) : State G :=
  { s with sessions := s.sessions.set h (i, u), books := update s.books i b }
def State.take {β : Type} (s : State G) (h : ℕ) (step : Party G → Session G → Step D (β × State G)) : Code D (Option β × State G) :=
  s.sessions[h]?.elim (pure (none, s)) fun (i, u) =>
    (fun r => r.elim (none, s.put h i .gone ((s.books i).closed u.slots)) fun r => (some r.1, r.2)) <$> (step i u).run
variable (a : Rho × Mat) (key : Key G)
def answer : (m : Move G) → State G → Code D (m.Reply D × State G)
  | .hash y, s => (·, s) <$> Code.hash D y
  | .ask c, s => (·, s) <$> Code.ask D c
  | .deal rest, s => let t := image a.2 (nearest (key.piece G.C))
    pure (if s.key.isSome then (none, s) else (some t, { s with key := some (t + rest) }))
  | .name gid, s => pure ((), if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s)
  | .commit i, s => (s.gid.filter fun _ => i ∉ G.C.1).elim (pure (none, s)) fun gid =>
    (fun r => (r.map (·.1), { s with sessions := s.sessions ++ (r.map fun r => (i, .committed r.2)).toList })) <$> (commit D i a.2 gid).run
  | .open h F S list sums, s => s.take D h fun i => fun
    | .committed u => do
      let v ← «open» D i (← need s.gid) (a, ← need s.key) (s.books i) u F S list sums
      pure (u.sd, s.put h i (.opened v) (((s.books i).opened G.ρ.ns).drawn G.ρ.K))
    | _ => failure
  | .refine h sds es, s => s.take D h fun i => fun
    | .opened u => do let r ← refine D a.2 (← need s.gid) u sds es; pure (r.1, s.put h i (.refined r.2) (s.books i))
    | _ => failure
  | .reveal h msg live, s => s.take D h fun i => fun
    | .refined u => do
      let r ← reveal D i (.of a (← need s.key)) u msg live
      pure ((u.sd', r.1), { s.put h i (.revealed r.2) (s.books i) with approved := msg :: s.approved })
    | _ => failure
  | .sign h sds tags, s => s.take D h fun i => fun
    | .revealed u => do
      let r ← sign D i (← need s.gid) key u sds tags
      pure (fun j => (r j).isSome, { s.put h i (.flagged u.toOpened r) (s.books i) with
        flags := (List.finRange _).filterMap (fun j => (r j).map fun x => (i, u.S, u.vw, j, x.1.input)) ++ s.flags })
    | _ => failure
  | .respond h j, s => s.take D h fun i => fun
    | .flagged u ready => do
      let r ← need (ready j); test ((s.books i).MayAnswer (u.first + j % G.ρ.ns))
      pure (← respond D i key u j r, s.put h i (.flagged u ready) ((s.books i).answered (u.first + j % G.ρ.ns) r.1.I r.1.c))
    | _ => failure
  | .expire h, s => (fun r => ((), r.2)) <$> s.take (β := Unit) D h fun _ _ => failure
/-- All honest signers sent the flag of one attempt on one view set, at this input. -/
def Released (flags : List (Flag G)) (input : Bytes) : Prop := ∃ f ∈ flags, f.2.2.2.2 = input ∧ ∀ l ∈ f.2.1.honest, (l, f.2) ∈ flags
/-- In an approval win no holder passed Reveal on the forged message, in any session, so one Reveal excuses a message for good. In a released win the forged input is
not released. No win binds a forgery to a signer set, and the keys of holders stay secret for ever. The chance is joint with the checks of one key generation, and is not divided
by a pass rate: proofs/rime-capped-any.md counts each key generation in Q_g. -/
def play (w : Win) (𝒜 : Adversary D) : Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  let (o, s) ← (𝒜 (a, key.shown, checks)).serve (answer D a key) ⟨none, none, [], fun _ => .empty, [], []⟩
  s.key.elim (pure False) fun t => (key.Passes checks ∧ ·) <$> forged (Code.hash D) (.of a t) o fun _ input =>
    if w = .approval then o.1 ∉ s.approved else ¬ Released s.flags input
/-- The chance of a win at the corrupt set C. -/
def chance (w : Win) (𝒜 : Adversary D) : ℝ :=
  Pr (aside (V' := Two (Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (play D w 𝒜))
end Any
end RimeCapped.Levers
