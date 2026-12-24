import HelpedWhiteout.Statement.Book
import Common.Hops.Game
import Common.Hardness
import ShortLived.Commit
import ShortLived.Ledger
/-! # Helped Whiteout: the protocol and the forgery game

`N` parties hold one ML-DSA-65 key from a dealer. A batch of nonces is made by `m` of them, the *makers*, for one set of signers. The other
makers are its *helpers*. A helper shows the image of its piece of the nonce and hands the piece to the signers as pads. Signers commit
to pieces of their own, open them once the message is known, and answer under pads and masks. Nothing is rejected on a secret, so
ledgers bound the leak (`Statement.Book`). The adversary holds a fixed set `C` of at most `f < T` parties, the coordinator and the network. It
starts processes, sets disks back, and plays the application.

- *Two parts.* `desk` holds the tests and the public changes of each step, and `vault` the parts that touch a secret or an oracle.
- *Oracles.* `H` is the hash of FIPS 204. The protocol's hash has typed inputs and answers under its labels. Pair keys are 32 bytes from the
  dealer, and anybody may call the hash on any key.
- *Steps.* Each step is atomic. A refused step changes nothing, but for the cases that `Book.next` names. A Deal sends its tag to each other
  maker. The adversary may read all public states.
- *Left out.* The name of the key, since the game has one key; byte forms; the digest that chains the states of a disk, which `Book` reads as
  the list of earlier ledgers, so that its collisions have no term; the expansion of `A` from `ρ`; the seeds from which the dealer, a Hello and a
  signer hash their draws, which are fresh here; the aborts of readers that run out of bytes; the sizes of sums and reports; several
  triples settled in one write; Combine, which is public; copied memory; and tests that only refuse more, such as the application's approval of the signers and the size of a batch. -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function
export ShortLived (enc dec)

/-! ## The group, shares and steering -/
/-- The group with its corrupt set; the prime `p` of shares and responses, the peak `P`, the largest batch, the bits `b` of a rounded image and
the budget `B`; the widths `π` of the key and `σ` of a piece, with the dealer's distribution and the sampler of a piece as a function of its
bytes; and the rule that picks one of 8,192 shifts from the matrix and the summed commitment. The reductions run that rule, so the bounds have
content for a rule that is cheap to compute. -/
structure Setting where
  (N T f m p P most b B coins : ℕ) (prime : p.Prime) (C : Finset (Fin N)) (π1 π2 σ1 σ2 : ℝ)
  (key : PMF Pair) (draw : (Fin coins → Fin 256) → Pair) (pick : Mat → Vec 6 Fq → ZMod 512 × Fin 16)
variable (G : Setting)
instance : Fact G.p.Prime := ⟨G.prime⟩
abbrev Party := Fin G.N
abbrev Key := Fin 32 → Fin 256
abbrev Tag := Fin 32 → Fin 256
abbrev Share := Vec 5 (ZMod G.p)
abbrev Challenge := Fin 256 → ℤ
/-- The distribution of a piece. -/
def Setting.piece : PMF Pair := G.draw <$> unif _
/-- Loads count in units of `2^-32` and reports in units of `2^-16`. A ledger may reach `(m - f) B`. -/
def Setting.board : Book.Board G.N := ⟨G.T, G.f, G.m, G.most, G.P * 2 ^ 32, (G.m - G.f) * G.B * 2 ^ 32, 2 ^ 16, G.C⟩
/-- The peak test. -/
def Setting.Peak (c : Challenge) : Prop := ∀ j, ShortLived.charge c j ≤ G.P * 2 ^ 32
/-- A challenge above the peak is not answered and has no load. -/
def Setting.load (c : Challenge) (j : Fin 128) : ℕ := if G.Peak c then ShortLived.charge c j else 0
/-- The image of the shift `(X^a, X^b, 0, 0, 0)`. -/
def shift (A : Mat) (a : ZMod 512 × Fin 16) : Vec 6 Fq :=
  rot a.1 (fun c => A c.divNat 0 c.modNat) + rot a.2.val fun c => A c.divNat 1 c.modNat
/-- The high part of the steered sum. -/
def Setting.steer (A : Mat) (w : Vec 6 Fq) : Vec 6 (ZMod 16) := highBits (w + shift A (G.pick A w))
variable {G}
def modp (v : Vec 5 ℤ) : Share G := fun i => v i
/-- Party `i` sits at the point `i + 1`. -/
def node (i : Party G) : ZMod G.p := (i.val + 1 : ℕ)
/-- The Lagrange weight of `i` at 0. -/
def lagrange (S : Finset (Party G)) (i : Party G) : ZMod G.p := ∏ j ∈ S.erase i, node j / (node j - node i)
/-- The shares of `s` on a polynomial of degree under `T` with the further coefficients `a`. -/
def shares (s : Share G) (a : Fin (G.T - 1) → Share G) (i : Party G) : Share G := s + ∑ j, node i ^ (j.val + 1) • a j
/-- The values for `j > i` in `J`, less those for `j < i`. -/
def signed {n : ℕ} {V : Type} [AddCommGroup V] (J : Finset (Fin n)) (i : Fin n) (v : Fin n → V) : V :=
  ∑ j ∈ J with i < j, v j - ∑ j ∈ J with j < i, v j
/-- One value for each party of `J`, and 0 for the others. -/
def row {n : ℕ} {V : Type} {M : Type → Type 1} [Monad M] [Zero V] (J : Finset (Fin n)) (f : Fin n → M V) : M (Fin n → V) :=
  each n fun j => if j ∈ J then f j else pure 0

/-! ## Names and oracles -/
variable (G)
abbrev Order := Book.Order G.N Dig (Fin 128)
abbrev Batch := Book.Batch G.N Dig (Fin 128)
/-- The rest of a request is `μ` and the sum of all `m` vectors. -/
abbrev Request := Book.Request G.N Dig (Bytes × Pad G.b)
abbrev Mem := Book.State G.N Dig (Fin 128) (Bytes × Pad G.b) Bytes
abbrev Step := Book.Move G.N Dig (Fin 128) (Bytes × Pad G.b) Bytes
/-- What the secret parts read of a batch. -/
structure Shape where (rid : Dig) (M S : Finset (Party G))
/-- The context of a commitment: batch, place and owner. -/
abbrev Label := Dig × ℕ × Party G
/-- What a tag from `i` to `j` says: that `i` dealt, or what it reports. -/
inductive Word | dealt (rid : Dig) (i j : Party G) | report (rid : Dig) (i j : Party G) (rep : Fin 128 → ℕ)
/-- The inputs that go with a pair key: a helper's piece, its pad for a signer, a mask between two signers, and a tag. -/
inductive Cell
  | piece (x : Label G) | hand (x : Label G) (i : Party G) | mask (rq : Request G) (ct : Bytes) (lo hi : Party G) | word (w : Word G)
/-- The inputs of `H` and of the protocol's hash. -/
inductive Point | h (y : Bytes) | order (r : Order G) | com (x : Label G) (sd : Seed) | keyed (k : Key) (x : Cell G)
variable {G}
def shape (b : Batch G) : Shape G := ⟨b.rid, b.M, b.S⟩
def Word.from : Word G → Party G | dealt _ i _ => i | report _ i _ _ => i
def Word.to : Word G → Party G | dealt _ _ j => j | report _ _ j _ => j
/-- The two parties whose key goes with the input, the lower first. -/
def Cell.ends : Cell G → Party G × Party G
  | piece x => (x.2.2, x.2.2) | hand x i => (min x.2.2 i, max x.2.2 i) | mask _ _ lo hi => (min lo hi, max lo hi)
  | word w => (min w.from w.to, max w.from w.to)
abbrev Cell.Ans : Cell G → Type | piece _ => Fin G.coins → Fin 256 | word _ => Tag | _ => Share G
def Cell.law : (x : Cell G) → PMF x.Ans | piece _ => unif _ | hand .. => unif _ | mask .. => unif _ | word _ => unif _
abbrev Point.Ans : Point G → Type | h _ => Out | order _ => Dig | com .. => Dig × Pad G.b | keyed _ x => x.Ans
def Point.law : (x : Point G) → PMF x.Ans | h _ => unif _ | order _ => unif _ | com .. => unif _ | keyed _ x => x.law

/-! ## The parts that touch a secret -/
section Parts
variable {Q : Type} {R : Q → Type} (A : Mat) (cell : (x : Cell G) → Prog Q R x.Ans)
/-- The pads of helper `x.2.2` for the signers in `S`, summed. -/
def handsOut (x : Label G) (S : Finset (Party G)) : Prog Q R (Share G) := (∑ i ∈ S, · i) <$> row S fun i => cell (.hand x i)
/-- The pads of the helpers in `J` for signer `i`, and its masks with the signers in `S`. -/
def handsIn (J S : Finset (Party G)) (i : Party G) (rq : Request G) (ct : Bytes) : Prog Q R (Share G) := do
  let u ← row J fun j => cell (.hand (rq.rid, rq.k, j) i)
  let v ← row (S.erase i) fun j => cell (.mask rq ct (min i j) (max i j))
  pure (∑ j ∈ J, u j + signed S i v)
/-- A helper's vector and its correction, with pads for the signers in `S`. -/
def lent (x : Label G) (S : Finset (Party G)) : Prog Q R (Pad G.b × Share G) := do
  let y := G.draw (← cell (.piece x)); pure (enc G.b (image A y), modp y.1 - (← handsOut cell x S))
/-- The high part `w₁` of a request: the sum less the pads is lifted and steered. -/
def w1Of (S : Finset (Party G)) (rq : Request G) (pad : Party G → Pad G.b) : Vec 6 (ZMod 16) :=
  G.steer A (dec (rq.rest.2 - ∑ j ∈ S, pad j))
/-- The test of the openings, then `c~` and `c`. -/
def challenged {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (com : Label G → Seed → M (Dig × Pad G.b)) (S : Finset (Party G))
    (rq : Request G) (sd : Party G → Seed) : M (Option (Bytes × Challenge)) := do
  let got ← row S fun j => com (rq.rid, rq.k, j) (sd j)
  if ∀ j ∈ S, (got j).1 = rq.L j then some <$> challengeOf hash rq.rest.1 (w1Of A S rq fun j => (got j).2) else pure none
end Parts
/-- What the adversary gets: `ρ`, `A`, all of `t`, and the shares and keys of corrupt parties. -/
structure Input (G : Setting) where (a : Rho × Mat) (t : Vec 6 Fq) (share : Party G → Share G) (key : Party G × Party G → Key)
/-- The calls that leave the public part. A token is named by its process `p` and its context. -/
inductive Hook (G : Setting)
  | ask (x : Point G) | lend (j : Party G) (β : Shape G) (k : ℕ) | commit (p : ℕ) (i : Party G) (β : Shape G) (k : ℕ)
  | reveal (p : ℕ) (i : Party G) (β : Shape G) (rq : Request G)
  | answer (p : ℕ) (i : Party G) (β : Shape G) (rq : Request G) (sd : Party G → Seed) | tag (w : Word G) | check (w : Word G) (v : Tag)
abbrev Hook.Ans : Hook G → Type
  | ask x => x.Ans | lend .. => Pad G.b × Share G | commit .. => Dig × Pad G.b | reveal .. => Seed
  | answer .. => Option (Challenge × Share G) | tag _ => Tag | check .. => Prop
/-- The matrix, all shares and keys, and the nonce and opening of each token. -/
structure Secrets (G : Setting) where
  (A : Mat) (share : Party G → Share G) (key : Party G × Party G → Key) (token : ℕ × Label G → Share G × Seed)
/-- One of the two parties is corrupt. -/
def Known (e : Party G × Party G) : Prop := e.1 ∈ G.C ∨ e.2 ∈ G.C
/-- The dealer, on the seed and matrix `a`. -/
def dealer (a : Rho × Mat) : PMF (Input G × Secrets G) := do
  let s ← G.key; let F := shares (modp s.1) (← unif _); let key ← unif (Party G × Party G → Key)
  pure (⟨a, image a.2 s, fun i => if i ∈ G.C then F i else 0, fun e => if Known e then key e else 0⟩, ⟨a.2, F, key, 0⟩)
/-- The parties' code. An Answer gives none if an opening is false, and no response if the challenge fails the peak test. -/
def real : (x : Hook G) → Secrets G → Prog (Point G) Point.Ans (x.Ans × Secrets G) := fun x s =>
  let cell (x : Cell G) : Prog (Point G) Point.Ans x.Ans := call (Point.keyed (s.key x.ends) x)
  match x with
  | .ask x => (·, s) <$> call x
  | .lend j β k => (·, s) <$> lent s.A cell (β.rid, k, j) β.S
  | .commit p i β k => do
    let y ← sample G.piece; let sd ← sample (unif Seed); let o ← call (Point.com (β.rid, k, i) sd)
    pure ((o.1, enc G.b (image s.A y) + o.2), { s with token := update s.token (p, β.rid, k, i) (modp y.1, sd) })
  | .reveal p i _ rq => pure ((s.token (p, rq.rid, rq.k, i)).2, s)
  | .answer p i β rq sd => do
    let some (ct, c) ← challenged s.A (fun y => call (Point.h y)) (fun x o => call (Point.com x o)) β.S rq sd | pure (none, s)
    if G.Peak c then
      let u ← handsIn cell (β.M \ β.S) β.S i rq ct
      pure (some (c, (s.token (p, rq.rid, rq.k, i)).1 + scale c (lagrange β.S i • s.share i) + u), s)
    else pure (some (c, 0), s)
  | .tag w => (·, s) <$> cell (.word w)
  | .check w v => (fun u => (u = v, s)) <$> cell (.word w)
/-- The dealer and the parties' code, as a game around a caller that returns its verdict. -/
def vault (G : Setting) : Game (Input G) (Hook.Ans (G := G)) Bool := 
  .on Point.law (sample (unif _ >>= dealer)) real fun b _ => pure b

/-! ## The steps -/
/-- The adversary calls the oracles, reads the public states, starts a process, sets a disk back, or sends a request to a process. -/
inductive Move (G : Setting)
  | ask (x : Point G) | peek | start (p : ℕ) (i : Party G) | restore (i : Party G) (sv : Book.Saved G.N Dig (Fin 128)) | hello (p : ℕ)
  | deal (p : ℕ) (r : Order G) (keep : Bool) | admit (p : ℕ) (rid : Dig) (all : Bool) (tag : Party G → Tag)
  | reveal (p : ℕ) (msg : Bytes) (rid : Dig) (k : ℕ) (L : Party G → Dig) (sum : Pad G.b)
  | answer (p : ℕ) (rid : Dig) (k : ℕ) (sd : Party G → Seed) | close (p : ℕ) (rid : Dig)
  | settle (p : ℕ) (t : Book.Triple G.N Dig) (R : Option (Finset (Party G) × (Party G → Fin 128 → ℕ))) (tag : Party G → Tag)
/-- A reply, of which each step fills some parts. At each place a signer sends a digest and a body, and a helper a vector and a
correction. Nonces, ledgers and reports show in the public states. -/
structure Reply (G : Setting) where
  (place : ℕ → Dig × Pad G.b × Share G := 0) (tag : Party G → Tag := 0) (opening : Seed := 0) (response : Option (Share G) := none)
abbrev Move.Reply : Move G → Type | ask x => x.Ans | peek => Mem G | _ => Option (HelpedWhiteout.Reply G)
def Move.isAsk : Move G → Bool | ask _ => true | _ => false
abbrev Code (G : Setting) := Prog (Hook G) Hook.Ans
def hashH (y : Bytes) : Code G Out := call (Hook.ask (.h y))
/-- All tags of the parties in `J` are true. -/
def allTrue (J : Finset (Party G)) (w : Party G → Word G) (tag : Party G → Tag) : Code G Prop :=
  (∀ j, · j) <$> each G.N fun j => if j ∈ J then call (Hook.check (w j) (tag j)) else pure True
/-- What party `i` sends for place `k` of a batch. -/
def made (p : ℕ) (i : Party G) (b : Batch G) (k : ℕ) : Code G (Dig × Pad G.b × Share G) :=
  if i ∈ b.S then (fun o => (o.1, o.2, 0)) <$> call (Hook.commit p i (shape b) k) else (0, ·) <$> call (Hook.lend i (shape b) k)
variable (tr : Bytes) (s : Mem G)
abbrev Ok (x : Step G) : Prop := Book.Ok G.board Book.all s x
abbrev next (x : Step G) : Mem G := Book.next G.board Book.all s x
/-- Runs a step of the process `p` whose tests pass, and refuses otherwise. -/
def within (p : ℕ) (x : Step G) (f : Book.Proc G.N Dig (Fin 128) (Bytes × Pad G.b) → Code G (Option (Reply G) × Mem G)) :
    Code G (Option (Reply G) × Mem G) := if Ok s x then (s.procs p).elim (pure (none, s)) f else pure (none, s)
/-- The steps of the parties, with `tr = H(pk)`. A Reveal stands for the application's approval of the formatted message. -/
def step : (x : Move G) → Code G (x.Reply × Mem G)
  | .ask x => (·, s) <$> call (Hook.ask x)
  | .peek => pure (s, s)
  | .start p i => pure (none, if Ok s (.start p i) then next s (.start p i) else s)
  | .restore i sv => pure (none, if Ok s (.restore i sv) then next s (.restore i sv) else s)
  | .hello p => do let x ← sample (unif Dig); within s p (.hello p x) fun _ => pure (some {}, next s (.hello p x))
  | .deal p r keep => do
    let b : Batch G := ⟨r, ← call (Hook.ask (.order r))⟩
    within s p (.deal p b keep 0) fun a => if Book.Deals G.board Book.all s p b then do
        let out ← each r.K fun k => made p a.i b k
        let tag ← row (r.M.erase a.i) fun j => call (Hook.tag (.dealt b.rid a.i j))
        let place (k : ℕ) := if h : k < r.K then out ⟨k, h⟩ else 0
        pure (some { place := place, tag := tag }, next s (.deal p b keep fun k => (place k).1))
      else pure (none, next s (.deal p b keep 0))
  | .admit p rid all tag => within s p (.admit p rid all) fun a => (a.held rid).elim (pure (none, s)) fun h => do
      if ← allTrue (h.b.senders a.i all) (.dealt rid · a.i) tag then pure (some {}, next s (.admit p rid all)) else pure (none, s)
  | .reveal p msg rid k L sum => do
    let rq : Request G := ⟨rid, k, L, take 64 (← hashH (tr ++ msg)), sum⟩
    within s p (.reveal p msg rq) fun a => (a.held rid).elim (pure (none, s)) fun h => do
      pure (some { opening := ← call (Hook.reveal p a.i (shape h.b) rq) }, next s (.reveal p msg rq))
  | .answer p rid k sd => within s p (.answer p rid k none) fun a => (a.held rid).elim (pure (none, s)) fun h =>
      ((h.token k).bind (·.bound)).elim (pure (none, s)) fun rq => do
        let o ← call (Hook.answer p a.i (shape h.b) rq sd)
        pure (some { response := (o.filter fun o => G.Peak o.1).map (·.2) }, next s (.answer p rid k (o.map fun o => G.load o.1)))
  | .close p rid => within s p (.close p rid) fun a => (a.held rid).elim (pure (none, s)) fun h => do
      let tag ← row univ fun j => call (Hook.tag (.report rid a.i j (h.closing G.board Book.all)))
      pure (some { tag := tag }, next s (.close p rid))
  | .settle p t R tag => within s p (.settle p t R) fun a => do
      if ← R.elim (pure True) fun x => allTrue x.1 (fun i => .report t.rid i a.i (x.2 i)) tag then pure (some {}, next s (.settle p t R))
      else pure (none, s)

/-! ## The game -/
/-- A formatted message and `n` signatures, for an `n` up to `w`. -/
structure Output (w : ℕ) where (msg : Bytes) (n : ℕ) (few : n ≤ w) (sig : Fin n → Sig)
abbrev Adversary (G : Setting) (w : ℕ) := Input G → Prog (Move G) Move.Reply (Output w)
/-- `μ`, `w₁` and `c`, as the verifier computes them. -/
abbrev Read := Bytes × Vec 6 (ZMod 16) × Challenge
/-- The stock verifier's test of each signature, without its limit on hints, which only helps the adversary, and what it reads. -/
def verified {w : ℕ} {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (pk : PK) (f : Output w) :
    Prog Q R (Prop × (Fin f.n → Read)) := do
  let ok ← each f.n fun i => verify hash pk f.msg (f.sig i)
  pure (∀ i, ok i, ← each f.n fun i => recompute hash pk f.msg (f.sig i))
variable {w : ℕ} {α : Type}
/-- The public part of the game, which ends with `last`. -/
def desk (last : Input G → Output w → Mem G → Code G α) : 
    Layer (Input G) (Move.Reply (G := G)) (Output w) (Input G) (Hook.Ans (G := G)) α where
  σ := (Input G × Bytes) × Mem G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun o => (i, (i, take 64 o), .start)) <$> call (Sum.inl (Hook.ask (.h (PK.of i.a i.t).encode)))
  host x s := (fun r => (r.1, s.1, r.2)) <$> (step s.1.2 s.2 x).via fun y => call (Sum.inl y)
  last f s := (last s.1.1 f s.2).via fun y => call (Sum.inl y)
/-- An event reads the output, the verifier's verdict with what it read, and the public states. -/
abbrev Event (G : Setting) (w : ℕ) := (f : Output w) → Prop → (Fin f.n → Read) → Mem G → Prop
def judge (E : Event G w) (i : Input G) (f : Output w) (s : Mem G) : Code G Bool :=
  (fun r => decide (E f r.1 r.2 s)) <$> verified hashH (.of i.a i.t) f
/-- The probability of an event. -/
def odds (𝒜 : Adversary G w) (E : Event G w) : ℝ := (vault G).chance ((desk (judge E)).run 𝒜)
/-- The requests on the message that all honest signers of a batch have bound at Reveal, whether they were answered or not. -/
def complete (s : Mem G) (msg : Bytes) : Set (Request G) :=
  {rq | ∃ b : Batch G, b.rid = rq.rid ∧ (b.S \ G.C).Nonempty ∧ ∀ i ∈ b.S \ G.C, .bound i b msg rq ∈ s.log}
/-- The premise on disks holds, or one of the two rules of an operator. -/
def Premise (s : Mem G) : Prop := Book.Lined G.board s.log ∨ Book.Tended G.board s.log
/-- **A win.** Distinct signatures pass and outnumber the complete requests on their message, in a run that meets the premise on disks or an
operator's rule. The adversary picks the makers and sets disks back, so it can void the premise, and at `2 m ≤ N + #C` it can do so with no
restore. `Operated` says when it cannot. -/
def Wins : Event G w := fun f ok _ s => ok ∧ Injective f.sig ∧ (complete s f.msg).encard < f.n ∧ Premise s
end HelpedWhiteout
