import ShortLived.Commit
import ShortLived.Statement.Game
/-! # Range keys: the game

A committee of `N` parties, at most `f = (N - 1)/3` of them corrupt, deals a short-lived key with all of its nonces and signs
under it. This file follows the rounds of the specification, with the ideal parts named below.

What is real: Shamir shares of degree `f`, commitments by a random oracle (`G_commit` of the specification, the points `g` here)
whose openings are shared, spare lots, the deal, the plan and the layout of nonces, echoes and holds, the ledger, vouches
under any signature scheme (the claims take a cap on its calls of `H`), and the verifier of FIPS 204.

What is ideal. Corruption is static: the set `C` is fixed before the run, and nothing is erased. The hashes are random
oracles. `ρ` and `A` are drawn at the start of the run, where the specification fixes them once for all keys, so work on
the matrix ahead of time is not counted. Channels are private and authentic, and the bound has no term for ML-KEM, tags
or the signatures on joins and headers that realize them: an honest dealer's points reach honest parties unseen, so the
model reads them from the dealer's coins when they are needed, and an echo of an honest party cannot be forged. Decisions
are compared as values, in place of their digests. The openings of a nonce are tested against their `D` digests in the deal, where the specification keeps one
digest of these (`G(group)`), and no term here prices a collision of it. A session is named by its number, and one process acts for an honest
party in it. A restart ends a process, which the adversary plays by naming it no more. An honest dealer's short vectors,
openings and coefficients are fresh coins here. `RangeKeys.Statement.Full` adds the seeds from which the specification draws them, their
shares and the scores of the test of degree, and carries the bound over.

What the adversary gets for free. It is the coordinator, the network and the application. It names the digests of
corrupt dealers, one party at a time. It knows the points that they dealt, so replies leave out what these points add,
and they may be any values: safety reads neither the test of degree nor complaints. A complaint shows the key of one
link, and on ideal channels an honest party complains of corrupt dealers alone. The adversary names the spare lots and sees
them whole, orders the kept lots, and names the sum of a nonce at its request, where the specification binds it to the plan
by a mark. Corrupt parties echo everything.

Progress is in `RangeKeys.Statement.Progress` and the certificate under a root in `RangeKeys.Statement.Root`. Blame is not
treated. -/
noncomputable section
namespace RangeKeys
open Common ShortLived Classical Finset Function

/-- The committee with its corrupt set `C`, the most sessions `U`, the nonces `L` wanted for a key, the budget `B`, the lots `Λ`
of a dealer, of which the first `ks` are key lots, the nonce lots `ny` that a dealer keeps, and the laws of key lots and
nonce lots. A nonce's image is rounded to `b` bits a coefficient, and `R` is the radius of steering. `Γ` is the scheme of
the identity keys, and `str pk terms` the string of a vouch. -/
structure Setting where
  (N U L B Λ ks ny b : ℕ) (R : ℤ) (C : Finset (Fin N)) (share nonce : PMF Pair)
  (Γ : SigScheme Bytes fun _ => Out) (str : PK → Bytes → Bytes)
instance {b : ℕ} : NeZero (2 ^ b) := ⟨pow_ne_zero _ two_ne_zero⟩
variable (G : Setting)
def Setting.f : ℕ := (G.N - 1) / 3
/-- A nonce sums `D = f + 1` lots, and so does the key. -/
abbrev Setting.D : ℕ := G.f + 1
abbrev Party := Fin G.N
abbrev Lot := Fin G.Λ
/-- A session, a dealer and a lot. -/
abbrev Label := Fin G.U × Party G × Lot G
/-- The opening of a commitment, 17 values modulo `q`. -/
abbrev Op := Fin 17 → Fq
/-- What a lot deals: its opening and the first part of its short vector. -/
abbrev Dealt := Op × Vec 5 Fq
/-- A pad or a body. Key lots use the first part and nonce lots the second. -/
abbrev Cover := Vec 6 Fq × Pad G.b

/-! ## Oracles, coins and shares -/
/-- The coins of one lot: its short vector, its opening, and the coefficients of degree 1 to `f` of its polynomials. -/
structure Coins where (x : Pair) (op : Op) (coef : Fin G.f → Dealt)
/-- `H`, `G`, and the coins of honest dealers, which only the game reads. -/
inductive Point | h (x : Bytes) | g (e : Label G) (op : Op) | coins (e : Label G)
variable {G}
abbrev Point.Ans : Point G → Type | h _ => Out | g .. => Dig × Cover G | coins _ => Coins G
/-- The law of the short vector of a lot. -/
def lotLaw (a : Lot G) : PMF Pair := if a.val < G.ks then G.share else G.nonce
def Point.law : (z : Point G) → PMF z.Ans
  | h _ => unif _ | g .. => unif _
  | coins e => do pure ⟨← lotLaw e.2.2, ← unif _, ← unif _⟩
abbrev O (G : Setting) := Prog (Point G) Point.Ans
def hash (x : Bytes) : O G Out := call (Point.h x)
def commit (e : Label G) (op : Op) : O G (Dig × Cover G) := call (Point.g e op)
def coins (e : Label G) : O G (Coins G) := call (Point.coins e)
/-- Party `l` holds the values at the point `l + 1`, since parties are numbered from 0 here. -/
def Coins.share (c : Coins G) (l : Party G) : Dealt :=
  (c.op, modq c.x.1) + ∑ k, ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1) • c.coef k
/-- What a commitment hides: `Ā x` for a key lot and its public form for a nonce lot. -/
def content (A : Mat) (a : Lot G) (x : Pair) : Cover G :=
  if a.val < G.ks then (image A x, 0) else (0, enc G.b (image A x))
/-- The digest and the body of an honest dealer's lot. -/
def sealed (A : Mat) (e : Label G) : O G (Dig × Cover G) := do
  let c ← coins e; let o ← commit e c.op; pure (o.1, content A e.2.2 c.x + o.2)

/-! ## Decisions -/
/-- The counted dealers, their digests, and the lots that each keeps: one key lot and `ny` nonce lots. Places read `kept` below
`ny` alone. It is typed on all numbers for ease, and costs are meant for deals that are given as finite lists. -/
structure Deal (G : Setting) where
  (counted : Finset (Party G)) (cm : Party G → Lot G → Dig) (key : Party G → Lot G) (kept : Party G → ℕ → Lot G)
def Deal.Ok (d : Deal G) : Prop := G.D ≤ #d.counted ∧ ∀ i,
  (d.key i).val < G.ks ∧ (∀ n, G.ks ≤ (d.kept i n).val) ∧ Set.InjOn (d.kept i) (Set.Iio G.ny)
def Deal.Spare (d : Deal G) (i : Party G) (a : Lot G) : Prop := i ∈ d.counted ∧ a ≠ d.key i ∧ ∀ n < G.ny, a ≠ d.kept i n
/-- The deal, the `r + 1` passing dealers `P`, the key dealers `K`, and the claimed sum of the key lots' bodies. -/
structure Plan (G : Setting) where
  (deal : Deal G) (r : ℕ) (P : Fin (r + 1) ↪ Party G) (K : Fin G.D ↪ Party G) (sum : Vec 6 Fq)
def Plan.Ok (π : Plan G) : Prop := (∀ i, π.P i ∈ π.deal.counted) ∧ ∀ i, π.K i ∈ Set.range π.P
/-- The number of nonces. -/
def Plan.size (π : Plan G) : ℕ := min G.L ((π.r + 1) * G.ny / G.D)
/-- The dealer and the lot at place `i` of the key (`none`) or of nonce `v`. -/
def Plan.place (π : Plan G) : Option ℕ → Fin G.D → Party G × Lot G
  | none, i => (π.K i, π.deal.key (π.K i))
  | some v, i => let x := v * G.D + i; let j := π.P (.ofNat _ x); (j, π.deal.kept j (x / (π.r + 1)))
/-- A request that a party has echoed: the formatted message, its digest and the claimed sum of bodies. -/
structure Request (G : Setting) where (msg mu : Bytes) (sum : Pad G.b)

/-! ## States -/
/-- The process of an honest party in one session: the digests that it took from each dealer, the decisions that it
echoed, its key vector and the challenges that it has charged. -/
structure Process (G : Setting) where
  (got : Party G → Option (Lot G → Dig)) (deal : Option (Deal G)) (plan : Option (Plan G))
  (t : Option (Vec 6 Fq)) (req : ℕ → Option (Request G)) (known : ℕ → Option (Fin 256 → ℤ))
/-- The dealings made, the processes, and each string that a party vouched for. -/
structure State (G : Setting) where
  (dealt : Fin G.U → Party G → Prop) (proc : Fin G.U → Party G → Process G) (vouched : List (Party G × Bytes))
def State.empty : State G :=
  ⟨fun _ _ => False, fun _ _ => ⟨fun _ => none, none, none, none, fun _ => none, fun _ => none⟩, []⟩
def State.put (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) : State G :=
  { s with proc := update s.proc κ (update (s.proc κ) l p) }
/-- The honest parties that meet `p` and the corrupt ones make a quorum of `N - f`. -/
def Quorum (p : Party G → Prop) : Prop := G.N - G.f ≤ #{j | j ∉ G.C ∧ p j} + #G.C
variable (s : State G) (κ : Fin G.U) (l : Party G)
def State.HoldsDeal (d : Deal G) : Prop := (s.proc κ l).deal = some d ∧ Quorum fun j => (s.proc κ j).deal = some d
def State.HoldsPlan (π : Plan G) : Prop := (s.proc κ l).plan = some π ∧ Quorum fun j => (s.proc κ j).plan = some π
/-- Party `j` echoed, for index `v` under the plan `π`, a request with the digest and the sum of `r`. -/
def State.Echoed (π : Plan G) (v : ℕ) (r : Request G) (j : Party G) : Prop :=
  (s.proc κ j).plan = some π ∧ ∃ r' ∈ (s.proc κ j).req v, r'.mu = r.mu ∧ r'.sum = r.sum
def State.HoldsRequest (π : Plan G) (v : ℕ) (r : Request G) : Prop :=
  (s.proc κ l).plan = some π ∧ (s.proc κ l).req v = some r ∧ Quorum (s.Echoed κ π v r)
/-- The ledger at root `j`, when index `v` is to be answered: the charges of all charged indexes, and the worst case
for each lower index that is not charged. -/
def Process.load (p : Process G) (v : ℕ) (j : Fin 128) : ℕ :=
  ∑ u ∈ range G.L, (p.known u).elim (if u < v then worst else 0) (charge · j)

/-! ## The steps of honest parties -/
/-- What the steps need from the hashes and from the coins of honest dealers: a call of `G` by the adversary or in an honest
party's test of an opening, the digest and body of a lot, its points at all parties (of which the corrupt ones leave), a spare lot, party `l`'s shares of the openings of the key or of a
requested nonce, and its share of a response. -/
inductive Need (G : Setting)
  | hash (x : Bytes) | commit (e : Label G) (op : Op) | test (e : Label G) (op : Op) | sealed (e : Label G)
  | points (e : Label G) | spare (e : Label G) (l : Party G)
  | openings (κ : Fin G.U) (π : Plan G) (w : Option (ℕ × Request G)) (l : Party G)
  | response (κ : Fin G.U) (π : Plan G) (v : ℕ) (l : Party G) (c : Fin 256 → ℤ)
abbrev Need.Ans : Need G → Type
  | hash _ => Out | commit .. | sealed _ => Dig × Cover G | test .. => Option (Dig × Cover G)
  | points _ => Party G → Dealt | spare .. => Dealt × Pair × Op
  | openings .. => Fin G.D → Op | response .. => Vec 5 Fq
/-- Party `l`'s shares of the lots of honest dealers at the `D` places of the key or of a nonce. -/
def shares (π : Plan G) (w : Option ℕ) : O G (Fin G.D → Dealt) := each G.D fun i =>
  if (π.place w i).1 ∈ G.C then pure 0 else (·.share l) <$> coins (κ, π.place w i)
/-- How the protocol meets these needs. -/
def real (A : Mat) : (x : Need G) → O G x.Ans
  | .hash x => hash x | .commit e op => commit e op | .test e op => some <$> commit e op | .sealed e => sealed A e
  | .points e => (·.share) <$> coins e
  | .spare e l => (fun c => (c.share l, c.x, c.op)) <$> coins e
  | .openings κ π w l => (fun v i => (v i).1) <$> shares κ l π (w.map (·.1))
  | .response κ π v l c => do
    let y ← shares κ l π (some v); let k ← shares κ l π none; pure (∑ i, (y i).2 + scale c (∑ i, (k i).2))
abbrev Step (G : Setting) := Prog (Need G) Need.Ans
def needHash (x : Bytes) : Step G Out := call (Need.hash x)
/-- The sum of the pads of `D` openings, each of which must give its digest in the deal. -/
def pads (π : Plan G) (w : Option ℕ) (ops : Fin G.D → Op) : Step G (Option (Cover G)) := do
  let o : Fin G.D → Option (Dig × Cover G) ← each G.D fun i => call (Need.test (κ, π.place w i) (ops i))
  pure (if ∀ i, (o i).map (·.1) = some (π.deal.cm (π.place w i).1 (π.place w i).2) then some (∑ i, (o i).elim 0 (·.2))
    else none)
/-- The share of the response, if the ledger allows it. -/
def respond (π : Plan G) (v : ℕ) (c : Fin 256 → ℤ) : Step G (Option (Vec 5 Fq) × State G) :=
  if ∀ j, (s.proc κ l).load v j ≤ G.B * 2 ^ 32 then (some ·, s) <$> call (Need.response κ π v l c) else pure (none, s)
/-- The requests that the adversary sends to a process. -/
inductive Ask (G : Setting)
  | deal | take (i : Party G) | give (i : Party G) (cm : Lot G → Dig) | echoDeal (d : Deal G) | spares
  | echoPlan (π : Plan G) | openKey | vouch (ops : Fin G.D → Op) (terms : Bytes)
  | request (v : ℕ) (msg : Bytes) (sum : Pad G.b) | «open» (v : ℕ) | answer (v : ℕ) (ops : Fin G.D → Op)
abbrev Ask.Value : Ask G → Type
  | deal => (Lot G → Dig × Cover G) × (Lot G → Party G → Dealt) | spares => Party G → Lot G → Dealt × Pair × Op
  | openKey | «open» _ => Fin G.D → Op | answer .. => Vec 5 Fq | _ => Unit
variable (a : Rho × Mat)
/-- One step of the process of the honest party `l` in session `κ`. A refusal gives `none`. -/
def act : (x : Ask G) → Step G (Option x.Value × State G)
  | .deal => if s.dealt κ l then pure (none, s) else do -- round 3: digests, bodies and the corrupt parties' points
      let o : Lot G → Dig × Cover G ← each G.Λ fun b => call (Need.sealed (κ, l, b))
      let u : Lot G → Party G → Dealt ← each G.Λ fun b => call (Need.points (κ, l, b))
      pure (some (o, fun b j => if j ∈ G.C then u b j else 0),
        { s with dealt := update s.dealt κ (update (s.dealt κ) l True) })
  | .take i => let p := s.proc κ l -- round 4, for an honest dealer
      if i ∉ G.C ∧ s.dealt κ i ∧ p.got i = none then do
        let o : Lot G → Dig × Cover G ← each G.Λ fun b => call (Need.sealed (κ, i, b))
        pure (some (), s.put κ l { p with got := update p.got i (some fun b => (o b).1) })
      else pure (none, s)
  | .give i cm => let p := s.proc κ l -- round 4, for a corrupt dealer
      pure (if i ∈ G.C ∧ p.got i = none then (some (), s.put κ l { p with got := update p.got i (some cm) }) else (none, s))
  | .echoDeal d => let p := s.proc κ l -- round 5
      pure (if p.deal = none ∧ d.Ok ∧ ∀ i ∈ d.counted, p.got i = some (d.cm i) then
        (some (), s.put κ l { p with deal := some d }) else (none, s))
  | .spares => match (s.proc κ l).deal with -- round 6
      | some d => if s.HoldsDeal κ l d then do
          let v : Party G → Lot G → Dealt × Pair × Op ← each G.N fun i => each G.Λ fun b =>
            if i ∉ G.C ∧ d.Spare i b then call (Need.spare (κ, i, b) l) else pure 0
          pure (some v, s)
        else pure (none, s)
      | none => pure (none, s)
  | .echoPlan π => let p := s.proc κ l -- round 7
      pure (if p.plan = none ∧ s.HoldsDeal κ l π.deal ∧ π.Ok then (some (), s.put κ l { p with plan := some π })
        else (none, s))
  | .openKey => match (s.proc κ l).plan with -- round 8
      | some π => if s.HoldsPlan κ l π then (some ·, s) <$> call (Need.openings κ π none l) else pure (none, s)
      | none => pure (none, s)
  | .vouch ops terms => let p := s.proc κ l -- round 9
      match p.plan with
      | some π => if s.HoldsPlan κ l π ∧ p.t = none then do
          pure ((← pads κ π none ops).elim (none, s) fun pad => let t := π.sum - pad.1
            (some (), { s.put κ l { p with t := some t } with
              vouched := (l, G.str (PK.of a t) terms) :: s.vouched }))
        else pure (none, s)
      | none => pure (none, s)
  | .request v msg sum => let p := s.proc κ l -- round 1 of signing; the call is the application's approval
      match p.plan, p.t with
      | some π, some t => if v < π.size ∧ p.req v = none then do
          let mu ← digest needHash (PK.of a t) msg
          pure (some (), s.put κ l { p with req := update p.req v (some ⟨msg, mu, sum⟩) })
        else pure (none, s)
      | _, _ => pure (none, s)
  | .open v => match (s.proc κ l).plan, (s.proc κ l).req v with -- round 2 of signing
      | some π, some r => if s.HoldsRequest κ l π v r then (some ·, s) <$> call (Need.openings κ π (some (v, r)) l)
        else pure (none, s)
      | _, _ => pure (none, s)
  | .answer v ops => let p := s.proc κ l -- round 3 of signing
      match p.plan, p.req v with
      | some π, some r => if s.HoldsRequest κ l π v r then
          (p.known v).elim (do
            (← pads κ π (some v) ops).elim (pure (none, s)) fun pad => do
              let c := (← challengeOf needHash r.mu (steered G.R a.2 (dec (r.sum - pad.2)))).2
              let p := { p with known := update p.known v (some c) }
              if ∀ j, p.load 0 j ≤ G.B * 2 ^ 32 then respond (s.put κ l p) κ l π v c else pure (none, s))
            (respond s κ l π v)
        else pure (none, s)
      | _, _ => pure (none, s)

/-! ## The game -/
/-- The adversary calls the hashes, sends a request to a process, or has an honest identity key sign. -/
inductive Move (G : Setting)
  | hash (x : Bytes) | commit (e : Label G) (op : Op) | ask (κ : Fin G.U) (l : Party G) (x : Ask G)
  | sign (i : Party G) (m : Bytes)
abbrev Move.Reply : Move G → Type
  | hash _ => Out | commit .. => Dig × Cover G | ask _ _ x => Option x.Value | sign .. => Option G.Γ.Sig
def Move.isHash : Move G → Bool | hash _ | commit .. => true | _ => false
/-- An identity key signs a string that its party vouched for, and any string that has not the form of a vouch. -/
def State.MaySign (i : Party G) (m : Bytes) : Prop := i ∉ G.C ∧ ((i, m) ∈ s.vouched ∨ ∀ pk terms, m ≠ G.str pk terms)
/-- The challenger's calls: the needs of the steps, and signatures under identity keys. -/
abbrev Below (G : Setting) : Need G ⊕ Party G × Bytes → Type := Two Need.Ans fun _ => Option G.Γ.Sig
def host : (x : Move G) → State G → Prog _ (Below G) (x.Reply × State G)
  | .hash x, s => (·, s) <$> call (Sum.inl (Need.hash x))
  | .commit e op, s => (·, s) <$> call (Sum.inl (Need.commit e op))
  | .ask κ l x, s => if l ∈ G.C then pure (none, s) else (act s κ l a x).via fun y => call (Sum.inl y)
  | .sign i m, s => if s.MaySign i m then (·, s) <$> call (Sum.inr (i, m)) else pure (none, s)
/-- A card (key, terms, and vouches of `D` distinct parties), a formatted message and signatures on it. -/
structure Forgery (G : Setting) where
  (pk : PK) (terms : Bytes) (who : Fin G.D ↪ Party G) (vouches : Fin G.D → G.Γ.Sig) (msg : Bytes) (sigs : List Sig)
abbrev Keys (G : Setting) := Party G → G.Γ.PK
/-- The adversary starts from the seed, the matrix and the identity keys. -/
abbrev Adversary (G : Setting) := (Rho × Mat) × Keys G → Prog (Move G) Move.Reply (Forgery G)
/-- The verifier's tests. Vouches of corrupt parties pass untested, and under another `ρ` the adversary names the matrix. -/
def passes (pub : Keys G) (f : Forgery G) : P Prop := do
  let card ← each G.D fun i => G.Γ.verify (pub (f.who i)) (G.str f.pk f.terms) (f.vouches i)
  let ok ← f.sigs.mapM (accepts call 55 f.pk f.msg)
  pure ((∀ i, f.who i ∉ G.C → card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧ ∀ b ∈ ok, b)
/-- The sessions and indexes at which an honest party with this key holds a request on this message. -/
def State.heldOn (pk : PK) (msg : Bytes) : Finset (Fin G.U × ℕ) := {x ∈ univ ×ˢ range G.L | ∃ l π r t,
  s.HoldsRequest x.1 l π x.2 r ∧ r.msg = msg ∧ (s.proc x.1 l).t = some t ∧ (PK.of a t).encode = pk.encode}
/-- The end of a run: the output, the verifier's verdict and the last state. -/
structure Ending (G : Setting) where (a : Rho × Mat) (pub : Keys G) (f : Forgery G) (ok : Prop) (s : State G)
/-- A forgery: more valid signatures under a vouched key than requests held under it on the message. At one signature, no honest
party with this key held a request on the message. -/
def Ending.Forged (e : Ending G) : Prop := e.ok ∧ #(e.s.heldOn e.a e.f.pk e.f.msg) < e.f.sigs.length
/-- The challenger's calls in the protocol, with the secret identity keys `sk`. -/
def below (A : Mat) (sk : Party G → G.Γ.SK) : (x : Need G ⊕ Party G × Bytes) → O G (Below G x)
  | .inl y => real A y | .inr y => (G.Γ.sign (sk y.1) y.2).via hash
def play (𝒜 : Adversary G) : O G (Ending G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via hash; let pub := fun i => (k i).1
  let r ← ((𝒜 (a, pub)).serve (host a) .empty).via (below a.2 fun i => (k i).2)
  pure ⟨a, pub, r.1, ← (passes a pub r.1).via hash, r.2⟩
def game (𝒜 : Adversary G) : O G (Ending G) := do play (← sample (unif (Rho × Mat))) 𝒜
/-- The probability of an event at the end of the game. -/
def chance (𝒜 : Adversary G) (E : Ending G → Prop) : ℝ :=
  (lazy Point.law (E <$> game 𝒜) (fun _ => none) True).toReal
end RangeKeys
