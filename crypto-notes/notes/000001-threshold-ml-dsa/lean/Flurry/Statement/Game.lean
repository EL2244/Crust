import Flurry.Statement.Vectors
import Flurry.Statement.Sharing
import Flurry.Statement.Budget
import ShortLived.Commit
import ShortLived.Ledger
/-! # The game of shared keys, with ideal pair keys and ideal vouches

`N` parties make short-lived ML-DSA-65 keys and sign under them, any `T` at a time. The adversary holds a fixed set `C` of
fewer than `T` parties, every coordinator and the network. In this file each pair of honest parties shares a uniform key,
and a vouch is an entry in the game's history. `Flurry.Statement.Setup` replaces both by a KEM and signatures.

- *Processes.* Offers, keys and tokens live in the memory of one process. The game numbers these states, and a request
  names one by its number. A restart or a copy of a disk holds none of the earlier states, which the adversary plays by
  naming them no more. Only pair keys last.
- *Steps.* The protocol sends Open with the tags of Agree, and Finish with Check and Vouch. Here they are separate calls,
  which only adds runs. A refused request changes nothing, but Answer spends its token first.
- *Oracles.* `H` is the hash of FIPS 204. `G` is the protocol's hash under its labels, with typed inputs and answers. The
  field `grp` stands for the hash of the list of parties. It is free in each request, which only adds runs.
- *Left out.* Byte forms, which the game takes as one to one on the points that the steps call; draws, which read fresh randomness here; the application, which the
  adversary plays; and tests that only refuse more.

One function `step` holds the tests and the public changes of each step. The record `Code` holds the parts that touch a
secret: `real` is the parties' code, and the simulator is a second `Code`. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
export ShortLived (enc dec steered)

/-! ## The group and the oracles -/
/-- The group with its corrupt set `C`, the limit `U` on opened offers, the peak `P` of a challenge's load, the widths of a
piece with the distribution that the sampler gives it, and the rows by the number of makers. -/
structure Setting where (N T U P : ℕ) (C : Finset (Fin N)) (π1 π2 : ℝ) (piece : PMF Pair) (row : ℕ → Row)
variable (G : Setting)
abbrev Party := Fin G.N
abbrev Tag := Fin 32 → Fin 256
abbrev PairKey := Fin 32 → Fin 256
/-- A pad, or a vector under a pad. A piece uses the part mod `q`, and a nonce the low `b` bits of the part mod `2^23`. -/
abbrev Cover := Vec 6 (Fq × ZMod (2 ^ 23))
/-- The challenge is charged at most the peak at each root. -/
def Setting.Peak (c : Fin 256 → ℤ) : Prop := ∀ j, ShortLived.charge c j ≤ G.P * 2 ^ 32
/-- A challenge above the peak is not answered: it counts as 0 and has no load. -/
def Setting.clip (c : Fin 256 → ℤ) : Fin 256 → ℤ := if G.Peak c then c else 0
def Setting.load (c : Fin 256 → ℤ) (j : Fin 128) : ℕ := if G.Peak c then ShortLived.charge c j else 0
/-- The context of a commitment: to party `i`'s piece, or to its nonce under the key `kid`. -/
inductive Label | piece (grp : Bytes) (i : Party G) | token (kid : Dig) (i : Party G)
/-- What names a key: the makers `D` with the digests of their offers, a salt and the terms. Here and below a row of values
has an entry for each party. The steps read the entries of the set, and `G` reads the row whole. -/
structure Opening where (grp : Bytes) (D : Finset (Party G)) (ds : Party G → Dig) (salt terms : Bytes)
/-- What a maker vouches for. -/
structure Vouch where (D : Finset (Party G)) (kid : Dig) (pk terms : Bytes)
/-- The request that Reveal binds: the key, `μ`, a salt, the signers with the digests of their tokens, and the sum. -/
structure Request where (kid : Dig) (mu salt : Bytes) (S : Finset (Party G)) (L : Party G → Dig) (sum : Cover)
/-- What a tag between two parties says: a gift for an invitation, or the sum with which the sender opened the key. -/
inductive Note | gift (nu : Dig) (γ : ℕ) | agree (sum : Cover)
/-- The inputs of `G` that follow a secret of 32 bytes. The first four follow a pair key. The last follows the secret of a KEM and
gives the pair key of `i` and `j` on the list `grp`. Of the parties' code only the set-up calls it (`Flurry.Statement.Setup`), and the adversary may call it too. -/
inductive Paired
  | deal (grp : Bytes) (i j : Party G) (d : Dig) | keep (i : Party G) (grp : Bytes) (r : Vouch G) (ds : Party G → Dig) (F : Share)
  | mask (kid β : Dig) (lo hi : Party G) | tag (kid : Dig) (i j : Party G) (x : Note) | key (grp : Bytes) (i j : Party G)
/-- The inputs of `G`, by label. -/
inductive GIn
  | commit (st : Label G) (sd : Seed) | key (k : Opening G) | turn (kid : Dig)
  | spin (kid : Dig) (mu salt : Bytes) (S : Finset (Party G)) (L : Party G → Dig)
  | bind (b : ℕ) (ct : Request G) (c : Bytes) | pair (p : PairKey) (x : Paired G)
variable {G}
abbrev Paired.Ans : Paired G → Type | deal .. => Share | mask .. => Share | _ => Tag
def Paired.law : (x : Paired G) → PMF x.Ans
  | deal .. => unif _ | keep .. => unif _ | mask .. => unif _ | tag .. => unif _ | key .. => unif _
abbrev GIn.Ans : GIn G → Type
  | commit .. => Dig × Cover | key _ => Dig | bind .. => Dig | pair _ x => x.Ans | _ => Fin G.N → ZMod 512
def GIn.law : (x : GIn G) → PMF x.Ans
  | commit .. => unif _ | key _ => unif _ | turn _ => unif _ | spin .. => unif _ | bind .. => unif _ | pair _ x => x.law
/-- The word of party `j`, by its place in the set `D`. -/
def byPlace (D : Finset (Party G)) (w : Fin G.N → ZMod 512) (j : Party G) : ZMod 512 :=
  w ⟨#{i ∈ D | i < j}, (card_le_card fun _ h => mem_Iio.2 (mem_filter.1 h).2).trans_lt (by simp)⟩
/-- The part that a piece reads, and the low `b` bits that a nonce reads. -/
def plain (x : Cover) : Vec 6 Fq := fun i => (x i).1
def lowPart (b : ℕ) (x : Cover) : Pad b := fun i => ((x i).2.val : ℕ)
def ofPlain (t : Vec 6 Fq) : Cover := fun i => (t i, 0)
def full {b : ℕ} (x : Pad b) : Cover := fun i => (0, ((x i).val : ℕ))
/-- The input `μ ‖ w₁` of `H` that gives `c~`: the sum less the turned pads is decoded and steered. -/
def point (A : Mat) (ρ : Row) (ct : Request G) (g : Party G → ZMod 512) (pad : Party G → Cover) : Bytes :=
  ct.mu ++ w1Encode (steered ρ.R A (dec (lowPart ρ.b (ct.sum - ∑ j ∈ ct.S, rot (g j) (pad j)))))

/-! ## A party's states -/
structure Offer (G : Setting) where (grp : Bytes) (i : Party G) (sent : Dig × Cover)
/-- A key of one process of party `i`. `made` says that Open made it, from the own `body` and the coordinator's `sum`. It is
finished once it holds `pk` and the tag for a restart. -/
structure Key (G : Setting) extends Opening G where
  (i : Party G) (kid : Dig) (made : Bool) (body sum : Cover) (done : Option (Bytes × Tag)) (checked : Bool)
  (budget : Fin 128 → ℕ) (nu : Option Dig)
structure Token (G : Setting) where (key : ℕ) (cm : Dig) (sw : Cover) (bound : Option (Request G))
def Key.vouch (k : Key G) (pk : Bytes) : Vouch G := ⟨k.D, k.kid, pk, k.terms⟩
abbrev Key.row (k : Key G) : Row := G.row #k.D
/-- The context of a nonce of party `j` for the key. -/
abbrev Key.token (k : Key G) (j : Party G) : Label G := .token k.kid j
/-- The public parts of the states of all honest processes, each under its number, the keys that honest parties hold for
corrupt ones, and the history. A key that Open made has its offer's number. `loose` holds once a Reveal ran while an honest
maker had not opened under its key. -/
structure Mem (G : Setting) where
  (next : ℕ) (offers : ℕ → Option (Offer G)) (keys : ℕ → Option (Key G)) (tokens : ℕ → Option (Token G))
  (named : Party G → Party G → PairKey) (opened : List (Party G × Dig × Opening G)) (sums : List (Party G × Dig × Cover))
  (finished : List (Party G × Bytes × Vouch G × (Party G → Dig))) (vouched : List (Party G × Vouch G))
  (revealed : List (Party G × Vouch G × Bytes × Request G)) (answered : List (Party G × Request G))
  (charged : List (Party G × Request G × (Fin 256 → ℤ))) (invited : List Dig)
  (given : List (Dig × Party G × Party G × Note)) (loose : Prop)
def Mem.empty : Mem G := ⟨0, fun _ => none, fun _ => none, fun _ => none, 0, [], [], [], [], [], [], [], [], [], False⟩
/-- An honest party has vouched for `r`. -/
def Mem.Backs (s : Mem G) (r : Vouch G) : Prop := ∃ j, (j, r) ∈ s.vouched
def Mem.Opened (s : Mem G) (kid : Dig) (j : Party G) : Prop := ∃ k, (j, kid, k) ∈ s.opened
def Mem.Bound (s : Mem G) (ct : Request G) (j : Party G) : Prop := ∃ r msg, (j, r, msg, ct) ∈ s.revealed

/-! ## The steps -/
variable {Q σ α : Type} {R : Q → Type}
/-- An act may refuse. What it changed before stays. -/
abbrev Act (σ : Type) (R : Q → Type) := OptionT (StateT σ (Prog Q R))
def need (o : Option α) : Act σ R α := OptionT.mk (pure o)
def test (p : Prop) : Act σ R Unit := need (if p then some () else none)
def up (p : Prog Q R α) : Act σ R α := OptionT.mk fun s => (fun a => (some a, s)) <$> p
/-- The parts of the steps that touch a secret, with the state `σ` that holds the secrets. `g` and `h` answer the hashes, and
`note` may keep a log of the parties' calls. Each other part gets the public states, and a state with its number. -/
structure Code (G : Setting) (σ : Type) (R : Q → Type) where
  (g : (x : GIn G) → σ → Prog Q R x.Ans) (h : Bytes → σ → Prog Q R Out) (note : GIn G ⊕ Bytes → Dig → σ → σ)
  (offer : Mem G → Bytes → Party G → Act σ R ((Dig × Cover) × (Party G → Share)))
  («open» : Mem G → ℕ → Key G → Act σ R Seed)
  (keep : Mem G → ℕ → Key G → Vouch G → (Party G → ZMod 512) → Share → Act σ R Tag)
  (enter : Mem G → ℕ → Key G → Vouch G → (Party G → ZMod 512) → Share → Tag → Act σ R Dig)
  (commit : Mem G → Key G → Act σ R (Dig × Cover))
  (reveal : Mem G → ℕ → Key G → Token G → Request G → Act σ R Seed)
  (answer : Mem G → ℕ → Key G → Token G → Request G → (Party G → ZMod 512) → (Fin 256 → ℤ) → Dig → Act σ R Share)
  (give : Mem G → Key G → Party G → Note → Act σ R Tag) (take : Mem G → Key G → Party G → Note → Tag → Act σ R Prop)
def head (o : Out) : Dig := fun i => o (i.castLE (by decide))
/-- The 64 bytes that an answer of `G` begins with, at the labels that give a digest. -/
def mark : (x : GIn G) → x.Ans → Option Dig
  | .commit .., v => some v.1 | .key _, v => some v | .bind .., v => some v | _, _ => none
variable (c : Code G σ R)
/-- A party's calls of the hashes. -/
def Code.callG (x : GIn G) : Act σ R x.Ans :=
  OptionT.mk fun s => (fun v => (some v, (mark x v).elim s (c.note (.inl x) · s))) <$> c.g x s
def Code.callH (y : Bytes) : StateT σ (Prog Q R) Out := fun s => (fun o => (o, c.note (.inr y) (head o) s)) <$> c.h y s
/-- The pads of the openings of a set, each of which must give its digest in the context of its own party. -/
def Code.pads (S : Finset (Party G)) (st : Party G → Label G) (sd : Party G → Seed) (d : Party G → Dig) :
    Act σ R (Party G → Cover) :=
  each G.N fun j => if j ∈ S then do let o ← c.callG (.commit (st j) (sd j)); test (o.1 = d j); pure o.2 else pure 0
def Code.turns (k : Key G) : Act σ R (Party G → ZMod 512) := byPlace k.D <$> c.callG (.turn k.kid)
def Code.spins (ct : Request G) : Act σ R (Party G → ZMod 512) := byPlace ct.S <$> c.callG (.spin ct.kid ct.mu ct.salt ct.S ct.L)
def muOf {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (pk msg : Bytes) : M Bytes := do
  pure (take 64 (← hash (take 64 (← hash pk) ++ msg)))
/-- The adversary calls the hashes, names the keys that an honest party holds for corrupt ones, may see the public states,
and sends requests, each to a state by its number. Answer also gives the digest that keys the masks, which is public. -/
inductive Call (G : Setting)
  | g (x : GIn G) | h (y : Bytes) | name (i : Party G) (p : Party G → PairKey) | peek | offer (grp : Bytes) (i : Party G)
  | «open» (o : ℕ) (k : Opening G) (sum : Cover) | agree (κ : ℕ) (j : Party G)
  | finish (κ : ℕ) (sp : Party G → Seed) (sum : Share) | check (κ : ℕ) (tag : Party G → Tag) | vouch (κ : ℕ)
  | commit (κ : ℕ) | reveal (κ τ : ℕ) (salt : Bytes) (S : Finset (Party G)) (L : Party G → Dig) (sum : Cover) (msg : Bytes)
  | answer (τ : ℕ) (sd : Party G → Seed)
  | enter (grp : Bytes) (i : Party G) (r : Vouch G) (ds : Party G → Dig) (sum : Share) (v : Tag)
  | give (κ : ℕ) (j : Party G) (nu : Dig) (γ : ℕ) | take (κ : ℕ) (J : Finset (Party G)) (γ : Party G → ℕ) (tag : Party G → Tag)
abbrev Call.Value : Call G → Type
  | g x => x.Ans | h _ => Out | offer .. => (Dig × Cover) × (Party G → Share) | «open» .. => Seed | finish .. => Tag
  | commit _ => Dig × Cover | reveal .. => Seed | answer .. => Option Share × Dig | enter .. => Dig | agree .. => Tag
  | give .. => Tag | take .. => Fin 128 → ℕ | peek => Mem G | _ => Unit
abbrev Call.Reply (x : Call G) : Type := Option x.Value
def sec (p : Act σ R α) : Act (Mem G × σ) R α := OptionT.mk fun s => (fun r => (r.1, s.1, r.2)) <$> p.run s.2
def mem : Act (Mem G × σ) R (Mem G) := OptionT.mk fun s => pure (some s.1, s)
def put (m : Mem G) : Act (Mem G × σ) R Unit := OptionT.mk fun s => pure (some (), m, s.2)
variable (rho : Fin 32 → Fin 256) (A : Mat)
def step : (x : Call G) → Act (Mem G × σ) R x.Value
  | .g x => OptionT.mk fun s => (fun v => (some v, s)) <$> c.g x s.2
  | .h y => OptionT.mk fun s => (fun o => (some o, s)) <$> c.h y s.2
  | .name i p => do let s ← mem; put { s with named := update s.named i p }
  | .peek => mem
  | .offer grp i => do
    let s ← mem; test (i ∉ G.C); let out ← sec (c.offer s grp i)
    put { s with next := s.next + 1, offers := update s.offers s.next (some ⟨grp, i, out.1⟩) }
    pure out
  | .open o e sum => do
    let s ← mem; let a ← need (s.offers o)
    test (a.grp = e.grp ∧ a.i ∈ e.D ∧ G.T ≤ #e.D ∧ a.sent.1 = e.ds a.i ∧ s.opened.length < G.U)
    let kid ← sec (c.callG (.key e))
    let k : Key G := ⟨e, a.i, kid, true, a.sent.2, sum, none, false, fun _ => initial G.T (G.row #e.D).B #e.D, none⟩
    let sp ← sec (c.open s o k)
    put { s with
      offers := update s.offers o none, keys := update s.keys o k
      opened := (a.i, kid, e) :: s.opened, sums := (a.i, kid, sum) :: s.sums }
    pure sp
  | .agree κ j => do
    let s ← mem; let k ← need (s.keys κ); test k.made
    let tag ← sec (c.give s k j (.agree k.sum))
    put { s with given := (k.kid, k.i, j, .agree k.sum) :: s.given }
    pure tag
  | .finish κ sp sum => do
    let s ← mem; let k ← need (s.keys κ)
    k.done.elim (do
      let pad ← sec (c.pads k.D (.piece k.grp) sp k.ds); let r ← sec (c.turns k)
      let pk := PK.encode ⟨rho, A, high (plain (k.sum - ∑ j ∈ k.D, rot (r j) (pad j)))⟩
      let v ← sec (c.keep s κ k (k.vouch pk) r sum)
      put { s with
        keys := update s.keys κ (some { k with done := some (pk, v) })
        finished := (k.i, k.grp, k.vouch pk, k.ds) :: s.finished }
      pure v) fun d => pure d.2
  | .check κ tag => do
    let s ← mem; let k ← need (s.keys κ); let _ ← need k.done; test k.made
    let ok ← sec (each G.N fun j => if j ∈ k.D.erase k.i then c.take s k j (.agree k.sum) (tag j) else pure True)
    test (∀ j, ok j)
    put { s with keys := update s.keys κ (some { k with checked := true }) }
  | .vouch κ => do
    let s ← mem; let k ← need (s.keys κ); let d ← need k.done; test (k.made ∧ k.checked)
    put { s with vouched := (k.i, k.vouch d.1) :: s.vouched }
  | .commit κ => do
    let s ← mem; let k ← need (s.keys κ); let out ← sec (c.commit s k)
    put { s with next := s.next + 1, tokens := update s.tokens s.next (some ⟨κ, out.1, out.2, none⟩) }
    pure out
  | .reveal κ τ salt S L sum msg => do -- on the formatted message M' = (0, len(ctx), ctx, M)
    let s ← mem; let k ← need (s.keys κ); let d ← need k.done; let a ← need (s.tokens τ)
    let cost := charge (G.P * 2 ^ 32) (#S - G.T + 1)
    test (k.checked ∧ G.T ≤ #S ∧ S ⊆ k.D ∧ k.i ∈ S ∧ a.key = κ ∧ a.bound = none ∧ a.cm = L k.i ∧ ∀ j, cost ≤ k.budget j)
    let ct : Request G := ⟨k.kid, ← sec (liftM (muOf c.callH d.1 msg)), salt, S, L, sum⟩
    let sd ← sec (c.reveal s τ k a ct)
    put { s with
      keys := update s.keys κ (some { k with budget := fun j => k.budget j - cost })
      tokens := update s.tokens τ (some { a with bound := some ct })
      revealed := (k.i, k.vouch d.1, msg, ct) :: s.revealed
      loose := s.loose ∨ ∃ j ∈ k.D \ G.C, ¬ s.Opened k.kid j }
    pure sd
  | .answer τ sd => do
    let s ← mem; let a ← need (s.tokens τ); let ct ← need a.bound; let k ← need (s.keys a.key)
    put { s with tokens := update s.tokens τ none }
    let pad ← sec (c.pads ct.S k.token sd ct.L); let g ← sec (c.spins ct)
    let ct' := take 48 (← sec (liftM (c.callH (point A k.row ct g pad))))
    let o ← sec (liftM (c.callH ct')); let β ← sec (c.callG (.bind k.row.b ct ct'))
    let e := sampleInBall o; let h := #ct.S - G.T + 1
    let z ← sec (c.answer s τ k a ct g (G.clip e) β)
    put { s with
      keys := update s.keys a.key
        (some { k with budget := fun j => k.budget j + (charge (G.P * 2 ^ 32) h - charge (G.load e j) h) })
      tokens := update s.tokens τ none, answered := (k.i, ct) :: s.answered, charged := (k.i, ct, e) :: s.charged }
    pure (if G.Peak e then some z else none, β)
  | .enter grp i r ds sum v => do
    let s ← mem; test (i ∉ G.C ∧ i ∈ r.D ∧ G.T ≤ #r.D)
    let k : Key G := ⟨⟨grp, r.D, ds, [], r.terms⟩, i, r.kid, false, 0, 0, some (r.pk, v), true, 0, none⟩
    let nu ← sec (c.enter s s.next k r (← sec (c.turns k)) sum v)
    put { s with next := s.next + 1, keys := update s.keys s.next (some { k with nu := nu }), invited := nu :: s.invited }
    pure nu
  | .give κ j nu γ => do
    let s ← mem; let k ← need (s.keys κ); test (k.checked ∧ ∀ l, γ ≤ k.budget l)
    let tag ← sec (c.give s k j (.gift nu γ))
    put { s with
      keys := update s.keys κ (some { k with budget := fun l => k.budget l - γ })
      given := (k.kid, k.i, j, .gift nu γ) :: s.given }
    pure tag
  | .take κ J γ tag => do
    let s ← mem; let k ← need (s.keys κ); let nu ← need k.nu
    let ok ← sec (each G.N fun j => if j ∈ J then c.take s k j (.gift nu (γ j)) (tag j) else pure False)
    let J' : Finset (Party G) := {j | ok j}
    let budget := fun l => k.budget l + gain G.T k.i J' γ
    put { s with keys := update s.keys κ (some { k with budget := budget, nu := none }) }
    pure budget

/-! ## The parties' code -/
/-- The key that party `i` holds for party `j`, and by a state's number its opening, its `y` and its share `F_i`. -/
structure Secrets (G : Setting) where (pair : Mem G → Party G → Party G → PairKey) (seed : ℕ → Seed) (y F : ℕ → Share)
/-- The key `K_ij` that the honest party `i` holds: a named key for a corrupt `j`, and else the pair's own. -/
def pairKey (m : Mem G) (pair : Party G → Party G → PairKey) (i j : Party G) : PairKey :=
  if j ∈ G.C then m.named i j else pair (min i j) (max i j)
abbrev Low (G : Setting) := Two (fun _ : Bytes => Out) (GIn.Ans (G := G))
/-- `G` on the key that `i` holds for `j`. -/
def paired (m : Mem G) (i j : Party G) (x : Paired G) : Act (Secrets G) (Low G) x.Ans := do
  up (call (Sum.inr (GIn.pair ((← get).pair m i j) x)))
/-- Draws an opening and hides `v` under its pad. The state with the next number keeps the opening. -/
def close (m : Mem G) (st : Label G) (v : Cover) : Act (Secrets G) (Low G) (Dig × Cover) := do
  let sd ← up (sample (unif Seed)); let o ← up (call (Sum.inr (GIn.commit st sd)))
  modify fun s => { s with seed := update s.seed m.next sd }; pure (o.1, v + o.2)
/-- The share `F_i` and the tag on it for a restart. The key with the number `κ` keeps `F_i`. -/
def share (m : Mem G) (κ : ℕ) (k : Key G) (r : Vouch G) (g : Party G → ZMod 512) (sum : Share) :
    Act (Secrets G) (Low G) Tag := do
  let u ← each G.N fun j => if j ∈ k.D then paired m k.i j (.deal k.grp j k.i (k.ds j)) else pure 0
  let F := sum + ∑ j ∈ k.D, rot (g j) (u j)
  modify fun s => { s with F := update s.F κ F }; paired m k.i k.i (.keep k.i k.grp r k.ds F)
/-- The sum of the masks `m_ij` over `j > i` in `J`, less the sum over `j < i`. -/
def signed (J : Finset (Party G)) (i : Party G) (v : Party G → Share) : Share :=
  ∑ j ∈ J with i < j, v j - ∑ j ∈ J with j < i, v j
def real : Code G (Secrets G) (Low G) where
  g x _ := call (Sum.inr x)
  h y _ := call (Sum.inl y)
  note _ _ s := s
  offer m grp i := do
    let x ← up (sample G.piece); let sent ← close m (.piece grp i) (ofPlain (image A x))
    let u ← each G.N fun j => paired m i j (.deal grp i j sent.1)
    pure (sent, padded G.T i (modq x.1) u)
  «open» _ o _ := do pure ((← get).seed o)
  keep := share
  enter m κ k r g sum v := do test ((← share m κ k r g sum) = v); up (sample (unif Dig))
  commit m k := do
    let x ← up (sample k.row.nonce); modify fun s => { s with y := update s.y m.next (modq x.1) }
    close m (k.token k.i) (full (enc k.row.b (image A x)))
  reveal _ τ _ _ _ := do pure ((← get).seed τ)
  answer m τ k a ct g c β := do
    let v ← each G.N fun j => if j ∈ ct.S.erase k.i then paired m k.i j (.mask k.kid β (min k.i j) (max k.i j)) else pure 0
    let s ← get; pure (rot (g k.i) (s.y τ) + scale c (weight ct.S k.i • s.F a.key) + signed ct.S k.i v)
  give m k j x := paired m k.i j (.tag k.kid k.i j x)
  take m k j x tag := do pure ((← paired m k.i j (.tag k.kid j k.i x)) = tag)

/-! ## The game -/
/-- The adversary starts from `ρ` and `A`, which are uniform, and ends with an output of the type `φ`. -/
abbrev Player (G : Setting) (φ : Type) := (Fin 32 → Fin 256) → Mat → Prog (Call G) Call.Reply φ
/-- A last check may call the hashes as a party does, and then reads the history and the code's state. -/
abbrev Last (G : Setting) (φ σ : Type) (R : Q → Type) (α : Type) :=
  (Fin 32 → Fin 256) → φ → StateT σ (Prog Q R) (Mem G → σ → α)
def play {φ : Type} (s : σ) (𝒜 : Player G φ) (last : Last G φ σ R α) : Prog Q R α := do
  let rho ← sample (unif _); let (f, s) ← (𝒜 rho A).serve (fun x => (step c rho A x).run) (.empty, s)
  let (r, s') ← last rho f s.2; pure (r s.1 s')
/-- A vouched string, the key in it, and a formatted message with its signature under that key. -/
structure Forgery (G : Setting) where (r : Vouch G) (pk : PK) (msg : Bytes) (sig : Sig)
/-- The stock verifier's test, and `μ`, `w₁` and `c`. Under another `ρ` the adversary names the matrix, which only helps it. -/
def reading (E : Forgery G → Prop → Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) → Mem G → σ → α) : Last G (Forgery G) σ R α :=
  fun rho f => do
    let ok ← verify c.callH f.pk f.msg f.sig; let x ← recompute c.callH f.pk f.msg f.sig
    pure (E f (ok ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) x)
/-- The probability of an event of the game, in which each pair of honest parties, and each honest party for itself, holds
a uniform key. -/
def odds (𝒜 : Player G (Forgery G)) (E : Forgery G → Prop → Mem G → Prop) : ℝ := Pr (aside GIn.law do
  let A ← sample (unif Mat); let p ← sample (unif _)
  play (real A) A ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (reading (real A) A fun f ok _ m _ => E f ok m))
/-- The requests on the message that all honest signers bound under the vouched string `r`, so under its key id, key and terms.
Only requests with an honest signer count. -/
def complete (s : Mem G) (r : Vouch G) (msg : Bytes) : Set (Request G) :=
  {ct | G.T ≤ #ct.S ∧ (ct.S \ G.C).Nonempty ∧ ∀ i ∈ ct.S \ G.C, (i, r, msg, ct) ∈ s.revealed}
/-- The signature passes under a key for which an honest party vouched, and no request on the message under that string was
bound by all its honest signers. -/
def Forged (f : Forgery G) (ok : Prop) (s : Mem G) : Prop := ok ∧ s.Backs f.r ∧ complete s f.r f.msg = ∅
/-- A Reveal ran before all honest makers opened, or at some root `j` the complete requests of one key pass its budget. Their
loads `w` lie under the peak and under the load of each challenge that a party answered, and count over `h_S`. -/
def Broken (s : Mem G) : Prop := s.loose ∨ ∃ κ k, s.keys κ = some k ∧
  ∃ (F : Finset (Request G)) (w : Request G → ℕ) (j : Fin 128),
  (∀ ct ∈ F, ct.kid = k.kid ∧ G.T ≤ #ct.S ∧ ∀ i ∈ ct.S \ G.C, s.Bound ct i) ∧ (∀ ct, w ct ≤ G.P * 2 ^ 32) ∧
  (∀ x ∈ s.charged, w x.2.1 ≤ G.load x.2.2 j) ∧ (2 ^ 32 * k.row.B : ℝ) < ∑ ct ∈ F, (w ct : ℝ) / (#ct.S - G.T + 1 : ℕ)
end Flurry
