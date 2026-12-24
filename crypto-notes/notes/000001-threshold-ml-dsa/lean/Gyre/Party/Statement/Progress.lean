import Gyre.Party.Statement.Coordinator
import Gyre.Party.Statement.Game
import Fips204.Statement.Model
/-! # Progress under an honest coordinator, on bytes

A round delivers what the coordinator sends out, collects the members' replies and hands them to the coordinator. With `T` or
more parties honest and on time, and all others absent from the start, a batch ends as its program ends when it runs in the clear on the extracted values. In every state,
whatever the replies, a signature that the coordinator gives is what `assemble` forms on a `c~` that is the hash of `μ` and `w₁`.

The counts 27 and 23 are caps that the proofs give, and the four rounds of a resharing are exact. No claim says what a member stores in a key
generation that fails. -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Circuit (keyPrepare keyFinish)
open Gyre.Engine (Plan)
variable (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
  (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))) (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)

/-- The log and the book leave room in memory, and so do the deliveries and the replies. -/
def Lead.Roomy (c : Lead) : Prop :=
  (c.log.map fun e => 8 + e.common.length + (e.own.map List.length).sum).sum < 2 ^ 60 ∧ c.book.objections.length < 2 ^ 30
def Lead.Takes (c : Lead) (replies : List (ℕ × Option Bytes)) : Prop :=
  c.Roomy ∧ (∀ a ∈ c.outgoing, a.2.length < 2 ^ 62) ∧ ∀ a ∈ replies, (a.2.getD []).length < 2 ^ 40
/-- One round. A member that aborts stays silent. One that stores a share replies with its certificate, and `stored` shows the share
until its next delivery. Without room for the log or a reply, nothing moves. -/
def round (me : ℕ → Identity) (c : Lead) (xs : ℕ → Member) : Event × Lead × (ℕ → Member) :=
  let out := c.outgoing
  let go (i : ℕ) := (out.find? (·.1 = i)).map fun a => { xs i with stored := none }.step O H E Ends (some (me i)) a.2
  let got (i : ℕ) : Option Bytes := (go i).bind fun r => r.2.stored.elim r.1.toOption (some ·.2)
  let replies := out.map fun a => (a.1, got a.1); let y := c.incoming O H E Ends dec assemble replies
  if c.Takes replies then (y.1, y.2, fun i => ((go i).map (·.2)).getD (xs i)) else (.next, c, xs)
/-- Rounds up to an event other than `next`, or up to `n` rounds. -/
def drive (me : ℕ → Identity) : ℕ → Lead → (ℕ → Member) → Event × Lead × (ℕ → Member)
  | 0, c, xs => (.next, c, xs)
  | n + 1, c, xs => match round O H E Ends dec assemble me c xs with
    | (.next, c', xs') => drive me n c' xs'
    | r => r

/-! ## An honest committee -/
/-- The lengths of hash.rs and of signatures, and the form of ML-KEM's keys. -/
structure Sound : Prop where
  long : (∀ k b, (O.digest k b).length = 64) ∧ (∀ V k b, (O.view V k b).length = 64) ∧ (∀ l, (O.linkKemSeed l).length = 64) ∧
    (∀ l v t, (O.batchSeed l v t).length = 64 ∧ (O.nonce l v t).length = 64 ∧ (O.spareSeed l v t).length = 64)
  short : (∀ l d, (O.linkCoins l d).length = 32) ∧ (∀ l v t, (O.hedgeSeed l v t).length = 64) ∧ (∀ s n, (O.hedge s n).length = 64) ∧
    (∀ a b c d, (O.signCoins a b c d).length = 32) ∧ (∀ s d i, (O.sessionSeed s d i).length = 32) ∧
    (∀ k s i l, (O.dealtKey k s i l).length = 32 ∧ (O.keyName k s i l).length = 64 ∧ (O.spareCoins k s i l).length = 32 ∧
      (O.padHalf k s i l).length = 32 ∧ (O.tagKey k s i l).length = 32) ∧
    (∀ a k s i l y c, (O.keyMask a k s i l y c).length = 32) ∧ (∀ k s i l y, (O.tag k s i l y).length = 32)
  kem : ∀ s, s.length = 64 → O.validKey (O.kemKey s) ∧ (O.kemKey s).length = kemBytes
  sig : ∀ sk ctx m rnd, (O.sign sk ctx m rnd).length ≤ sigBytes
variable (x : Task) (me : ℕ → Identity) (link fresh : ℕ → Bytes)
/-- The signature of party `i` on this text verifies, in whichever call of the batch it is made. -/
def Works (i : ℕ) (purpose : String) (what : Bytes) : Prop := ∀ n,
  let σ := { me i with fresh := O.hedge (O.hedgeSeed (link i) (fresh i) (x.name O)) n }.sign O purpose what
  x.who.signed O i purpose what σ ∧ σ.length = sigBytes
/-- The parties `here` of a valid task, `T` or more, are honest, their links decapsulate, and their hellos verify. -/
structure Committed (here : List ℕ := x.who.all) : Prop where
  valid : x.Valid O
  enough : here.Sublist x.who.all ∧ x.who.T ≤ here.length
  keys : ∀ i ∈ here, x.who.keys.getD (i - 1) [] = (me i).vk ∧ O.kemKey (O.linkKemSeed (link i)) = x.who.linkKey i
  links : ∀ i ∈ here, ∀ l ∈ here, i ≠ l → ∃ ct k, linkTo O (link i) (x.who.linkKey l) = some (ct, k) ∧
    ct.length = kemBytes ∧ O.decapsulate (O.linkKemSeed (link l)) ct = some k
  hellos : ∀ i ∈ here, Works O x me link fresh i "gyre/hello"
    (helloText O (x.name O) i (O.nonce (link i) (fresh i) (x.name O) ++ O.kemKey (O.spareSeed (link i) (fresh i) (x.name O))))
/-- The parties `here` join with the shares that they hold, the others send no hello, and the coordinator lists under a clean book. -/
def start (held : ℕ → Option Share) (here : List ℕ := x.who.all) : Option (Lead × (ℕ → Member)) := do
  let y (i : ℕ) := if i ∈ here then join O (me i) x i (link i) (held i) (fresh i) else none; let no := x.who.all.map fun _ => false
  let c ← lead O x ⟨no, no, no, []⟩ (x.who.all.map fun i => (y i).map (·.2))
  match ← here.mapM y with
  | [] => none
  | a :: _ => some (c, fun i => ((y i).getD a).1)
/-- The seed from which party `i` deals in the batch `B`. -/
def seedOf (B : Batch) (i : ℕ) : Bytes := O.sessionSeed (O.batchSeed (link i) (fresh i) (x.name O)) B.sid i
/-- The signatures on the headers of the batch verify. -/
def Headed (B : Batch) : Prop := ∀ i ∈ B.listed, let seed := seedOf O x link fresh B i
  Works O x me link fresh i "gyre/header" (B.named O 14 i (B.deal O i seed (B.seals O x.who i seed (link i))).header)
/-- The extracted values of a batch in which all listed parties deal. -/
def clear (B : Batch) : ℕ → Fq := tape B.listed (B.listed.map fun i => through (B.seeded i)
  ((B.seeded i).map fun l => B.stream O (O.dealtKey (seedOf O x link fresh B i) B.sid i l) i l) 0 B.len) B.f
/-- From the view `V`, the program in the clear draws a challenge of zero before its lock. Each has chance `q^-16`. -/
def Zero : Bytes → Plan Fq → Prop
  | V, .sum v k => Zero (O.view V 3 (pack v)) (k v)
  | V, .coin k => O.challenge V = 0 ∨ Zero (O.view V 14 (pack (List.ofFn (O.challenge V)))) (k (O.challenge V))
  | _, _ => False
/-- The decoder keeps a list of `2f + 1` or more vectors that all lie on polynomials of degree `f`, as `Decodes` asks. -/
def Keeps : Prop := ∀ f n l, (l.map (·.1)).Pairwise (· < ·) → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 →
  2 * f + 1 ≤ l.length → OnCurves f n l → dec f n l = some l

/-! ## The claims -/
/-- **Key generation.** The first `T + f` parties that join are listed. But for a challenge of zero, the batch ends within 27 rounds. Each
listed party stores the key of the clear run with its point of one sharing
of `s₁` of degree `f`, and the coordinator gives the key with all certificates if they verify. It fails if the tape is void or
ExpandA passes its bound. -/
def Generates : Prop := ∀ x me link fresh here, Sound O → Keeps dec → x.kind = .keygen → Committed O x me link fresh here →
  ∃ c xs, start O x me link fresh (fun _ => none) here = some (c, xs) ∧ c.batch.listed = here.take (x.who.T + x.who.f) ∧
    (Headed O x me link fresh c.batch → let τ := clear O x link fresh c.batch
    Zero O (round O H E Ends dec assemble me c xs).2.1.view (Engine.keygen E τ) ∨ ∃ n ≤ 27,
      let r := drive O H E Ends dec assemble me n c xs
      match (keyPrepare fun t => τ (2944 + t)).run.2 with
      | none => r.1 = .failed
      | some k => let (rho, t) := (keyFinish E k).run.2
        if Ends rho then r.1 ≠ .next ∧ ∃ s : Sharing, s.rho = rho ∧ s.t = t ∧
          (∃ P : Fin 1280 → Polynomial Fq, (∀ j, (P j).natDegree ≤ x.who.f ∧ (P j).eval 0 = k.s1 j) ∧ ∀ i ∈ c.batch.listed,
            (r.2.2 i).stored.map (·.1) = some ⟨s, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), link i⟩) ∧
          ((∀ i ∈ c.batch.listed, Works O x me link fresh i "gyre/certificate"
            (O.digest 6 (x.name O ++ (PK.of (rho, E rho) t).encode ++ s.name))) → ∃ rs, r.1 = .key s c.batch.listed rs)
        else r.1 = .failed)
/-- The signature of a prepared attempt in the clear, with the high bits that its first opening gives. -/
def signed (Γ : Engine.Suite) (s : Sharing) (s1 : Vec 5 Fq) (m : Bytes) (r : Γ.Ready Fq) : Option (Sig × Vec 6 (ZMod 16)) :=
  let y := (Γ.finish H (E s.rho) s.t s1 r (take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m)))).run
  y.2.map (·, fun j => (Circuit.unpack 5 16 ((y.1.headD []).getD · 0) j : ℕ) + 1 - ((Γ.pub r).getD j 0).val)
/-- **Signing.** The parties that join hold points of one sharing of a generated key. But for a challenge of zero, a batch locks within
23 rounds. It takes an approved message if an attempt is not void. Within three rounds for each attempt and two more, it then ends with what `assemble` gives on the first accepted attempt of the clear
run, whose signature the stock verifier accepts, and it uses up the attempts exactly if none is accepted. -/
def Signs : Prop := ∀ x me link fresh here (s : Sharing) κ k (P : Fin 1280 → Polynomial Fq) (ctx m : Bytes), Sound O → Keeps dec →
  x.kind = .sign → x.sharing = some s → Committed O x me link fresh here → ctx.length ≤ 255 → m.length < 2 ^ 31 →
  (keyPrepare κ).run.2 = some k → (keyFinish E k).run.2 = (s.rho, s.t) → (∀ j, (P j).natDegree ≤ x.who.f ∧ (P j).eval 0 = k.s1 j) →
  ∃ c xs, start O x me link fresh (fun i => some ⟨s, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), link i⟩) here = some (c, xs) ∧
    c.batch.listed = here.take (x.who.T + x.who.f) ∧ (Headed O x me link fresh c.batch →
    let τ := clear O x link fresh c.batch; let M := formatted ctx m; let pk := PK.of (s.rho, E s.rho) s.t
    let rs := (List.range x.attempts).filterMap fun b => (x.suite.prepare (E s.rho) fun i => τ (2944 + x.suite.len * b + i)).run.2
    Zero O (round O H E Ends dec assemble me c xs).2.1.view
      (Engine.sign x.suite H (s.rho, E s.rho) s.t k.s1 (x.atOnce - 1) x.attempts τ) ∨ ∃ n ≤ 23,
      let r := drive O H E Ends dec assemble me n c xs; let y := r.2.1.sign O M [] []
      r.1 = .ready ∧ r.2.1.Roomy ∧ (y.1 = true ↔ rs ≠ []) ∧ (rs ≠ [] → ∃ n' ≤ 3 * rs.length + 2,
        let e := (drive O H E Ends dec assemble me n' y.2 fun i => (r.2.2 i).approve O ctx m).1
        match rs.findSome? (signed H E x.suite s k.s1 M) with
        | none => e = .exhausted rs.length
        | some (σ, w1) => Env.closed.Pr (accepts (fun x => pure (H x)) 55 pk M σ) = 1 ∧
            ∃ t ≤ rs.length, e = (assemble pk.encode σ.ct σ.z w1).elim .failed (.signature · t)))
/-- What member `i` answers to its next delivery. -/
def said (me : ℕ → Identity) (c : Lead) (xs : ℕ → Member) (i : ℕ) : Bytes :=
  ((c.outgoing.find? (·.1 = i)).bind fun a => ((xs i).step O H E Ends (some (me i)) a.2).1.toOption).getD []
/-- The sharing that a resharing hands on: the secret of `P`, with the next `f` blocks of the tape `τ` as its higher coefficients. -/
def handed (P : Fin 1280 → Polynomial Fq) (f : ℕ) (τ : ℕ → Fq) (t : Fin 1280) : Polynomial Fq :=
  .C ((P t).eval 0) + ∑ k ∈ range f, .C (τ (1280 * k + t)) * .X ^ (k + 1)
/-- **Resharing.** The parties that join hold points of one sharing, and reach the link keys of the next record. If their signatures on
the gifts verify, the batch ends after four rounds with the gifts of all listed parties. Each newcomer that holds no share under its link seed, and whose links
decapsulate, takes from its parcel its point of the sharing of `s₁` that the clear tape gives at the next degree, under the new name. With the receipts of all newcomers, the old shares may go. -/
def Reshares : Prop := ∀ x me link fresh here (s : Sharing) next (P : Fin 1280 → Polynomial Fq), Sound O → x.kind = .reshare →
  x.sharing = some s → x.target = some next → Committed O x me link fresh here → (∀ t, (P t).natDegree ≤ x.who.f) →
  (∀ i ∈ here, ∀ j ∈ next.all, ∃ a ∈ linkTo O (link i) (next.linkKey j), a.1.length = kemBytes) →
  let old (i : ℕ) : Share := ⟨s, x.who.name O, i, x.wide, fun t => (P t).eval (i : Fq), link i⟩
  ∃ c xs, start O x me link fresh (some <| old ·) here = some (c, xs) ∧ c.batch.listed = here.take (x.who.T + x.who.f) ∧
    (Headed O x me link fresh c.batch → let y := drive O H E Ends dec assemble me 3 c xs
    (∀ i ∈ c.batch.listed, Works O x me link fresh i "gyre/given" (O.digest 22 (x.name O ++ c.batch.sid ++ y.2.1.view ++
      cut (said O H E Ends me y.2.1 y.2.2 i) 1 (64 * next.keys.length)))) →
    let r := drive O H E Ends dec assemble me 4 c xs
    let new := made O c.batch.sid r.2.1.view s.rho s.t; let what := O.digest 25 (new.name ++ next.name O)
    r.1 = .gifts ∧ (r.2.1.gifts.map (·.1) = c.batch.listed ∧ 2 * r.2.1.batch.f < r.2.1.gifts.length) ∧ r.2.1.parcels.map (·.1) = next.all ∧
    (∃ Q : Fin 1280 → Polynomial Fq, (∀ t, Q t = handed P next.f (clear O x link fresh c.batch) t ∧ (Q t).natDegree ≤ next.f ∧ (Q t).eval 0 = (P t).eval 0) ∧
      ∀ a ∈ r.2.1.parcels, ∀ you l, next.keys.getD (a.1 - 1) [] = you.vk → O.kemKey (O.linkKemSeed l) = next.linkKey a.1 →
        (∀ i ∈ c.batch.listed, ∀ k ∈ linkTo O (link i) (next.linkKey a.1), O.decapsulate (O.linkKemSeed l) k.1 = some k.2) →
        ∀ z, Receives O you x a.1 l none a.2 z ↔
          z = .ok (⟨new, next.name O, a.1, x.wide, fun t => (Q t).eval (a.1 : Fq), l⟩, you.sign O "gyre/stored" what)) ∧
    ∀ σ : ℕ → Bytes, (∀ j ∈ next.all, next.signed O j "gyre/stored" what (σ j) ∧ (σ j).length = sigBytes) →
      ∀ i, MayErase O (old i) x (r.2.1.erasure (next.all.map σ)))
/-- The states that the coordinator reaches from a list, with the messages that it took to sign. A refused request changes nothing. -/
inductive Reaches : Lead → List Bytes → Prop
  | lead (x book hellos c) : lead O x book hellos = some c → Reaches c []
  | incoming {c ms} (r) : Reaches c ms → Reaches (c.incoming O H E Ends dec assemble r).2 ms
  | sign {c ms} (m parties approvals) : Reaches c ms → (c.sign O m parties approvals).1 = true →
      Reaches (c.sign O m parties approvals).2 (ms ++ [m])
/-- **Outputs.** Whatever the replies, a signature is Assemble's on a `c~` that is the hash of `μ` and `w₁` for the last message. -/
def Outputs : Prop := ∀ c ms r σ t, Reaches O H E Ends dec assemble c ms → (c.incoming O H E Ends dec assemble r).1 = .signature σ t →
  ∃ s ∈ c.task.sharing, ∃ m ∈ ms.getLast?, ∃ ct z w1, some σ = assemble (PK.of (s.rho, E s.rho) s.t).encode ct z w1 ∧
    ct = take 48 (H (take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m)) ++ w1Encode w1))
/-- Assemble of the interface to ML-DSA-65, on vectors as the games hold them. -/
def stock (X : Fips204.Xof) (b : Fips204.Bound) (pk ct : Bytes) (z : Vec 5 Fq) (w1 : Vec 6 (ZMod 16)) : Option Bytes :=
  Fips204.assemble Fips204.ml65 X b pk ct (.ofFn fun i => .ofFn fun j => z (finProdFinEquiv (i, j)))
    (.ofFn fun i => .ofFn fun j => ((w1 (finProdFinEquiv (i, j))).val : ℤ))
/-- With the hash and Assemble of the standard, such a signature passes Verify_internal of FIPS 204 on the message taken last. -/
def Verifies : Prop := ∀ X b c ms r σ t, Reaches O X.out E Ends dec (stock X b) c ms →
  (c.incoming O X.out E Ends dec (stock X b) r).1 = .signature σ t → ∃ s ∈ c.task.sharing, ∃ m ∈ ms.getLast?,
    Fips204.verifyInternal Fips204.ml65 X b (PK.of (s.rho, E s.rho) s.t).encode m σ = some true
/-- **Certificates.** Whatever the replies, a key comes with the valid certificates of `T` or more distinct parties of the record. -/
def Certifies : Prop := ∀ c ms r s ps σs, Reaches O H E Ends dec assemble c ms →
  (c.incoming O H E Ends dec assemble r).1 = .key s ps σs → c.task.who.T ≤ ps.length ∧ ps.Nodup ∧
    (∀ i ∈ ps, i ∈ c.task.who.all) ∧ List.Forall₂ (fun i σ =>
    c.task.who.signed O i "gyre/certificate" (O.digest 6 (c.task.name O ++ (PK.of (s.rho, E s.rho) s.t).encode ++ s.name)) σ) ps σs
end Gyre.Party
