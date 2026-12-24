import Refine.Stateless.Statement.Game
import Refine.Nunatak.Statement.Link
/-!
# The forged cookie or MAC as a win in a game of MACs

The term forgery of Statement.Game is at most the win of a written forger in the game of a MAC under many keys of
Refine.Nunatak.Statement.Link. The holder keeps six keys: the cookie keys of the three honest parties and their three pair keys.
The forger runs the adversary once, with the relay and the model's parties, and never sees these keys. It asks for the cookies
and MACs on the facts that honest parties report, and makes at most one test for each move that asks for a session for attempts:
the first cookie or MAC of an honest giver on a fact that this giver did not report. So the term is at most the MAC's advantage
as a PRF under six keys, at a written program, plus m / 2^256 for m such moves.

**Limits.** No ask of the forger stands for the other uses of these keys in the crate. The dealer hashes all six into the key's
digest, which the corrupt party stores and which begins each input of the MAC, while the game fixes the digest apart from them.
The pair keys also serve the links, which are ideal in this game, give the salts and streams of proofs and the MACs on notices
of refusal, and after key generation have their parts hashed into public names. At the end of key generation and in a repair they give the pads and MACs of the
key tags that givers send. The digest of a party's stored keys reads its cookie key and its pair keys. The keys are uniform draws, where the crate's
dealer reads them from a stream. The forger asks again, at each move, for the tags on all facts reported so far, and no claim
counts these asks or time. It draws its tables of pieces and tag keys whole, with entries for each label of 64 bytes; the forger of Statement/Demand draws them on demand.
-/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H)
open Refine.Nunatak.Code (LinkAsk closed macWins prfAdvantage teller)

/-- The name of a key, a purpose and an input of the MAC. -/
abbrev Point := Bytes × Bytes × Bytes
abbrev Asking := Prog LinkAsk LinkAsk.Reply
/-- The names of the cookie key of e and of the pair key of i and l. -/
def cookieName (e : ℕ) : Bytes := [0, .ofNat _ (e % 4)]
def pairName (i l : ℕ) : Bytes := [1, .ofNat _ (min i l % 4), .ofNat _ (max i l % 4)]
variable (J : Party) (M : Names)
/-- The six keys that J lacks. -/
def heldNames : List Bytes := ((List.range 4).filter (· ≠ J.val)).flatMap fun e =>
  cookieName e :: ((List.range e).filter (· ≠ J.val)).map (pairName · e)
/-- Seals whose keys are names but for those of J. The MAC under a name reads the list l, and elsewhere it differs from y. -/
def byName (pair : Party → Fin 32 → Fin 256) (l : List (Point × Bytes)) (y : Bytes) : Seals :=
  ⟨fun k p x => if k.length < 32 then (l.lookup (k, p, x)).elim (fun i => y[i]! + 1) fun z i => z[i]! else M.mac k p x, M.kd, cookieName,
    fun i l => if i = J.val then .ofFn (pair (.ofNat _ l)) else if l = J.val then .ofFn (pair (.ofNat _ i)) else pairName i l⟩
def codeOf (mu : Bytes) (f : Told) : Bytes := M.kd ++ mu ++ le 8 f.bytes.length ++ f.bytes
/-- The points of the cookie of e on a fact, and of the MAC that o directs to e. -/
def cookieAt (e : ℕ) (mu : Bytes) (f : Told) : Point := (cookieName e, ascii "cookie", codeOf M mu f)
def macAt (o e : ℕ) (mu : Bytes) (f : Told) : Point := (pairName o e, ascii "fact", codeOf M mu f ++ le 4 o ++ le 4 e)
/-- The tags under the holder's keys in the reports on these facts. -/
def fetch (made : List (ℕ × Bytes × Told)) : Asking (List (Point × Bytes)) :=
  (made.flatMap fun x => cookieAt M x.1 x.2.1 x.2.2 ::
    ((List.range 4).filter fun e => e ≠ x.1 ∧ e ≠ J.val).map (macAt M x.1 · x.2.1 x.2.2)).mapM fun p =>
      (p, ·) <$> call (R := LinkAsk.Reply) (.tag p.1 p.2.1 p.2.2)
/-- The first cookie or MAC of an offered fact whose honest giver did not report it, with its point. -/
def tried (made : List (ℕ × Bytes × Told)) (mu : Bytes) (s : Listing) (e : ℕ) (x : Offered) : Option (Point × Bytes) :=
  match x.proof with
  | .inl c => if (e, mu, x.fact) ∈ made then none else some (cookieAt M e mu x.fact, c)
  | .inr (c, c') => ((s.others e).zip [c, c']).findSome? fun y =>
      if y.1 = J.val ∨ (y.1, mu, x.fact) ∈ made then none else some (macAt M y.1 e mu x.fact, y.2)
variable (a : Rho × Mat) (t : Vec 6 Fq)
/-- The one guess of a move: the first such proof for an honest E₁, or else for an honest E₂. -/
def guess (N : Notes) : Move → Option (Point × Bytes)
  | .attempts rq₁ rq₂ _ =>
    let one (rq : Slice U8) (E : Session → Party) := (started true rq).bind fun x =>
      if E x.1.model = J then none else x.2.findSome? (tried J M N.made (muAt a t x.1) x.1 (E x.1.model))
    (one rq₁ (·.E₁)).or (one rq₂ (·.E₂))
  | _ => none
/-- A move through the relay, against the model's parties h. The forger tests its guess, runs the move once to learn the facts
that it reports, and again with their tags. -/
def asking (n : Named) (pair : Party → Fin 32 → Fin 256) (h : (x : Ask) → Book → world.Prog (x.Reply × Book)) (m : Move)
    (u : Notes × Book) : Asking (m.Reply × Notes × Book) := do
  let g := guess J M a t u.1 m
  let run (l : List (Point × Bytes)) : Asking ((m.Reply × Notes) × Book) :=
    closed ((relay a t J n (byName J M pair l (g.elim [] (·.2))) (Expands a.1) m u.1).serve h u.2)
  g.elim (pure ()) fun g => (fun _ => ()) <$> call (R := LinkAsk.Reply) (.test g.1.1 g.1.2.1 g.1.2.2 g.2)
  let r ← run (← fetch J M u.1.made)
  let r ← run (← fetch J M r.1.2.made)
  pure (r.1.1, r.1.2, r.2)
set_option synthInstance.maxSize 2048 in
/-- **The forger.** It plays the run of chance, with its own key, pieces and model. -/
def macForger {β : Type} (A : Adversary β) : Asking Unit := do
  let rho ← sample (unif Rho); let s ← sample Stock.key
  let a := (rho, expand rho)
  let t := image a.2 s
  let (n, pair, x) ← sample (A.first (a, t))
  (heldNames J).forM fun id => call (R := LinkAsk.Reply) (.fresh id)
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  let held (mu : Bytes) (W : Party) (i : Item) :=
    itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
  let _ ← (A.rest x fun W => keyTags (κ J W) (key W)).serve (asking J M a t n pair fun y b =>
    pure (respond H a.2 (.of a t) t J (trueValues H a.2 s key F κ) held y b)) (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩)

/-! ## The claims -/

/-- **A forged cookie or MAC is a win of the forger**, which opens six keys and makes one test a move at most. -/
def Forged : Prop := ∀ (M : Names) (J : Party) (β : Type) (A : Adversary β),
  forgery J M A ≤ macWins M.mac (macForger J M A) ∧ (macForger J M A).Calls (· matches .fresh _) 6 ∧
  ∀ m, (∀ x U, (A.rest x U).Calls Move.isAttempts m) → (macForger J M A).Calls (· matches .test ..) m
/-- **The bounds of Secure, down to the MAC's advantage as a PRF** and one guess a move. -/
def SecurePrf : Prop := Words64 → ∀ (C : Outside) (M : Names) (J : Party) (A : Adversary Output) (N m n L : ℕ), M.Ok →
  (∀ x U, (A.rest x U).Calls Move.isStep n) → (∀ x U, (A.rest x U).Calls Move.isAttempts m) → 6 ≤ L →
  let last := prfAdvantage M.mac (teller m (macForger J M A)) + m / 2 ^ 256
  forgery J M A ≤ last ∧
  world.Pr (game J C M (· ≤ N) A) ≤ Listed.bound65 H expand J N (toListed H J (toModel J M A)) L + 9 * n / (q : ℝ) ^ 9 + last ∧
  world.Pr (game J C M (fun _ => True) A) ≤
    Listed.bound65 H expand J (2 ^ 20 * m) (toListed H J (toModel J M A)) L + 9 * n / (q : ℝ) ^ 9 + last

end Refine.Stateless.Code
