import MoulinHelped.Model.Bytes.Approvals
import MoulinHelped.Model.Steps
import MoulinHelped.Proof.LinkShape
open Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Linking (passAt)
variable {G : Setup} {α β σ Q : Type} {R : Q → Type}

def Path (act : (x : Q) → σ → R x → σ → Prop) : Prog Q R β → σ → β → σ → Prop
  | .ret a, z, b, z' => b = a ∧ z' = z
  | .draw _ f, z, b, z' => ∃ a, Path act (f a) z b z'
  | .ask x f, z, b, z' => ∃ y z₁, act x z y z₁ ∧ Path act (f y) z₁ b z'
variable (k : Kit G) (o : Oracles) (h : Bytes → Common.Dig)
def Does (x : Move G) (z : GameState G) (y : x.Reply) (z' : GameState G) : Prop :=
  (y, z') ∈ (fixed o (host (mode realHooks fun _ _ _ => pure 0) x z)).support
def Answers : (x : SecretCall G) → x.Reply → Prop
  | .hash x, y => y = List.ofFn (h x) | .ask (.hash x), y => y = h x | .tag .., y => y.length = 32 | _, _ => True
def Acts : (x : Vault G) → GameState G → x.Reply → GameState G → Prop
  | .ora x, z, y, z' => y = o x ∧ z' = z
  | .count, z, y, z' => y = z.1.runs.length ∧ z' = z
  | .look, z, y, z' => y.1.length = z.2.runs.length ∧ y.2 = z.2.stored.map (fun y => (y.1, y.2.1)) ∧ z' = z
  | .start j t, z, y, z' => Does o (.start j t) z y z'
  | .sign c ts m, z, y, z' => Does o (.online (.sign c ts m)) z y z'
  | .fastSign _ c ts m, z, y, z' => ∃ x, Does o (.online (.fastSign c ts m x)) z y z'
  | .step l r p, z, y, z' => l.runBelow.elim (fun e => ∃ p', Does o (.reply e r p') z y z') fun e =>
      if l.fast then ∃ x, Does o (.online (.fastNext e r x)) z y z' else Does o (.online (.next e r p)) z y z'
  | .abort _, z, _, z' => z' = z ∨ ∃ e y, Does o (.abort e) z y z'
  | .audit .., z, _, z' | .peek .., z, _, z' | .owed _, z, _, z' => z' = z
  | .sec x _, z, y, z' => Answers h x y ∧ z' = z
abbrev St (G : Setup) := Wires G × GameState G
def Makes (x : ByteMove G) (z : St G) (y : x.Reply) (z' : St G) : Prop := Path (Acts o h) (z.1.answer k x) z.2 (y, z'.1) z'.2
def Takes (x : Call G) (z : Hosts G × St G) (y : Reply x) (z' : Hosts G × St G) : Prop :=
  Path (Makes k o h) (answer k x z.1) z.2 (y, z'.1) z'.2
inductive Reach : Hosts G × St G → Prop
  | first (pk) : Reach ({ pk := pk }, { pk := pk }, .init)
  | step {x z y z'} : Reach z → Takes k o h x z y z' → Reach z'

def early (z : GameState G) : List (Party G × Transcript G) := z.1.runs.map fun a => (a.party, a.transcript)
def late (z : GameState G) : List (Party G × Transcript G) := z.2.runs.map fun a => (a.party, a.transcript)
def pubs (z : GameState G) : List (Party G × KeyInfo) := z.2.stored.map fun y => (y.1, y.2.1)
def honest (t : Task G) : Finset (Party G) := (t.parties ∪ t.receivers) \ G.corrupt
structure CoreFacts (z : GameState G) : Prop where
  passed : ∀ a ∈ late z, a.2.task.attempts = 0 → ∀ j ∈ honest a.2.task, ∃ b ∈ early z, b.1 = j ∧ b.2.task = a.2.task ∧ b.2.past ≠ [] ∧ (b.2.reply 1).sid = (a.2.reply 1).sid
  waves : ∀ y ∈ z.2.sessions, ∃ S key K ts past b, y.2.1 = ⟨.batch S key K, { request := (ts, y.2.2.1), fast := b } :: past⟩ ∧ ts ≠ [] ∧
    key.keyNo = y.1 ∧ (Task.batch S key K).Ok
  held : ∀ τ ∈ z.2.tags, ∀ S key K, τ.2.1.task = .batch S key K → (τ.1, key) ∈ pubs z
  marked : ∀ x ∈ z.2.fast.marks, ∀ S key K, x.1.2.task = .batch S key K → (x.1.1, key) ∈ pubs z
def Flew (y : Response G) : Prop := ∃ b, y = .sent b
def Fresh (z z' : GameState G) (a : Party G × Transcript G) : Prop :=
  (∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ (τ.1, τ.2.1) = a) ∧ ∀ x ∈ z'.2.fast.marks, x ∈ z.2.fast.marks ∨ x.1 = a
def Stores (t : Task G) (j : Party G) (n : ℕ) : Prop := match t with | .keygen _ => n = 30 | .reshare .. => j ∈ t.receivers ∧ n = 7 | _ => False
def coeffs (t : Task G) (l : Party G → Vals) : ℕ → Vals := (fit G.point t.parties t.f l).getD 0
def rhoIn (t : Task G) (l : Party G → Vals) : Key := rhoOf fun n => (coeffs t l 0 n).1
def Keyed (t : Task G) (rho : Key) (l : Party G → Vals) (key : KeyInfo) : Prop := match t with
  | .reshare _ old _ => key.rho = old.rho ∧ key.t = old.t
  | _ => key.rho = rho ∧ key.t = Moulin.Proof.reduced fun c => (coeffs t l (c % (t.f + 1)) (c / (t.f + 1))).1
def Moved : (x : Move G) → GameState G → x.Reply → GameState G → Prop
  | .start j t, z, y, z' => z'.2 = z.2 ∧
      (¬ Flew y ∧ early z' = early z ∨ Flew y ∧ early z' = early z ++ [(j, ⟨t, []⟩)] ∧ t.Ok ∧ j ∈ honest t)
  | .reply e r _, z, y, z' => ¬ Flew y ∧ early z' = early z ∧ z'.2 = z.2 ∨ ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
      (early z)[e]? = some (j, d) ∧ early z' = (early z).set e a ∧ (z'.2 = z.2 ∧ (Flew y → d.past.length + 1 < passAt d.task) ∨
        d.past.length + 1 = passAt d.task ∧ ¬ Linking.Leaver d.task j ∧ late z' = late z ++ [(j, a.2.afterCommit)] ∧ pubs z' = pubs z ∧
          Fresh z z' (j, a.2.afterCommit))
  | .abort _, z, _, z' => early z' = early z ∧ z'.2 = z.2
  | .online (.next e r _), z, y, z' => early z' = early z ∧ (¬ Flew y ∧ z' = z ∨ ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
      (late z)[e]? = some (j, d) ∧ late z' = (late z).set e a ∧ Fresh z z' a ∧
        if Stores d.task j d.past.length ∧ Flew y then ∃ key, pubs z' = (j, key) :: pubs z ∧ Keyed d.task (rhoIn d.task (d.reply 25).list) (d.reply 27).list key
        else pubs z' = pubs z)
  | .online (.sign e ts m), z, y, z' => early z' = early z ∧ pubs z' = pubs z ∧ (¬ Flew y ∧ z' = z ∨ Flew y ∧ ∃ j d,
      let a := (j, (⟨d.task, { request := (ts, m) } :: d.past⟩ : Transcript G))
      (late z)[e]? = some (j, d) ∧ d.task matches .batch .. ∧ late z' = late z ++ [a] ∧ Fresh z z' a)
  | .online (.fastSign e ts m _), z, y, z' => early z' = early z ∧ pubs z' = pubs z ∧ (¬ Flew y ∧ z' = z ∨ Flew y ∧ ∃ j d,
      let a := (j, (⟨d.task, { request := (ts, m), fast := true } :: d.past⟩ : Transcript G))
      (late z)[e]? = some (j, d) ∧ d.task matches .batch .. ∧ late z' = late z ++ [a] ∧ Fresh z z' a)
  | .online (.fastNext e r _), z, y, z' => early z' = early z ∧ pubs z' = pubs z ∧ (¬ Flew y ∧ z' = z ∨ ∃ j d,
      let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G)); (late z)[e]? = some (j, d) ∧ d.task matches .batch .. ∧ late z' = (late z).set e a ∧
        Fresh z z' a)
  | .look, z, _, z' | .online .look, z, _, z' | .online (.ora _), z, _, z' | .online (.peek ..), z, _, z' => z' = z
def Cored : Prop := ∀ (G : Setup) (o : Oracles), G.Ok → ∃ I : GameState G → Prop, I .init ∧ (∀ z, I z → CoreFacts z) ∧
  ∀ x z y z', I z → Does o x z y z' → I z' ∧ Moved x z y z'

def hashOf (w : String) (parts : List Bytes) : Bytes := List.ofFn (h (encode (label w :: parts)))
def imageOf' (rho : Key) (T : Vec 6 Fq) : Bytes := pack [(true, 1536)] (ofQ (nth (Mat.app (o (.a rho)) fun n => (ofQ (nth T) n).2)))
def keyParts (rho : Key) (T : Vec 6 Fq) : List Bytes :=
  [List.ofFn rho, pack [(true, 1536)] (ofQ (nth T)), hashOf h "image" [imageOf' o rho T]]
def keyOf (rho : Key) (T : Vec 6 Fq) : Bytes := hashOf h "key" (keyParts o h rho T)
def Home (s : Wires G) (y : Bytes) (ρ : ℕ) : Prop := ∃ data, (ρ, data, y) ∈ s.committees
def Reads (z : St G) (l : Link G) : Prop := l.task.Ok ∧ l.party ∈ honest l.task ∧ (∀ p ∈ l.parts, p.length < 2 ^ 100) ∧
  ∃ version K roster seats name, match l.task with
    | .keygen ρ => l.parts = [version, [1], K, roster, seats, []] ∧ Home z.1 roster ρ
    | .batch _ key _ => ∃ T, (l.parts = [version, [2], K, roster, seats, name, T, keyOf o h key.rho key.t] ∨
        ∃ x, l.parts = [version, [4], K, roster, seats, name, T, x, keyOf o h key.rho key.t]) ∧ Home z.1 roster key.committee ∧
        (.ofNat 256 (G.point l.party) ∈ T.tail ↔ l.party ∈ l.task.signers)
    | .reshare _ key ρ => ∃ new, l.parts = [version, [3], K, roster, seats, name, new, keyOf o h key.rho key.t] ∧
        Home z.1 roster key.committee ∧ Home z.1 new ρ ∧ ∃ j, (j, key) ∈ pubs z.2
structure WireFacts (z : St G) : Prop where
  core : CoreFacts z.2
  links : ∀ l ∈ z.1.links, Reads o h z l
  rosters : (∀ x ∈ z.1.committees, x.2.2 = hashOf h "cohort" [x.2.1] ∧ x.2.1.length < 2 ^ 100) ∧
    z.1.committees.Pairwise fun x y => x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1
  passed : ∀ a ∈ late z.2, a.2.task.attempts = 0 → ∃ rid, ∀ j ∈ honest a.2.task, ∃ l ∈ z.1.links, l.party = j ∧ l.task = a.2.task ∧ l.n ≠ 0 ∧ l.sid = rid
def Began (z : GameState G) (j : Party G) (m : Bytes) : Prop := ∃ d : Transcript G, j ∈ d.task.signers ∧
  ((∃ τ ∈ z.2.tags, τ.1 = j ∧ τ.2.1 = d) ∨ (j, d) ∈ z.2.fast.marks.map (·.1)) ∧ ∃ r ∈ d.past.head?, r.request.1 ≠ [] ∧ r.request.2 = m
def rhoSeen (z : GameState G) (l : Link G) : Key :=
  l.runBelow.elim (fun _ => 0) fun e => (late z)[e]?.elim 0 fun a => rhoIn a.2.task (a.2.reply 25).list
def listSeen (z : GameState G) (l : Link G) : Party G → Vals := l.runBelow.elim (fun _ => 0) fun e => (late z)[e]?.elim 0 fun a => (a.2.reply 27).list
def Calm (z z' : St G) : Prop := z'.1.committees = z.1.committees ∧ z'.2.2 = z.2.2
def Closed (c : ℕ) (s s' : Wires G) : Prop :=
  s'.links = s.links ∨ ∃ l, s.links[c]? = some l ∧ s'.links = s.links.set c { l with isOpen := false }
def Wrote : (x : ByteMove G) → St G → x.Reply → St G → Prop
  | .ora x, z, y, z' => y = o x ∧ z' = z
  | .fn f, z, y, z' => z' = z ∧ match f, y with | .hash x, y => y = h x | _, _ => True
  | .committee ρ data, z, y, z' => z'.2 = z.2 ∧ z'.1.links = z.1.links ∧
      z'.1.committees = if y.isSome then (ρ, data, hashOf h "cohort" [data]) :: z.1.committees else z.1.committees
  | .outside .., z, _, z' | .hedge .., z, _, z' | .refused .., z, _, z' => Calm z z' ∧ z'.1.links = z.1.links
  | .abort c, z, _, z' => Calm z z' ∧ Closed c z.1 z'.1
  | .start j data, z, y, z' => Calm z z' ∧ (y = none ∧ z'.1.links = z.1.links ∨ y.isSome ∧ ∃ l, z'.1.links = z.1.links ++ [l] ∧
      l.party = j ∧ decodeParts data = some l.parts ∧ l.n = 0)
  | .sign c data, z, y, z' => z'.1.committees = z.1.committees ∧ pubs z'.2 = pubs z.2 ∧
      (∀ l ∈ z.1.links, rhoSeen z'.2 l = rhoSeen z.2 l ∧ listSeen z'.2 l = listSeen z.2 l) ∧
      (y = none ∧ z'.1.links = z.1.links ∧ z'.2 = z.2 ∨ y.isSome ∧ ∃ l l' a b m x, z.1.links[c]? = some l ∧ decodeParts data = some [a, b, m, x] ∧
        z'.1.links = z.1.links ++ [l'] ∧ l.task matches .batch .. ∧ l'.party = l.party ∧ l'.parts = l.parts ∧ l'.task = l.task ∧
        ∀ j m', Began z'.2 j m' → Began z.2 j m' ∨ j = l.party ∧ m' = m ∧ l.party ∈ l.task.signers)
  | .reply c common private', z, y, z' => z'.1.committees = z.1.committees ∧ (∀ j m, Began z'.2 j m → Began z.2 j m) ∧
      (∀ c' ≠ c, ∀ l ∈ z.1.links[c']?, rhoSeen z'.2 l = rhoSeen z.2 l ∧ listSeen z'.2 l = listSeen z.2 l) ∧
      (y = none ∧ z'.2 = z.2 ∧ Closed c z.1 z'.1 ∧ (∀ l ∈ z'.1.links[c]?, l.isOpen = false) ∨ ∃ l l' x b, let list := (l.common x { pk := fun _ => [] } 0 common).list
        z.1.links[c]? = some l ∧ l.isOpen ∧ l.cut common private' = some x ∧ y = some b ∧ z'.1.links = z.1.links.set c l' ∧
        l'.party = l.party ∧ l'.parts = l.parts ∧ (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17) ∧
        l'.attempts = l.attempts ∧ (l.task.attempts = 0 → l.attempts = 0) ∧
        l'.sid = (if l.n = 0 then hashOf h "rid" (l.parts ++ pieces (.replicate (common.length / 64) 64) common) else l.sid) ∧
        (∃ m, (l.attempts = 0 → m = none) ∧ let v := viewed (if l.n = 0 then l'.sid else l.digest) common m; l'.digest = hashOf h v.1 v.2) ∧
        (l.task matches .keygen _ → l'.isOpen → 24 ≤ l.n → rhoSeen z'.2 l' = if l.n = 24 then rhoIn l.task list else rhoSeen z.2 l) ∧
        (l.task matches .keygen _ → l'.isOpen → 26 ≤ l.n → listSeen z'.2 l' = if l.n = 26 then list else listSeen z.2 l) ∧
        if Stores l.task l.party l.n ∧ 1 < b.length then ∃ key, pubs z'.2 = (l.party, key) :: pubs z.2 ∧ Keyed l.task (rhoSeen z.2 l) (listSeen z.2 l) key
        else pubs z'.2 = pubs z.2)
def Wired : Prop := ∀ (G : Setup) (k : Kit G) (o : Oracles) (h : Bytes → Common.Dig), k.Ok → ∃ I : St G → Prop,
  (∀ pk, I ({ pk := pk }, .init)) ∧ (∀ z, I z → WireFacts o h z) ∧ ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z'

def Clash (l : List Bytes) : Prop := ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ h a = h b
def Ends (out : α → D G (Bool × Win)) (last : LayerOutput G α → State G → Box.X Bool) (win : Prop) : Prop := ∀ o h z, Reach k o h z →
  ∀ a r (z' : Hosts G × St G), Path (Makes k o h) (out a z.1) z.2 (r, z'.1) z'.2 → let b := r.getD (false, .shareModQ 0 0)
    true ∈ (fixed o (last (a, b, z'.1) z'.2.2.2)).support → Clash h z'.1.seen ∨ win ∧ fixed o (adversaryWins false b.2 z'.2.2.2) = pure true
def Small (out : α → D G (Bool × Win)) : Prop := ∀ a s, Law.Calls (fun _ => true) (out a s) 32 ∧
  Law.Calls (!ByteMove.isOra ·) (out a s) 0 ∧ Leaves (fun r => r.2.seen.length ≤ s.seen.length + 32) (out a s)
def Joined : Prop := ChannelsIdeal → Bound → ∀ (G : Setup) (k : Kit G) (α : Type) (out : α → D G (Bool × Win)) last, k.Ok →
  Unpadded last → Small out →
  (Ends k out last False → Rare k out last fun _ _ _ => 0) ∧
  (Ends k out last True → ∀ a : ℝ, 1 < a → a ≤ 2 ^ 16 → Rare k out last (forging k a))
end MoulinHelped.Approvals
