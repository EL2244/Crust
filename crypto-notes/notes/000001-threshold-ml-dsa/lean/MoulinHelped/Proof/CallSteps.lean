import MoulinHelped.Proof.Blame.Life
import MoulinHelped.Proof.CallPlan
import MoulinHelped.Proof.Packed.CallPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Common.Hop (eval)
open Common (Gains)
variable {G : Setup} {α β γ : Type}

def Each (p : ∀ G : Setup, Kit G → Fix' → Prop) : Prop := ∀ G k g, k.Ok → Lawful g → p G k g

def ShutStep : Prop := Each fun _ k g => ∀ x σ y σ', Step k g x σ y σ' → Clean (sh σ) → Clean (sh σ') ∧ Later g (sh σ) (sh σ')
def SeenOf : Prop := ∀ (G : Setup) g (s : HiddenStore G) n x w y u, Clean s → Shows s n x → Stands g s n w y u → label w ≠ label "audit" →
  seen g s w (x :: y) = u
def ShowsEq : Prop := ∀ (G : Setup) (s : HiddenStore G) n n' x x', Clean s → s.names[n]? = s.names[n']? → Shows s n x → Shows s n' x' → x = x'
def Gave (g : Fix') (σ σ' : Mach G) : (x : Vault G) → x.Reply → Prop
  | .ora z, y => σ' = σ ∧ y = g (.inl z)
  | .sec (.ask f) _, y => σ' = σ ∧ y = eval (onCells g) ((sh σ).ask f)
  | .sec (.commitHash n key y) _, r => n < (sh σ).names.length → Briefed g (sh σ') n (if key then "key" else "seed") y r
  | .sec (.tag n y) _, r => r.length = 32 ∧ ∀ c, (sh σ).pairs[n]? = some (.inl c) → (c, encode y) ∈ (sh σ').tagged ∧ r = tagOf g (.inl c) y
  | .sec (.check n y τ) _, r => ∀ c, (sh σ).pairs[n]? = some (.inl c) → (c, encode y) ∈ (sh σ).tagged → τ = tagOf g (.inl c) y → r = true
  | .audit l _, r => (∀ c ∈ l.audited, l.seeds.getD c 0 < (sh σ).names.length) →
      ∃ x, List.Forall₂ (fun c => Shows (sh σ') (l.seeds.getD c 0)) (l.audited.sort (· ≤ ·)) x ∧ r = x.flatten
  | .abort l, r => ∀ e, l.runBelow = .inl e → 1 ≤ l.n → Armed (sh σ) l → ∃ said, Keep.Moves g (.move (.abort e)) σ.1.1 said σ'.1.1 ∧
      (said matches .disclosed .. → ∃ x x', List.Forall₂ (Shows (sh σ')) l.seeds x ∧
        List.Forall₂ (fun j => Shows (sh σ') (l.runs j)) (l.task.partners l.party) x' ∧ r = some (x ++ x').flatten)
  | .step l r p, y => ∀ e, l.runBelow = .inl e → l.task.Ok → l.party ∈ l.task.parties ∪ l.task.receivers → 1 ≤ l.n → Armed (sh σ) l → ∃ named d v,
      Keep.Moves g (.reply e r { p with named := named } d v) σ.1.1 y σ'.1.1 ∧ (l.n = 1 → Arcs g (sh σ') l named) ∧ (l.n = 2 → Diths g (sh σ') l d)
  | _, _ => True
def Vaulted : Prop := Each fun _ k g => ∀ x σ y σ', Step k g x σ y σ' → Clean (sh σ) → Gave g σ σ' x y

def Goods : Prop := Each fun _ k g => Steady k g (Good k g) ∧ ∀ pk x, Good k g (begun pk x)
def Owns (a' a : OnlineRun G) : Prop := a'.own.1 = a.own.1 ∧ ∀ x : Output, x ≠ .part → a'.own.2 x = a.own.2 x
structure Grown (g : Fix') (z z' : St G) : Prop where
  later : Later g (sh z.2) (sh z'.2)
  hashes : (lg z.2).hashes ⊆ (lg z'.2).hashes
  links : z.1.links.length ≤ z'.1.links.length
  recs : (lt z.2).stored ⊆ (lt z'.2).stored
  runs : ∀ a ∈ (lt z.2).runs, ∃ a' ∈ (lt z'.2).runs, a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧ a.transcript.past <:+ a'.transcript.past ∧ Owns a' a
def Spared (c : ℕ) (z z' : St G) : Prop := ∀ l ∈ z.1.links[c]?, z'.1.links[c]? = some l ∧
  l.runBelow.elim (fun e => (wd z'.2).runs[e]? = (wd z.2).runs[e]?) fun e =>
    (lt z'.2).runs[e]? = (lt z.2).runs[e]? ∧ (lt z'.2).fast.waits.lookup e = (lt z.2).fast.waits.lookup e
def Frames : Prop := Each fun _ k g => ∀ x z y z', Good k g z → Makes k g x z y z' → Grown g z z' ∧ ∀ c, ¬ Holds [c] x → Spared c z z'
def Asked : Prop := Each fun _ k g => ∀ z, Good k g z → (∀ o y z', Makes k g (.ora o) z y z' → z' = z ∧ y = g (.inl o)) ∧
  (∀ w p y z', Makes k g (.fn (.hash (encode (label w :: p)))) z y z' → z' = z ∧ List.ofFn (n := 64) y = hashOf g w p) ∧
  ∀ w p y z', label w ≠ label "tie" → Makes k g (.fn (.g (label w) (encode p))) z y z' → z' = z ∧ y = seen g (sh z.2) w p
def Starts : Prop := Each fun G k g => ∀ j data z y z', Good k g z → Makes k g (.start j data) z y z' → z'.1.stored = z.1.stored ∧
  ((y = none ∧ z'.1.links = z.1.links) ∨ ∃ l : Link G, encode l.parts = data ∧ z'.1.links.length = z.1.links.length + 1 ∧
    l = { stat l with keys := l.keys } ∧ l.party = j ∧ putLink l {} ∈ z'.1.links ∧ (Batch l.task → Put g l z.1.links.length (.sent {}) y z' ∧
      (∀ S key K, l.task = .batch S key K → ∃ v, (j, key, v) ∈ (lt z'.2).stored) ∧ ∃ a ∈ (wd z'.2).runs[l.first]?, ∃ s f,
        l.task.plan.party l.task j = .send s f ∧ a.party = j ∧ a.transcript = ⟨l.task, []⟩ ∧ a.wait = some f ∧ a.log.head? = some (s, {}) ∧ a.own.1.received = 0))
def taskOf (S : List (Party G)) (K : Size) (roster name y : Bytes) : List Bytes :=
  [text "moulin-h-1", le 1 (if K.slots = 0 then 2 else 4), le 1 K.attempts, roster, counted (S.map G.point), name,
    counted (K.signers.sort (· ≤ ·))] ++ (if K.slots = 0 then [] else [le 1 K.slots ++ le 1 K.holderCount]) ++ [y]
def Opened : Prop := Each fun G k g => ∀ z (l : Link G) (S : List (Party G)) ρ (K : Size) roster name y, Good k g z → l ∈ z.1.links → l.n = 0 →
  S = S.toFinset.sort (· ≤ ·) → S.toFinset ⊆ G.members ρ → l.party ∈ S → K.attempts ≤ 32 ∧ K.slots < 256 ∧ K.holderCount < 256 ∧ (K.slots = 0 → K.holderCount = 0) ∧ (∀ p ∈ K.signers, p < 256) →
  let p := taskOf S K roster name y
  encode l.parts = encode p → l.parts = p ∧ ∃ key, l.task = .batch S.toFinset key K ∧ Keep.Held z.1 key name ρ ∧ KeyHashed (view z.2) key y
def Replies : Prop := Each fun G k g => ∀ c common own z y z' (l : Link G) x, Good k g z → z.1.links[c]? = some l → l.isOpen → Batch l.task →
  l.cut common own = some x → (∀ e ∈ x.listed l.party, e.2 = ownEntry l e.1) → Makes k g (.reply c common own) z y z' →
  ∃ m, Marks l m ∧ ∃ bad l' said, (∀ j ∈ bad, ∃ e ∈ x.ps, e.1.2 = j ∧ Field.Tags e.1.1 ∧ ¬ Passes g (sh z.2) l x e) ∧
    Like (Keep.moved (sealedAt g l x common m (next g l x common)) z.2.1.1 z'.2.1.1) l' ∧ Kin l l' ∧
    let r := marked m (heardAs g l x common z.1); let p : Private G := ⟨fun _ => none, l.received x, bad⟩
    l.runBelow.elim (fun e => ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) z.2.1.1 said z'.2.1.1 ∧
      (l.n = 0 → Arcs g (sh z'.2) { l' with task := l.task } named) ∧ (l.n = 1 → Diths g (sh z'.2) { l' with task := l.task } d)) (fun e => if l.fast then ∃ x, Keep.Moves g (.fastNext e r x) z.2.1.1 said z'.2.1.1 else Keep.Moves g (.next e r p) z.2.1.1 said z'.2.1.1) ∧
    l'.runBelow = (Keep.moved l z.2.1.1 z'.2.1.1).runBelow ∧ (l'.live = (Keep.moved l z.2.1.1 z'.2.1.1).live ∧ l'.picks = pickedAt l' (lt z'.2)) ∧
    l'.taken = (fit G.point l.task.parties l.task.f r.list).elim 0 (fun y => (List.range l'.live).countP fun n => (y 0 n).1 = 1) ∧
    Put g l' c (Link.deposits { l' with n := l.n + 1, task := l.task } said) y z'
def Shown : Prop := Each fun G k g => ∀ c z y z' (l : Link G) e, Good k g z → z.1.links[c]? = some l → l.isOpen → Batch l.task →
  l.runBelow = .inl e → 1 ≤ l.n → (∀ a ∈ (wd z.2).runs[e]?, ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) → Makes k g (.abort c) z y z' →
  ∃ x x', List.Forall₂ (Shows (sh z'.2)) l.seeds x ∧ List.Forall₂ (fun j => Shows (sh z'.2) (l.runs j)) (l.task.partners l.party) x' ∧
    y = some (x ++ x').flatten
def Waved : Prop := Each fun G k g => ∀ c z y z' (l : Link G) e ts msg (short : Bool), Good k g z → z.1.links[c]? = some l → Batch l.task →
  l.runBelow = .inr e → (∀ τ ∈ ts, τ < 32) → ts.Pairwise (· < ·) → let kind := le 1 (if short then 1 else 2)
  Makes k g (.sign c (encode [l.sid, counted ts, msg, kind])) z y z' →
  (y = none ∧ z'.1.links = z.1.links) ∨ ∃ b, (if short then ∃ x, Keep.Moves g (.fastSign e ts msg x) z.2.1.1 (.sent b) z'.2.1.1
      else Keep.Moves g (.move (.online (.sign e ts msg))) z.2.1.1 (.sent b) z'.2.1.1) ∧
    z'.1.links.length = z.1.links.length + 1 ∧ z'.1.links[c]? = some l ∧
    Put g { l with runBelow := .inr (lt z.2).runs.length, digest := hashOf g "sign" [l.digest, counted ts, msg, kind], start := l.n,
                   attempts := ts.length, live := 0,
                   picks := if short then (counted ts).tail else [], fast := short } z.1.links.length (.sent b) y z'
def Mates : Prop := Each fun G k g => ∀ z (l l' : Link G), Good k g z → l ∈ z.1.links → l' ∈ z.1.links → l.isOpen → l'.isOpen → Batch l.task →
  l.n = 1 → l'.n = 1 → l'.task = l.task → l'.sid = l.sid → l.party ≠ l'.party → (∃ c, pairOf (sh z.2) l l'.party = some c ∧
    pairOf (sh z.2) l' l.party = some c) ∧ (l'.party ∈ l.task.partners l.party → (sh z.2).names[l.runs l'.party]? = (sh z.2).names[l'.runs l.party]?)

def Parses : Prop := ∀ (G : Setup) g (s : HiddenStore G) (l l' : Link G) b p, G.Ok → Batch l.task → l'.task = l.task → l'.n = l.n → l'.fields = l.fields →
  l'.party ∈ l.task.parties → Wrote g s l' b p → parts l l'.party (flat p) = some p ∧ (flat p).length ≠ 1
def Fitted (l : Link G) (m : Party G → Parts G) : Prop := ∀ j, (∃ d, parts l j d = some (m j)) ∨ j ∉ l.task.parties ∧ m j = []
def WordFits (l : Link G) (word : Bytes) : Prop :=
  (∀ n, Field.word n ∈ l.fields → word.length = n) ∧ (∀ n, Field.image n ∈ l.fields → ∃ v, word = pack [(true, n)] v) ∧
    ∀ n, Field.clear n ∈ l.fields → ∃ v, word = pack [(false, n)] v
def pointsOf (l : Link G) (m : Party G → Parts G) (told : Prop) (j : Party G) : Vals :=
  if told then (m j).toCoordinator else (m j).values fun f => some (f.entry l.task j)
def Cuts : Prop := ∀ (G : Setup) g (l : Link G) m word given, G.Ok → Batch l.task → Fitted l m → WordFits l word → let v := formReply l m word given
  ∃ cs, ∀ l' : Link G, l'.task = l.task → l'.n = l.n → l'.fields = l.fields → l'.party ∈ l.task.parties → ∃ ps,
    l'.cut v.common (v.own l'.party) = some ⟨cs, ps⟩ ∧
    (∀ s, Wrote g s l' l'.last (m l'.party) → ∀ e ∈ (⟨cs, ps⟩ : Cut G).listed l'.party, e.2 = ownEntry l' e.1 ∧
      ∀ w, (heardAs g l' ⟨cs, ps⟩ v.common w).list l'.party = cut (Form.span (e.1.entry l.task l'.party)) (l'.last.entry l'.party)) ∧
    (∀ f ∈ l.fields, Pure.Lists f → l'.party ∈ f.senders l.task → ∃ y, (⟨cs, ps⟩ : Cut G).listed l'.party = some (f, y)) ∧
    (∀ e ∈ ps, e.1.1 ∈ l.fields ∧ (Field.Tags e.1.1 → e.1.2 ∈ l.task.parties.erase l'.party ∧ ∀ s (o : Link G) b, o.party = e.1.2 → o.party ∉ G.corrupt → o.task = l.task →
      o.n = l.n → o.fields = l.fields → o.digest = l'.digest ∧ o.picks = l'.picks → Wrote g s o b (m o.party) → pairOf s l' o.party = pairOf s o l'.party → l'.party ∉ G.corrupt →
      (e.1.1 matches .batched .. → b.entry l'.party = codeword l.task.f (m o.party).toCoordinator (G.point l'.party)) → Passes g s l' ⟨cs, ps⟩ e)) ∧
    (∀ name by' to' f, l.fields = [.echo name by' to' f []] → by' = l.task.partyList → ∀ w,
      (heardAs g l' ⟨cs, ps⟩ v.common w).list = fun j => if j ∈ l.task.parties then pointsOf l m False j else 0) ∧
    ∀ name y, l.task.slots = 0 → l.fields = [.batched name y] → ∀ j ≠ l'.party, l'.received ⟨cs, ps⟩ false j = codeword l.task.f (m j).toCoordinator (G.point l'.party)
def Points : Prop := ∀ (G : Setup) g (s : HiddenStore G) (l : Link G) b p, G.Ok → Batch l.task → l.party ∈ l.task.parties → Wrote g s l b p →
  (∀ name y, l.fields = [.batched name y] → p.toCoordinator = cut (span y) b.toCoordinator) ∧
  (∀ f, l.fields = [.toCoordinator l.task.partyList f] → p.toCoordinator = cut (Form.span f) b.toCoordinator) ∧
  ∀ name to' f, l.fields = [.echo name l.task.partyList to' f []] → p.values (fun f => some (f.entry l.task l.party)) = cut (Form.span f) (b.entry l.party)
def Rekeyed : Prop := ∀ (G : Setup) (a : CorruptReply G) no of S i K n,
  batch a S i K n = batch { a with key := { a.key with runNo := no, keyNo := of } } S i K n

variable (t : Task G) (g : Oracles) (i : Party G) (o : Party G → OutputShares) (n : ℕ × ℕ)
def Akin (φ : β → γ) : PostCommit G β → (Party G → PostCommit G γ) → Option Vals → ℕ → Prop
  | .ask x k, q, due, e => Akin φ (k (x.at g)) q due e
  | .send s k, q, due, e => (e ≤ 5 ∨ e = 17 ∨ e = 18) ∧ (s.echo = ∅ ↔ e = 5) ∧ (s.spread ↔ e = 1 ∨ e = 17) ∧ (e = 4 → s.lists) ∧
      (∀ y, s.step = .testValue y → e = 3) ∧
      ∃ (s' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G γ),
      (∀ j ∈ t.parties \ G.corrupt, (q j).run g = .send (s' j) (k' j) ∧ Shaped t s (s' j) j ((s' j).body (o j)) ∧ (s' j).step = s.step ∧
        (s.spread → cut n ((s' j).body (o j)).toCoordinator = ((s' j).body (o j)).toCoordinator)) ∧
      ∀ b, (∀ j ∈ t.parties \ G.corrupt, b j = (s' j).body (o j)) →
      (∀ j ∈ t.parties \ G.corrupt, ∀ d ∈ due, shownAt s b j = codeword t.f d (G.point j)) ∧
      (s.lists ∨ s.echo = ∅ → (fit G.point (t.parties \ G.corrupt) t.f (shownAt s b)).isSome) ∧
      ∀ f r, tested t s b = some f → s.echo ≠ ∅ →
        let got (j i : Party G) : Vals := if s.spread then codeword t.f (b i).toCoordinator (G.point j) else if i ∈ t.parties then (b i).entry i else 0
        Akin φ (k r (got i)) (fun j => k' j r (got j)) (if s.spread then some (f 0) else none) (e + 1)
  | .done b, q, _, _ => ∀ j ∈ t.parties \ G.corrupt, (q j).run g = .done (φ b)
  | .fail, _, _, _ => True
def Akins : Prop := ∀ (G : Setup) (t : Task G) g i o, G.Ok → t.Ok → t.receivers = ∅ → i ∈ t.parties → Lined t (fun j => Function.update (o j) .part 0) →
  (∀ key word told, Akin t g i o (2816, 0) some (openMaskedKey t i key word told) (fun j => some <$> openMaskedKey t j key word told) none 17) ∧
  ∀ p ts msg, Akin t g i o (0, 1536 * ts.length) (fun _ => (none : Option ReadyBatch)) (signing t i p ts msg)
    (fun j => (fun _ => none) <$> signing t j p ts msg) none 0

def Off (key : KeyInfo) (s : State G) : Prop := ∃ (S : Finset (Party G)) (K : Size) (past : List (Broadcast G)) (o : Party G → OutputShares), past.length = 17 ∧
  (∀ j ∈ S \ G.corrupt, ∃ a ∈ s.runs, a.party = j ∧ a.transcript.task = .batch S key K ∧ past <:+ a.transcript.past ∧ a.own.2 = o j) ∧
    ¬ Lined (.batch S key K) fun j => Function.update (o j) .part 0
def Lines : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α), G.Ok →
  (game fun _ s => pure (decide (∃ x ∈ s.reports, Off x.2 s))).chance A ≤ blameError G
def keyInput (g : Fix') (key : KeyInfo) : List Bytes := let T := ofQ (nth key.t)
  [List.ofFn key.rho, pack [(true, 1536)] T, hashOf g "image" [pack [(true, 1536)] (ofQ (nth (Mat.app (g (.inl (.a key.rho))) fun n => (T n).2)))]]
def Clashes (g : Fix') (key : KeyInfo) (σ : Mach G) : Prop :=
  ∃ x ∈ (lg σ).hashes, x.1 ≠ encode (label "key" :: keyInput g key) ∧ x.2 = hashOf g "key" (keyInput g key)
def Under (R : List Bytes) (key : KeyInfo) (s : State G) : Prop :=
  ∃ a ∈ s.runs, a.transcript.past ≠ [] ∧ List.ofFn (a.transcript.reply 1).sid ∈ R ∧ ∃ S K, a.transcript.task = .batch S key K
def Bad (g : Fix') (x : KeyInfo × List Bytes) (z : St G) : Prop := Clashes g x.1 z.2 ∨ ∃ key, Off key (lt z.2) ∧ Under x.2 key (lt z.2)
def Fair (y : RunSummary G) : Prop := Lived y.1.committee {} y.2.2.1 y.2.1 ∧
  ∀ x ∈ y.2.2.1, (∀ i ∈ x.1, i ∈ G.members y.1.committee) ∧ x.2.Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1
def top (n : ℕ) : Coordinator G (KeyInfo × Selector G × List (List (Party G) × Finding G) × List Bytes) := do
  let a ← askCorrupt {}; pure (a.key, ← lifetime a (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
structure Facts : Prop where
  (shutStep : ShutStep) (seenOf : SeenOf) (showsEq : ShowsEq) (goods : Goods) (frames : Frames) (asked : Asked) (starts : Starts)
  (opened : Opened) (replies : Replies) (shown : Shown) (waved : Waved) (mates : Mates) (parses : Parses) (cuts : Cuts)
  (points : Points) (rekeyed : Rekeyed) (listsFit : ListsFit) (blind : Blind) (akins : Akins) (staged : Staged)
end MoulinHelped.ByteBlame.Road
