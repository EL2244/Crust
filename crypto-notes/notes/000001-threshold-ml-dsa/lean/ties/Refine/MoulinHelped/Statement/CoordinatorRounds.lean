import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinCore.Statement.Readings.Outputs
import Refine.MoulinHelped.Statement.Here
import MoulinHelped.Model.Bytes.Coordinator
open MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The coordinator's rounds

The game's coordinator gathers the words of all parties, computes, and gathers again. Here
each stretch between two gatherings is a function of the tables and the words, and Unfolds says that the game's coordinator
is these functions in a row within a batch or a phase. The game has no coordinator for key generation and resharing, since the attacker holds that
role, so relayRound defines it. -/
noncomputable section
namespace Refine.Helped.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.Helped (Tables Here next)
open Refine.Moulin (sigEncode)
variable {G : Setup} {α β : Type} (X : Tables)

/-- A program of the game's coordinator with its calls of oracles answered by the tables. -/
def atTables : Prog (ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) (Two ByteMove.Reply (Asks G)) α →
    Prog (ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) (Two ByteMove.Reply (Asks G)) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => atTables (k b)
  | .ask q k => match q, k with
    | .inl (.fn f), k => atTables (k (X.call f)) | .inl (.ora z), k => atTables (k (X.ora z))
    | q, k => .ask q fun y => atTables (k y)
/-- The value of a step that calls oracles alone, and d for any other. -/
def val (p : ByteBlame.Coordinator G α) (d : α) : α := match atTables X (p ([], ∅)) with | .ret y => y.1 | _ => d
abbrev Words (G : Setup) := Party G → Option Bytes
/-- The messages cut into fields, and the findings on their forms. -/
def cutAll (l : Link G) (w : Words G) (j : Party G) : Parts G := ((w j).bind (parts l j)).getD []
def formal (l : Link G) (w : Words G) (S : List (Party G) := l.task.partyList) : Finding G := ByteBlame.sortMessages l w (fun j d => (parts l j d).isSome) S
def typed (t : MoulinHelped.Task G) (h : ByteBlame.RoundLog G) : MoulinHelped.RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }

/-! ## Before the commit point -/
/-- A round names parties, asks for disclosures, or gives a reply with the link, the past and the values after it. -/
inductive Early' (G : Setup) | found (y : Finding G) | disclose (l : Link G) (h : ByteBlame.RoundLog G)
  | reply (v : ByteBlame.View G) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) (audit : MoulinHelped.Stream)
/-- A round on messages m of the due forms. r is the last reply, and z the string that the coordinator draws. -/
def earlyRound (key : KeyInfo) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G) (z : Bytes) (m : Party G → Parts G) : Early' G :=
  let t := l.task; let n := l.n; let b (j : Party G) := (m j).body t j; let A := X.ora (.a key.rho)
  let word := if n = 1 ∨ n = 2 then z else if n = (if t.slots = 0 then 3 else 6) then
      MoulinHelped.pack [(true, 1536 * t.attempts)] (if t.slots ≠ 0 then (typed t h).word t A else ofQ fun k =>
        nth (imageOf A (after (2816 * candidateOf t r (k / 1536)) ((typed t h).roundingSum t))) (k % 1536))
    else MoulinHelped.pack [(false, t.slots * Packed.openedIn t 11)] ((typed t h).clear t b)
  let v := ByteBlame.formReply l m word ((typed t h).gives t (n + 1) b); let y := val X (taking l v) (l, r, ⟨[], []⟩)
  let h' : ByteBlame.RoundLog G := h ++ [(l, m, v, y.2.1)]
  let seeds (i : Party G) := (l.audited.sort (· ≤ ·)).zip (m i).octets; let R := t.rounders.sort (· ≤ ·)
  let names := R.filter fun i => val X (h.fails l i (seeds i)) false
  let dith (i : Party G) (c : ℕ) := if i ∈ R then ((seeds i).lookup c).map fun x => val X (dithers l i c x) 0 else none
  if n = 2 ∧ ¬ (typed t h).SquaresOk t b then .disclose l h'
  else if n = 3 ∧ names ≠ [] then .found { blamed := names }
  else if n = 3 ∧ ¬ ((typed t h).audit t r fun i => { toCoordinator := (m i).toCoordinator, seeds := dith i }).2 then .disclose l h'
  else .reply v y.1 h' y.2.1 (X.gOf "audit" [y.1.sid, y.2.2.word])

/-! ## Disclosure and replay -/
section
variable (l : Link G) (h : ByteBlame.RoundLog G) (w : Words G)
def many (i : Party G) : ℕ := if i ∈ l.task.rounders then l.task.candidates else 0
/-- The seeds and session keys that party i disclosed, what it held by them, and the steps that it was due to send. -/
def shownBy (i : Party G) : List Bytes := pieces (.replicate (many l i + (l.task.partners i).length) 64) ((w i).getD [])
def seedsOf (i : Party G) : List Bytes := (shownBy l w i).take (many l i)
def keyOf (i j : Party G) : Bytes := (shownBy l w i).getD (many l i + (l.task.partners i).idxOf j) []
def heldBy (i : Party G) : PartyState G := val X (h.own l i (seedsOf l w i) (keyOf l w i)) ⟨0, 0, 0⟩
def dueFrom (i : Party G) : List (Outgoing G (PartyState G)) := replayed (l.task.plan.party l.task i) (h.map (·.2.2.2))
/-- The message p holds the values of the body b. -/
def Same (t : MoulinHelped.Task G) (i : Party G) (b : Message G) (p : Parts G) : Prop := ∀ x ∈ p, match x.1 with
  | .sum _ f => x.2.take 1 ⊆ [MoulinHelped.pack f b.sum] | .toCoordinator _ f => x.2.take 1 ⊆ [MoulinHelped.pack f b.toCoordinator]
  | .deal d => x.2 ⊆ [] ∨ x.2 = (x.1.targets t i).map fun j => MoulinHelped.pack (dealForm t d) (b.deal d j)
  | .packed n => x.2 = (packing t i n b).map fun y => MoulinHelped.pack [y.1] y.2
  | .list _ | .echo .. => x.2.take 1 ⊆ [MoulinHelped.pack (x.1.entry t i) (b.entry i)] | _ => True
/-- The findings from the disclosures w. -/
def identified : Finding G := let t := l.task
  let y := ByteBlame.sortMessages l w fun j d => d.length = 64 * (many l j + (t.partners j).length)
  let hashes (i : Party G) := (t.partners i).map fun j =>
    (X.gOf "key" (keyOf l w i j :: l.sid :: ({ l with party := i }.ends j).map (le 2 ∘ t.number))).read 0 192
  let names := t.partyList.filter fun i => val X (h.fails l i ((seedsOf l w i).zipIdx.map .swap)) false ∨ hashes i ≠ h.octets 1 i
  let pairs := (t.partyList.product t.partyList).filterMap fun (i, j) =>
    if i < j ∧ j ∈ t.partners i ∧ keyOf l w i j ≠ keyOf l w j i then some {i, j} else none
  let differs (i : Party G) := (List.zipWith (fun s y => ¬ Same t i (s.body (heldBy X l h w i)) (y.2.1 i)) (dueFrom l h i) h).tail.findIdx id
  if y.Nonempty then y else if names ≠ [] ∨ pairs ≠ [] then { blamed := names, disputes := pairs }
  else { blamed := t.partyList.filter fun i => differs i + 1 < h.length ∧ ∀ j ∈ t.parties, differs i ≤ differs j }
/-- The code compares digests of messages without their tags. -/
def digestOf (y : Bytes) : Dig := X.hashOf "message" (X.core.longParts y)
def untagged (p : Parts G) : Bytes := p.flatMap fun x => match x.1 with | .echo .. | .batched .. => x.2.headD [] | _ => x.2.flatten
def nonceOf (i : Party G) : Bytes := h[0]?.elim [] fun y => (y.2.1 i)[0]?.elim [] (·.2.headD [])
/-- The entries that the replay of party i forms for the body b, in the round of the link l'. -/
def again (i : Party G) (l' : Link G) (b : Message G) : Bytes :=
  let H : Here G := { l := { l' with party := i, nonce := nonceOf h i }, seeds := seedsOf l w i, runs := keyOf l w i }
  (l'.fields.filter (i ∈ ·.senders l.task)).flatMap fun f => match next X (H.entry b f).run { host := ⟨0, 0, 0⟩ } with
    | .done (.ok y) _ => y | _ => []
/-- A collision: a message and its replay differ and have one digest, or an audited seed differs from the disclosed one and
has its commitment. -/
def Clash : Prop := ∃ i ∈ l.task.partyList, ∃ x ∈ ((dueFrom l h i).zip h).tail,
  let a := again X l h w i x.2.1 (x.1.body (heldBy X l h w i)); let b := untagged (x.2.2.1 i)
  let com (c : ℕ) (y : Bytes) := (X.gOf "seed" [y, nonceOf h i, le 2 (l.task.number i), le 2 c]).read 0 192
  a ≠ b ∧ digestOf X a = digestOf X b ∨ x.2.1.n = 3 ∧ ∃ y ∈ (x.2.1.audited.sort (· ≤ ·)).zip (x.2.2.1 i).octets,
    y.2 ≠ (seedsOf l w i).getD y.1 [] ∧ com y.1 y.2 = com y.1 ((seedsOf l w i).getD y.1 [])
end

/-! ## After the commit point -/
/-- What the calls of the steps have shown: the digits and offsets of the attempts, and the key that parties store. -/
structure Seen where (digits : ℕ → Option Digits := fun _ => none) (picks : ℕ → Option Pick := fun _ => none) (key : Option KeyInfo := none)
def answer (l : Link G) (z : Ask) : z.Ans :=
  (val (G := G) X (ByteBlame.oracles (State.serve GameState.init.2 ⟨l.party, ⟨l.task, []⟩, 0, [], none, none⟩ z))
    ((by cases z <;> exact default : z.Ans), GameState.init.2)).1
def Seen.note (s : Seen) : (z : Ask) → z.Ans → Seen
  | .offsets _ _ _ wt, a => { s with digits := wt, picks := a } | .store key _, _ => { s with key := key } | _, _ => s
/-- The steps up to their next round or end. -/
def settled (l : Link G) : PostCommit G β → Seen → PostCommit G β × Seen
  | .ask z k, s => settled l (k (answer X l z)) (s.note z (answer X l z))
  | p, s => (p, s)
/-- The link once the step has fixed the count of live attempts. -/
def lively (l : Link G) (s : Outgoing G OutputShares) : Link G :=
  match s.step with | .testValue y => { l with live := (List.range 32).countP (y · ≠ none) } | _ => l
/-- A round names parties, ends with opened values, or gives a reply with the link, the values that the steps read, the
opened values and those of a spread. -/
inductive Late' (G : Setup) | found (y : Finding G) | opened (z : Vals)
  | reply (v : ByteBlame.View G) (l : Link G) (r : Broadcast G) (lst : Party G → Vals) (z : Vals) (due : Option Vals)
/-- A round of the step s on messages m of the due forms. due holds the values that the round before spread. -/
def lateRound (l : Link G) (s : Outgoing G OutputShares) (due : Option Vals) (m : Party G → Parts G) : Late' G := let t := l.task
  let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (m j).toCoordinator else (m j).values fun f => some (f.entry t j)
  let names := t.partyList.filter fun j => ∃ d ∈ due, points j ≠ codeword t.f d (G.point j)
  if names ≠ [] then .found { blamed := names } else
  match if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f points else some 0 with
  | none => .found { misfit := points }
  | some f => if s.echo = ∅ then .opened (f 0) else
    let v := ByteBlame.formReply l m []; let y := val X (taking l v) (l, {}, ⟨[], []⟩)
    .reply v { y.1 with taken := (List.range l.live).countP fun n => (f 0 n).1 = 1 } y.2.1
      (if s.spread then fun j => codeword t.f (points j) (G.point l.party) else y.2.1.list) (f 0) (if s.spread then f 0 else none)
/-- The part of attempt τ's response that the coordinator holds: the rounded nonce less its mask. -/
def known (t : MoulinHelped.Task G) (h : ByteBlame.RoundLog G) (κ : PrepResult G) (τ : ℕ) : Vec 5 Fq := let p := typed t h; let c := Packed.polysPerUnit t
  let nonce (x : ℕ → Moulin.Fp) (g : ℕ) := if t.slots = 0 then x g else
    p.read t 6 (p.rounds[5]?.elim (fun _ => {}) (·.1)) (c * (11 * τ + g / 256) + g % 256 % c) (g % 256 / c)
  (κ.revealed τ).elim 0 fun x k => p.roundingSum t (2816 * candidateOf t (p.rounds[2]?.elim {} (·.2.broadcast)) τ + k) + (rounded t (nonce x) 0).1 k
/-- The part of the response that the offset k adds. -/
def shift (k : Fin 8192) : Vec 5 Fq := rot (k.val : ZMod 512) (Pi.single 0 1) + rot (k.val / 512 : ℕ) (Pi.single 256 1)
/-- The signatures of an online phase: one for each attempt of ts whose accept bit in acc is 1, if it has at most 55 hints
and the verifier of ML-DSA accepts it. z holds the opened responses. -/
def signatures (p : ReadyBatch) (pub : ℕ → Vec 5 Fq) (ts : List ℕ) (m : Bytes) (s : Seen) (accept z : Vals) : List Bytes :=
  let live := ts.filter (s.picks · ≠ none); let pk := p.key.pk p.A
  (live.filter fun τ => (accept (live.idxOf τ)).1 = 1).zipIdx.filterMap fun (τ, n) => do
    let y ← s.picks τ; let wt ← s.digits τ
    let z : Vec 5 Fq := fun k => (z (1280 * n + k)).2 + pub τ k + shift y.k k
    let near := p.A.app z - scale y.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
    let σ : Sig := ⟨y.ct, z, fun i => useHint false (near i) ≠ bucket (moved p.A wt y.k) i⟩
    if #{i | σ.h i} ≤ 55 ∧ val (G := G) X (ByteBlame.oracles (verify MoulinHelped.hash pk m σ)) false then some (sigEncode σ) else none

/-- The common part of a reply in a four-round phase: the given sum, in the forms of the round's fields. -/
def briefCommon (l : Link G) (sum : Vals) : Bytes := l.fields.flatMap fun | .sum _ f => MoulinHelped.pack f sum | _ => []
/-- The findings on the answers to the last reply of a batch: the forms of the helpers' terms, and the complaints of all holders. -/
def collected (l : Link G) (w : Words G) (S : List (Party G)) : Finding G := let u := { l with task := l.task.among (l.task.parties \ l.task.signers) }
  { ByteBlame.sortMessages u w (fun j d => (parts l j d).isSome) S with disputes := (ByteBlame.sortMessages l w (fun _ _ => True) S).disputes }
/-- The game's coordinator is these rounds in a row, within a batch or a phase. No field covers the starts of batches and phases, the step over the commit
point, a failed step before it, or the last gathering of a phase with no attempt left. Statement/Coordinator writes these out, and no claim compares them with
the game's. -/
structure Unfolds (G : Setup) : Prop where
  early : ∀ key task s k (l : Link G) h v r c μ, atTables X (ByteBlame.coordBeforeCommit key task (.send s k) l h v r c μ) = atTables X ((do
    let (w, at') ← ByteBlame.gather l v (l.n = 0) fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)
    let c := if l.n = 0 then at' else c
    if (formal l w).Nonempty then return .inl (formal l w)
    let z ← if l.n = 1 ∨ l.n = 2 then ByteBlame.drawn 64 else pure []
    match earlyRound X key l h r z (cutAll l w) with
    | .found y => pure (.inl y) | .disclose l h => .inl <$> h.discloseAndReplay l c
    | .reply v l h r _ => ByteBlame.coordBeforeCommit key task (k r r.list) l h v r c : ByteBlame.Coordinator G _) μ)
  ending : ∀ (l : Link G) (h : ByteBlame.RoundLog G) c μ, atTables X (h.discloseAndReplay l c μ) =
    atTables X (((fun y => identified X l h y.1) <$> ByteBlame.gather l {} false fun j => .abort (c j) : ByteBlame.Coordinator G _) μ)
  ask : ∀ β S (p : PostCommit G β) l v x new opens c due s μ,
    atTables X (ByteBlame.coordAfterCommit S p l v x new opens c due μ) = atTables X (ByteBlame.coordAfterCommit S (settled X l p s).1 l v x new opens c due μ)
  late : ∀ β S s (k : _ → _ → PostCommit G β) l v x new opens c due μ, atTables X (ByteBlame.coordAfterCommit S (.send s k) l v x new opens c due μ) = atTables X ((do
    let l := lively l s
    let (w, at') ← ByteBlame.gather l v opens x
    let c := if new then at' else c
    if (formal l w S).Nonempty then return .inl (formal l w S)
    match lateRound X l s due (cutAll l w) with
    | .found y => pure (.inl y) | .opened _ => pure (.inr (none, l, c))
    | .reply v l r lst _ due => ByteBlame.coordAfterCommit S (k r lst) l v (fun j => .reply (c j) v.common (v.own j)) false false c due : ByteBlame.Coordinator G _) μ)
  closes : ∀ β S (b : β) l v x new opens c due μ, atTables X (ByteBlame.coordAfterCommit S (.done b) l v x new opens c due μ) = atTables X ((do
    let (w, _) ← ByteBlame.gather l v false x
    pure (if (collected l w S).Nonempty then .inl (collected l w S) else .inr (some b, l, c)) : ByteBlame.Coordinator G _) μ)
  briefAsk : ∀ β S (p : PostCommit G β) l v x new c s μ,
    atTables X (ByteBlame.fastSession S p l v x new c μ) = atTables X (ByteBlame.fastSession S (settled X l p s).1 l v x new c μ)
  /-- A round of a four-round phase gathers the signers' messages, and the reply is the sum that the cheaters name. -/
  brief : ∀ β S s (k : _ → _ → PostCommit G β) l v x new c μ, atTables X (ByteBlame.fastSession S (.send s k) l v x new c μ) = atTables X ((do
    let l := lively l s
    let u := { l with task := l.task.among l.task.signers }
    let (w, at') ← ByteBlame.gather u v new x
    let c := if new then at' else c
    let y := ByteBlame.sortMessages u w (fun j d => (parts l j d).isSome) S
    if y.Nonempty then return some y
    if s.step matches .release _ then return none
    let a ← ByteBlame.askCorrupt {}
    let v : ByteBlame.View G := { common := briefCommon l a.sum }
    let (l', r, _) ← taking l v
    ByteBlame.fastSession S (k r 0) l' v (fun j => .reply (c j) v.common []) false c : ByteBlame.Coordinator G _) μ)

/-! ## Key generation and resharing -/
/-- The form of a message, and the reply, with ciphertexts handed on. In the sum of a resharing an old party sends the
first two vectors of the field's form and a new party the last two, and the common part holds both sums. -/
def formK (l : Link G) (j : Party G) (f : MoulinHelped.Field G) : List (Form × ℕ) := match f with
  | .ciphertexts .. => if j ∈ f.senders l.task then (f.targets l.task j).map fun _ => ([], 1568) else []
  | .sum _ x => if l.task.receivers ≠ ∅ ∧ j ∈ f.senders l.task then [(if j ∈ l.task.parties then x.take 2 else x.drop 2, 0)] else sentForm l j f
  | f => sentForm l j f
/-- The common part of the sum of a resharing: the old parties' sum in the first two vectors, and the new parties' in the last two. -/
def handCommon (l : Link G) (m : Party G → Parts G) (s : List (Party G)) (x : Form) : Bytes :=
  let part (j : Party G) (y : Form) := MoulinHelped.unpack y (((m j)[0]?.elim [] (·.2)).headD [])
  MoulinHelped.pack (x.take 2) ((s.filter (· ∈ l.task.parties)).map fun j => part j (x.take 2)).sum ++
    MoulinHelped.pack (x.drop 2) ((s.filter (· ∉ l.task.parties)).map fun j => part j (x.drop 2)).sum
def partsK (l : Link G) (j : Party G) (d : Bytes) : Option (Parts G) := (cutBy (l.fields.flatMap (formK l j)) d).map fun p =>
  (l.fields.foldl (fun (o, p) f => let n := (formK l j f).length; (o ++ [(f, p.take n)], p.drop n)) ([], p)).1
/-- The reply after the first round. -/
def handView (l : Link G) (m : Party G → Parts G) : ByteBlame.View G := match l.fields with
  | [.sum s x] => if l.task.receivers ≠ ∅ then { ByteBlame.formReply l m [] with common := handCommon l m s x } else ByteBlame.formReply l m []
  | _ => ByteBlame.formReply l m []
def formedK (l : Link G) (m : Party G → Parts G) : ByteBlame.View G := if l.n ≠ 0 then handView l m else
  { ByteBlame.formReply l m [] with own := fun j => l.fields.zipIdx.flatMap fun (f, n) => (f.sources l.task j).flatMap fun i =>
      ((m i)[n]?.elim [] (·.2)).getD ((f.targets l.task i).idxOf j) [] }
/-- A round of the relay: a message is missing or malformed, spread points do not fit, or a reply leaves, with the link and
the values that the steps read. -/
inductive Relayed (G : Setup) | missing | misfit | reply (v : ByteBlame.View G) (l : Link G) (r : Broadcast G) (lst : Party G → Vals)
def relayRound (l : Link G) (w : Words G) : Relayed G := let t := l.task; let all := t.partyList ++ t.receiverList
  let spread := l.fields.any (· matches .batched ..)
  let m (j : Party G) := (partsK l j ((w j).getD [])).getD []
  if ∃ j ∈ all, w j = none ∧ (∃ f ∈ l.fields, j ∈ f.senders t) ∨ partsK l j ((w j).getD []) = none then .missing
  else if spread ∧ fit G.point t.parties t.f (fun j => (m j).toCoordinator) = none then .misfit else
  let v := formedK l m; let x := (l.cut v.common (v.own l.party)).getD ⟨[], []⟩
  let sid := if l.n = 0 then List.ofFn (X.hashOf "rid" (l.parts ++ all.map x.bytes)) else l.sid
  let l' := { l with sid := sid, n := l.n + 1, digest := List.ofFn (X.hashOf "view" [if l.n = 0 then sid else l.digest, v.common]) }
  let r := l'.common x ⟨fun _ => [], [], [], [], []⟩ 0 v.common
  .reply v l' r (if spread then fun j => codeword t.f (m j).toCoordinator (G.point l.party) else r.list)
end Refine.Helped.Coordinator
