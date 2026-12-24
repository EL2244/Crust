import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Eval
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Nodes
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Labels
import MoulinHelped.Sealed.OnBytes.Proof.CoreInner
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf echoAt quickAt stepOf bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}

/-! ## The game with the numbers of the scheme -/
/-- A run stores under the number of its identifier. -/
def coded (μ : Mode G (StateT (State G) (Low G))) : Mode G (StateT (State G) (Low G)) :=
  { μ with enter := fun e => let n := code (e.transcript.reply 1).sid; μ.enter { e with runNo := n, keyNo := n } }
abbrev Beside (G : Setup) := GameState G × Shelf G × Used G
def codedHost : (x : Call G) → Beside G → Low G (x.Ans × Beside G)
  | .inl x, s => if x.1.isOra then lazyHost false (.inl x) s else
      (fun r => (r.1, r.2, s.2.1, ((x.2.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ s.2.2)) <$> hostLate (coded (fed false s.2 x.2)) x.1 s.1
  | x, s => lazyHost false x s
def codedBy (G : Setup) (ver : Win → State G → X Bool) : Game Unit (Call.Ans (G := G)) Win :=
  .on (belowLaw G) (pure ((), GameState.init, {}, [])) codedHost fun o s => down (ver o s.1.2)
/-- A caller over deeds, with its moves and its output in the words of the game. -/
def through (pick : Pick G α) (same : Bool) (C : Deeds G α) (_ : Unit) : Calls G Win := C.serve (translate same) {} >>= fun r => lastBy pick r.1 r.2 same
/-- The books around the adversary, over deeds. -/
def booked (W : Wire G) (A : Threshold.Adversary (layered W) α) : Deeds G α := atFirst W >>= fun y => Prod.fst <$> (A y.1).serve inFront y.2

/-! ## Runs at a fixed table -/
abbrev Fix (G : Setup) := Tbl G
abbrev Under (G : Setup) := Dict G × Beside G
variable (g : Fix G)
abbrev ora : Oracles := fun z => g (.inr z)
abbrev cellAt (c : Cell G) : c.Ans := g (.inl (.inl c))
abbrev extraAt (c : Extra G) : c.Ans := g (.inl (.inr c))
abbrev base (x : Spot G) : x.Ans := cellAt g (.base x)
/-- The value at a point of a batch. -/
def plainAt : (x : Point G) → x.Ans
  | .hash x => base g (.hash x) | .keyed k (.run rid p) => base g (.keyed k (.run rid (rising none ∅ p)))
  | .keyed k (.echo a b th e) => base g (.keyed k (.echo (marks none ∅ a b) th e)) | .keyed k (.mark l a b v) => base g (.keyed k (.mark l (nums none ∅ a b) v))
  | .keyed k (.pad v p) => base g (.keyed k (.pad v (marks none ∅ p.1 p.2)))
  | .draw hedge s => base g (.draw hedge s) | .nonce d j p => base g (.nonce d j p) | .secret d j p => base g (.secret d j p)
  | .seeds sv th j => base g (.seeds sv th (G.point j)) | .streams rk a b => base g (.streams rk (nums none ∅ a b))
  | .bindKey rk rid p => base g (.bindKey rk rid (nums none ∅ p.1 p.2)) | .bindSeed y u j c => base g (.bindSeed y u (G.point j) c)
  | .dither y rid salt j c => base g (.dither y rid salt (G.point j) c) | .markHash v a b y => base g (.markHash v (G.point a) (G.point b) y)
  | .cover l y v j => base g (.cover l y v (G.point j)) | .audit rid word => base g (.audit rid word)
/-- The table as a batch reads it. -/
def narrow : OnBytes.Core.Fix G := fun
  | .inl (.base x) => plainAt g x | .inl (.echo ..) => 0 | .inl (.mark ..) => 0 | .inl (.nonce i s) => cellAt g (.nonce i s)
  | .inl (.cover l v i) => cellAt g (.cover l v i) | .inl (.markHash v a b) => cellAt g (.markHash v a b) | .inl (.key rid p) => cellAt g (.key rid p)
  | .inl (.bindKey o rid p) => cellAt g (.bindKey o rid p) | .inl (.streams rid a b) => cellAt g (.streams rid a b) | .inl (.seeds i s th) => cellAt g (.seeds i s th)
  | .inl (.bindSeed x c) => cellAt g (.bindSeed x c) | .inl (.dither x salt c) => cellAt g (.dither x salt c)
  | .inl (.pad v p) => cellAt g (.pad v p) | .inl (.lane rid p) => cellAt g (.lane rid p) | .inl (.string v i) => cellAt g (.string v i)
  | .inl (.spare rid a b) => cellAt g (.spare rid a b) | .inr z => g (.inr z)
def Sound : Prop := ∀ z, g z ∈ (belowLaw G z).support
/-- Code of party i over ideal seals. It draws nothing. -/
abbrev lefts (i : Party G) (p : Acts G α) (s : Mid G) : α × Mid G := runs g true true true true i p s
/-- Code of the books over the game. -/
def rights (p : Deeds G α) (σ : Under G) : PMF (α × Under G) :=
  (fixed g ((p.serve (translate true) σ.1).serve codedHost σ.2)).map fun r => (r.1.1, r.1.2, r.2)
def acts (p : Act W α) (b : Books W) (σ : Under G) : PMF ((α × Books W) × Under G) := rights g (p.run b) σ

/-! ## What a party truly holds -/
/-- The inputs of hashes are apart as they were read, and no ciphertext was taken before it was made. -/
def _root_.MoulinHelped.Sealed.OnBytes.ChosenMoves.Mid.Good (s : Mid G) : Prop := s.seen.Apart ∧ s.early = false
theorem _root_.MoulinHelped.Sealed.OnBytes.ChosenMoves.Mid.Good.seen {s : Mid G} (h : s.Good) : s.seen.Apart := h.1
/-- What a start of party i reads from the shares N under their names. -/
def heldIn (W : Wire G) (N : List (Bytes × Record G)) (i : Party G) (t : Task G) (parts : List Bytes) : Option (Vals × Ring G) := Desk.holds i W { named := N } t parts
theorem holds_eq (d : Desk G) (i t parts) : d.holds i W t parts = heldIn W d.named i t parts := rfl
/-- The parts name the task. A party that holds no share of its key starts on nothing, and the others on the share under the name in the parts. -/
theorem heldIn_iff {N : List (Bytes × Record G)} {i t parts y} : heldIn W N i t parts = some y ↔ ∃ name, W.shape parts t.committee (target t) = some (bare t, name) ∧
    ((keyIn t = none ∨ i ∉ t.parties) ∧ y = (0, ⟨fun _ => none, t.receivers⟩) ∨
      ∃ key z, keyIn t = some key ∧ i ∈ t.parties ∧ N.lookup name = some (key, y.1, z) ∧ y.2 = ⟨z, t.receivers⟩) := by
  unfold heldIn Desk.holds
  cases W.shape parts t.committee (target t) with
  | none => simp
  | some x =>
    obtain ⟨t₀, name⟩ := x
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq]
    by_cases e : t₀ = bare t
    swap; · simp [e]
    subst e
    simp only [if_true, true_and, exists_eq_left']
    cases k : keyIn t with
    | none => have : t.receivers = ∅ := by cases t <;> first | rfl | cases k
              simp [this, eq_comm]
    | some key =>
      by_cases m : i ∈ t.parties
      swap; · simp [m, eq_comm]
      simp only [m, if_true, not_true, reduceCtorEq, or_self, false_and, false_or, Option.some.injEq, true_and]
      refine ⟨fun h => ?_, fun ⟨_, z, a, b, c⟩ => ?_⟩
      · obtain ⟨⟨k', x, z⟩, a, b⟩ := Option.bind_eq_some_iff.1 h
        split_ifs at b with c; cases b; cases c
        exact ⟨_, z, rfl, a, rfl⟩
      · subst a; rw [b, Option.bind_some, if_pos rfl, ← c]
theorem heldIn_append {N : List (Bytes × Record G)} {i t parts y} (h : heldIn W N i t parts = some y) (N') : heldIn W (N ++ N') i t parts = some y := by
  obtain ⟨name, a, b⟩ := heldIn_iff.1 h
  exact heldIn_iff.2 ⟨name, a, b.imp_right fun ⟨key, z, c, d, e, f⟩ => ⟨key, z, c, d, List.lookup_append.trans (by rw [e]; rfl), f⟩⟩
theorem heldIn_new {N : List (Bytes × Record G)} {i t parts y} (h : heldIn W N i t parts = some y) : y.2.new = t.receivers := by
  obtain ⟨-, -, ⟨-, rfl⟩ | ⟨_, _, -, -, -, e⟩⟩ := heldIn_iff.1 h
  exacts [rfl, by rw [e]]
theorem heldIn_mem {N : List (Bytes × Record G)} {i t parts y key} (h : heldIn W N i t parts = some y) (m : i ∈ t.parties) (k : keyIn t = some key) :
    ∃ z : Ring G, (key, y.1, z) ∈ N.map (·.2) ∧ ∀ j, y.2 j = z j := by
  obtain ⟨name, -, ⟨c | c, -⟩ | ⟨_, z, c, -, u, e⟩⟩ := heldIn_iff.1 h
  · cases k.symm.trans c
  · exact (c m).elim
  cases k.symm.trans c
  obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 u
  exact ⟨z, List.mem_map.2 ⟨(name, _), by simp, rfl⟩, fun j => by rw [e]⟩
/-- The task, the draw with its identifier and first hash, the names of the keys, the share, which names are true, and the parts of the task. -/
structure Origin (G : Setup) where (t : Task G) (x : Sown G) (ring : Ring G) (share : Vals) (sure : Party G → Bool) (parts : List Bytes)
/-- The replies from round 2 on with their private parts and the hashes after them, newest first. -/
abbrev Path (G : Setup) := List (Broadcast G × (Bool → Party G → Vals) × Dig)
def flat (H : Path G) : Hist G := H.map fun e => (e.1, e.2.1)
variable (K : Keys G)
def keyAt (i j : Party G) : Option (Handle G) → Dig
  | none => K.1 (pairOf i j)
  | some h => fun k => extraAt g (.base (.half h.1.2 i j h.bare)) k ^^^ extraAt g (.half j i h.bare) k
/-- The keys of party i as a table of pairs. -/
def keysOf (i : Party G) (κ : Ring G) : Keys G := (fun p => let j := if p.1 = i then p.2 else p.1; keyAt g K i j (κ j), K.2)
def mark (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Mark := let x := if out then (i, j) else (j, i)
  if j ∈ G.corrupt then base g (.keyed (keyAt g K i j (κ j)) (.mark l (nums (κ j) κ.new x.1 x.2) v)) else extraAt g (.mark (κ j) l x.1 x.2 (nums (κ j) κ.new x.1 x.2) v)
def echo (i : Party G) (κ : Ring G) (j : Party G) (out : Bool) (v : Dig) (e : Tagged) : Mac := let x := if out then (i, j) else (j, i)
  if j ∈ G.corrupt then base g (.keyed (keyAt g K i j (κ j)) (.echo (marks (κ j) κ.new x.1 x.2) v e)) else extraAt g (.echo (κ j) x.1 x.2 (marks (κ j) κ.new x.1 x.2) v e)
def sum (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) : Mark := total ((others S i).map fun j => mark g K i κ l j false v)
abbrev Streams (G : Setup) := Party G → PairStreams × PairStreams
variable (o : Origin G)
/-- The streams of the game with honest parties, and 0 with corrupt ones. -/
def early (i : Party G) (rid : Dig) : Streams G := fun j => if j ∈ G.corrupt then 0 else (extraAt g (.flow rid i j), extraAt g (.flow rid j i))
/-- What a shadow holds in a key run. -/
def shift : Streams G := fun j => let i := o.x.i; let rid := o.x.rid
  if j ∈ G.corrupt then let h := o.ring j; let R := o.ring.new; let p := keyAt g K i j h; let k := base g (.keyed p (.run rid (rising h R (pairOf i j))))
    (update (base g (.streams k (nums h R i j))) .online (base g (.keyed p (.pad rid (marks h R i j)))),
      update (base g (.streams k (nums h R j i))) .online (base g (.keyed p (.pad rid (marks h R j i)))))
  else if o.sure j then 0 else (extraAt g (.off (o.ring j) rid i j), extraAt g (.off (o.ring j) rid j i))
/-- The true streams. -/
def streams : Streams G := if o.t matches .batch .. then OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid
  else early g o.x.i o.x.rid + shift g K o
def seeds (x : Sown G) : Fin 64 → Dig := cellAt g (.seeds x.i x.s x.th)
/-- The share as the steps of a batch read it. -/
def Origin.recs : Shares G := (keyIn o.t).toList.map (o.x.i, ·, o.share)
/-- A key run on the streams σ after the replies H, where all tests of tags pass. A run that has not sent is over. -/
def keyRun (σ : Streams G) : Path G → Moved G
  | [] => let y := Hop.eval (answers (ora g) σ (fun _ _ => 0) fun _ _ _ => true) (dealt o.x.i o.t); (y.1, y.2, none)
  | e :: H => let m := (keyRun σ H).2.1
    if ∀ b, (keyRun σ H).1.1 ≠ .sent b then ((.quiet, 0), {}, none) else
    Hop.eval (answers (ora g) σ (fun _ _ => 0) fun _ _ _ => true) (replied o.x.i o.t m o.share o.x.rid
      (if o.t matches .keygen _ ∧ commits m then wideOf (extraAt g (.wide o.x.i o.x.s e.2.2)) else 0) e.1 e.2.1 0)
variable (W)
/-- The answer and the memory of the party after the replies H. -/
def runAt (H : Path G) : Out G × Memory G := if o.t matches .batch .. then batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H)
  else ((keyRun g o (streams g K o) H).1, (keyRun g o (streams g K o) H).2.1)
/-- The share that the last reply made the party store. -/
def wrote (H : Path G) : Option (KeyInfo × Vals) := if o.t matches .batch .. then none else (keyRun g o (streams g K o) H).2.2
def msgAt (H : Path G) : Message G := bodyOf (runAt W g K o H).1.1
def Sent (H : Path G) : Prop := ∃ b, (runAt W g K o H).1.1 = .sent b
/-- The streams of a batch in the game, the part of a pad from corrupt parties, its part of the term, and the ready load with the whole term. -/
def lined : Streams G := OnBytes.Core.lined (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid
def known (v : Dig) (S : Finset (Party G)) : Vals := OnBytes.Core.known (narrow g) (keysOf g K o.x.i o.ring) o.x.i v S
def owedAt (a : Phase G) : Vals := OnBytes.Core.owedAt (narrow g) (keysOf g K o.x.i o.ring) o.t o.x.i o.x.rid a
def armed (a : Phase G) : Phase G := OnBytes.Core.armed (narrow g) (keysOf g K o.x.i o.ring) o.t o.x.i o.x.rid a
/-- The message after H, where the last one of a batch is the deposit. -/
def wordAt (H : Path G) : Message G := let m := (runAt W g K o H).2
  if ready m then (if o.x.i ∈ o.t.signers then {} else { sum := (m.phases 0).elim 0 fun a => (armed g K o a).own .part }) else msgAt W g K o H
def Says (H : Path G) : Prop := Sent W g K o H ∨ ready (runAt W g K o H).2
/-- The deal of the game's run: in a key run on streams 0 with corrupt parties. -/
def dealtAt : Message G := if o.t matches .batch .. then msgAt W g K o [] else bodyOf (keyRun g o (early g o.x.i o.x.rid) []).1.1
def tagsOn (i : Party G) (κ : Ring G) (v : Dig) (f : Face G) (y : Message G) : Party G → Mac :=
  if i ∈ f.echo then fun j => echo g K i κ j true v (W.said f i (y.entry j)) else 0
def bytesAt (H : Path G) (v : Dig) : Bytes := let y := wordAt W g K o H
  ({ t := o.t, source := o.x.s, nonce := o.x.nonce, past := H.map (·.1) } : Proc G).bytes o.x.i (formOf W) y (seeds g o.x)
    (tagsOn W g K o.x.i o.ring v (OnBytes.Core.faceIn (runAt W g K o H).2) y)
def disclosed : Bytes := disclosure ((places o.t o.x.i).map (seeds g o.x))
  ((partners o.t o.x.i).map fun j => OnBytes.Core.runKey (narrow g) (keysOf g K o.x.i o.ring) o.x.i j o.x.rid)

/-! ## Hashes tie a party to its history -/
variable {W}
abbrev Sends' (G : Setup) := List ((Party G × Source × Deal G × Party G) × Ct)
/-- The hash of the task of a resharing, or of the committee, less two bytes. -/
def context (t : Task G) (parts : List Bytes) : Bytes :=
  if t matches .reshare .. then List.ofFn (extraAt g (.base (.context parts t.committee (target t)))) else (parts.getD 3 []).drop 2
abbrev Origin.deal : Task G × List Bytes := (bare o.t, o.parts)
/-- κ₀ holds the names that the start read. -/
inductive Tied (W : Wire G) (g : Fix G) (seen : Seen G) (sends : Sends' G) (κ₀ : Ring G) (o : Origin G) : Dig → Path G → Prop
  | batch (nonces : Nonces G) list : o.t matches .batch .. → o.ring = κ₀ → nonces o.x.i = o.x.nonce ∧ nonces.parts = o.parts → (.inr (.inl (o.x.i, o.x.s)), o.x.nonce) ∈ seen →
      (.inl (.rid o.t nonces), o.x.rid) ∈ seen → (.inl (.view o.x.rid {} list), o.x.th) ∈ seen → Tied W g seen sends κ₀ o o.x.th []
  | key (nonces : Nonces G) (list : Listing G) (cts sent : Party G → Ct) {own y} : ¬ o.t matches .batch .. → nonces o.x.i = o.x.nonce ∧ nonces.parts = o.parts → (.inr (.inl (o.x.i, o.x.s)), o.x.nonce) ∈ seen →
      (.inl (.rid o.t nonces), o.x.rid) ∈ seen → (.inl (.view o.x.rid {} list), o.x.th) ∈ seen →
      (.inr (.inr (.inl ⟨only (mates o.x.i o.t) cts, o.x.i, o.t, own⟩)), list o.x.i) ∈ seen →
      (seen.Lists o.t o.parts y ∧ ∀ j ∈ mates o.x.i o.t, ((o.x.i, o.x.s, ⟨bare o.t, o.parts, W.keyIn (listing o.t y j) j⟩, j), sent j) ∈ sends) →
      o.ring = ringAfter W y o.x.i o.t (context g o.t o.parts) κ₀ sent cts →
      Tied W g seen sends κ₀ o o.x.th []
  | next {v H own} r h tags sum (list : Listing G) v' : Tied W g seen sends κ₀ o v H → (.inl (.part h tags ⟨sum, some v, o.x.i, own⟩), list o.x.i) ∈ seen → (.inl (.view v r list), v') ∈ seen →
      Tied W g seen sends κ₀ o v' ((r, h, v') :: H)
inductive Led (seen : Seen G) (v₀ : Dig) : Dig → List (Broadcast G) → Prop
  | first : Led seen v₀ v₀ []
  | next {v l} r v' : Led seen v₀ v l → (.inl (.next v r), v') ∈ seen → Led seen v₀ v' (r :: l)
inductive Summed (seen : Seen G) (v₀ : Dig) : Dig → List Vals → Prop
  | first : Summed seen v₀ v₀ []
  | next {v Y z} step masked y v' : Summed seen v₀ v Y → (.inl (.context v step masked y z), v') ∈ seen → Summed seen v₀ v' (y :: Y)
/-- The logs hold the values of the table. -/
def True' (seen : Seen G) (sends : Sends' G) : Prop := (∀ a ∈ seen, a.2 = a.1.elim (fun x => base g (.hash x.raw))
  (Sum.elim (fun y => cellAt g (.nonce y.1 y.2)) (Sum.elim (fun c => base g (.hash (.part c.bytes))) fun y => widened (extraAt g (.base (.cohort y.1 y.2)))))) ∧ ∀ a ∈ sends, a.2 = extraAt g (.sent a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2)
/-- The replies as the game takes them. From reply 6 of a resharing on, the private parts and the hashes are dropped. -/
def gist (t : Task G) : Path G → Path G
  | [] => []
  | e :: H => (if Trails t (H.length + 2) then (pared t (H.length + 2) e.1, 0, 0) else e) :: gist t H
/-- The hash before the last reply. -/
def before (o : Origin G) : Path G → Dig | _ :: e :: _ => e.2.2 | _ => o.x.th

/-! ## A shadow, and the runs of the game -/
/-- The two seats differ in secrets alone. -/
def Shadow (a a' : Seat G) : Prop := a'.ring = a.ring ∧ (a'.sent, a'.about) = (a.sent, a.about) ∧ OnBytes.Core.Shadow a.proc a'.proc
def firstOf (root : Root G) (rid : Dig) : Broadcast G := { nonces := root, sid := rid }
/-- The runs p of the game hold the memory m of a batch, less the spent attempts. -/
abbrev Mirror := @OnBytes.Core.Mirror
/-- The runs p of the game hold the memory m of a key run, with its pad. -/
def Copy (z : GameState G) (r₁ : Broadcast G) (p : Base G) (m : Memory G) : Prop := match m.phases 0, m.batch with
  | none, some a => p.load = none ∧ ∃ a' ∈ z.1.runs[p.no]?, a'.party = a.party ∧ a'.transcript = rooted r₁ a.transcript ∧
      a'.log.head? = a.log.head? ∧ a'.wait = a.wait ∧ z.1.own a' = a.own ∧ (a'.transcript.sid.bind (z.1.tables.lookup ·)).isSome
  | some a, _ => ∃ c ∈ p.load, ∃ a' ∈ z.2.runs[c]?, OnBytes.Core.Late r₁ a a' ∧ a'.own.2 = a.own
  | none, none => False
abbrev tagAt := @OnBytes.Core.tagAt
abbrev Waits := @OnBytes.Core.Waits
abbrev maskedOf := @OnBytes.Core.maskedOf
/-- The run of a key run in the game has dealt on streams 0 with corrupt parties, and waits for the reply to round 2. -/
def Dealt (z : GameState G) (root : Root G) (p : Base G) : Prop :=
  Copy z (firstOf root o.x.rid) p (keyRun g o (early g o.x.i o.x.rid) []).2.1 ∧ ∀ a ∈ z.1.runs[p.no]?, a.own.1.named = fun _ => none
def leaders (w : World G) (k : ℕ) : ℕ := w.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = k
/-- What holds in each state of the game under translate. -/
structure Tidy (d : Dict G) (z : GameState G) : Prop where
  unnamed : ∀ a ∈ z.1.runs, ∀ j ∉ G.corrupt, a.own.1.named j = none
  (rids : ∀ a ∈ z.1.runs, ∀ I ∈ a.transcript.sid, Sessions.Below z.1.runs.length I) (tables : ∀ x ∈ z.1.tables, Sessions.Below z.1.runs.length x.1)
  passed : ∀ x ∈ z.1.committed, x.2 = 0
  tasks : ∀ c a, z.1.runs[c]? = some a → d.tasks.lookup c = some a.transcript.task ∧
    d.rids.lookup c = a.transcript.past.getLast?.map (·.sid)
  stored : d.stored = z.2.stored.map (·.2.1)
  honest : ∀ y ∈ z.2.stored, y.1 ∉ G.corrupt
  waves : ∀ y ∈ z.2.sessions, ∃ S key K ts f past, y.2.1 = ⟨.batch S key K, { request := (ts, y.2.2.1), fast := f } :: past⟩ ∧ ts ≠ [] ∧ key.keyNo = y.1 ∧
    (Task.batch S key K).Ok
  beyond : ∀ c, z.1.runs.length ≤ c → d.rids.lookup c = none
  ok : ∀ a ∈ z.2.runs, Approvals.Core.RunOk a
  late : ∀ c, (z.2.runs.length ≤ c → d.late.lookup c = none) ∧ ∀ a ∈ z.2.runs[c]?, (¬ isBatch a.transcript.task → (d.late.lookup c).isSome) ∧
    ∀ x ∈ d.late.lookup c, ∀ k ∈ a.wait, ∀ r l, Lineage.Names (fun y => y.runNo = x.1 ∧ y.keyNo = x.2) (k r l)
  briefs : Approvals.Core.WaitsOk z.2
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
