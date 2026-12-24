import MoulinMajority.Sealed.Adaptive.Keys.Proof.Eval
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Nodes
import MoulinMajority.Sealed.Adaptive.Proof.CoreInner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}

/-! ## The game with the numbers of the scheme -/
/-- A run stores under the number of its identifier. -/
def coded (μ : Mode G (StateT (State G) (Low G))) : Mode G (StateT (State G) (Low G)) :=
  { μ with enter := fun e => let n := code (e.transcript.reply 1).sid; μ.enter { e with runNo := n, keyNo := n } }
abbrev Beside (G : Setup) := GameState G × Shelf G × Used G
def plainHooks (G : Setup) : Hooks G (Low G) := ⟨down, fun _ => down drawWideMask, fun _ _ => pure⟩
def usedAfter (x : Move G) (o : Context G) (l : Used G) : Used G := if x.isOra then l else ((o.filter (·.2.2)).map fun o => (o.1.i, o.1.s, o.2.1)).toList ++ l
/-- The game at the parties that have fallen so far, with no log of openings. A fall is refused and leaves a mark on the shelf. -/
def codedHost : (x : Call G) → Beside G → Low G (x.Ans × Beside G)
  | .inl (.move x, o), s => (fun r => (r.1.1, r.2, s.2.1, usedAfter x o s.2.2)) <$>
      moveAt (plainHooks G) (coded (fed false s.2 o)) x (s.1.1.late Task.plan x, s.1.2)
  | .inl (.fall j, _), s => pure (none, s.1, { s.2.1 with fallen := s.2.1.fallen ++ [j, j] }, s.2.2)
  | .inr (.inl x), s => (fun r => (r.1, s.1, r.2, s.2.2)) <$> up (x.under false s.2.1)
  | .inr (.inr (.given i u th _)), s => (·, s) <$> peek (.wide i u th)
  | .inr (.inr c), s => (·, s) <$> peek c
omit [Bad] in
/-- The same game with its falls. -/
def codedStand : (x : Call G) → Stand G × Shelf G × Used G → Low G (x.Ans × Stand G × Shelf G × Used G)
  | .inl (.move x, o), s => letI := Bad.of s.1.fallen
    (fun r => (r.1, r.2, s.2.1, usedAfter x o s.2.2)) <$> (s.1.late (.move x)).move (plainHooks G) (coded (fed false s.2 o)) x
  | x, s => lazyHost false x s
omit [Bad] in
def codedBy (G : Setup) (ver : Win → Stand G → X Bool) : Game Unit (Call.Ans (G := G)) Win :=
  .on (belowLaw G) (pure ((), Stand.init, {}, [])) codedStand fun o s => down (ver o s.1)
omit [Bad] in
/-- A caller over deeds, which also gives the fallen parties, with its moves and its output in the words of the game. -/
def through (pick : Pick G α) (same : Bool) (C : Deeds G (α × List (Party G))) (_ : Unit) : Calls G Win :=
  C.serve (translate same) {} >>= fun r => (fun l => pick r.1.1 (r.2.place same r.1.2 l)) <$> stores
omit [Bad] in
/-- The books around the adversary, over deeds. -/
def booked (W : Gear G) (A : Threshold.Adversary (layered W) α) : Deeds G (α × List (Party G)) :=
  atFirst W >>= fun y => (fun r => (r.1, r.2.chest.vault.fallen)) <$> (A y.1).serve inFront y.2

/-! ## Runs at a fixed table -/
abbrev Fix (G : Setup) := Tbl G
abbrev Under (G : Setup) := Dict G × Beside G
variable (g : Fix G)
/-- The table without its further cells. -/
def narrow : Sealed.Core.Fix G := fun | .inl c => g (.inl (.inl c)) | .inr z => g (.inr z)
abbrev ora : Oracles := fun z => g (.inr z)
abbrev cellAt (c : Cell G) : c.Ans := g (.inl (.inl c))
abbrev extraAt (c : Extra G) : c.Ans := g (.inl (.inr c))
abbrev base (x : Point G) : x.Ans := cellAt g (.base x)
def Sound : Prop := ∀ z, g z ∈ (belowLaw G z).support
/-- Code of party i over ideal seals. It draws nothing. -/
abbrev lefts (W : Gear G) (g : Fix G) (i : Party G) (p : Acts G α) (s : Mid G) : α × Mid G := runs W g true true true i p s
/-- Code of the books over the game. -/
def rights (p : Deeds G α) (σ : Under G) : PMF (α × Under G) :=
  (fixed g ((p.serve (translate true) σ.1).serve codedHost σ.2)).map fun r => (r.1.1, r.1.2, r.2)
def acts (p : Work W α) (b : Books W) (σ : Under G) : PMF ((α × Books W) × Under G) := rights g (p.run b) σ
/-- Code of a shadow of party i, which leaves its notes in the chest c. -/
def mocks (b : Books W) (i : Party G) (p : Acts G α) (c : Chest G) (σ : Under G) : PMF ((α × Chest G) × Under G) := rights g (p.serve (b.mock i) c) σ

/-! ## What a party truly holds -/
/-- The task, the draw with its identifier and first hash, the names of the keys, the share, and which names are true. -/
structure Origin (G : Setup) where (t : Task G) (x : Sown G) (ring : Ring G) (share : Vals) (sure : Party G → Bool)
def flat (H : Path G) : Hist G := H.map fun e => (e.1, e.2.1)
abbrev Streams (G : Setup) := Party G → PairStreams × PairStreams
/-- The values under each name of a key, the true streams of key runs under it, and the references, also for names that come into use later. -/
structure Lens (G : Setup) where
  (tag : Party G → Party G → Option (Handle G) → (u : Keyed G) → u.Ans)
  (real : Party G → Party G → Option (Handle G) → Dig → PairStreams × PairStreams) (ref : Dig → Party G → Party G → PairStreams)
omit [Bad] in
/-- The name o of party i toward j is in use. -/
def Entered (c : Chest G) (i j : Party G) (o : Option (Handle G)) : Prop := ∀ h ∈ o, ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, j, h)
omit [Bad] in
/-- Some name of the pair p was read under rid while both ends stood. -/
def Marked (c : Chest G) (rid : Dig) (p : Party G × Party G) : Prop := (c.truth.lookup (rid, p)).isSome ∨ ∃ h, (rid, p, h) ∈ c.offs
omit [Bad] in
/-- The stream under a run key, as calls meet it. -/
def streamAt (c : Chest G) (y : Dig) (a b : Party G) : PairStreams := (c.flows.lookup (y, a, b)).getD (base g (.streams y a b))
omit [Bad] in
/-- The lens shows the values that the state s has fixed. -/
structure Fits (W : Gear G) (g : Fix G) (s : Mid G) (K : Lens G) : Prop where
  tag : ∀ i j o u, Entered s.toChest i j o → u.pair = pairOf i j →
    (∀ rid p, u = .run rid p → (s.names.lookup (rid, p)).isSome ∨ Opened s.vault.fallen p) → K.tag i j o u = s.usingAt W g true i j o u
  true : ∀ i j h rid, s.toChest.Noted i j h rid → s.truth.lookup (rid, pairOf i j) = some h → K.real i j h rid = (extraAt g (.flow rid i j), extraAt g (.flow rid j i))
  off : ∀ i j h rid, s.toChest.Noted i j h rid → s.truth.lookup (rid, pairOf i j) ≠ some h →
    K.real i j h rid = (extraAt g (.flow rid i j) + extraAt g (.off h rid i j), extraAt g (.flow rid j i) + extraAt g (.off h rid j i))
  opened : ∀ i j o rid, Entered s.toChest i j o → Opened s.vault.fallen (pairOf i j) → ¬ s.toChest.Noted i j o rid →
    let y := K.tag i j o (.run rid (pairOf i j)); K.real i j o rid = (streamAt g s.toChest y i j, streamAt g s.toChest y j i)
  ref : ∀ rid a b, Marked s.toChest rid (pairOf a b) → K.ref rid a b = extraAt g (.flow rid a b)
  zero : ∀ rid a b, Opened s.vault.fallen (pairOf a b) → ¬ Marked s.toChest rid (pairOf a b) → K.ref rid a b = 0
/-- The books read the tags that the lens shows. -/
def Lit (g : Fix G) (b : Books W) (K : Lens G) : Prop := ∀ i j o u, Entered b.chest i j o → u.pair = pairOf i j → ¬ u matches .run .. →
  ∀ σ, rights g (b.under i j o u) σ = .pure (K.tag i j o u, σ)
variable (K : Lens G)
/-- The table as party i reads it under the names κ. -/
def seenBy (i : Party G) (κ : Ring G) : Sealed.Core.Fix G := fun
  | .inl (.key rid p) => let j := if p.1 = i then p.2 else p.1; K.tag i j (κ j) (.run rid p) | z => narrow g z
def noKeys : Keys G := (0, 0)
omit g in
def mark (_ : Fix G) (K : Lens G) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Mark := let x := if out then (i, j) else (j, i)
  K.tag i j (κ j) (.mark l x.1 x.2 v)
omit g in
def echo (_ : Fix G) (K : Lens G) (i : Party G) (κ : Ring G) (j : Party G) (out : Bool) (v : Dig) (e : Vals) : Mac := let x := if out then (i, j) else (j, i)
  K.tag i j (κ j) (.echo x.1 x.2 v e)
def sum (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) : Mark := total ((others S i).map fun j => mark g K i κ l j false v)
variable (o : Origin G)
/-- The references, on which the run of the game deals in a key run. -/
def early (i : Party G) (rid : Dig) : Streams G := fun j => (K.ref rid i j, K.ref rid j i)
/-- The true streams. -/
def streams : Streams G := if o.t matches .batch .. then Sealed.Core.streams (seenBy g K o.x.i o.ring) noKeys o.x.i o.x.rid
  else fun j => K.real o.x.i j (o.ring j) o.x.rid
/-- What a shadow holds in a key run. -/
def shift : Streams G := (fun j => K.real o.x.i j (o.ring j) o.x.rid) - early K o.x.i o.x.rid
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
def runAt (H : Path G) : Out G × Memory G := if o.t matches .batch .. then batchAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H)
  else ((keyRun g o (streams g K o) H).1, (keyRun g o (streams g K o) H).2.1)
/-- The share that the last reply made the party store. -/
def wrote (H : Path G) : Option (KeyInfo × Vals) := if o.t matches .batch .. then none else (keyRun g o (streams g K o) H).2.2
def msgAt (H : Path G) : Message G := bodyOf (runAt W g K o H).1.1
def Sent (H : Path G) : Prop := ∃ b, (runAt W g K o H).1.1 = .sent b
/-- The deal of the game's run: in a key run on the references. -/
def dealtAt : Message G := if o.t matches .batch .. then msgAt W g K o [] else bodyOf (keyRun g o (early K o.x.i o.x.rid) []).1.1
def tagsOn (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (y : Message G) : Party G → Mac :=
  if i ∈ S then fun j => echo g K i κ j true v (y.entry j) else 0
def bytesAt (H : Path G) (v : Dig) : Bytes := let y := msgAt W g K o H
  ({ t := o.t, source := o.x.s, nonce := o.x.nonce, past := H.map (·.1) } : Proc G).bytes o.x.i (formOf W) y (seeds g o.x)
    (tagsOn g K o.x.i o.ring v (echoOf (runAt W g K o H).2) y)
def disclosed : Bytes := disclosure ((places o.t o.x.i).map (seeds g o.x))
  ((partners o.t o.x.i).map fun j => Sealed.Core.runKey (seenBy g K o.x.i o.ring) noKeys o.x.i j o.x.rid)

/-! ## Hashes tie a party to its history -/
variable {W}
abbrev Sends' (G : Setup) := List ((Party G × Source × Task G × Party G) × Ct)
/-- κ₀ holds the names that the start read. -/
inductive Tied (seen : Seen G) (sends : Sends' G) (κ₀ : Ring G) (o : Origin G) : Dig → Path G → Prop
  | batch nonces list : o.t matches .batch .. → o.ring = κ₀ → nonces o.x.i = o.x.nonce → (.inr (.inl (o.x.i, o.x.s)), o.x.nonce) ∈ seen →
      (.inl (.rid o.t nonces), o.x.rid) ∈ seen → (.inl (.view o.x.rid {} list), o.x.th) ∈ seen → Tied seen sends κ₀ o o.x.th []
  | key nonces list (cts sent : Party G → Ct) : ¬ o.t matches .batch .. → nonces o.x.i = o.x.nonce → (.inr (.inl (o.x.i, o.x.s)), o.x.nonce) ∈ seen →
      (.inl (.rid o.t nonces), o.x.rid) ∈ seen → (.inl (.view o.x.rid {} list), o.x.th) ∈ seen →
      (.inr (.inr (only (mates o.x.i o.t) cts)), list o.x.i) ∈ seen → (∀ j ∈ mates o.x.i o.t, ((o.x.i, o.x.s, o.t, j), sent j) ∈ sends) →
      o.ring = ringAfter o.x.i o.t κ₀ sent cts →
      Tied seen sends κ₀ o o.x.th []
  | next {v H} r h tags sum list v' : Tied seen sends κ₀ o v H → (.inl (.part h tags sum), list o.x.i) ∈ seen → (.inl (.view v r list), v') ∈ seen →
      Tied seen sends κ₀ o v' ((r, h, v') :: H)
inductive Led (seen : Seen G) (v₀ : Dig) : Dig → List (Broadcast G) → Prop
  | first : Led seen v₀ v₀ []
  | next {v l} r v' : Led seen v₀ v l → (.inl (.next v r), v') ∈ seen → Led seen v₀ v' (r :: l)
/-- The logs hold the values of the table. -/
def True' (seen : Seen G) (sends : Sends' G) : Prop := (∀ a ∈ seen, a.2 = a.1.elim (fun x => base g (.hash x))
  (Sum.elim (fun y => cellAt g (.nonce y.1 y.2)) fun c => extraAt g (.base (.cts c)))) ∧ ∀ a ∈ sends, sends.lookup a.1 = some a.2
/-- The hash before the last reply. -/
def before (o : Origin G) : Path G → Dig | _ :: e :: _ => e.2.2 | _ => o.x.th

/-! ## A shadow, and the runs of the game -/
/-- The two seats differ in secrets alone. -/
def Shadow (a a' : Seat G) : Prop := a'.ring = a.ring ∧ a'.sent = a.sent ∧ Sealed.Core.Shadow a.proc a'.proc
def firstOf (root : Root G) (rid : Dig) : Broadcast G := { nonces := root, sid := rid }
/-- The runs p of the game hold the memory m, less the spent attempts. -/
abbrev Mirror := @Sealed.Core.Mirror _
abbrev tagAt := @Sealed.Core.tagAt
/-- The run of a key run in the game has dealt on the references, and waits for the reply to round 2. -/
def Dealt (z : GameState G) (root : Root G) (p : Base G) : Prop :=
  Mirror z (firstOf root o.x.rid) (fun _ => False) p (keyRun g o (early K o.x.i o.x.rid) []).2.1
/-- The most runs of kind k at the least party outside any set. -/
def leaders (w : World G) (k : ℕ) : ℕ := univ.sup fun F => ledAt F k w
omit [Bad] in
def isStore : Ask → Bool | .store .. => true | _ => false
/-- The steps store at most once between two messages, and never in a batch (b). -/
def Thrift (b : Bool) : Bool → PostCommit G β → Prop
  | done, .ask x k => if isStore x then (b = false ∧ done = false) ∧ ∀ y, Thrift b true (k y) else ∀ y, Thrift b done (k y)
  | _, .send _ k => ∀ r l, Thrift b false (k r l) | _, _ => True
omit [Bad] in
/-- The shelf knows the fallen parties F, holds true keys, and has shown each listed key with a fallen end that N names. -/
structure Stocked (g : Sealed.Core.Fix G) (N : List ((Dig × Party G × Party G) × Option (Handle G))) (F : List (Party G)) (u : Shelf G) : Prop where
  (fallen : u.fallen = F) (keys : ∀ y ∈ u.keys, y.2.2 = g (.inl (.key y.1 y.2.1)))
  out : ∀ rid p, (N.lookup (rid, p)).isSome → u.Listed rid p → p.1 ≤ p.2 → Opened F p → ∃ y ∈ u.keys, (y.1, y.2.1) = (rid, p)
theorem Stocked.grown {g : Sealed.Core.Fix G} {N F} {u u' : Shelf G} (h : Stocked g N F u) (h' : Sealed.Core.Grown g u u') : Stocked g N F u' :=
  ⟨h'.1.trans h.1, fun y m => (h'.4 y m).elim (h.2 y) id, fun rid p n a b c => let ⟨y, m, e⟩ := h.3 rid p n (h'.lists.1 a) b c; ⟨y, h'.3 m, e⟩⟩
theorem Stocked.named {g : Sealed.Core.Fix G} {N N' F} {u : Shelf G} (h : Stocked g N F u) (n : ∀ k, (N'.lookup k).isSome → (N.lookup k).isSome ∨ ¬ Opened F k.2) :
    Stocked g N' F u := ⟨h.1, h.2, fun rid p a b c d => h.3 rid p ((n _ a).resolve_right (not_not.2 d)) b c d⟩
/-- What holds in each state of the game under translate. -/
structure Tidy (d : Dict G) (z : GameState G) : Prop where
  unnamed : ∀ a ∈ z.1.runs, a.party ∉ G.corrupt → ∀ j ∉ G.corrupt, a.own.1.named j = none
  (rids : ∀ a ∈ z.1.runs, ∀ I ∈ a.transcript.sid, Sessions.Below z.1.runs.length I) (tables : ∀ x ∈ z.1.tables, Sessions.Below z.1.runs.length x.1)
  passed : ∀ x ∈ z.1.committed, x.2 = 0
  tasks : ∀ c a, z.1.runs[c]? = some a → d.tasks.lookup c = some a.transcript.task ∧
    d.rids.lookup c = a.transcript.past.getLast?.map (·.sid)
  stored : d.stored = z.2.stored.map (·.2.1)
  (early : d.early = z.1.runs.map (·.party)) (later : d.later = z.2.runs.map (·.party))
  idle : ∀ a ∈ z.1.runs, a.party ∈ G.corrupt → a.wait = none
  waves : ∀ y ∈ z.2.sessions, ∃ S key K ts past, y.2.1 = ⟨.batch S key K, { request := (ts, y.2.2.1) } :: past⟩ ∧ ts ≠ [] ∧ key.keyNo = y.1 ∧
    (Task.batch S key K).Ok
  beyond : ∀ c, z.1.runs.length ≤ c → d.rids.lookup c = none
  ok : ∀ a ∈ z.2.runs, Approvals.Core.RunOk a
  thrift : ∀ a ∈ z.2.runs, ∀ k ∈ a.wait, ∀ r l, Thrift (isBatch a.transcript.task) false (k r l)
  late : ∀ c, (z.2.runs.length ≤ c → d.late.lookup c = none) ∧ ∀ a ∈ z.2.runs[c]?, (¬ isBatch a.transcript.task → (d.late.lookup c).isSome) ∧
    ∀ x ∈ d.late.lookup c, ∀ k ∈ a.wait, ∀ r l, Lineage.Names (fun y => y.runNo = x.1 ∧ y.keyNo = x.2) (k r l)
end MoulinMajority.Adaptive.Sealed.Keys.Core
