import Refine.MoulinMajorityFull.Proof.CoordinatorBase
import MoulinMajority.Proof.CallFormCut
import MoulinMajority.Proof.CallLateForm
import MoulinMajority.Proof.CallWalkEarly
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame (taking sentForm)
open MoulinMajority.ByteBlame.Road (Batch Fitted wordsOf viewOf typed)
universe u
variable {G : Setup} {α β γ O : Type} (X : Tables)

def Rest (p : Prg α) (tape : List Got) (ρ : Prg α) : Prop := ∀ σ,
  exec X p.run (taped (tape ++ σ)) = exec X ρ.run (taped σ) ∧ asked X ρ.run (taped σ) ⊆ asked X p.run (taped (tape ++ σ))
structure Waits (s : Session G) (b : Board G) (κ : Got → Prg (Ended G)) : Prop where
  (live : s.live = true) (round : s.round = some (.new s.t b)) (done : s.done = none) (ready : s.ready = none) (last : s.last = b.last)
  (opened : s.opened = b.n + 1) (inquiry : s.inquiry = none) (found : s.found = {}) (noted : s.noted = []) (failed : s.failed = false)
  rest : Rest X s.job.run (s.tape.map Cargo.got) (query (.trade (some (stow (some b)))) >>= κ)
def Hashed (log : List Point) (y d : Bytes) : Prop := Computes X (longHash y) d ∧ asked X (longHash y).run (taped []) ⊆ log
def Noted (log : List Point) (t : MoulinMajority.Task G) (b : Board G) (m : Party G → ByteBlame.Parts G) (L L' : Log G) : Prop := ∃ d : Party G → Bytes,
  (∀ j ∈ t.parties, b.Awaits t j → Hashed X log (untagged (m j)) (d j)) ∧ L' = { L with
    sent := L.sent.modify (L.sent.length - 1) fun y j => if j ∈ t.parties ∧ b.Awaits t j then some (d j) else y j }
structure Indexed (k : Kit G) (t : MoulinMajority.Task G) (i : Party G) : Prop where
  (ok : k.Ok) (batch : Batch t) (least : t.partyList.head? = some i) (plain : t.slots = 0)
structure Sited (k : Kit G) (t : MoulinMajority.Task G) (i : Party G) : Prop where
  (ok : k.Ok) (batch : Batch t) (least : t.partyList.head? = some i)
theorem Indexed.sited {k : Kit G} {t : MoulinMajority.Task G} {i} (S : Indexed k t i) : Sited k t i := ⟨S.ok, S.batch, S.least⟩

structure Told.As (y : Told) (f : ℕ) (S : List (Party G)) (z : Finding G) : Prop where
  (is : y.Is f S z) (names : y.blamed.length ≤ 2 ^ 16) (pairs : z.disputes.length ≤ 2 ^ 16) (silent : z.silent.Nodup)
  (columns : ∀ m ∈ y.misfit, m.2.2.length ≤ 2 ^ 16)
theorem Sited.few {k : Kit G} {t : MoulinMajority.Task G} {i} (S : Sited k t i) : t.partyList.length ≤ 128 := by
  rw [Task.partyList, length_sort]
  simpa using card_le_card_of_injOn (t := Icc 1 128) G.point (fun a _ => mem_coe.2 (mem_Icc.2 (S.ok.1.1 a)))
    ((S.ok.1.2 _).1.injOn.mono (coe_subset.2 S.batch.1.1))
theorem Indexed.few {k : Kit G} {t : MoulinMajority.Task G} {i} (S : Indexed k t i) : t.partyList.length ≤ 128 := S.sited.few
def Step : Prop := ∀ (G : Setup) (k : Kit G) X (O α β : Type) (out : Turn → Session G → Option O) (s : Session G) b κ (l : Link G) (T U : MoulinMajority.Task G) i n v x
  opens c past log (f : RoundsEnd G O → Host G α) (g : _ → ByteBlame.Coordinator G β) Q, Sited k l.task i → Sited k U i → l.task.parties ⊆ U.parties → s.t = l.task → s.whole = U →
  stage T past.length = l.task → Waits X s b κ → b.On l → (∃ j ∈ l.task.parties, b.Awaits l.task j) →
  let C := Session.calls k.K out; let y (w) := ByteBlame.sortMessages l w (Road.Fits l) U.partyList
  (∀ w at' log' z, log <:+ log' → (y w).Nonempty → Told.As z l.task.f U.partyList (y w) → Trk X log' (f (.inl z, if opens then at' else c, past)) (g (w, at')) Q) →
  (∀ w at' log' F lg, log <:+ log' → ¬ (y w).Nonempty → F.b = b → F.m = wordsOf l w →
    Option.Rel (Noted X log' l.task b (wordsOf l w)) s.log lg → let c := if opens then at' else c
    Trk X log' (ofModel (Session.land { s with log := lg, round := none } F) >>= fun y => onward ofModel T i C
      (fun s v => rounds ofModel T i C n s v (fun j => .reply (c j) v.common (v.own j)) false c) [y.1] y.2 c past >>= f) (g (w, at')) Q) →
  Trk X log (rounds ofModel T i C (n + 1) s v x opens c past >>= f) (ByteBlame.gather l v opens x >>= g) Q
def Speaks (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (word : Bytes) : Prop := ∀ f ∈ b.fields, match f with
  | .word _ | .image _ => word = b.word | .clear e => word = MoulinMajority.pack [(false, e)] (ofP fun x => b.read t m (x / t.slots) (x % t.slots)) | _ => True
def Forms : Prop := ∀ (G : Setup) (k : Kit G) X (b : Board G) (l : Link G) i m word, Sited k l.task i → b.On l → Fitted l m →
  Road.WordFits l word → Speaks b l.task m word → let v := ByteBlame.formReply l m word (b.gives l.task m)
  b.common l.task m = v.common ∧ (∀ j, b.own l.task m j = v.own j) ∧ (∀ j ∉ b.readers l.task, v.own j = []) ∧ b.Brings l.task (b.cargo l.task m) ∧
  (l.party ∈ l.task.parties → (cutCommon l v.common).cs = ((l.cut v.common (v.own l.party)).getD ⟨[], []⟩).cs) ∧
  ∀ (D : RunState G) spread, D.l = l → l.party ∈ l.task.parties → b.last = false → ∃ l' r x, Evals X (taking l v) (l', r, x) ∧
    let held (j : Party G) := MoulinMajority.unpack [firstForm l.fields] ((b.cargo l.task m).entry l.task 0 j)
    Computes X ((RunState.landing b spread (b.cargo l.task m).got).run D)
      (.done (r, if spread then fun j => codeword l.task.f (held j) (G.point l.party) else r.list), { D with
        l := l', past := D.past ++ [b.cargo l.task m], drawn := if l'.n = 3 then r else D.drawn, form := firstForm l.fields
        shares := if spread then held else r.list })

structure Ready (r : Session G) (U : MoulinMajority.Task G) (l : Link G) (p : ReadyBatch) : Prop where
  (t : r.t = l.task) (ready : ∃ D, r.ready = some (D, p) ∧ D.l = l ∧ D.due = none) (opened : r.opened ≠ 0) (round : r.round = none)
  (inquiry : r.inquiry = none) (found : r.found = {}) (noted : r.noted = []) (failed : r.failed = false)
  (few : ∀ τ, p.image τ ≠ none → τ < 32) (n : 17 ≤ l.n) (whole : r.whole = U)
def partiesFor (t : MoulinMajority.Task G) (z : Finding G) : List (Party G) := if z.misfit.isSome then t.afterCommit.partyList else t.partyList
abbrev Alike (t : MoulinMajority.Task G) (y : Option Told) (z : Option (Finding G)) : Prop := Option.Rel (fun y z => y.As t.f (partiesFor t z) z) y z
def Closes : Prop := ∀ (G : Setup) (k : Kit G) X key (β : Type) (b : Option β) (r : Session G) (U : MoulinMajority.Task G) (l l' : Link G) p i v c log, Sited k U i →
  l.task = U.afterCommit → Ready r U l p → l'.task = l.task → Trk X log (closing ofModel U i (model k.K key) r v c)
    (Road.lastReply U.partyList b l' v (fun j => .reply (c j) v.common (v.own j)) c)
    fun _ y z => Alike U y.1 z.getLeft? ∧ (y.1 = none → y.2 = r ∧ z = .inr (b, l', c))
def Phases : Prop := ∀ (G : Setup) (k : Kit G) X key (U : MoulinMajority.Task G) (l : Link G) i c n (r : Session G) p signed log, Sited k U i → l.task = U.afterCommit → l.party = i →
  Ready r U l p → Trk X log (signingSessions ofModel U i (model k.K key) c n r signed) (ByteBlame.signingSessions l U.partyList c n p signed)
    fun _ y z => Alike U y.1 z.1 ∧ y.2 = z.2
def readied (y : Last ReadyBatch × RunState G) : Prg (Ended G) := match y with | (.done p, D) => pure (.ready D p) | _ => halt .fail
def Loaded : Prop := ∀ (G : Setup) (k : Kit G) X key (U : MoulinMajority.Task G) (D : RunState G) i word told (s : Session G) b κ v c past m n log, let l := D.l
  Sited k U i → l.task = U.afterCommit → l.party = i → l.n = 17 → l.start = 0 → l.attempts = 0 → D.due = none → D.kept = decide (U.slots ≠ 0) →
  (∀ τ, told τ ≠ none → τ < 32) → s.t = l.task → s.whole = U → s.log = none → past.length = Road.lockAt U + 1 → 2 ≤ m →
  Waits X s b κ → Computes X D.boarding b →
  Rest X s.job.run (s.tape.map Cargo.got) ((lateP role 0 serve (openMaskedKey l.task i key word told)).run D >>= readied) →
  let x (j : Party G) : ByteMove G := .reply (c j) v.common (v.own j)
  Trk X log (do
      let y ← rounds ofModel U i (model k.K key).run m s v x false c past
      (·, y.2.2) <$> beyond ofModel U i (model k.K key) y.1 y.2.1 n)
    (do match ← ByteBlame.coordAfterCommit U.partyList (openMaskedKey l.task i key word told) l v x false false c none with
      | .inr (some p, l', c) => ByteBlame.signingSessions l' U.partyList c n p false
      | y => pure (y.getLeft?, false))
    fun _ y z => Alike U y.1.1 z.1 ∧ y.1.2 = z.2 ∧ past <+: y.2

inductive Chron (l₀ : Link G) : ByteBlame.RoundLog G → Link G → PreCommit G (PrepResult G) → Prop
  | start : Chron l₀ [] l₀ (l₀.task.plan.party l₀.task l₀.party)
  | step {h l s k m word l' r x} : Chron l₀ h l (.send s k) → Fitted l m → Road.WordFits l word →
      Evals X (taking l (ByteBlame.formReply l m word)) (l', r, x) → Chron l₀ (h ++ [(l, m, ByteBlame.formReply l m word, r)]) l' (k r r.list)
structure Records (log : List Point) (l₀ : Link G) (h : ByteBlame.RoundLog G) (L : Log G) : Prop where
  (parts : L.parts = l₀.parts) (privates : L.privates = h.map fun _ _ => none) (commons : L.commons = h.map (·.2.2.1.common)) (deal : L.deal = l₀.task.rounds.getD 1 [])
  told : L.told = [0, 1].map fun n => l₀.task.partyList.map fun j => (h.octets n j).flatten
  sent : List.Forall₂ (fun y e => ∀ j, if j ∈ l₀.task.parties ∧ ∃ f ∈ e.1.fields, j ∈ f.senders l₀.task then
    ∃ d ∈ y j, Hashed X log (untagged (e.2.1 j)) d else y j = none) L.sent h
def Audited (log : List Point) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) : Prop := ∀ e ∈ h[3]?, ∀ i ∈ t.rounders,
  ∀ y ∈ (e.1.audited.sort (· ≤ ·)).zip (e.2.1 i).octets,
    let input := [y.2, h[0]?.elim [] fun e => (e.2.1 i)[0]?.elim [] (·.2.headD []), le 2 (t.number i), le 2 y.1]
    .inr (.g (label "seed") (encode input)) ∈ log ∧ (X.gOf "seed" input).read 0 192 = (h.octets 0 i).getD y.1 []
def Ending : Prop := ∀ (G : Setup) (k : Kit G) X (O : Type) (out : Turn → Session G → Option O) (t : MoulinMajority.Task G) i parts h l p (l' : Link G) L
  (s : Session G) c log, let l₀ := { bareLink t 0 i with parts := parts }
  Indexed k t i → Chron X l₀ h l p → 3 ≤ h.length → h.length ≤ 16 → Records X log l₀ h L → Audited X log t h →
  l'.task = t → l'.sid = l.sid → l'.ditherSalt = l.ditherSalt → s.t = t → s.inquiry = some { log := L } →
  Trk X log (ended ofModel t i (Session.calls k.K out) s c) (h.discloseAndReplay l' c) fun _ y z => y.As t.f t.partyList z
inductive Chronicle (l₀ : Link G) : ByteBlame.RoundLog G → Link G → PreCommit G (PrepResult G) → Prop
  | start : Chronicle l₀ [] l₀ (l₀.task.plan.party l₀.task l₀.party)
  | step {h l s k m word l' r x} : Chronicle l₀ h l (.send s k) → Fitted l m → Road.WordFits l word →
      Evals X (taking l (viewOf l h m word)) (l', r, x) → Chronicle l₀ (h ++ [(l, m, viewOf l h m word, r)]) l' (k r r.list)
def bareOwn (l : Link G) (m : Party G → ByteBlame.Parts G) (given : Bool → Party G → Vals) (j : Party G) : Bytes :=
  l.fields.zipIdx.flatMap fun (f, n) => if f matches .echo .. then [] else (f.sources l.task j).flatMap (Road.pieceAt l m given j f n)
def privatesOf (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) : List (Party G → Option Bytes) := h.zipIdx.map fun (e, n) j =>
  if t.slots ≠ 0 ∧ 2 ≤ n ∧ j ∈ t.parties then some (bareOwn e.1 e.2.1 ((typed t (h.take n)).gives t (n + 1) (Road.bodies t e.2.1)) j) else none
structure Logged (log : List Point) (l₀ : Link G) (h : ByteBlame.RoundLog G) (L : Log G) : Prop where
  (parts : L.parts = l₀.parts) (deal : L.deal = l₀.task.rounds.getD 1 [])
  replies : ∃ n, (n = h.length ∨ l₀.task.slots ≠ 0 ∧ n = 2 ∧ h.length = 3) ∧ L.commons = (h.take n).map (·.2.2.1.common) ∧
    L.privates = privatesOf l₀.task (h.take n)
  told : L.told = [0, 1].map fun n => l₀.task.partyList.map fun j => (h.octets n j).flatten
  sent : List.Forall₂ (fun y e => ∀ j, if j ∈ l₀.task.parties ∧ ∃ f ∈ e.1.fields, j ∈ f.senders l₀.task then
    ∃ d ∈ y j, Hashed X log (untagged (e.2.1 j)) d else y j = none) L.sent h
def EndingOn (P : ∀ {G : Setup}, MoulinMajority.Task G → Prop) : Prop := ∀ (G : Setup) (k : Kit G) X (O : Type) (out : Turn → Session G → Option O) (t : MoulinMajority.Task G) i parts h l p
  (l' : Link G) L (s : Session G) c log, let l₀ := { bareLink t 0 i with parts := parts }
  Sited k t i → P t → Chronicle X l₀ h l p → 3 ≤ h.length → h.length ≤ Road.lockAt t → Logged X log l₀ h L → Audited X log t h →
  l'.task = t → l'.sid = l.sid → l'.ditherSalt = l.ditherSalt → s.t = t → s.inquiry = some { log := L } →
  Trk X log (ended ofModel t i (Session.calls k.K out) s c) (h.discloseAndReplay l' c) fun _ y z => y.As t.f (partiesFor t z) z
def EndingPacked : Prop := EndingOn fun t => t.slots ≠ 0
def EndingBoth : Prop := EndingOn fun _ => True
def batchBody {m : Type → Type u} (lift : {α : Type} → m α → Host G α) (i : Party G) (C : Code G m) (a : ByteBlame.CorruptReply G) (files : Bytes × Bytes) (S : List (Party G)) (K : Size) (n : ℕ) :
    Host G (Option Told × Bool × List Bytes) := do
  let t : MoulinMajority.Task G := .batch S.toFinset a.key K
  let nu ← game (ByteBlame.drawn 64); let dr ← game (ByteBlame.drawn 64)
  let some (s, task) ← lift (C.batch files.1 files.2 (S.map G.point) K (nu, dr)) | throw Quit.broke
  let (y, c, past) ← rounds lift t i C.run 20 s {} (fun j => .start j task) true 0 []
  let z ← beyond lift t i C y c n
  let rids ← if past.length < (if K.slots = 0 then 17 else 18) then pure [] else
    (fun r => [r]) <$> game (ByteBlame.hashAt "rid" ((decodeParts task).getD [] ++ sixties (past.headD [])))
  pure (z.1, z.2, rids)
def Batched : Prop := ∀ (G : Setup) (k : Kit G) X (a : ByteBlame.CorruptReply G) files S i K n log, let t : MoulinMajority.Task G := .batch (List.toFinset S) a.key K
  Sited k t i → t.partyList = S → Filed k.K.key a files (X.hashed "cohort" [files.1]) →
  Trk X log (batchBody ofModel i (model k.K a.key) a files S K n) (batchOn a S i K n) fun _ y z => Alike t y.1 z.1 ∧ y.2 = z.2
def Carries : Prop := ∀ (G : Setup) (k : Kit G) X (Halts : List Point → Prop) C, k.Ok → (∀ l l', l ⊆ l' → Halts l → Halts l') →
  Coded k X Halts C → Carried k X Halts C
end Refine.MoulinMajorityFull.Coordinator
