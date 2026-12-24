import MoulinHelped.Proof.CallJoinMach
import MoulinHelped.Proof.CallWalkSeat
import MoulinHelped.Proof.LinkPlaceInv
import MoulinHelped.Proof.Packed.FindAny
open Common Common.Hop Moulin Moulin.Proof.Box MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Finding
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Road
open Moulin.Engine (nth)
open Common (Gains Sends)
open Common.Hop (val)
open scoped ENNReal
variable {G : Setup} {α β : Type}

inductive Mark (G : Setup) | begin | nu (l : Link G) (h : RoundLog G) | dr
abbrev Mark.Reply : Mark G → Type | .begin => Unit | _ => Bytes
abbrev Asked (G : Setup) := ByteMove G ⊕ Option (CoordRuns G × View G)
abbrev HubM (G : Setup) := StateT (CoordRuns G) (Prog (Asked G ⊕ Mark G) (Two (Two ByteMove.Reply (Asks G)) Mark.Reply))
def up (p : Coordinator G β) : HubM G β := fun s => (p s).via fun z => .ask (.inl z) .ret
def mark (x : Mark G) : HubM G x.Reply := fun s => .ask (.inr x) fun y => .ret (y, s)
def earlyM (key : KeyInfo) (task : Bytes) : PreCommit G (PrepResult G) → Link G → RoundLog G → View G → Broadcast G → (Party G → ℕ) →
    HubM G (Finding G ⊕ PrepResult G × Link G × RoundLog G × (Party G → ℕ))
  | .send _ k, l, h, v, r, c => do
    let t := l.task; let n := l.n
    let (w, at') ← up (gather l v (n = 0) fun j => if n = 0 then .start j task else .reply (c j) v.common (v.own j))
    let y := sortMessages l w fun j d => (parts l j d).isSome; let c := if n = 0 then at' else c
    if y.Nonempty then return .inl y
    let m (j : Party G) := ((w j).bind (parts l j)).getD []
    let typed (h : RoundLog G) : MoulinHelped.RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
    let b (j : Party G) := (m j).body t j; let given := (typed h).gives t (n + 1) b
    let word ← if n = 1 then mark (.nu l (h ++ [(l, m, formReply l m (.replicate 64 0) given, {})])) else if n = 2 then mark .dr
      else if n = (if t.slots = 0 then 3 else 6) then up ((fun A => pack [(true, 1536 * t.attempts)] (if t.slots ≠ 0 then (typed h).word t A else ofQ fun k =>
        nth (imageOf A (after (2816 * candidateOf t r (k / 1536)) ((typed h).roundingSum t))) (k % 1536))) <$> oracles (call (Ora.a key.rho)))
      else pure (pack [(false, t.slots * Packed.openedIn t 11)] ((typed h).clear t b))
    let v' := formReply l m word given; let (l', r', _) ← up (taking l v'); let h' : RoundLog G := h ++ [(l, m, v', r')]
    if n = 2 ∧ ¬ (typed h).SquaresOk t b then return .inl (← up (h'.discloseAndReplay l c))
    if n = 3 then
      let seeds (i : Party G) := (l.audited.sort (· ≤ ·)).zip (m i).octets; let R := t.rounders.sort (· ≤ ·)
      let names ← up (R.filterM fun i => h.fails l i (seeds i))
      if names ≠ [] then return .inl { blamed := names }
      let d ← up (R.mapM fun i => (i, ·) <$> (seeds i).mapM fun (c, x) => (c, ·) <$> dithers l i c x)
      if ¬ ((typed h).audit t r fun i => { toCoordinator := (m i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2 then
        return .inl (← up (h'.discloseAndReplay l c))
    earlyM key task (k r' r'.list) l' h' v' r' c
  | .done κ, l, h, _, _, c => pure (.inr (κ, l, h, c))
  | _, l, h, _, _, c => .inl <$> up (h.discloseAndReplay l c)
def batchM (a : CorruptReply G) (S : List (Party G)) (i : Party G) (K : Size) (n : ℕ) : HubM G (Option (Finding G) × Bool × List Bytes) := do
  let t : Task G := .batch S.toFinset a.key K; let T := ofQ (nth a.key.t); let A ← up (oracles (call (Ora.a a.key.rho)))
  let y ← up do hashAt "key" [List.ofFn a.key.rho, pack [(true, 1536)] T, ← hashAt "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (T n).2)))]]
  let p := taskOf S K a.committee a.name y
  mark .begin
  let e ← earlyM a.key (encode p) (t.plan.party t i) { party := i, task := t, parts := p, runBelow := .inl 0, first := 0, keys := 0 } [] {} {} 0
  let .inr (κ, l, h, c) := e | pure (e.getLeft?, false, [])
  let v := h.getLast?.elim {} (·.2.2.1); let l := if t.slots = 0 then l else { l with task := t.afterCommit, n := 17 }
  up <| (fun y => (y.1, y.2, [l.sid])) <$> do
    match ← coordAfterCommit t.partyList (openMaskedKey t.afterCommit i a.key (h[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed) l v
      (fun j => .reply (c j) v.common (v.own j)) false false c none with
    | .inr (some p, l, c) => signingSessions l t.partyList c n p false
    | y => pure (y.getLeft?, false)
def lifeM (a : CorruptReply G) (K : ℕ) : ℕ → Selector G → HubM G (Selector G × List (List (Party G) × Finding G) × List Bytes)
  | 0, p => pure (p, [], [])
  | n + 1, p => do
    let b ← up (askCorrupt {})
    let (p, some (i :: W)) := p.pick a.key.committee b.search | pure (p, [], [])
    let (S, k, w) := p.widen a.key.committee (i :: W)
    let (y, signed, r) ← batchM a S i ⟨if p.failed then 4 else K, k, w, chosenSigners a.key.committee (i :: W) b.signers⟩ n
    let p := if signed then { p with failed := false } else p
    let (p', l, r') ← lifeM a K n (y.elim p (p.note a.key.committee (i :: W)))
    pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l, r ++ r')
def topM (n : ℕ) : HubM G (KeyInfo × Selector G × List (List (Party G) × Finding G) × List Bytes) := do
  let a ← up (askCorrupt {}); pure (a.key, ← lifeM a (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
abbrev Marked (G : Setup) := Prog (Vault G ⊕ Mark G) (Two Vault.Reply Mark.Reply)
variable (k : Kit G)

variable (g : Fix') (N : ℕ)
def cellAt : Dig ⊕ ℕ → String → List Bytes → Stream
  | .inl x, w, y => g (.inr (.pub (.g (label w) (encode (List.ofFn x :: y))))) | .inr c, w, y => g (.inr (.own (2, c, label w, encode y)))
def Low (e : Dig ⊕ ℕ) : Prop := ∀ c, e = .inr c → c < N
def pick {A : Type} [Inhabited A] (p : A → Prop) : A := if h : ∃ x, p x then h.choose else default
abbrev Firsts (G : Setup) := List (ℕ × SessionId G × Link G)
abbrev See := String → List Bytes → Stream
def seedAt (l : Link G) (h : RoundLog G) (i : Party G) (c : ℕ) : List Bytes :=
  [h[0]?.elim [] fun y => (y.2.1 i)[0]?.elim [] (·.2.headD []), le 2 (l.task.number i), le 2 c]
def keyAt (l : Link G) (i j : Party G) : List Bytes := l.sid :: ({ l with party := i }.ends j).map (le 2 ∘ l.task.number)
def keyHash' (l : Link G) (h : RoundLog G) (i j : Party G) : Bytes := (h.octets 1 i).getD ((l.task.partners i).idxOf j) []
def arcAt (see : See) (l : Link G) (x : Bytes) (a b : Party G) : PairStreams := fun u n =>
  let one (q : Bool) : Stream := (l.streamId a b u q).input.elim 0 fun y => see y.1 (x :: y.2)
  (((one false).draw Moulin.P n : Fp), ((one true).draw q n : Fq))
variable (z : GameState G) (F : Firsts G) (see : See)
def runOf' (I : SessionId G) (j : Party G) : ℕ := (F.find? fun y => y.2.1 = I ∧ y.2.2.party = j).elim 0 (·.1)
def named (E : Party G → ℕ) (j i : Party G) : PairStreams × PairStreams := ((z.1.runs[E j]?).bind (·.own.1.named i)).getD 0
def ownAt (l : Link G) (h : RoundLog G) (E : Party G → ℕ) (i : Party G) : PartyState G :=
  ⟨fun j => if i ∉ G.corrupt then named z E i j else if j ∉ G.corrupt then (named z E j i).swap else if j ∈ l.task.partners i then
      let x := List.ofFn (pick fun x : Dig => (see "key" (List.ofFn x :: keyAt l i j)).read 0 192 = keyHash' l h i j)
      (arcAt see l x i j, arcAt see l x j i) else 0, handedAt l.task h i, 0⟩
def Poised (e : ℕ) (t : Task G) (I : SessionId G) : Prop := Batch t ∧ I.1 = t ∧ (F.filter (·.2.1 = I)).getLast?.map (·.1) = some e ∧
  (∀ y ∈ F, y.2.1 = I → y.2.2.apart = [] ∧ ∃ a ∈ z.1.runs[y.1]?, a.wait.isSome ∧ a.transcript.past.length = 1) ∧
  ∀ j ∈ t.parties \ G.corrupt, ∃ y ∈ F, y.2.1 = I ∧ y.2.2.party = j
structure Bound (G : Setup) where (t : Task G) (rid : Dig) (src : Party G → ℕ → Dig ⊕ ℕ) (X : Party G → ℕ → Both Fp)
def Bound.Fit (θ : Bound G) : Prop := Batch θ.t ∧ ∀ i c, Low N (θ.src i c)
def Bound.rows (θ : Bound G) (dr : Bytes) : Broadcast G := let a := audits g (encode [List.ofFn θ.rid, dr])
  let drawn := audited a θ.t.audits (List.range θ.t.candidates) 0
  { audited := drawn.1, rows := fun g n => (nth a (drawn.2 + (2816 * θ.t.audits * g + n) / 8)).val.testBit (n % 8) }
def Bound.Past (θ : Bound G) (nu dr : Bytes) (d : Party G → ℕ → Pair) : Prop := ∃ n < 40, ¬ Find.RowOk θ.t (Find.rowSum θ.t (θ.rows g dr)
  (fun i c => residue θ.t.row (θ.X i c) (if i ∈ G.corrupt then ditherOf θ.t.roundingRow (nth fun j : Fin 8 =>
    cellAt g (θ.src i c) "dither" [List.ofFn θ.rid, nu, le 2 (θ.t.number i), le 2 c, le 2 j]) else d i c)) n)
structure Ledger (G : Setup) where
  (cur : Option ℕ := none) (due : Option (Bound G × Bytes × (Party G → ℕ)) := none) (totals row guess : Bool := false)
def Guessed' (shown : List ℕ) (l : Link G) (h : RoundLog G) : Prop := Batch l.task ∧ ∃ i ∈ l.task.parties ∩ G.corrupt, ∃ j ∈ l.task.partners i, j ∈ G.corrupt ∧ ∃ c < N, c ∉ shown ∧
  (∀ y ∈ F, ∀ j', encode (keyAt l i j) ≠ encode (keyAt y.2.2 y.2.2.party j')) ∧ (cellAt g (.inr c) "key" (keyAt l i j)).read 0 192 = keyHash' l h i j
def Ledger.note (shown : List ℕ) (ω : Ledger G) : (x : Mark G) → x.Reply → Ledger G
  | .begin, _ => { ω with cur := some z.1.runs.length, due := none }
  | .nu l₀ h₀, nu => let I := (ω.cur.bind (F.lookup ·)).map (·.1)
    let t : Task G := I.elim (.keygen 0) (·.1); let l : Link G := { l₀ with task := t }; let h : RoundLog G := h₀.map fun e => ({ e.1 with task := t }, e.2)
    let ok := ∃ e ∈ ω.cur, ∃ J ∈ I, Poised z F e l.task J ∧ l.sid.length = 64; let E (j : Party G) := I.elim 0 (runOf' F · j); let o := ownAt z see l h E
    { cur := none, totals := ω.totals || decide (ok ∧ Find.Few l.task ∧ Find.BadOf l.task (Find.totalsOf l.task o)), row := ω.row
      guess := ω.guess || decide (Guessed' g N F shown l₀ h₀)
      due := if ok then some (⟨l.task, (l.sid.getD · 0), fun i c => pick fun e =>
        Low N e ∧ (cellAt g e "seed" (seedAt l h i c)).read 0 192 = (h.octets 0 i).getD c [],
        fun i c => both (after (2816 * c) (l.task.plan.additiveShare l.task i (o i)))⟩, nu, E) else none }
  | .dr, dr => { ω with due := none, row := ω.row || decide (∃ y ∈ ω.due, (∀ i ∈ y.1.t.rounders \ G.corrupt, ∃ a ∈ z.1.runs[y.2.2 i]?, 2 ≤ a.transcript.past.length) ∧
      y.1.Past g y.2.1 dr fun i => (z.1.runs[y.2.2 i]?).elim 0 (·.own.2)) }
def Mark.law : (x : Mark G) → PMF x.Reply | .begin => .pure () | .nu .. | .dr => (unif Dig).map List.ofFn
def kept {σ : Type} (host : (x : Vault G) → σ → Mc (x.Reply × σ)) (z : σ → GameState G) (s : σ → HiddenStore G) (μ : σ → Watch G) :
    (x : Vault G ⊕ Mark G) → σ × Ledger G → PMF (Two Vault.Reply Mark.Reply x × σ × Ledger G)
  | .inl x, τ => (fixed g (host x τ.1)).map fun r => (r.1, r.2, τ.2)
  | .inr x, τ => x.law.map fun y => (y, τ.1, τ.2.note g N (z τ.1) (μ τ.1).firsts (seen g (s τ.1)) ((s τ.1).disclosed.map (·.1)) x y)
def onMach := kept g N (hostW k) (·.1.1.1) (·.1.1.2.1) (·.1.2)
def hostH (x : Vault G) (σ : Place.Half G) : Mc (x.Reply × Place.Half G) :=
  (fun r => (r.1, r.2, σ.2.note σ.1.1 σ.1.2.1 x r.1)) <$> (x.answer true).serve (filled k x) σ.1
def onHalf := kept g N (hostH k) (·.1.1) (·.1.2.1) (·.2)
def flag (p : Prop) : ℝ≥0∞ := if p then 1 else 0
def oddsM (B : (Party G → Bytes) → Marked G α) (P : α → Flagged G × Ledger G → Prop) : ℝ≥0∞ := avg (unif (Party G → Dig)) fun x =>
  Hop.val (onMach k g N) (fun a τ => flag (P a τ)) (B fun h => (k.K.gen (x h)).1) ((((.init, { seeds := x }, {}), {}), false), {})
def oddsH (B : (Party G → Bytes) → Marked G α) (P : Place.Half G × Ledger G → Prop) : ℝ≥0∞ := avg (unif (Party G → Dig)) fun x =>
  Hop.val (onHalf k g N) (fun _ τ => flag (P τ)) (B fun h => (k.K.gen (x h)).1) (((.init, { seeds := x }, []), {}), {})
def oddsW (B : Linking.Above G α) (P : α → Flagged G → Prop) : ℝ≥0∞ := avg (unif (Party G → Dig)) fun x =>
  Hop.val (fun y τ => fixed g (hostW k y τ)) (fun a τ => flag (P a τ)) (B fun h => (k.K.gen (x h)).1) (((.init, { seeds := x }, {}), {}), false)

def Collided : Prop := ∃ y ∈ F, Batch y.2.2.task ∧ ∃ i ∈ y.2.2.task.parties, ∃ x : String × List Bytes,
  ((∃ v c, y.2.1.2.1 i = some (.inr v) ∧ c < 64 ∧ x = ("seed", [le 64 v, le 2 (y.2.2.task.number i), le 2 c])) ∨
    ∃ j ∈ y.2.2.task.parties, x = ("key", keyAt y.2.2 i j)) ∧
  ∃ e e', e ≠ e' ∧ Low N e ∧ Low N e' ∧ (cellAt g e x.1 x.2).read 0 192 = (cellAt g e' x.1 x.2).read 0 192
def Small (F : Fix' → ℝ≥0∞) (δ : ℝ≥0∞) : Prop := ∃ (ps : List (Mc Bool)) (d : ℝ≥0∞),
  (ps.map fun p => lazy (laws Ora.law Cell.law) p (fun _ => none) true).sum + d ≤ δ ∧
  ∀ g, Lawful g → F g ≤ (ps.map fun p => fixed g p true).sum + d
def isBegin : Vault G ⊕ Mark G → Bool | .inr .begin => true | _ => false
def isNu : Vault G ⊕ Mark G → Bool | .inr (.nu ..) => true | _ => false
def Each (p : ∀ G : Setup, Kit G → Prop) : Prop := ∀ G k, k.Ok → p G k
def Moved : Prop := Each fun G k => ∀ g N α (B : (Party G → Bytes) → Marked G α) (P : Ledger G → Prop),
  oddsM k g N B (fun _ τ => P τ.2 ∧ ¬ τ.1.1.2.misplaced ∧ ¬ τ.1.1.2.misstep) ≤ oddsH k g N B fun τ => P τ.2 ∧ ¬ τ.1.2.misstep
def Totals : Prop := Each fun G k => ∀ g N α (B : (Party G → Bytes) → Marked G α) n, (∀ pk, Law.Calls isBegin (B pk) n) →
  oddsH k g N B (fun τ => τ.2.totals ∧ ¬ τ.1.2.misstep) ≤ n * .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8)
def dithLaw (r : Row) : PMF Pair := (unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v)
def worst (G : Setup) (g : Fix') (N : ℕ) : ℝ≥0∞ := ⨆ (θ : Bound G) (_ : θ.Fit N), avg (unif Dig) fun nu =>
  avg (each G.n fun _ => each 64 fun _ => dithLaw θ.t.roundingRow) fun d => avg (unif Dig) fun dr =>
    flag (θ.Past g (List.ofFn nu) (List.ofFn dr) fun i => nth (d i))
def Rows : Prop := Each fun G k => ∀ g N α (B : (Party G → Bytes) → Marked G α) n, 0 < N → (∀ pk, Law.Calls isNu (B pk) n) →
  oddsH k g N B (fun τ => τ.2.row ∧ ¬ τ.1.2.misstep) ≤ n * worst G g N
def Soft : Prop := ∀ (G : Setup) N, G.Ok → N ≤ 2 ^ 300 → Small (worst G · N) (1 / 2 ^ 32)
def Guess : Prop := Each fun G k => ∀ N α (B : (Party G → Bytes) → Marked G α) n, (∀ pk, Law.Calls isNu (B pk) n) →
  Small (fun g => oddsM k g N B fun _ τ => τ.2.guess ∧ ¬ τ.1.1.2.misplaced) (n * (2 ^ 14 * N / 2 ^ 1536))
def Slices : Prop := Each fun G k => ∀ N α (A : ByteAdversary G α) (v : Gains) M, N ≤ 2 ^ 300 → v.Bounds ByteMove.isOra A → Common.Sends ByteMove.isOra A M →
  Small (fun g => oddsW k g ((wire k _).run A) fun _ τ => Collided g N τ.1.2.firsts) (.ofReal (max 0 (v.search 3 (calls M) (1 / 2 ^ 512))))
end MoulinHelped.ByteBlame.Finding
