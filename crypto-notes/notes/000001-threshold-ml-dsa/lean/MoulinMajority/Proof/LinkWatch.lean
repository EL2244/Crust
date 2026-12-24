import MoulinMajority.Proof.LinkPlan
noncomputable section
namespace MoulinMajority.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Vault.isOra : Vault G → Bool | .ora _ | .sec (.ask _) _ => true | _ => false
abbrev Above (G : Setup) (α : Type) := (Party G → Bytes) → Prog (Vault G) Vault.Reply α
def ridOf (t : Task G) (r : Broadcast G) : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some (r.nonces j) else none, r.sid)
def others (l : Link G) : List (Party G) := (l.task.partyList ++ l.task.receiverList).erase l.party
def Placed (l : Link G) (j : Party G) : Prop := j ∉ G.corrupt ∧ j ∉ l.apart

structure Watch (G : Setup) where
  (firsts : List (ℕ × SessionId G × Link G) := []) (seconds : List (ℕ × Link G) := []) (seeded seen : List ℕ := [])
  (hit misplaced misstep : Bool := false)
variable (μ : Watch G) (z : GameState G) (s : HiddenStore G)
def pairOf (l : Link G) (j : Party G) : Option (ℕ ⊕ Bytes) := s.pairs[l.keys j]?
def runOf (l : Link G) (j : Party G) : Option (ℕ ⊕ Bytes) := if j ∈ l.task.partners l.party then s.names[l.runs j]? else none
def Watch.Knows (e : ℕ) (l : Link G) : Prop := (∃ y ∈ μ.firsts, y.1 = e ∧ y.2.2.party = l.party ∧ y.2.2.task = l.task ∧ y.2.2.sid = l.sid ∧
  y.2.2.runs = l.runs ∧ y.2.2.seeds = l.seeds) ∧ l.ditherSalt = (μ.seconds.lookup e).elim [] (·.ditherSalt)
def Watch.Fresh (e : ℕ) (I : SessionId G) (l : Link G) : Prop := l.sid.length = 64 ∧ (∀ y ∈ μ.firsts, y.1 ≠ e) ∧
  l.seeds.Nodup ∧ l.seeds ⊆ μ.seeded ∧ (∀ y ∈ μ.firsts, l.seeds.Disjoint y.2.2.seeds) ∧
  ∀ j ∈ others l, l.keys j < s.pairs.length ∧ (j ∈ l.task.partners l.party → l.runs j < s.names.length) ∧
    (∀ c ∈ μ.seeded, runOf s l j ≠ some (.inl c)) ∧
    (Placed l j → (∃ c, pairOf s l j = some (.inl c)) ∧ (j ∈ l.task.partners l.party → ∃ c, runOf s l j = some (.inl c))) ∧
    ∀ y ∈ (e, I, l) :: μ.firsts, ∀ j' ∈ others y.2.2, (y.1, j') ≠ (e, j) →
      if Placed l j ∧ Placed y.2.2 j' ∧ y.2.1 = I ∧ y.2.2.party = j ∧ j' = l.party then
        pairOf s l j = pairOf s y.2.2 j' ∧ runOf s l j = runOf s y.2.2 j' ∧ l.sid = y.2.2.sid
      else (∀ c, runOf s l j = some (.inl c) → runOf s y.2.2 j' ≠ some (.inl c)) ∧
        (Placed l j ∨ Placed y.2.2 j' → pairOf s l j ≠ pairOf s y.2.2 j' ∨ l.sid ≠ y.2.2.sid) ∧ (y.1 ≠ e → ¬ (y.2.1 = I ∧ y.2.2.party = l.party))
def Watch.Places : (x : Vault G) → x.Reply → Prop
  | .step l r _, _ => ∀ e, l.runBelow = .inl e → (l.n = 1 → μ.Fresh s e (ridOf l.task r) l) ∧
      (l.n = 2 → μ.Knows e { l with ditherSalt := [] } ∧ μ.seconds.lookup e = none ∧ (l.seeds ≠ [] → l.ditherSalt ≠ []))
  | .abort l, y => y.isSome → ∀ e, l.runBelow = .inl e → μ.Knows e l
  | .audit l b, _ => ∃ e, l.runBelow = .inl e ∧ μ.Knows e l ∧ (μ.seconds.lookup e).isSome ∧
      ∀ c ∈ l.audited, c < l.seeds.length ∧ ∃ a ∈ z.1.runs[e]?, b.seeds c = some (a.own.2 c)
  | .sec (.commitHash _ true y) _, _ => ∃ f ∈ μ.firsts, ∃ j, y = f.2.2.sid :: (f.2.2.ends j).map (le 2 ∘ f.2.2.task.number)
  | _, _ => True
def Watch.Names (e : ℕ) (j : Party G) : Prop := ∃ y ∈ μ.firsts, y.1 = e ∧ j ∈ others y.2.2 ∧ ¬ Placed y.2.2 j
def Logged {H O Q β : Type} {R : Q → Type} (a : Run G H O Q R β) (tags : List (Tag G)) (ok : Party G → Prop) (r : Broadcast G)
    (p : Private G) : Prop := ∀ y ∈ a.log.head?, ∀ j ∈ y.1.echo.erase a.party, j ∉ p.spoiled → j ∉ G.corrupt → ok j ∧
  ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if y.1.spread then p.received false else r.list) j
def Watch.Steps : Vault G → Prop
  | .step l r p => l.runBelow.elim (fun e => ∃ a ∈ z.1.runs[e]?, a.wait.isSome ∧ a.party = l.party ∧ a.transcript.task = l.task ∧ l.task.Ok ∧
      l.n = a.transcript.past.length + 1 ∧ (l.n ≤ 2 → ∃ y, a.heard r p = some (.inr y)) ∧
      Logged a z.1.tags (fun j => l.n = 3 → ¬ μ.Names e j ∧
        ∀ e', ∀ b ∈ z.1.runs[e']?, b.party = j → b.transcript.sid = a.transcript.sid → ¬ μ.Names e' a.party) r p ∧
      (l.n = 1 → r.nonces a.party = .inl e ∧ (∀ j i, r.nonces j = .inl i → i < z.1.runs.length) ∧
        ∀ j ∈ l.apart, j ∈ G.corrupt ∨ l.task matches .keygen _ ∨ j ∈ l.task.receivers ∨ a.party ∈ l.task.receivers) ∧
      (l.n = 2 → l.seeds.length = if a.party ∈ l.task.rounders then l.task.candidates else 0) ∧
      (l.task matches .keygen _ → ∀ κ, a.heard r p = some (.inr (.done κ)) → l.n = 23))
    fun e => ∀ a ∈ z.2.runs[e]?, Logged a z.2.tags (fun _ => True) r p
  | .abort l => ∀ e, l.runBelow = .inl e → ∀ a ∈ z.1.runs[e]?, a.party = l.party ∧ a.transcript.task = l.task ∧
      l.seeds.length = if a.party ∈ l.task.rounders then l.task.candidates else 0
  | _ => True
def Watch.note (x : Vault G) (y : x.Reply) : Watch G :=
  let μ' : Watch G := match x, y with
    | .step l r _, _ => l.runBelow.elim (fun e => if l.n = 1 then { μ with
          firsts := (e, ridOf l.task r, l) :: μ.firsts, seen := ((l.task.partyList ++ l.task.receiverList).filterMap (r.nonces · |>.getRight?)).take 256 ++ μ.seen }
        else if l.n = 2 then { μ with seconds := (e, l) :: μ.seconds } else μ) fun _ => μ
    | .sec .seed _, c => { μ with seeded := c :: μ.seeded }
    | .sec .nonce _, y => { μ with seen := integer y :: μ.seen, hit := μ.hit || decide (integer y ∈ μ.seen) }
    | _, _ => μ
  { μ' with misplaced := μ.misplaced || decide (¬ μ.Places z s x y), misstep := μ.misstep || decide (¬ μ.Steps z x) }

abbrev Mc := Prog (Ora ⊕ Cell) (Two Ora.Ans Cell.Ans)
def onOra (p : X β) : Mc β := p.via fun y => .ask (.inl y) .ret
def onCell (p : Sh β) : Mc β := p.via fun y => .ask (.inr y) .ret
variable (k : Kit G)
def low : (y : StepCall G ⊕ SecretCall G) → GameState G × HiddenStore G × Log → Mc (Beneath G y × GameState G × HiddenStore G × Log)
  | .inl x, σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (x.answer σ.1)
  | .inr x, σ => (fun r => (r.1, σ.1, r.2)) <$> onCell (noted k (plain k) x σ.2)
abbrev Mach (G : Setup) := (GameState G × HiddenStore G × Log) × Watch G
def mach (last : α → State G → X Bool) (fin : Bool → Mach G → Prop) : Game (Party G → Bytes) (Vault.Reply (G := G)) α :=
  .on (laws Ora.law Cell.law) ((fun r => (r.1, (.init, r.2), {})) <$> begin k)
    (fun x σ => (fun r => (r.1, r.2, σ.2.note σ.1.1 σ.1.2.1 x r.1)) <$> (x.answer false).serve (low k) σ.1)
    fun a σ => (fun b => decide (fin b σ)) <$> onOra (last a σ.1.1.2)
def mask (l : Link G) (o i j : Party G) (a : PairStreams) : PairStreams := fun u n => if u = .online then a u n else if o ∈ l.task.partners l.party then
  (if (l.streamId i j u false).input.isSome then (a u n).1 else 0, if (l.streamId i j u true).input.isSome then (a u n).2 else 0) else 0
abbrev Tabs (G : Setup) := List (SessionId G × Table G)
def filled (x : Vault G) : (y : StepCall G ⊕ SecretCall G) → GameState G × HiddenStore G × Tabs G → Mc (Beneath G y × GameState G × HiddenStore G × Tabs G)
  | .inl (.reply e r p ..), σ => match x with
    | .step l .. => do
      let I := ridOf l.task r
      let tabs ← if l.n = 1 ∧ σ.2.2.lookup I = none then (fun T => (I, T) :: σ.2.2) <$> sample (unif (Table G)) else pure σ.2.2
      let T := (tabs.lookup I).getD 0; let i := l.party
      let named (j : Party G) := (p.named j).or (if l.n = 1 ∧ j ∈ others l then some (mask l j i j (T i j), mask l j j i (T j i)) else none)
      let d ← if l.n = 2 then l.seeds.mapM fun _ => sample ((unif (Fin 8 → Stream)).map fun v => ditherOf l.task.roundingRow (nth v)) else pure []
      let v ← if l.n = 23 ∧ l.task matches .keygen _ then sample ((unif (Fin 4 → Stream)).map wideOf) else pure 0
      (fun r => (r.1, r.2, σ.2.1, tabs)) <$> onOra ((StepCall.reply e r { p with named := named } (d.getD · 0) v).answer σ.1)
    | _ => pure (.quiet, σ)
  | .inl y, σ => (fun r => (r.1, r.2, σ.2)) <$> onOra (y.answer σ.1)
  | .inr y, σ => (fun r => (r.1, σ.1, r.2, σ.2.2)) <$> onCell (σ.2.1.answer k y)
def half (last : α → State G → X Bool) : Game (Party G → Bytes) (Vault.Reply (G := G)) α :=
  .on (laws Ora.law Cell.law) ((fun r => (r.1, ((.init, r.2, []), {}))) <$> HiddenStore.first k)
    (fun x (σ : (GameState G × HiddenStore G × Tabs G) × Watch G) =>
      (fun r => (r.1, r.2, σ.2.note σ.1.1 σ.1.2.1 x r.1)) <$> (x.answer true).serve (filled k x) σ.1)
    fun a σ => (· && !σ.2.misstep) <$> onOra (last a σ.1.1.2)

def Log.Clash (g : Log) : Prop := ∃ x ∈ g.hashes, ∃ y ∈ g.hashes, x.1 ≠ y.1 ∧ x.2 = y.2
def Each (claim : (G : Setup) → Kit G → (α : Type) → (α → State G → X Bool) → Prop) : Prop := ∀ G k α last, k.Ok → claim G k α last
def Joined : Prop := Each fun G k α last => ∀ B : Above G α, (shut k).chance (((vault false _ α).comp (core last)).run B) ≤
  (mach k last fun b σ => Log.verdict b σ.1.2).chance B
def Placing : Prop := Each fun G k α last => ∀ B : Above G α,
  (mach k last fun b σ => b ∧ ¬ σ.2.misplaced ∧ ¬ σ.2.misstep).chance B ≤ (half k last).chance B
def Stepped : Prop := Each fun G k α last => ∀ B : Above G α,
  (half k last).chance B ≤ (game last).chance (((vault true _ α).comp (relay k α)).run B)
def Kept : Prop := Each fun G k α last => ∀ A : ByteAdversary G α, (mach k last fun _ σ =>
  (σ.1.2.2.bad ∨ (σ.2.misplaced ∨ σ.2.misstep) ∧ σ.1.2.1.cts.Nodup) ∧ ¬ σ.1.2.2.Clash ∧ ¬ σ.2.hit).chance ((wire k α).run A) = 0
def Clash : Prop := Each fun G k α last => ∀ (B : Above G α) (v : Gains) (N n : ℕ), v.Bounds Vault.isOra B → Sends Vault.isOra B N →
  N ≤ n → (mach k last fun _ σ => σ.1.2.2.Clash).chance B ≤ max 0 (v.collide 1 n (1 / 2 ^ 512))
def Hit : Prop := Each fun G k α last => ∀ (B : Above G α) (N : ℕ), Sends Vault.isOra B N →
  (mach k last fun _ σ => σ.2.hit).chance B ≤ (256 * N) ^ 2 / 2 ^ 513
def Counts : Prop := Each fun G k α last => ∀ (A : ByteAdversary G α) (v : Gains) (M : ℕ), v.Bounds ByteMove.isOra A → Sends ByteMove.isOra A M →
  (v.under (2 * ·) (2 ^ 3 * (M + 2))).Bounds Vault.isOra ((wire k α).run A) ∧ Sends Vault.isOra ((wire k α).run A) (2 ^ 13 * (M + 2)) ∧
  (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).Bounds Sec.isOra ((above k last).run A) ∧
  Sends Sec.isOra ((above k last).run A) (2 ^ 30 * (M + 2))
end MoulinMajority.Linking
