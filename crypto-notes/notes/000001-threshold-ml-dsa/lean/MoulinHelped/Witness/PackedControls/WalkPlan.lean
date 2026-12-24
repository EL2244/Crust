import MoulinHelped.Proof.Packed.Plan
import MoulinHelped.Witness.Controls.RunShowSplitDith
import MoulinHelped.Witness.Runs.Lock
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member answerC stepC)

structure Copy where
  mem : Member
  sent : ∀ {G : Setup}, Task G → (ℕ → Broadcast G) → Party G → ℕ → Outgoing G (PartyState G)
  stages : ∀ (G : Setup) (t : Task G), Ok t → ∀ (P : Plan) (i : Party G) (d : Transcript G), d.task = t →
    let n := d.past.length; let p := mem P t i
    (n < 18 → Goes t d.reply n → (∃ k, p.after d.gots = .send (sent t d.reply i (n + 1)) k) ∧
      p.sent d.gots = (List.range' 1 (n + 1)).map (sent t d.reply i)) ∧
    (18 ≤ n → Goes t d.reply 17 → p.after d.gots = (if i ∈ t.holders then .done (ended t d.reply) else .fail) ∧
      p.sent d.gots = (List.range' 1 18).map (sent t d.reply i)) ∧
    (¬ Goes t d.reply (min n 17) → p.after d.gots = .fail)
  shape : ∀ {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ), (sent t γ i n).echo = (sentAt t γ i n).echo ∧
    (sent t γ i n).lists = (sentAt t γ i n).lists ∧ (sent t γ i n).spread = (sentAt t γ i n).spread ∧
    (sent t γ i n).step = (sentAt t γ i n).step
  one : ∀ {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (i : Party G), sent t γ i 1 = {}
  entry : ∀ {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (o : PartyState G) (j j' : Party G),
    ((sent t γ i n).body o).entry j = ((sent t γ i n).body o).entry j'
  congr : ∀ {G : Setup} (t : Task G) (γ γ' : ℕ → Broadcast G) (i : Party G) (n : ℕ), (∀ e < n, γ e = γ' e) → sent t γ i n = sent t γ' i n
  causal : ∀ (G : Setup) (t : Task G), Ok t → ∀ γ i n (o o' : PartyState G), Goes t γ (n - 1) → o.streams = o'.streams →
    (3 ≤ n → o.dither = o'.dither) → (∀ b x, x < place t b n → o.received b i x = o'.received b i x) →
    (sent t γ i n).body o = (sent t γ i n).body o'

section Build
variable {G : Setup} (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)
  (bump : ℕ → Party G → Bool → Vals)
abbrev Says (G : Setup) := (ℕ → Broadcast G) → (Party G → PartyState G) → ℕ → Party G → Message G
abbrev Gives (G : Setup) := RoundLog G → ℕ → (Party G → Message G) → Bool → Party G → Vals
variable (S : Says G) (Gv : Gives G)
def pastS (γ : ℕ → Broadcast G) (o : Party G → PartyState G) : RoundLog G := { rounds := [1, 2, 3].map fun n => (S γ o n, { broadcast := γ n }) }
def dueS (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (n : ℕ) (b : Bool) (j : Party G) : Vals :=
  Gv (pastS S γ o) n (S γ o n) b j
def replyS (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (n : ℕ) : Broadcast G :=
  let sums : Vals := ∑ j ∈ t.parties, (S γ o n j).sum
  let lists : Party G → Vals := fun j => (S γ o n j).entry j
  let clear : Vals := if n = 11 then (pastS S γ o).clear t (S γ o 11) else (r n).word
  { r n with sum := sums, list := lists, word := clear }
def own₀C (j : Party G) : PartyState G := ⟨fun i => if i ∈ G.corrupt ∨ j ∈ G.corrupt then K j i else (T j i, T i j), 0, δ j⟩
def fillS (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (n : ℕ) (j : Party G) : PartyState G :=
  { o j with received := t.receives (n - 1) (o j).received fun b i => if i = j then dueS S Gv γ o n b j + bump n j b else 0 }
def buildS : ℕ → (ℕ → Broadcast G) × (Party G → PartyState G)
  | 0 => (r, own₀C T K δ)
  | n + 1 => let γ := Function.update (buildS n).1 (n + 1) (replyS t r S (buildS n).1 (buildS n).2 (n + 1))
      (γ, fillS t bump S Gv γ (buildS n).2 (n + 1))
variable (C : Copy)
def saidC : Says G := fun γ o n j => if j ∈ t.parties then (C.sent t γ j n).body (o j) else {}
def γC : ℕ → Broadcast G := (buildS t r T K δ bump (saidC t C) Gv 18).1
def oC : Party G → PartyState G := (buildS t r T K δ bump (saidC t C) Gv 18).2
def GvAlike (Gv : Gives G) : Prop :=
  ∀ (h h' : RoundLog G) n b, 2 ≤ n → (∀ m < 3, m + 1 < n → h.rounds[m]? = h'.rounds[m]?) → Gv h n b = Gv h' n b
def textGives : Gives G := fun h n b => h.gives t n b
def saidH (hb : ℕ → Party G → Message G) : Says G := fun γ o n j => if j ∈ (t.parties \ G.corrupt) then hb n j else saidC t C γ o n j
end Build

section Hub
variable {G : Setup} (C : Copy) (t : Task G) (r : ℕ → Broadcast G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)
  (bump : ℕ → Party G → Bool → Vals) (Gv : Gives G)
def hon (t : Task G) : List (Party G) := (t.parties \ G.corrupt).sort (· ≤ ·)
def bodyOf : Response G → Message G | .sent b => b | _ => {}
def hubBuild (hb : ℕ → Party G → Message G) (n : ℕ) : (ℕ → Broadcast G) × (Party G → PartyState G) :=
  buildS t r 0 K δ bump (saidH t C hb) Gv n
def hubAt (hb : ℕ → Party G → Message G) (n : ℕ) : Broadcast G × (Party G → Private G) :=
  ((hubBuild C t r K δ bump Gv hb n).1 n, fun j => ⟨fun i => if n = 1 ∧ i ∈ G.corrupt then some (K j i) else none,
    fun b i => if n ≠ 1 ∧ i = j then dueS (saidH t C hb) Gv (hubBuild C t r K δ bump Gv hb n).1
      (hubBuild C t r K δ bump Gv hb (n - 1)).2 n b j + bump n j b else 0, ∅⟩)
def repliesTo {α : Type} (rp : Broadcast G × (Party G → Private G)) (k : (Party G → Message G) → Prog (Move G) Move.Reply α) :
    ℕ → List (Party G) → (Party G → Message G) → Prog (Move G) Move.Reply α
  | _, [], b => k b
  | c, j :: l, b => .ask (.reply c rp.1 (rp.2 j)) fun y => repliesTo rp k (c + 1) l (Function.update b j (bodyOf y))
def starts {α : Type} (k : Prog (Move G) Move.Reply α) : List (Party G) → Prog (Move G) Move.Reply α
  | [] => k
  | j :: l => .ask (.start j t) fun _ => starts k l
def rounds {α : Type} (k : (ℕ → Party G → Message G) → Prog (Move G) Move.Reply α) :
    ℕ → ℕ → (ℕ → Party G → Message G) → Prog (Move G) Move.Reply α
  | 0, _, hb => k hb
  | m + 1, n, hb => repliesTo (hubAt C t r K δ bump Gv hb n)
      (fun b => rounds k m (n + 1) (Function.update hb (n + 1) b)) 0 (hon t) fun _ => {}
def hubC {α : Type} (k : (ℕ → Party G → Message G) → Prog (Move G) Move.Reply α) : Prog (Move G) Move.Reply α :=
  starts t (rounds C t r K δ bump Gv k 17 1 fun _ _ => {}) (hon t)
end Hub

section Runs
variable {G : Setup} (C : Copy) (ρ : Task G → Plan) (t : Task G) (T : Table G) (γ : ℕ → Broadcast G)
  (p : ℕ → Party G → Private G) (v : Party G → ℕ → Pair)
def gotsTo (n : ℕ) : List (Got G) := (List.range' 1 n).map fun e => (γ e, (γ e).list)
def dithC (v : Party G → ℕ → Pair) (n : ℕ) (j : Party G) (a : PrepRun G) : ℕ → Pair :=
  if n = 1 ∧ j ∈ t.rounders ∧ t.attempts ≠ 0 then v j else a.own.2
def runC : ℕ → Party G → PrepRun G
  | 0, j => match C.mem (ρ t) t j with
    | .send _ k => fresh t j k
    | _ => fresh t j fun _ _ => .fail
  | n + 1, j => let a := Witness.heard (runC n j) (γ (n + 1)) (p (n + 1) j) (dithC t v n j (runC n j))
      match (C.mem (ρ t) t j).after (gotsTo γ (n + 1)) with
      | .send m k => { a with wait := some k, log := (m, m.body (ownT T a)) :: a.log }
      | .done κ => { a with result := some κ }
      | _ => a
def ridC : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some ((γ 1).nonces j) else none, (γ 1).sid)
structure WorldAt (n : ℕ) (w : World G) : Prop where
  runs : w.runs = (hon t).map (runC C ρ t T γ p v n)
  tables : 1 ≤ n → w.tables.lookup (ridC t γ) = some T
  passed : w.committed = []
  tags : ∀ i ∈ hon t, ∀ m ≤ n, ∀ s k, (C.mem (ρ t) t i).after (gotsTo γ m) = .send s k → i ∈ s.echo →
    (i, (⟨t, ((List.range' 1 m).map γ).reverse⟩ : Transcript G), (s.body (ownT T (runC C ρ t T γ p v m i))).entry) ∈ w.tags
  tables1 : 1 ≤ n → w.tables = [(ridC t γ, T)]
end Runs

def histC {G : Setup} (C : Copy) (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams)
    (δ : Party G → ℕ → Pair) (bump : ℕ → Party G → Bool → Vals) (Gv : Gives G) (n : ℕ) (j : Party G) : Message G :=
  saidC t C (γC t r T K δ bump Gv C) (oC t r T K δ bump Gv C) n j
def histK {G : Setup} (C : Copy) (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams)
    (δ : Party G → ℕ → Pair) (bump : ℕ → Party G → Bool → Vals) (Gv : Gives G) (e : ℕ) (j : Party G) : Message G :=
  if j ∈ t.parties \ G.corrupt ∧ 1 ≤ e ∧ e ≤ 18 then histC C t r T K δ bump Gv e j else {}
def pC {G : Setup} (C : Copy) (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams)
    (δ : Party G → ℕ → Pair) (bump : ℕ → Party G → Bool → Vals) (Gv : Gives G) (n : ℕ) (j : Party G) : Private G :=
  ⟨fun i => if n = 1 ∧ i ∈ G.corrupt then some (K j i) else none,
    fun b i => if n ≠ 1 ∧ i = j then dueS (saidC t C) Gv (buildS t r T K δ bump (saidC t C) Gv n).1
      (buildS t r T K δ bump (saidC t C) Gv (n - 1)).2 n b j + bump n j b else 0, ∅⟩
def Names {G : Setup} (t : Task G) (r : ℕ → Broadcast G) : Prop :=
  ∀ j, (r 1).nonces j = if j ∈ hon t then .inl ((hon t).idxOf j) else .inr 0
def Quiet {G : Setup} (r : ℕ → Broadcast G) : Prop := r 0 = r 1 ∧ (r 1).sum = 0 ∧ (r 1).list = 0
def Walk17 : Prop := ∀ (C : Copy) (G : Setup) (t : Task G) (ρ : Task G → Plan) (U : Above G) (μ : Mode G (Laws U))
  (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair) (bump : ℕ → Party G → Bool → Vals)
  (Gv : Gives G) (δh : Party G → ℕ → Pair) {α : Type} (k : (ℕ → Party G → Message G) → Prog (Move G) Move.Reply α) (s : U.σ),
  G.Ok → Ok t → hon t ≠ [] → (hon t).length ≤ G.maxRuns → 0 < t.cap.2 → Names t r → Quiet r → GvAlike Gv → (∀ j ∈ G.corrupt, δh j = δ j) →
  (∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) →
  (∀ w, w.tables = [] → μ.table w = pure T) →
  (∀ w a, a.party ∈ t.rounders → ¬ Ablation.Game.DrewSeat a.party w → μ.dither w a = pure (δ a.party)) →
  (∀ j s', (μ.takes t j).run s' = PMF.pure (true, s')) →
  Goes t (γC t r T K δ bump Gv C) 17 →
  ∃ w, WorldAt C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 w ∧
    lawWith (stepC C.mem true ρ μ) (hubC C t r K δh bump Gv k) (World.empty, s) =
      lawWith (stepC C.mem true ρ μ) (k (histK C t r T K δ bump Gv)) (w, s)

end MoulinHelped.Packed.Ablation.Walk
