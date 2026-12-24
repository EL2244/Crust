import MoulinHelped.Counted.Proof.Coordinator.EndRep
import MoulinHelped.Counted.Proof.Coordinator.JudgeWiden
import MoulinHelped.Counted.Proof.Coordinator.StageLayer
import MoulinHelped.Counted.Proof.Programs.GameRel
open Common Cost MoulinMajority MoulinHelped.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Cheaters.Ending (begun)
open MoulinHelped.OnBytes (Log)
variable {G : Setup} (β j : ℕ)

abbrev dig : _root_.Cost.Rep Bytes := sized 520
abbrev flag : _root_.Cost.Rep Bool := sized 2
abbrev left : _root_.Cost.Rep ℕ := sized 257
abbrev short : _root_.Cost.Rep Bytes := sized (β - 2 ^ 10)
abbrev failures (ρ : ℕ) : _root_.Cost.Rep (List (List (Party G) × Finding G)) := many (_root_.Cost.both (seatsOn ρ 128) (found ρ)) j
def life : _root_.Cost.Rep (Life G) := fun c w => _root_.Cost.both record (_root_.Cost.both (upto 32) (_root_.Cost.both (sized β) (_root_.Cost.both (sized β) (_root_.Cost.both (failures j c.a.key.committee) (many dig j)))))
  (c.a.key, c.K, c.a.committee, c.a.name, c.failed.reverse, c.rids.reverse) w ∧ (4 ≤ c.K ∧ 4 ∣ c.K) ∧
  (code c.a.committee).size + (code c.a.name).size + 2 ^ 30 ≤ β
abbrev Turn.home (b : Turn G) : ℕ := b.c.a.key.committee
def keptBy (ρ : ℕ) (W : List (Party G)) : _root_.Cost.Rep (Finset ℕ) := fun T w => w = code T ∧ #T = G.threshold ρ ∧ T ⊆ W.toFinset.image G.point
def turn : _root_.Cost.Rep (Turn G) := fun b => _root_.Cost.both (life β j) (_root_.Cost.both (_root_.Cost.both left (keptBy b.home (b.i :: b.W))) (_root_.Cost.both (planner b.home)
  (_root_.Cost.both (widened b.home (b.i :: b.W)) (picked b.home b.p)))) (b.c, (b.n, b.T), b.p, b.widened, b.i :: b.W)
def result : _root_.Cost.Rep (Out G) := fun o => _root_.Cost.both record (_root_.Cost.both (planner o.1.committee) (_root_.Cost.both (failures j o.1.committee) (many dig j)))
  (o.1, o.2.1, o.2.2.1.reverse, o.2.2.2.reverse)
variable (b : Turn G)
def along (t : Task G) : _root_.Cost.Rep (Link G) := fun l w => hlOn β t l w ∧ l.party = b.i ∧ b.i ∈ seats t
abbrev follows : _root_.Cost.Rep (Link G) := along β b b.task
abbrev trails : _root_.Cost.Rep (Link G) := along β b b.task.afterCommit
class Homed (t : Task G) : Prop where (home : t.committee = b.home) (old : t.parties ⊆ b.task.parties) (new : t.receivers = ∅)
instance : Homed b b.task := ⟨rfl, subset_rfl, rfl⟩
theorem after_facts (S : Finset (Party G)) (key : KeyInfo) : ∀ K, let t : Task G := .batch S key K
    t.afterCommit.committee = t.committee ∧ t.afterCommit.parties ⊆ t.parties ∧ t.afterCommit.receivers = ∅ ∧ t.afterCommit.slots = 0
  | ⟨_, 0, _, _⟩ => ⟨rfl, subset_rfl, rfl, rfl⟩
  | ⟨K, n + 1, w, T⟩ => ⟨rfl, holders_sub (.batch S key ⟨K, n + 1, w, T⟩), rfl, rfl⟩
instance : Homed b b.task.afterCommit := let h := after_facts _ _ b.size; ⟨h.1, h.2.1, h.2.2.1⟩
def After.task : After G → Task G | .early .. | .ending _ => b.task | _ => b.task.afterCommit
instance {o : After G} : Homed b (o.task b) := by cases o <;> unfold After.task <;> infer_instance
abbrev spots : _root_.Cost.Rep (At G) := table fun n w => cnt n w.snd
def heardAt (t : Task G) : _root_.Cost.Rep (Heard G) := fun y w => table (_root_.Cost.both (sized (2 ^ 38)) cnt) y w ∧ ∀ i ∉ t.partyList, (y i).1 = none
def seen (t : Task G) : _root_.Cost.Rep (ByteBlame.View G) := fun v w => view v w ∧ ∀ i ∉ seats t, v.own i = []
def hand : _root_.Cost.Rep (Hand G) := fun x w => match x with
  | .start d => w.fst = num 0 ∧ short β d w.snd | .reply c v => w.fst = num 1 ∧ _root_.Cost.both spots view (c, v) w.snd
  | .stop c => w.fst = num 2 ∧ spots c w.snd | .wave c d => w.fst = num 3 ∧ _root_.Cost.both spots (short β) (c, d) w.snd

def Light : Ask → Prop | .matrix _ | .spend .. | .offsets .. => True | _ => False
def hubKind (G : Setup) : Kind G OutputShares Ask Ask.Ans (Option ReadyBatch) Answer := { lateKind β G with ok := Light, P := fun _ _ => True }
def flowing {O Q γ A : Type} {R : Q → Type} (t : Task G) (K : Kind G O Q R γ A) (n q : ℕ) : _root_.Cost.Rep (PartySteps G O Q R γ) := fun p w =>
  (∃ past, going β K ⟨t, past⟩ b.i n p w) ∧ Within p q
abbrev earlyFlow (l : Link G) : _root_.Cost.Rep (PreCommit G (PrepResult G)) := flowing β b b.task (earlyKind G) 3 (30 - l.n)
abbrev Waving (G : Setup) := Link G × At G × ℕ × ReadyBatch × Bool
def waving : _root_.Cost.Rep (Waving G) := fun x w => _root_.Cost.both (trails β b) (_root_.Cost.both spots (_root_.Cost.both left (_root_.Cost.both pool flag))) x w ∧ 0 < x.1.n ∧ x.1.n ≤ 64
def post : _root_.Cost.Rep (Post G) := fun o w => match o with
  | .loading => w.fst = num 0 | .wave l c n p s k => w.fst = num (if k then 2 else 1) ∧ waving β b (l, c, n, p, s) w.snd
def Post.cap : Post G → ℕ | .loading => 64 | _ => 128
def Post.Fits (o : Post G) (l : Link G) : Prop := 0 < l.n ∧ l.n ≤ o.cap
abbrev lateFlow (o : Post G) (l : Link G) (n : ℕ) : _root_.Cost.Rep (PostCommit G (Option ReadyBatch)) := flowing β b b.task.afterCommit (hubKind β G) n (o.cap - l.n)
def ended (o : Post G) : _root_.Cost.Rep (Ended G) :=
  _root_.Cost.either (found b.home) fun y w => _root_.Cost.both (maybe (maybe pool)) (_root_.Cost.both (trails β b) spots) y w ∧ o.Fits y.2.1

abbrev Summing (G : Setup) := Turn G × Bytes × Post G × PostCommit G (Option ReadyBatch) × Link G × At G
def summing : _root_.Cost.Rep (Summing G) := fun x w => _root_.Cost.both (turn β j) (_root_.Cost.both dig (_root_.Cost.both (post β x.1) (_root_.Cost.both (lateFlow β x.1 x.2.2.1 x.2.2.2.2.1 3)
  (_root_.Cost.both (trails β x.1) spots)))) x w ∧ x.2.2.1.Fits x.2.2.2.2.1
def entry : _root_.Cost.Rep (Entry G) := fun e w => match e with
  | .shut b y s r => w.fst = num 0 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both (maybe (found b.home)) (_root_.Cost.both flag (many dig 1))) (b, y, s, r) w.snd
  | .early b d p l h v r c => w.fst = num 1 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both (short β) (_root_.Cost.both (earlyFlow β b l) (_root_.Cost.both (follows β b) (_root_.Cost.both (begun β b.task)
      (_root_.Cost.both (seen b.task) (_root_.Cost.both (common β) spots)))))) (b, d, p, l, h, v, r, c) w.snd ∧
      l.n = h.length ∧ l.n ≤ 30 ∧ v = lastView h ∧ (l.n = 0 → ∃ s k, p = .send s k)
  | .ending b l h c => w.fst = num 2 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both (follows β b) (_root_.Cost.both (begun β b.task) spots)) (b, l, h, c) w.snd
  | .late b rid o p l v x new c due => w.fst = num 3 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both dig (_root_.Cost.both (post β b) (_root_.Cost.both (lateFlow β b o l 3) (_root_.Cost.both (trails β b)
      (_root_.Cost.both (seen b.task) (_root_.Cost.both (hand β) (_root_.Cost.both flag (_root_.Cost.both spots (maybe vals))))))))) (b, rid, o, p, l, v, x, new, c, due) w.snd ∧ o.Fits l
  | .life c n p => w.fst = num 4 ∧ _root_.Cost.both (life β j) (_root_.Cost.both left (planner c.a.key.committee)) (c, n, p) w.snd
  | .done o => w.fst = num 5 ∧ result j o w.snd
  | .waves b rid l c n p s => w.fst = num 6 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both dig (waving β b)) (b, rid, l, c, n, p, s) w.snd
  | .asks b rid l c n p s => w.fst = num 7 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both dig (waving β b)) (b, rid, l, c, n, p, s) w.snd
  | .sums b rid o s k l c => w.fst = num 8 ∧ summing β j (b, rid, o, .send s k, l, c) w.snd
def after (l : Link G) : _root_.Cost.Rep (After G) := fun o w => match o with
  | .early d s k h r c => w.fst = num 0 ∧ _root_.Cost.both (short β) (_root_.Cost.both (earlyFlow β b l) (_root_.Cost.both (begun β b.task) (_root_.Cost.both (common β) spots)))
      (d, .send s k, h, r, c) w.snd ∧ l.n = h.length
  | .ending h => w.fst = num 1 ∧ begun β b.task h w.snd
  | .flight rid o s k new c due => w.fst = num 2 ∧ _root_.Cost.both dig (_root_.Cost.both (post β b) (_root_.Cost.both (sent b.task.afterCommit 0) (_root_.Cost.both (lateFlow β b o l 3)
      (_root_.Cost.both flag (_root_.Cost.both spots (maybe vals)))))) (rid, o, s, .send s k, new, c, due) w.snd ∧ o.Fits l
  | .last rid o y c => w.fst = num 3 ∧ _root_.Cost.both dig (_root_.Cost.both (post β b) (_root_.Cost.both (maybe (maybe pool)) spots)) (rid, o, y, c) w.snd ∧ o.Fits l
def stage : _root_.Cost.Rep (Stage G) := fun s w => match s with
  | .first n => w.fst = num 0 ∧ left n w.snd
  | .pick c n p => w.fst = num 1 ∧ _root_.Cost.both (life β j) (_root_.Cost.both left (planner c.a.key.committee)) (c, n, p) w.snd
  | .gathered b l v opens y o => w.fst = num 2 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both (along β b (o.task b)) (_root_.Cost.both (seen b.task) (_root_.Cost.both flag
      (_root_.Cost.both (heardAt (o.task b)) (after β b l))))) (b, l, v, opens, y, o) w.snd
  | .wave b rid l c n p s => w.fst = num 3 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both dig (waving β b)) (b, rid, l, c, n, p, s) w.snd
  | .asks b rid l c n p s => w.fst = num 4 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both dig (waving β b)) (b, rid, l, c, n, p, s) w.snd
  | .done o => w.fst = num 5 ∧ result j o w.snd
  | .sums b rid o s k l c => w.fst = num 6 ∧ summing β j (b, rid, o, .send s k, l, c) w.snd
def next : _root_.Cost.Rep (Next G) := fun x w => match x with
  | .stop s => w.fst = num 0 ∧ stage β j s w.snd
  | .gather b l v opens x o => w.fst = num 1 ∧ _root_.Cost.both (turn β j) (_root_.Cost.both (along β b (o.task b)) (_root_.Cost.both (seen b.task) (_root_.Cost.both flag
      (_root_.Cost.both (hand β) (after β b l))))) (b, l, v, opens, x, o) w.snd

def listing : _root_.Cost.Rep Vals := fun x w => ∃ s : List Twin, x = (s.getD · 0) ∧ w = code s
def act (z : ℕ → Search G) (m : ℕ) : _root_.Cost.Rep (ByteBlame.CorruptReply G) := fun a w => ∃ i, a.search = z i ∧
  _root_.Cost.both (table (withDefault [] (sized m))) (_root_.Cost.both asSet (_root_.Cost.both record (_root_.Cost.both (sized m) (_root_.Cost.both (sized m) (_root_.Cost.both (sized m) (_root_.Cost.both (sized m)
    (_root_.Cost.both flag (_root_.Cost.both (sized m) (_root_.Cost.both (sized m) (_root_.Cost.both flag listing)))))))))) (a.said, a.mute, a.key, a.committee, a.name, a.attempts, a.request,
      a.signed, i, a.signers.sort (· ≤ ·), a.fast, a.sum) w ∧
  (code a.committee).size + (code a.name).size ≤ m
def mine (n : ℕ) : _root_.Cost.Rep (ByteBlame.CoordRuns G) := fun m => _root_.Cost.both (many cnt n) (_root_.Cost.both asSet asSet) (m.1.reverse, m.1, m.2)
def log (k : Kit G) (n : ℕ) : _root_.Cost.Rep (Log G) := fun s w => ∃ stamp : Party G → ℕ,
  _root_.Cost.both (upto n) (_root_.Cost.both (table (maybe seat)) (_root_.Cost.both (table cnt) asSet)) (s.parties.length, fun c : ℕ => s.parties[c]?, stamp, s.cut) w ∧
  (∀ h, stamp h ≤ s.parties.length) ∧ ∀ c, c ∈ s.dead ↔ ∃ i ∈ s.parties[c]?, c < stamp (k.host i)
def now (k : Kit G) : _root_.Cost.Rep (Now G) := _root_.Cost.both (stage β j) (_root_.Cost.both (mine (128 * j)) (log k (128 * j)))

variable {β j b} {j' : ℕ} {w : Val}
theorem life.mono {c : Life G} (h : life β j c w) (e : j ≤ j') : life β j' c w :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1.le (h.1.2.2.2.2.1.1.trans e), h.1.2.2.2.2.2.le (h.1.2.2.2.2.2.1.trans e)⟩, h.2⟩
theorem turn.mono (h : turn β j b w) (e : j ≤ j') : turn β j' b w := ⟨life.mono h.1 e, h.2⟩
theorem result.mono {o : Out G} (h : result j o w) (e : j ≤ j') : result j' o w :=
  ⟨h.1, h.2.1, h.2.2.1.le (h.2.2.1.1.trans e), h.2.2.2.le (h.2.2.2.1.trans e)⟩
theorem stage.mono {s : Stage G} (h : stage β j s w) (e : j ≤ j') : stage β j' s w := by
  cases s
  exacts [h, ⟨h.1, life.mono h.2.1 e, h.2.2⟩, ⟨h.1, turn.mono h.2.1 e, h.2.2⟩, ⟨h.1, turn.mono h.2.1 e, h.2.2⟩,
    ⟨h.1, turn.mono h.2.1 e, h.2.2⟩, ⟨h.1, result.mono h.2 e⟩, ⟨h.1, ⟨turn.mono h.2.1.1 e, h.2.1.2⟩, h.2.2⟩]
end MoulinHelped.Counted.Cheaters.Coordinator
