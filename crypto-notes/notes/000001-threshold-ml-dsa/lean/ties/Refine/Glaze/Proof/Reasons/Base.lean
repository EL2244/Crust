import Refine.Glaze.Statement.Reasons
import Refine.Glaze.Proof.Carried.RoundA
/-! # Public values of a pool -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α : Type}

/-- The value of a program that calls oracles alone, on the tables g. -/
def Yields (g : Y.Tables) : Above₅ Y α → α → Prop
  | .ret a, v => a = v
  | .ask (.inl z) k, v => Yields g (k (g z)) v
  | _, _ => False
def SameToss (a b : Toss) : Prop := a.seed = b.seed ∧ a.lambda = b.lambda
def SameLink : Link → Link → Prop
  | .started, .started | .echoed, .echoed | .ready, .ready => True
  | .tossed a, .tossed b => SameToss a b ∧ a.links.length = b.links.length
  | .opened a, .opened b => SameToss a b
  | .committed a _ _ c, .committed b _ _ d => SameToss a b ∧ c = d
  | .settling a c, .settling b d => SameToss a b ∧ c = d
  | _, _ => False
def SameBound (a b : Bound) : Prop := a.content = b.content ∧ a.mu = b.mu ∧ a.sums = b.sums ∧ a.cms = b.cms ∧
  a.picks.map (·.map (·.c)) = b.picks.map (·.map (·.c)) ∧ a.scores = b.scores
def SameBlock : Block → Block → Prop
  | .fresh, .fresh | .used, .used => True
  | .committed _ _ c, .committed _ _ d => c = d
  | .bound _ a, .bound _ b => SameBound a b
  | .proved _ _ a k s, .proved _ _ b k' s' => SameBound a b ∧ k = k' ∧ s = s'
  | _, _ => False
/-- The pool a has the public values of the pool b. -/
structure Shadows (a b : Pool) : Prop where
  named : a.id = b.id ∧ a.set = b.set ∧ a.place = b.place ∧ a.blocks = b.blocks
  own : root a.tree = root b.tree ∧ a.tossCommit = b.tossCommit ∧ a.checkCommit = b.checkCommit
  lines : a.roots = b.roots ∧ a.tossCommits = b.tossCommits ∧ a.checkCommits = b.checkCommits
  link : SameLink a.link b.link
  toss : Option.Rel SameToss a.toss b.toss
  state : a.state.length = b.state.length ∧ ∀ n : ℕ, SameBlock a.state[n]! b.state[n]!
structure Watches (w : Watch Y) (s : Hosted Y) : Prop where
  pools : ∀ i S, HasSigner i S → Option.Rel Shadows (w.pool i S) (s.signers i S).pool
  coins : ∀ id, w.coins id = (s.ideal.coins id).map fun p => (p.set, p.blocks, p.taken)
  caps : w.asked = s.asked ∧ w.answered = s.answered
/-- The claim for one kind of request on a live pool: reason and watched give the reason and the public values of the text. -/
def Sees (P : Request → Prop) : Prop := ∀ (Y : Setup) (K : Calls Y) g pub dealt s t c, Y.Drawn g → Keys dealt → Sim g pub dealt s t c →
  ∀ i S x, P x → HasSigner i S → ∀ p ∈ (s.signers i S).pool, ∀ a, Shadows a p → ∀ (seed : B32) f y σ',
    (s.signers i S).step (programsFor (K.X g 0) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S)
      (x.call (str seed)) = some (y, σ') →
    (∀ e, y = .error e → Yields g (reason K.φ S a i x) e) ∧ ∃ a', Yields g (watched pub.1 S a x y) a' ∧ Option.Rel Shadows a' σ'.pool

end Refine.Glaze.Play
