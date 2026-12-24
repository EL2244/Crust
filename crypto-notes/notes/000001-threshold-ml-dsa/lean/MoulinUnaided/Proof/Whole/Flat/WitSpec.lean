import MoulinUnaided.Proof.EngineWitness.More
import MoulinUnaided.Proof.Whole.Committees.PlaySpec
import MoulinUnaided.Whole.Parts.OneLine
import MoulinUnaided.Witness.EngineRun
open Common.Hop Moulin.Engine Moulin.Proof.Box MoulinUnaided.Engine.Witness MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.Lines.Wit
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Layout Piece)
open MoulinUnaided.Engine.Witness (common held cast)
open MoulinUnaided.Whole.Pairwise (Kem Label Given Wide)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Host Slot Drawn)
open MoulinUnaided.Whole.DigestLayer (Read Turn Naming)
open MoulinUnaided.Whole.DigestLayer.Lines (Cross wide)
open MoulinUnaided.Whole.Parts.Shapes (Caps)
open MoulinUnaided.Whole.Committees.Wit (Reaches Room Primed Answer Said Flight make body aux nonce mingled)
open MoulinUnaided.Whole.Committees.Play (Honest Pairs)
open MoulinUnaided.Whole.PadLayer (Long vec)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G}

section
variable (l k)
abbrev Hub := Prog (OneWorld.Call k (world l k Wit.idle)) (OneWorld.Call.Reply k (world l k Wit.idle))
variable {l k}
def go (x : Turn (eng G) (Item G) Empty) (e : Given (eng G)) : Hub l k (Said k) := call (OneWorld.Call.act (.go (0, x) e))
def turns (t : Moulin.Engine.Task (eng G)) (f : ℕ → Box.Party G → Hub l k (Said k)) : Hub l k (Box.Party G → Said k) :=
  (fun r j => r.getD ((Engine.Witness.cast t).idxOf j) none) <$>
    (Engine.Witness.cast t).zipIdx.mapM fun x => f x.2 x.1
def stage (t : Moulin.Engine.Task (eng G)) (L : Layout (eng G)) (ns : Box.Party G → Piece) (y : Box.Party G → Said k)
    (m : Flight G) : Hub l k (Box.Party G → Said k) :=
  let b (j : Box.Party G) := if j ∈ G.C then m.body j else body (y j)
  turns t fun c j => go (.reply c ⟨common t L b, fun _ => .inr 0,
    fun i => if i ∈ G.C then m.aux i else aux (y i), 0⟩ ns (held t L b j)) (mingled y (m.given j) j)
variable (l k)
def steers (b : Bytes) (first : Box.Party G → Given (eng G)) (script : List (Flight G)) (last : Given (eng G)) (h : Box.Party G) :
    Hub l k Bool := .ask (.take b) fun o => o.elim (pure false) fun ρ => do
  let t := make ρ
  let y₀ ← turns t fun _ j => go (.start j t 0) (first j)
  let y ← script.foldlM (stage t ((Parts.rules G k.nb).lay t) (Wit.nonce <| y₀ ·)) y₀
  (fun r => r.any (·.1.1.isSome)) <$> go (.gate 0) (mingled y last h)
def Unflagged (z : (OneWorld.linked k (world l k Wit.idle)).σ) : Prop := let p := z.2.2.2.1.1; let all := z.2.2.2.1.2.lines
  z.2.2.2.2.lost = false ∧ ¬ Cross (world l k Wit.idle).B k.A p (all · |>.1) ∧
    ∀ x, ¬ (all x).1.Lost (k.A p) (world l k Wit.idle).B
end

variable (l k) (last : α → State G → X Bool)
abbrev whole := OneWorld.game k (world l k last)
abbrev Spot := (whole l k last).σ × Tab (whole l k last).V
variable {l k last}
def Moves (z : Spot l k last) (x : OneWorld.Call k (world l k last)) (r : x.Reply) (z' : Spot l k last) : Prop :=
  ((r, z'.1), z'.2) ∈ (lazyT (whole l k last).ν (raise ((whole l k last).host x z.1)) z.2).support
abbrev Follows : Spot l k last → Spot l k last → Prop := Relation.ReflTransGen fun z z' => ∃ x r, Moves z x r z'
def Opens (d : Pairwise.OnHosts.Drawn k.N) (b : Bytes) (ρ : ℕ) (z : Spot l k last) : Prop := ∃ i, ∃ z₀ : Spot l k last,
  ((i, z₀.1), z₀.2) ∈ (lazyT (whole l k last).ν (raise ((whole l k last).first ())) fun _ => none).support ∧
  z₀.1.2.1 = d ∧ Moves z₀ (.take b) (some ρ) z

abbrev oracle (y : Moulin.Proof.Box.Ora) : (whole l k last).Z := Sum.inr (Sum.inl (Sum.inl y))
abbrev block (x : Option Piece) : (whole l k last).Z := Sum.inr (Sum.inl (Sum.inr (Sum.inr x)))
def Clean (t : (whole l k last).σ) : Prop := let p := t.2.2.2.2.1.1; let all := t.2.2.2.2.1.2; let B := (world l k last).B
  t.2.2.2.2.2.lost = false ∧ ¬ Cross B k.A p (all.lines · |>.1) ∧ (∀ x, ¬ (all.lines x).1.Lost (k.A p) B)
abbrev lower (t : (whole l k last).σ) := (t.2.2.2.2.1.2.lines 0).2
def inner (t : (whole l k last).σ) : State G := (post _ _ (lower t)).2.2.2.w.1
abbrev ledger (t : (whole l k last).σ) := (lower t).1.1
def Agree (t : (whole l k last).σ) (key : StoredShare) : Prop := let u := t.2.2.1; let v := t.2.2.2.2.2; let no := Sum.inr (wide (n := 0) 0 key.run)
  ∀ a ∈ G.on key.home \ G.C, (u.rings (no, a)).isSome ∧ ∀ b ∈ (G.on key.home \ G.C).erase a,
    v.key (u.key no a b) = v.key (u.key no b a) ∧ ∃ y, v.keys[u.key no a b]? = some (false, y)
def Stores (z : Spot l k last) (key : StoredShare) : Prop :=
  Clean z.1 ∧ key.run ∈ (inner z.1).fair ∧ Many G key ∧
  (∀ j ∈ G.on key.home \ G.C, (j, key) ∈ (inner z.1).stored ∧ (j, key) ∈ (inner z.1).reports) ∧
  Agree z.1 key ∧ ∃ A, z.2 (oracle (.a key.rho)) = some A ∧ ∀ O : (y : Moulin.Proof.Box.Ora) → y.Ans, O (.a key.rho) = A →
    fixed O (brokenAt () (inner z.1)) = PMF.pure false ∧ fixed O (unfitAt () (inner z.1)) = PMF.pure false
def Strung (z : Spot l k last) (key : StoredShare) (x : Piece) : Prop :=
  ∃ n c, (ledger z.1).gates[key.run]? = some (some (key.home, x, n)) ∧ (ledger z.1).totals.lookup c = some x
def Took (z : Spot l k last) (t : Moulin.Engine.Task (eng G)) (x : Piece) : Prop := ∃ c b : CrsLayer.Block,
  z.2 (block none) = some c ∧ z.2 (block (some x)) = some b ∧ ∀ j ∈ (t.old ∪ t.new) \ G.C, ∃ i n,
    (∃ a ∈ (ProtocolView.world _ _ (lower z.1)).runs[i]?, a.party = j ∧ a.dg.1 = t.at n) ∧
    (ledger z.1).rings.lookup i = some ⟨.string x n, b.keys false, b.keys false, c.keys false⟩
def Shows (z : Spot l k last) (x : Turn (eng G) (Item G) Empty) (y : (world l k last).B.Out) (z' : Spot l k last) : Prop :=
  ∃ e b a, Moves z (.act (.go (0, x) e)) (some ((some y, b), a)) z'
def Adds (z : Spot l k last) (x x' : Turn (eng G) (Item G) Empty) (v : List Moulin.Fp) (z' : Spot l k last) : Prop := ∃ z₁, ∃ p p' : Long,
  Shows z x (.inr (.inr ((.quiet, some p), []))) z₁ ∧ Shows z₁ x' (.inr (.inr ((.quiet, some p'), []))) z' ∧ p + p' = PadLayer.vec v

def Made (d : Pairwise.OnHosts.Drawn k.N) (b : Bytes) (ρ : ℕ) (z : Spot l k last) (key : StoredShare) (x : Piece) : Prop :=
  (∃ z₀, Opens d b ρ z₀ ∧ Follows z₀ z) ∧ Stores z key ∧ Strung z key x ∧ key.home = ρ
def Later (claim : ∀ {G : Box.Setup} {α : Type} (_ : Places) {k : Kit G} (_ : α → State G → X Bool), Pairwise.OnHosts.Drawn k.N →
    Bytes → Committee → ℕ → Prop) : Prop :=
  ∀ (G : Box.Setup) (α : Type) l (k : Kit G) (last : α → State G → X Bool) (w : Host k.N → Wide)
    (v : Pairwise.OnHosts.Slot k.N → Pairwise.Block) b r, let d := Drawn.of k.K w v
    Honest k d b r → 0 ∈ lines l → claim l last d b r (k.number (k.index b) (r.shape d.pk))
end MoulinUnaided.Whole.Lines.Wit
