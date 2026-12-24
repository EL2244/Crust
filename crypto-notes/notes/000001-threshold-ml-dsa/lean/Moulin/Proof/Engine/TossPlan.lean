import Moulin.Proof.Engine.RunCapFours
import Moulin.Proof.Engine.RunInv
import MoulinUnaided.Whole.Commit.IdealToss
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ Q' : Type} {R : Q' → Type}

def Echo.Tossed (e : Echo) : Prop := e = .one ∨ e = .two ∨ e = .three
def Echo.part (e : Echo) (v : Val G) : Val G :=
  match e with | .four => ((0, 0, 1, 0), v.2) | .final => ((0, 0, 1, 0), 0) | _ => (v.1, 0)
def World.bare (w : World G) : World G := { w with tags := w.tags.map fun τ => { τ with coin := none }, fours := [] }
def World.Shows (w : World G) (e : Echo) (d : Digest G) : Prop := (e.pieces d.1 \ G.C).Nonempty ∧
  (∀ j ∈ e.pieces d.1 \ G.C, (w.tag e d j).isSome) ∧ (e = .four → w.NearTagged .one d.rid)
def World.Held (w : World G) (e : Echo) (d : Digest G) : Prop := e ≠ .final ∧ (e.pieces d.1 \ G.C).Nonempty ∧
  ∀ j ∈ e.pieces d.1 \ G.C, (w.tag e d j).isSome
def Tag.Leads (τ : Tag G) : Prop := (honest τ.dg.1.old).head? = some τ.party
def Ignores (k : Got G → β) : Prop := ∀ got v, k { got with coin := v } = k got
def Alike (w w' : World G) : Move F → Prop
  | .reply c r .. => ∀ a ∈ w.runs[c]?, ∀ e k, a.wait = some (e, k) → w.Admits c a e r →
    (e = some .four → ∃ g, w.fours.lookup a.dg.near = some g ∧ w'.fours.lookup a.dg.near = some g) ∧
    (Ignores k ∨ w.coin (e.getD .final) a.dg = w'.coin (e.getD .final) a.dg)
  | .coin e d => w.Shows e d → w.coin e d = w'.coin e d ∧
    (e = .four → ∃ g, w.fours.lookup d.near = some g ∧ w'.fours.lookup d.near = some g)
  | _ => True
def World.aim (w : World G) : Move F → Option (Echo × Digest G)
  | .reply c .. => w.runs[c]?.bind fun a => (a.wait.bind (·.1)).bind fun e =>
    if e = .four ∨ a.party ∈ a.dg.1.old then some (e, a.dg) else none
  | .coin e d => some (e, d)
  | _ => none

instance : Fintype Echo := ⟨{.one, .two, .three, .four, .final}, fun e => by cases e <;> simp⟩
variable (ρ : Rules G) (s : Crs G)
abbrev Lot := Option (Fin ρ.nb) × Echo
abbrev Lots := Lot ρ → Val G
def nonced (e : Echo) (d : Digest G) : Task G × (Party G → Option (ℕ ⊕ ℕ)) × Echo × Unit :=
  (d.1, fun j => if j ∈ d.1.old ∪ d.1.new then d.2.getLast?.map (·.nonces j) else none, e, ())
noncomputable def lotOf (p : Task G × (Party G → Option (ℕ ⊕ ℕ)) × Echo × Unit) : Lot ρ := ((((honest p.1.old).head?.bind p.2.1).bind (·.getLeft?)).bind fun c =>
  if h : c < ρ.nb then some ⟨c, h⟩ else none, p.2.2.1)
noncomputable def lot (e : Echo) (d : Digest G) : Lot ρ := lotOf ρ (nonced e d)
variable {ρ} in
def onto (o : Lot ρ → Option (Val G)) (T : Lots ρ) : Lots ρ := fun k => (o k).getD (T k)
variable {ρ} in
def parts (T : Lots ρ) : Lots ρ := fun k => k.2.part (T k)
def clean (x : Move F) (w : World G) : Mid F (x.Reply × World G) :=
  (fun r => (r.1, r.2.bare)) <$> answer ρ s (real ρ s) x w
def ideal (T : Lots ρ) (x : Move F) (w : World G) : Mid F (x.Reply × World G) :=
  clean ρ s x ((w.aim x).elim w fun y => w.fix y.1 y.2 (T (lot ρ y.1 y.2)))
variable (H : Bytes → Out) (U : Upper F)
def kern (h : (x : Q') → σ → Mid F (R x × σ)) (x : Q') (z : σ × U.σ) : PMF (R x × σ × U.σ) :=
  (lawU H U (h x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
def gain (h : (x : Q') → σ → Mid F (R x × σ)) (pay : α → U.σ → ℝ≥0∞) (p : Common.Prog Q' R α) (w : σ) (u : U.σ) : ℝ≥0∞ :=
  Hop.val (kern H U h) (fun a z => pay a z.2) p (w, u)
structure Book (G : Setup) where (count : ℕ) (set table : Point G → Option (Val G))
def Book.ask (b : Book G) (p : Point G) : Mid F (Val G × Book G) := (b.set p).elim
  ((b.table p).elim ((fun v => (v, { b with table := Function.update b.table p (some v) })) <$> Coin.unif _) fun v => pure (v, b))
  fun v => pure (v, b)
abbrev Server (F : Face G) := (x : Down F) → Book G × World G → Mid F (x.Reply × Book G × World G)
def picks (f : Piece → Point G) : PMF (List (Point G) × Piece) := (Common.unif Piece).map fun x => ([f x], x)
def Thin (f : Piece → Point G) : Prop := ∀ p, ((picks f).map fun z => p ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512)
def anew : Server F
  | .move x, z => (fun r => (r.1, z.1, r.2)) <$> answer ρ s (real ρ s) x z.2
  | .ask p, z => (fun r => (r.1, r.2, z.2)) <$> z.1.ask p
  | .fix e d v, z => pure ((), z.1, z.2.fix e d v)
  | .pick _ _ f, z => if z.1.count < 4 * ρ.nb ∧ Thin f then Coin.unif Piece >>= fun x => (fun y : Val G =>
      (x, ⟨z.1.count + 1, Function.update z.1.set (f x) (some y), z.1.table⟩, z.2)) <$> Coin.unif _
    else (·, z) <$> Coin.unif Piece
def reading (T : Lots ρ) : Server F
  | .move x, z => (fun r => (r.1, z.1, r.2)) <$> ideal ρ s T x z.2
  | .ask p, z => (fun r => (r.1, r.2, z.2)) <$> z.1.ask p
  | .fix .., z => pure ((), z)
  | .pick e d f, z => Coin.unif Piece >>= fun x => ideal (F := F) ρ s T (.coin e d) z.2 >>= fun r => (fun y : Val G =>
      (x, { z.1 with set := r.1.elim z.1.set fun v => Function.update z.1.set (f x) (some (e.mix v y)) }, r.2)) <$> Coin.unif _
def stacked (κ : Reader G) (h : Server F) (x : Act F) (z : Opened G × Book G × World G) : Mid F (x.Reply × Opened G × Book G × World G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer κ x z.1).serve h z.2
def Book.empty : Book G := ⟨0, fun _ => none, fun _ => none⟩
def Early : Prop := ∀ (G : Setup) (F : Face G) (α : Type) H (ρ : Rules G) s (U : Upper F) base coins takes lay
  (pay : α → U.σ → ℝ≥0∞) (A : Common.Prog (Move F) Move.Reply α) u, G.Ok → ρ.Ok → IdealRules H U base coins takes lay →
  (∀ f u c, pay f (coins u c) = pay f u) → base u = [] →
  mean (Common.unif (Lots ρ)) (fun T => gain H U (ideal ρ s (parts T)) pay A .empty u) ≤
    gain H U (answer ρ s (real ρ s)) pay A .empty u
def Late : Prop := ∀ (G : Setup) (F : Face G) (α : Type) κ H (ρ : Rules G) s (U : Upper F) (pay : α → U.σ → ℝ≥0∞)
  (A : Common.Prog (Act F) Act.Reply α) u, G.Ok → ρ.Ok → (∀ f u, pay f u ≤ 1) →
  gain H U (stacked κ (anew ρ s)) pay A ([], .empty, .empty) u ≤ mean (Common.unif (Lots ρ)) (fun T =>
    gain H U (stacked κ (reading ρ s (parts T))) pay A ([], .empty, .empty) u) + 16 * ρ.nb ^ 2 / 2 ^ 512

inductive Shape (old : Prop) : ℕ → Set Echo → PartyProg G β → Prop
  | ret (a n left) : Shape old n left (.ret a)
  | coin {m k n left} : (∀ i, Shape old n left (k i)) → Shape old n left (.coin m k)
  | draw {l k n left} : (∀ z, Shape old n left (k z)) → Shape old n left (.ask (.draw l) k)
  | calm {m : Sent G} {k : Got G → PartyProg G β} {n left} : m.coin = none → Ignores k →
      (m.echo = none ∧ n ≠ 1 ∨ m.echo = some .one ∧ n = 1 ∧ ¬ old ∨ m.echo = some .four ∧ 2 ≤ n) →
      (∀ got, Shape old (n + 1) left (k got)) → Shape old n left (.ask (.send m) k)
  | toss {m : Sent G} {k : Got G → PartyProg G β} {n left e} : old → m.echo = some e → (e = .one ∧ n = 1 ∨ (e = .two ∨ e = .three) ∧ e ∈ left ∧ 2 ≤ n) →
      (∀ got, Shape old (n + 1) (left \ {e}) (k got)) →
      Shape old n left (Coin.unif (Coins G) >>= fun v => .ask (.send { m with coin := some v }) k)
def Shaped (old : Prop) (n : ℕ) (left : Set Echo) (p : PartyProg G β) : Prop :=
  Shape old n left p ∧ Fours p (if .four ∈ left then 1 else 0)
structure Waits (old : Prop) (n : ℕ) (left : Set Echo) (e : Option Echo) (k : Got G → PartyProg G β) : Prop where
  steps : ∀ got, Shaped old (n + 1) left (k got)
  one : e = some .one ↔ n = 1
  late : ∀ e' ∈ e, e' ≠ .final ∧ (e' ≠ .one → 2 ≤ n)
  ignores : ¬ (old ∧ ∃ e' ∈ e, e'.Tossed) → Ignores k
def Task.left (t : Task G) : Set Echo := {e | e = .two ∨ e = .three ∨ e = .four ∧ t.to.isSome}
def recoin (v : Coins G) : Halt G β → Halt G β
  | .inr (m, k) => .inr ({ m with coin := m.coin.map fun _ => v }, k)
  | y => y
structure World.Tidy (w : World G) : Prop where
  ok : ρ.Ok
  sane : w.Sane ρ
  waits : ∀ a ∈ w.runs, ∀ e k, a.wait = some (e, k) → ∃ left ⊆ a.dg.1.left,
    Waits (a.party ∈ a.dg.1.old) a.dg.2.length left e (fun got => (k got).run) ∧ (e = some .four → a.dg.1.to.isSome) ∧
    (∀ τ ∈ w.tags, τ.party = a.party → τ.dg.rid = a.dg.rid → τ.echo ∉ left) ∧
    ∀ e' ∈ e, a.party ∈ e'.senders a.dg.1 → (w.tag e' a.dg a.party).isSome
  late : ∀ a ∈ w.runs, 2 ≤ a.dg.2.length → w.Tests a.party .one a.dg.rid
  length : ∀ τ ∈ w.tags, τ.echo ≠ .final → if τ.echo = .one then τ.dg.2.length = 1 else 2 ≤ τ.dg.2.length
  once : ∀ τ ∈ w.tags, ∀ τ' ∈ w.tags, τ.echo ≠ .final → τ.party = τ'.party → τ.echo = τ'.echo → τ.dg.rid = τ'.dg.rid →
    τ.dg = τ'.dg
end Moulin.Engine
