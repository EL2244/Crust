import Gyre.Async.Proof.Fallback.Run
import Gyre.Async.Proof.Fallback.Veil
import Gyre.Async.Proof.Keygen.Twin
import Gyre.Async.Proof.Keys.CircGood
import Gyre.Async.Proof.Model.WholeM
import Gyre.Async.Statement.Game.Simulator
open Gyre.Async.Circuit Gyre.Async.Fallback Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem _root_.Gyre.Async.Game.Setup.Ok.dims {p : Game.Setup L} (h : p.Ok) : p.Dims := fun r => by
  rcases degree_cases r with e | e <;> rw [e]
  exacts [h.2.2.2.2.1, h.2.2.2.2.2]
structure Env (L : Type) [Field L] [Algebra Fq L] where (p : Game.Setup L) (u : Public) (dims : p.Dims)
structure Env.Fit (E : Env L) : Prop where
  ok : E.p.Ok
  binds : ∀ r r' : V L, r * r = r → r' * r' = r' → E.u.1.part 0 256 r = E.u.1.part 0 256 r' → r = r'
structure Idx (L : Type) where
  (S : Finset (Place (V L))) (F : Finset Bytes) (M : Finset (MulCall (V L))) (R : Finset (SaltName (V L)))
  (P : Finset (PadName L)) (T : Finset (ℕ × ℕ)) (K : Finset ℕ) (C : Finset ℕ) (H : Bytes → Common.Out)
abbrev Raw := Vec 5 (Fin 9) × Vec 6 (Fin 9) × Omega
def Raw.blank (x : Raw) : Blank := ⟨fun i => ((((x.1 i).val : ℤ) + -4 : ℤ) : Fq), fun i => ((((x.2.1 i).val : ℤ) + -4 : ℤ) : Fq), x.2.2⟩
abbrev Tabs (I : Idx L) := (I.S → V L) × (I.S → V L) × (I.F → Common.Out) × (I.M → V L) × (I.R → Fin (2 ^ 256)) × (I.P → V L)
abbrev Tapes (I : Idx L) := (I.T → Fin 137077 → Fq) × (I.K → Raw) × (I.C → Vec 14 Bool)
abbrev Ω (I : Idx L) := Tabs I × Tapes I
variable {I : Idx L}
def Ω.raw (ω : Ω I) : Place (V L) → V L := table I.S ω.1.1
def Ω.raw' (ω : Ω I) : Place (V L) → V L := table I.S ω.1.2.1
def Ω.τ (ω : Ω I) : Place (V L) → V L := inField sidOf ω.raw
def Ω.τ' (ω : Ω I) : Place (V L) → V L := inField sidOf ω.raw'
def Ω.H (_ : Ω I) : Bytes → Common.Out := I.H
def Ω.υ (ω : Ω I) : MulCall (V L) → V L := inField (·.s) (table I.M ω.1.2.2.2.1)
def Ω.ς (ω : Ω I) : SaltName (V L) → ℕ := bytes I.R ω.1.2.2.2.2.1
def Ω.π (ω : Ω I) : PadName L → V L := table I.P ω.1.2.2.2.2.2
def Ω.t (ω : Ω I) (κ i u : ℕ) : Fq := nth (table I.T ω.2.1 (κ, i)) u
def Ω.β (ω : Ω I) (κ : ℕ) : Blank := (table I.K ω.2.2.1 κ).blank
def Ω.ρ (ω : Ω I) (k : ℕ) : Vec 14 Bool := if h : k ∈ I.C then ω.2.2.2 ⟨k, h⟩ else fun _ => false
instance [Fintype L] : Fintype (Tabs I) :=
  have : Fintype (I.S → V L) := inferInstance
  have : Fintype (I.F → Common.Out) := inferInstance
  have : Fintype (I.M → V L) := inferInstance
  have : Fintype (I.R → Fin (2 ^ 256)) := inferInstance
  have : Fintype (I.P → V L) := inferInstance
  instFintypeProd _ _
instance : Fintype (Tapes I) :=
  have : Fintype (I.T → Fin 137077 → Fq) := inferInstance
  have : Fintype (I.K → Raw) := inferInstance
  have : Fintype (I.C → Vec 14 Bool) := inferInstance
  instFintypeProd _ _
instance : Nonempty (Ω I) := ⟨((0, 0, 0, 0, 0, 0), 0, fun _ => (0, 0, 0), fun _ _ => false)⟩
def mass [Fintype L] (I : Idx L) (X : Ω I → Prop) : ENNReal := mean (unif (Ω I)) fun ω => ind (X ω)

variable (E : Env L) (ω : Ω I)
structure ISt where (order : List ℕ) (count : ℕ) (attempts : ℕ → ℕ → Attempt × ℕ) (msgs : ℕ → List Bytes)
def keyOf (κ : ℕ) : Key := (ω.β κ).key E.u
def plain : (x : Ask) → ISt → x.Reply × ISt
  | .hash x, g => (ω.H x, g)
  | .commit κ c l x, g => (fun i => E.u.1.app (bits (ω.ρ g.count)) i +
      if 256 ≤ i.1 then nth (x + l • (ω.β κ).chunk c) (i - 256) else 0, { g with count := g.count + 1 })
  | .omega κ, g => ((ω.β κ).ω, if κ ∈ g.order then g else { g with
      order := g.order ++ [κ], attempts := Function.update g.attempts κ fun _ => (prepare (keyOf E ω κ).A, 0)
      msgs := Function.update g.msgs κ [] })
  | .tee κ, g => (if κ ∈ g.order then (keyOf E ω κ).t else 0, g)
  | .step κ i, g => let r := nextOn ω.H (ω.t κ i) (g.attempts κ i).1 (g.attempts κ i).2
    (r.1, { g with attempts := Function.update g.attempts κ (Function.update (g.attempts κ) i r.2) })
  | .message κ i m, g => if κ ∈ g.order then match (g.attempts κ i).1 with
      | .ret (some rd) => let k := keyOf E ω κ
        let r := nextOn ω.H (ω.t κ i) (finish k.A k.t (ω.β κ).s1 rd (muOf ω.H k m)) (g.attempts κ i).2
        (r.1, { g with attempts := Function.update g.attempts κ (Function.update (g.attempts κ) i r.2)
                       msgs := Function.update g.msgs κ (m :: g.msgs κ) })
      | _ => ([], g)
    else ([], g)

abbrev Foe (L : Type) [Field L] := Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery
abbrev Env.c : Ctx Fq (V L) ℕ := E.p.game E.u ω.H ω.τ ω.υ ω.π
def realH := E.p.reply ω.H ω.τ ω.υ ω.ς ((E.c ω).step .none)
def simH (x : Call₂ (V L)) (g : Rec L × ISt) : x.Reply × Rec L × ISt :=
  let r := evalQ (plain E ω) (blankOf x, g.1) (E.p.answer E.u ω.H ω.τ ω.τ' ω.υ ω.ς ω.π x g.1) g.2
  (r.1.1, r.1.2, r.2)
def realAt (a : Foe L) (n : ℕ) := stage (realH E ω) a .init n
def simAt (a : Foe L) (n : ℕ) := stage (simH E ω) a
  (⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩, ⟨[], 0, fun _ _ => (pure none, 0), fun _ => []⟩) n
def Passes (test : Test) (f : Forgery) (ks : List (Key × List Bytes)) : Prop := test (fun x => pure (ω.H x)) ks f = pure true
def RealWin (a : Foe L) (test : Test) (n : ℕ) : Prop := let g := realAt E ω a n
  ∃ f, g.prog = .ret f ∧ (E.c ω).NoLuck g.st ∧ Passes ω test f (E.p.keysIn E.u (E.c ω) g.st)
def SimWin (a : Foe L) (test : Test) (n : ℕ) : Prop := let g := simAt E ω a n
  ∃ f, g.prog = .ret f ∧ Passes ω test f (g.st.2.order.map fun κ => (keyOf E ω κ, g.st.2.msgs κ))
def Allowed (test : Test) : Prop := test = forged ∨ ∃ D : Forgery → Bool, test = fun _ _ f => pure (D f)
def pairs (σ : State ℕ (V L)) : List (Sd L × ℕ × ℕ) :=
  ((used σ).flatMap fun | (s, .coms, pub) => (E.p.kept s pub).map (s, ·) | _ => []).dedup
def made (a : Foe L) : ℕ → List (Sd L × ℕ × ℕ)
  | 0 => []
  | n + 1 => made a n ++ (pairs E (realAt E ω a (n + 1)).st).filter (· ∉ made a n)

def Usable (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (H : Header ℕ (V L)) : Use → Prop
  | .point v => v ∈ c.layout s H.prev
  | .part st v => H.prev = [] ∧ (∃ k < 11, st = .pre k) ∧ v < 64 * 88901
def Aimed (I : Idx L) : Call₂ (V L) → Prop
  | .old x => ∀ z ∈ x.aim, Place.offset z.1 z.2.1 z.2.2.1 z.2.2.2 ∈ I.S
  | .mul _ => True
  | .salt x _ => x ∈ I.R
def Enough (I : Idx L) (a : Foe L) : Prop := (∀ k < E.p.NC, k ∈ I.C) ∧ ∀ (ω : Ω I) n, let g := realAt E ω a n
  (∀ s i keys H, DealtBy g.st s i keys H → ∀ l ∈ s.positions, ∀ κ u, Usable (E.c ω) s H u → Place.stream s H.b i l κ u ∈ I.S) ∧
  (∀ s, g.st.Joined s → origin s ∈ I.K ∧ ∀ r < 64, (origin s, attemptNo s r) ∈ I.T) ∧
  (∀ q s r v, g.st.SignedBy q (.ack s r v) → ∀ j ≤ s.n', ∀ k < 3, ∀ b, (q, s, j, r, k, b) ∈ I.P) ∧ ∀ x ∈ g.head, Aimed I x
def Covers (I : Idx L) (a : Foe L) : Prop := ∀ τ τ₁ υ υ₁ ς ς₁ π π₁, (∀ x ∈ I.S, τ₁ x = τ x) → (∀ x ∈ I.M, υ₁ x = υ x) →
  (∀ x ∈ I.R, ς₁ x = ς x) → (∀ x ∈ I.P, π₁ x = π x) →
  (∀ x, ς x < 2 ^ 256) → (∀ x, ς₁ x < 2 ^ 256) → ∀ n,
  let c τ υ π := E.p.game E.u I.H τ υ π
  let g τ υ ς π := stage (E.p.reply I.H τ υ ς ((c τ υ π).step .none)) a .init n
  g τ₁ υ₁ ς₁ π₁ = g τ υ ς π ∧ ((c τ₁ υ₁ π₁).NoLuck (g τ υ ς π).st ↔ (c τ υ π).NoLuck (g τ υ ς π).st)

def Hid : Call₂ (V L) → Prop
  | .old (.hash (.stream s b i l κ _)) => E.p.pair s i l ∧ κ = hid ω.τ s b i l
  | .old (.guess s b i l h x) => E.p.Right ω.τ s b i l h x
  | .salt x v => E.p.pair x.1 x.2.2.1 x.2.2.2 ∧ v = ω.ς x
  | _ => False
structure Fine (a : Foe L) (n : ℕ) : Prop where
  luck : (E.c ω).NoLuck (realAt E ω a n).st
  clean : ∀ j < n, ∀ x ∈ (realAt E ω a j).head, ¬ Hid E ω x
def Guess (a : Foe L) (n : ℕ) : Prop := ∃ x ∈ (simAt E ω a n).head, Aimed I x ∧ Hid E ω x

structure Shift (L : Type) extends Fallback.Shift L where (out : Sd L → ℕ → ℕ → V L × V L)
def Env.move (Δ : Shift L) : Both.Move₃ Fq (V L) ℕ :=
  ⟨⟨(E.c ω).layout, E.p.lag, Δ.val, fun s j => decide (E.p.pair s j j), Δ.vec, fun s st j k => ω.ς (s, st, j, k)⟩, Δ.out⟩
def Env.moved (Δ : Shift L) (s : Sd L) (j i : ℕ) (H : Header ℕ (V L)) (v : Val) : V L :=
  (E.c ω).truePt s j i H v + E.p.lag s j • Δ.val s H.b i v
def Env.now (s : Sd L) (D : Stmts ℕ (V L)) : Wire → V L := (E.c ω).wires .none s ⟨[D], [], none, []⟩ ((E.c ω).truePt s 0)
def Env.new (Δ : Shift L) (s : Sd L) (D : Stmts ℕ (V L)) : Wire → V L :=
  (E.c ω).wires .none s ⟨[D], [], none, []⟩ (E.moved ω Δ s 0)
def Env.fresh (s : Sd L) (D : Stmts ℕ (V L)) (r u : ℕ) : Fq :=
  E.p.sc (E.now ω s D (Plan.wireAt (Plan.placeIn 1 ((E.c ω).shape .none s 1 D).eta (r * 137077 + u))) 0)
abbrev Env.own (ω' : Ω I) (circ : Circ Fq (V L) ℕ) := E.p.own E.u ω'.τ ω'.τ' ω'.υ ω'.π circ
def Env.at (ω' : Ω I) (Δ : Shift L) (m : Rec L) (s : Sd L) (D : Stmts ℕ (V L)) (j : ℕ) : Ctx Fq (V L) ℕ :=
  E.own ω' (m.circ E.u (E.own ω' (E.p.circuit E.u ω'.H)) s (E.new ω Δ s D) (E.p.lag s j) false)
def Env.Wants (m : Rec L) (s : Sd L) (pub : Pub ℕ (V L)) (st : Step) : Prop := let c := E.c ω
  s.hd.kind = .sign ∨ st = .rho ∨ st = .pub →
    ∀ u (h : u < (c.stepVals .none s pub st (c.truePt s 0)).length), (c.stepVals .none s pub st (c.truePt s 0))[u] =
      algebraMap Fq _ ((m.opened s (c.circ.nattempts s (c.shapeOn .none s pub)) st).getD u 0)
structure Linked (ω' : Ω I) (σ : State ℕ (V L)) (ms : List (Sd L × ℕ × ℕ)) (Δ : Shift L) : Prop where
  hash : ω'.H = ω.H
  kept : ω'.υ = ω.υ ∧ ω'.ς = ω.ς
  rest : ∀ x, (∀ s b i l u, E.p.pair s i l → x ≠ .stream s b i l (hid ω.τ s b i l) u) → ω'.τ x = ω.τ x
  corrupt : ∀ s b i, ¬ (E.c ω).honest s i → Δ.val s b i = 0
  strm : ∀ s i ks H, DealtBy σ s i ks H → ∀ l ∈ s.members, l ≠ i → E.p.pair s i l → ∀ v ∈ (E.c ω).layout s H.prev,
    let now u := E.p.draw (ω.τ (.stream s H.b i l (hid ω.τ s H.b i l) u)) u
    let new u := E.p.draw (ω'.τ' (.stream s H.b i l 0 u)) u
    new (.point v) = now (.point v) + E.p.lag s l • Δ.val s H.b i v
  head : ∀ s i ks H, DealtBy σ s i ks H → let c := E.c ω
    c.masked s i H.prev H.N H.roots (c.truePt s 0 i H + Δ.val s H.b i) = H.masked ∧
      (∀ e < 2, (c.forms s i H.prev H.N H.roots H.masked e).lin (Δ.val s H.b i) = 0) ∧
      c.score s i H (c.total (c.weighs s i H) s H.prev (Δ.val s H.b i)) = 0
  parts : ∀ s k pub m, σ.Had (.used s (.pre k) 1 pub) → (E.c ω).modeOn .none s pub (.pre k) = .mul →
    E.Wants ω m s pub (.pre k) → ∀ king, ∀ j ∈ groupOf s.f (Ctx.dealersOn .none s pub) king, (E.c ω).honest s j →
    let c := E.c ω; let c' := E.at ω ω' Δ m s pub.deal j; let key := c.trueKey .none s pub.deal
    c'.partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king j (c'.stepVals .none s pub (.pre k) (E.moved ω Δ s j)) key =
      c.partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king j (c.stepVals .none s pub (.pre k) (c.truePt s j)) key
  check : ∀ s k pub m dg, σ.Had (.used s (.pre k) 1 pub) → (E.c ω).modeOn .none s pub (.pre k) = .mul →
    E.Wants ω m s pub (.pre k) → σ.Had (.digestHeld dg) → dg.sid = s → dg.st = .pre k → ∀ j ∈ s.members, (E.c ω).honest s j →
    (∃ pf, σ.Had (.proved s (.pre k) 1 j pf)) → (E.at ω ω' Δ m s pub.deal j).checkOn .none s pub (.pre k) j dg (E.moved ω Δ s j) =
      (E.c ω).checkOn .none s pub (.pre k) j dg ((E.c ω).truePt s j)
  ends : ∀ s k run pub m h pf, σ.Had (.used s (.pre k) run pub) → (E.c ω).modeOn .none s pub (.pre k) = .mul →
    E.Wants ω m s pub (.pre k) → σ.Had (.proofHeld s (.pre k) run h pf) → ∀ j ∈ s.members, (E.c ω).honest s j →
    (E.at ω ω' Δ m s pub.deal j).endsOn .none s pub (.pre k) run h ((E.move ω Δ).proof s (.pre k) h pf) (E.moved ω Δ s j) =
      (E.c ω).endsOn .none s pub (.pre k) run h pf ((E.c ω).truePt s j)
  proof : ∀ s k pub m j pf, σ.Had (.used s (.pre k) 2 pub) → E.Wants ω m s pub (.pre k) → σ.Had (.proved s (.pre k) 2 j pf) →
    (E.at ω ω' Δ m s pub.deal j).proofOn .none s pub (.pre k) j (E.moved ω Δ s j)
      (s.positions.map fun l => E.p.open ω.ς (s, .pre k, j, l)) = (E.move ω Δ).proof s (.pre k) j pf
  king : ∀ s k pub l js, σ.Had (.used s (.pre k) 2 pub) → positionSet s.n js → js.length = 2 * s.f + 1 →
    (∀ j ∈ js, E.p.pair s j j → ∃ pf, σ.Had (.proved s (.pre k) 2 j pf)) →
    ∀ g < Whole.ncols s.f ((E.c ω).stepVals .none s pub (.pre k) 0).length,
      nodes.interp js (fun j => if E.p.pair s j l then Δ.vec s (.pre k) j l g else 0) 0 = 0
  share : ∀ s o j k, s.out = some o → (E.c ω).honest s j →
    Δ.val s 1 j (.share k) = (Δ.out o.sid j k).1 ∧ Δ.val s 1 j (.opn k) = (Δ.out o.sid j k).2
  tape : ∀ s D, s.hd.kind = .sign → σ.Had (.held (.deal s 1 D)) → ∀ r < E.p.sizes.tau s ((E.c ω).shape .none s 1 D),
    ∀ u < 137077, ω'.t (origin s) (attemptNo s r) u = E.fresh ω s D r u
  still : ∀ s j, ¬ (E.c ω).honest' s j ∨ s.hd.kind = .sign ∨ (∃ acks, σ.Had (.held (.fix s acks)) ∧ acks.lookup j = none) →
    Δ.out s j = 0
  give : ∀ s st pub, st = .give ∨ st = .coms → σ.Had (.used s st 1 pub) → let c := E.c ω; let η := c.shapeOn .none s pub
    ∀ j ∈ s.positions', (∀ k < s.chunks', c.newChunk s η pub.vals (E.new ω Δ s pub.deal) k j =
      c.newChunk s η pub.vals (E.now ω s pub.deal) k j + Δ.out s j k) ∧
      binaryOpenings (c.newShare s η pub.vals (E.new ω Δ s pub.deal) j) = true
  out : ∀ s pub, σ.Had (.used s .coms 1 pub) → let c := E.c ω; let η := c.shapeOn .none s pub
    ∀ j ∈ s.positions', ∀ k < s.chunks', (Δ.out s j k).1 = E.p.lagOut s pub j •
      (c.newVal s η pub.vals (E.new ω Δ s pub.deal) k - c.newVal s η pub.vals (E.now ω s pub.deal) k)
  encrypted : ∀ q s r v, σ.SignedBy q (.ack s r v) → ∀ j, s.party' j = some q → ∀ k < s.chunks',
    (E.own ω' (E.p.circuit E.u ω.H)).pad q s j r k = (E.c ω).pad q s j r k - Δ.out s j k
  blank : ∀ s pub, s.hd.kind = .keygen → σ.Had (.used s .coms 1 pub) → ∀ k < 3,
    vec ((ω'.β (origin s)).chunk k) = (E.c ω).newVal s ((E.c ω).shapeOn .none s pub) pub.vals (E.now ω s pub.deal) k
  opening : ∀ n s j k pub, ms[n]? = some (s, j, k) → σ.Had (.used s .coms 1 pub) →
    vec (bits (ω'.ρ n)) = ((E.c ω).newChunk s ((E.c ω).shapeOn .none s pub) pub.vals (E.now ω s pub.deal) k j).2
structure Follows (ω' : Ω I) (σ : State ℕ (V L)) (ms : List (Sd L × ℕ × ℕ)) (m : Rec L) (g : ISt) : Prop where
  idle : ∀ i, m.pre i = [] → m.fin i = [] ∧ ∀ κ, g.attempts κ i = if κ ∈ g.order then (prepare (keyOf E ω' κ).A, 0) else (pure none, 0)
  pre : ∀ s, σ.Joined s → s.hd.kind = .sign → ∀ r < 64, let i := attemptNo s r; let z := preOf ω'.H (keyOf E ω' (origin s)) (ω'.t (origin s) i)
    m.pre i = z.1 ∧ (m.fin i = [] → g.attempts (origin s) i = z.2)
  unpre : ∀ i, m.pre i ≠ [] → ∃ s r, σ.Joined s ∧ s.hd.kind = .sign ∧ r < 64 ∧ i = attemptNo s r
  fin : ∀ s r pub msg, σ.Had (.used s (.w r) 1 pub) → pub.msg = some msg → let i := attemptNo s r
    m.fin i = finOf ω'.H (keyOf E ω' (origin s)) (ω'.β (origin s)).s1 (ω'.t (origin s) i) (E.p.enc msg) ++
      [List.ofFn (muVals (E.p.mu ω'.H (E.p.keyAt E.u s) msg))] ∧ m.fin i ≠ []
  unfin : ∀ i, m.fin i ≠ [] → ∃ y ∈ tried σ, i = attemptNo y.1 y.2
  sent : m.sent = (tried σ).length
  msgs : ∀ κ, ∀ y ∈ g.msgs κ, ∃ s j n, σ.Had (.held (.msg s j n)) ∧ origin s = κ ∧ σ.Joined s ∧ y = E.p.enc n
  keys : m.keys.reverse = g.order ∧ g.order.Nodup ∧ ∀ κ, κ ∈ g.order ↔ ∃ s pub, σ.Had (.used s .rho 1 pub) ∧ origin s = κ
  known : ∀ κ ∈ g.order, m.ω κ = (ω'.β κ).ω ∧ m.t κ = (keyOf E ω' κ).t
  count : m.made = ms.length ∧ g.count = ms.length ∧ ∀ s z, (m.com s z).isSome ↔ (s, z) ∈ ms
  com : ∀ s j k w pub, m.com s (j, k) = some w → σ.Had (.used s .coms 1 pub) →
    (vec fun i : Fin 256 => nth w i, vec fun i : Fin 1280 => nth w (256 + i)) =
      (E.c ω).com ((E.c ω).newChunk s ((E.c ω).shapeOn .none s pub) pub.vals (E.now ω s pub.deal) k j)
structure Rel (ω' : Ω I) (Δ : Shift L) (a : Foe L) (n : ℕ) : Prop where
  prog : (simAt E ω' a n).prog = (realAt E ω a n).prog
  state : (simAt E ω' a n).st.1.σ = (E.move ω Δ).state (realAt E ω a n).st
  follows : Follows E ω ω' (realAt E ω a n).st (made E ω a n) (simAt E ω' a n).st.1 (simAt E ω' a n).st.2
structure Inside (σ : State ℕ (V L)) : Prop where
  reach : (E.c ω).Reachable .none σ
  committee : ∀ r, σ.Had (.ok (.committee r)) → Luck.epsNum r.n r.f r.t * q ^ (16 - degree r) ≤ E.p.eps
  dealt : ∀ s i ks H, DealtBy σ s i ks H → ks = keys ω.τ s H.b i ∧
    ∃ sh, σ.Had (.joined s i sh) ∧ H = (E.c ω).mkHeader s i H.prev H.N ks sh
  salts : ∀ s st j pf, σ.Had (.proved s st 2 j pf) → pf.hashes.map (·.2) = s.positions.map fun l => ω.ς (s, st, j, l)
  addressed : Addressed σ
  cap : E.p.Capped σ
end Gyre.Async.Coupling
