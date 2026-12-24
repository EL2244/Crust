import Gyre.Async.Proof.Keys.ReduceRest
import Gyre.Async.Quantum.Proof.Hashed.Plan
import Gyre.Async.Quantum.Proof.Rule.Coin
/-! # Gyre with real digests: the steps of the proof

This module sets out the steps that carry the asynchronous protocol with an honest majority from the game with digests
to a run with real digests. For each scene it fixes the tables and context of the game that replays the run, and the
last state of that run. It defines `script`, the program that names a run's actions in turn. It also states `Lifts`,
the claim that such a run and its digests match that game. -/
open Gyre.Async.Coupling Gyre.Async.Digests Gyre.Async.Game Common Common.Coin Common.HashChain
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
open Common (mean ind)
open Gyre.Async.Ahead (RuleCOn)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]

namespace Scene
variable (S : Scene L)
/-- The place table of the game that replays the scene's run. `Digests.retable` builds it from the scene's table `τ`. -/
def τN : Place (V L) → V L := retable S.q S.t.τ S.t.τ
/-- The multiplication table of the game that replays the scene's run. `Digests.reMul` builds it from the scene's tables
`τ` and `υ`. -/
def υN : MulCall (V L) → V L := reMul S.q S.t.τ S.t.υ
/-- The context of the game that replays the scene's run. `Digests.second` builds it from the scene's tables. -/
def cN : Ctx Fq (V L) ℕ := second S.q S.t
/-- The last state of the scene's run, after all actions in `l`. -/
def last : State ℕ (V L) := (S.at' S.l.length).1
end Scene
/-- The program that asks for each action of the list in turn, ignores the replies, and then returns `f`. -/
def script {α : Type} (f : α) : List (Act ℕ (V L)) → Coin.Prog (Call₂ (V L)) Call₂.Reply α
  | [] => .ret f
  | a :: l => .ask (.old (.act a)) fun _ => script f l
def Veiled (p : Game.Setup L) : In (V L) → Prop
  | .leaf z _ => Hidden p z | .vec y _ => p.pair y.1 y.2.2.1 y.2.2.2 | _ => False
structure Met (p : Game.Setup L) (c : Ctx Fq (V L) ℕ) (h : In (V L) → Ans L) (U : In (V L) → Prop) (σ : State ℕ (V L)) : Prop where
  size : ∀ s, σ.Joined s → c.committeeOk s.committee = true
  made : ∀ x ∈ σ.procs, ∀ s l Hd key item, .made s l (.deal Hd key item) ∈ x.mem →
    ∀ y ∈ rootPts p h s (c.mkRoot s (positionOf x s) Hd.prev Hd.N l key item), U y
  dealt : ∀ x ∈ σ.procs, ∀ s keys Hd z, .dealt s keys Hd ∈ x.mem → x.joinedAt s = some z → (∀ y ∈ ptsD h s z.1 Hd, U y) ∧
    ∀ y ∈ sumPts p h s (totals c (c.weighs s z.1 Hd) s z.1 Hd.prev Hd.N keys z.2), U y
  good : ∀ x ∈ σ.procs, ∀ s i Hd key item, .good s i Hd key item ∈ x.mem → (∀ y ∈ ptsD h s i Hd, U y) ∧ (positionOf x s ≠ i →
    rootOf Hd (positionOf x s) = rootOn (digs p h h) s Hd.b i (positionOf x s) (c.mkRoot s i Hd.prev Hd.N (positionOf x s) key item) ∧
      ∀ y ∈ rootPts p h s (c.mkRoot s i Hd.prev Hd.N (positionOf x s) key item), U y)
  sums : ∀ dg, σ.Had (.tookSums dg) → U (.kings dg)
  check : ∀ s st j pf, σ.Had (.got s j (.check st pf)) ∨ σ.Had (.tookCheck s st j pf) → ∀ y ∈ ptsK h s st j pf, U y
  echoed : ∀ x ∈ σ.procs, ∀ s st j pf pub, .proofEchoed s st 2 j pf ∈ x.mem ∨ .proofHeld s st 2 j pf ∈ x.mem →
    x.startedOn s st 2 = some pub → ∀ y ∈ ptsM h s pub.deals st j pf, U y
  took : ∀ s st j k ds pf xs, σ.Had (.took s st j k ds pf xs) → (∀ y ∈ ptsM h s ds st j pf, U y) ∧ ∃ salt,
    U (.vec (s, st, j, k) (xs, salt)) ∧ pf.hashes[k - 1]? = some ([], (digs p h h).vec s st j k (xs, salt))
variable (L)
def Opens : Prop := ∀ (p : Game.Setup L) (c : Ctx Fq (V L) ℕ) (h : In (V L) → Ans L) (D : Finset (In (V L) × Ans L)),
  (∀ y ∈ D, y.2 = h y.1) → (Function.Injective (openRoot D) ∧ (∀ s st j k, Function.Involutive (openVec D s st j k)) ∧
    Function.Injective (openStub D) ∧ Sound c (digs p h h) (opn D) ∧
    ((∀ a b d e y z, (.leaf a d, y) ∈ D → (.leaf b e, z) ∈ D → Digests.digest p a = Digests.digest p b → d = e → a = b) →
      Function.Injective fun r => (openRoot D r).map (Digests.digest p))) ∧
  (¬ HashChain.Clash (fun y : Ans L => (y.1 : ℕ)) D →
    (∀ s i prev N l key item, s.n ≤ 128 → l ∈ s.members → (c.cols s prev).length < 2 ^ 30 →
      (∀ y ∈ rootPts p h s (c.mkRoot s i prev N l key item), (y, h y) ∈ D) →
      openRoot D (rootOn (digs p h h) s (prev.length + 1) i l (c.mkRoot s i prev N l key item)) = c.mkRoot s i prev N l key item) ∧
    (∀ W s i prev N keys sh, s.n ≤ 128 → i ∈ s.members → let zs := totals c W s i prev N keys sh
      (∀ y ∈ sumPts p h s zs, (y, h y) ∈ D) → openRoot D (root s (prev.length + 1) i (sumName c s i prev N)
        (tree (digs p h h) (Plan.lg s.m) (totalDigs (digs p h h) zs))) = zs) ∧
    (∀ way s i Hd l z, s.n ≤ 128 → leads (digs p h h) way s i Hd l z → (stubIn z, h (stubIn z)) ∈ D →
      (∀ y ∈ pathPts h (h (stubIn z)).1 (s.members.idxOf z.h) (way.leaf l z.h), (y, h y) ∈ D) →
      leafAt s ((opn D).hd Hd) l z.h = some (openStub D z) ∧ ∀ k, let w := keyLeaf s Hd.b i l k
        (.leaf w 0, h (.leaf w 0)) ∈ D → ((way.leaf l z.h).getLast? = some ((digs p h h).leaf w 0) ↔
          (rootOf ((opn D).hd Hd) l)[s.m]? = some w)) ∧
    (∀ lf : Leaf ℕ (V L), lf.frag.length < 2 ^ 30 → (∀ y ∈ leafPts p h lf, (y, h y) ∈ D) →
      openStub D (stub (digs p h h) lf) = lf) ∧
    (∀ way s i Hd l, s.n ≤ 128 → l ∈ s.members → l ≠ i → rooted (digs p h h) c way s i Hd l →
      let y := In.list (totLeaf s Hd.b i l (way.total l)); (y, h y) ∈ D →
      (∀ y' ∈ pathPts h (h y).1 (s.members.idxOf l) (way.path l), (y', h y') ∈ D) →
      c.totalAt s i ((opn D).hd Hd) l = some (way.total l)) ∧
    ∀ s st j k e, e.1 ≠ [] → (.vec (s, st, j, k) e, h (.vec (s, st, j, k) e)) ∈ D →
      openVec D s st j k ([], (digs p h h).vec s st j k e) = e)
def Local : Prop := ∀ (p : Game.Setup L) u H τ ς π, p.Ok → ∃ M, (look p u H τ ς π M).Good oracle (fun x => (part x).isSome) (2 ^ 16) 31 ∧
  (∀ h, M h (fun _ => False) .init) ∧ ∀ h U σ, M h U σ → Met p (game p u H h τ π) h U σ
/-- Under `Ok`, each state of a scene's run equals the state of the replayed game after the matching actions of `script`.
Each opening is reachable in the game with digests. Each leaf on a hidden name in `D` comes from a DEAL that some
member made, with the true digest. Each vector between honest positions is true, and its prover's proof carries its
digest. -/
def Lifts : Prop := ∀ S : Scene L, S.Ok → (∀ (α : Type) (f : α) k, k ≤ S.l.length → (stage (S.q.reply S.H S.τN S.υN S.ς (S.cN.step .none))
      (script f (S.acts S.l.length)) .init (S.acts k).length).st = S.N (S.at' k).1) ∧
    (∀ k ≤ S.l.length, (first S.q S.t).Reachable .none (S.O.state (S.at' k).1)) ∧
    (∀ z (d : ℕ) y, (.leaf z d, y) ∈ S.D → Hidden S.p z → ∃ x ∈ S.last.procs, ∃ Hd key item,
      .made z.sid z.l (.deal Hd key item) ∈ x.mem ∧ ∃ lf ∈ S.c.mkRoot z.sid (positionOf x z.sid) Hd.prev Hd.N z.l key item,
        z = { lf with frag := [] } ∧ d = if lf.h = 0 then 0 else (digs S.p S.h S.h).list { lf with part := 0 }) ∧
    (∀ s st j k e y, (.vec (s, st, j, k) e, y) ∈ S.D → S.p.pair s j k → e.2 = S.ς (s, st, j, k) ∧ (y.1 : ℕ) = S.e (s, st, j, k) ∧
      ∃ pf, S.last.Had (.proved s st 2 j pf) ∧ pf.hashes[k - 1]? = some ([], S.e (s, st, j, k)))
abbrev Wit := (Place (V L) → V L) → (PadName L → V L) → Finset (In (V L) × Ans L) → In (V L) → Prop
variable {L}
def Caught (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (wit : Wit L) : Prop := ∀ S : Scene L, S.p = p → S.u = u → S.H = H →
  S.Ok → (∀ D' ⊆ S.D, ∀ x, ¬ wit S.τ S.π D' x) → S.cN.NoLuck (S.N S.last)
variable (L) in
def Doomed [Fintype L] : Prop := ∀ (p : Game.Setup L) u H, p.Ok → ∃ (names : In (V L) → Finset ℕ) (wit : Wit L), Caught p u H wit ∧
  ∀ (W : Type) (ω : PMF W) (τ : W → Place (V L) → V L) (π : W → PadName L → V L),
    Game.Ok ⟨ω, fun y : Ans L => (y.1 : ℕ), fun _ => part, fun _ => names, fun w => wit (τ w) (π w)⟩ (sizes p)

abbrev Wide (I : Idx L) (T : Finset (In (V L))) := Ω I × (T → Ans L) × (T → Ans L) × (I.S → V L)
section
variable {I : Idx L} {T : Finset (In (V L))} (E : Coupling.Env L) (w : Wide I T)
def Wide.h : In (V L) → Ans L := table T w.2.1
def Wide.h' : In (V L) → Ans L := table T w.2.2.1
def scene (l : List (Act ℕ (V L) × Way (V L))) : Scene L := ⟨E.p, E.u, I.H, w.h, w.1.τ, w.1.ς, w.1.π, l⟩
def shifted (ω : Ω I) : Ω I := ((fun x => match x.1 with
  | .key .. => retable E.p ω.τ ω.raw x.1 | _ => ω.1.1 x, ω.1.2), ω.2)
def tagOf : Call (V L) → Call₂ (V L)
  | .stream s b i l key v => .old (.hash (.stream s b i l key v))
  | .hash (.leaf z _) => .old (.guess z.sid z.b z.i z.l z.h z.part)
  | .hash (.vec y e) => .salt y e.2
  | _ => .old (.fips [])
def HidN (ω : Ω I) (x : Call (V L)) : Prop := Coupling.Hid E ω (tagOf x)
def Hid (x : Call (V L)) : Prop := HidN E (shifted E w.1) x
def realK := (look E.p E.u I.H w.1.τ w.1.ς w.1.π fun _ _ _ => True).kept oracle w.h
def fake : (x : Call (V L)) → x.Reply
  | .stream s b i l key v => inField sidOf (table I.S w.2.2.2) (.stream s b i l key v)
  | .hash x => w.h' x
  | .fips _ => 0
  | .act .. => none
def maskK (x : Call (V L)) (z : State ℕ (V L) × List (In (V L))) : x.Reply × State ℕ (V L) × List (In (V L)) :=
  if Hid E w x then (fake w x, z) else realK E w x z
def simK (x : Call (V L)) (g : Rec L × Coupling.ISt) : x.Reply × Rec L × Coupling.ISt :=
  let r := evalQ (Coupling.plain E w.1) ((fake w x, g.1) : x.Reply × Rec L) (answer E.p E.u I.H w.h w.h' w.1.τ w.1.τ' w.1.ς w.1.π x g.1) g.2
  (r.1.1, r.1.2, r.2)
def Bad (wit : Wit L) (U : List (In (V L))) : Prop := HashChain.Clash (fun y : Ans L => (y.1 : ℕ)) (Link.graph w.h U) ∨
  ∃ D' ⊆ Link.graph w.h U, ∃ x, wit w.1.τ w.1.π D' x
def realPay (test : Test) (f : Forgery) (σ : State ℕ (V L)) : Prop :=
  Passes w.1 test f (keysIn E.p E.u (game E.p E.u I.H w.h w.1.τ w.1.π) σ)
def simPay (test : Test) (f : Forgery) (g : Coupling.ISt) : Prop :=
  Passes w.1 test f (g.order.map fun κ => (Coupling.keyOf E w.1 κ, g.msgs κ))
end
def Within {σ α : Type} (C : Finset (Call (V L))) (k : (x : Call (V L)) → σ → x.Reply × σ) : Coin.Prog (Call (V L)) Call.Reply α → σ → Prop
  | .ret _, _ => True
  | .coin _ a, s => ∀ i, Within C k (a i) s
  | .ask x a, s => x ∈ C ∧ Within C k (a (k x s).1) (k x s).2
def Alike : In (V L) → In (V L) → Prop
  | .leaf a d, .leaf b e => { a with part := 0 } = { b with part := 0 } ∧ d = e
  | .vec y e, .vec y' e' => y = y' ∧ e.1.length = e'.1.length ∧ (e'.2 = e.2 ∨ e'.2 = 0)
  | _, _ => False
def CoversSim (E : Coupling.Env L) (I : Idx L) (a : Foe L) : Prop := ∀ (ω : Ω I) τ υ, (∀ x ∈ I.S, τ x = ω.τ x) →
  (∀ x ∈ I.M, υ x = ω.υ x) → ∀ n, simAt E ω a n = stage (fun x g =>
    let r := evalQ (Coupling.plain E ω) (Fallback.blankOf x, g.1) (E.p.answer E.u ω.H τ ω.τ' υ ω.ς ω.π x g.1) g.2
    (r.1.1, r.1.2, r.2)) a (rec0, ist0) n
structure Roomy (E : Coupling.Env L) (I : Idx L) (T : Finset (In (V L))) (C : Finset (Call (V L))) (b : ℕ) : Prop where
  aimed : ∀ x ∈ C, Aimed I (tagOf x)
  all : ∀ (w : Wide I T) l, (∀ y ∈ l, Call.act y.1 y.2 ∈ C) → l.length ≤ b → let S := scene E w l
    (∀ x ∈ (S.at' l.length).2, x ∈ T ∧ ∀ x', Alike x x' → x' ∈ T) ∧ ∀ f : Forgery, let E' : Coupling.Env L := ⟨S.q, E.u, E.dims⟩
      Enough E' I (script f (S.acts l.length)) ∧ Covers E' I (script f (S.acts l.length)) ∧
        CoversSim E' I (script f (S.acts l.length))
def Under (I₀ I : Idx L) : Prop :=
  I₀.S ⊆ I.S ∧ I₀.M ⊆ I.M ∧ I₀.R ⊆ I.R ∧ I₀.P ⊆ I.P ∧ I₀.T ⊆ I.T ∧ I₀.K ⊆ I.K ∧ I₀.C ⊆ I.C
variable [Fintype L]
def avg (I : Idx L) (T : Finset (In (V L))) (φ : Wide I T → ℝ≥0∞) : ℝ≥0∞ := mean (Common.unif (Ω I)) fun ω =>
  mean (Common.unif (T → Ans L)) fun f => mean (Common.unif (T → Ans L)) fun f' => mean (Common.unif (I.S → V L)) fun g => φ (ω, f, f', g)
variable (L)
def Mapped : Prop := ∀ (E : Coupling.Env L) (I : Idx L) T C b wit (a : Coin.Prog (Call (V L)) Call.Reply Forgery) d, E.Fit → Base.Plain a →
  Caught E.p E.u I.H wit → Roomy E I T C b → a.Calls (· matches .act ..) b → (∀ w : Wide I T, Within C (maskK E w) a (.init, [])) →
  ∃ Ψ : Wide I T → Wide I T, let r w := evalQ (maskK E w) d a (.init, [])
    Set.InjOn Ψ {w | ¬ Bad w wit (r w).2.2} ∧ ∀ w, ¬ Bad w wit (r w).2.2 →
      let r' := evalQ (simK E (Ψ w)) d a (rec0, ist0)
      r'.1 = (r w).1 ∧ HidN E (Ψ w).1 = Hid E w ∧
        ∀ test, Allowed test → realPay E w test (r w).1 (r w).2.1 → simPay E (Ψ w) test r'.1 r'.2.2
def Named : Prop := ∀ (E : Coupling.Env L) (I : Idx L) T C b wit (P : Coin.Prog (Call (V L)) Call.Reply (Option (Call (V L)))), E.Fit →
  Base.Plain P → Caught E.p E.u I.H wit → Roomy E I T C b → P.Calls (· matches .act ..) b →
  (∀ w : Wide I T, Within C (maskK E w) P (.init, [])) →
  avg I T (fun w => worth (maskK E w) (fun y z => ind (∃ x ∈ y, x ∈ C ∧ Hid E w x ∧ ¬ Bad w wit z.2)) P (.init, [])) ≤ .ofReal (1 / 2 ^ 256)
def Masked : Prop := ∀ (E : Coupling.Env L) (I : Idx L) T C b wit (a : Coin.Prog (Call (V L)) Call.Reply Forgery) x e test, E.Fit →
  RuleCOn stem oracle a (1 / 2 ^ 256) x e → a.Calls (· matches .act ..) b → Caught E.p E.u I.H wit → Roomy E I T C b →
  (∀ w : Wide I T, Within C (realK E w) a (.init, []) ∧ Within C (maskK E w) a (.init, [])) →
  let pay (w : Wide I T) f (z : State ℕ (V L) × List (In (V L))) := ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)
  Near (avg I T fun w => worth (realK E w) (pay w) a (.init, [])).toReal (avg I T fun w => worth (maskK E w) (pay w) a (.init, [])).toReal x e
def Room : Prop := ∀ (E : Coupling.Env L) H (a : Coin.Prog (Call (V L)) Call.Reply Forgery) b, E.Fit →
  ∃ (C : Finset (Call (V L))) (I₀ : Idx L) (T₀ : Finset (In (V L))), ∀ (I : Idx L) T, I.H = H → Under I₀ I → T₀ ⊆ T →
    (∀ w : Wide I T, Within C (realK E w) a (.init, []) ∧ Within C (maskK E w) a (.init, [])) ∧ Roomy E I T C b ∧
    ∀ M (ω : Ω I) h, (look E.p E.u H ω.τ ω.ς ω.π M).Along oracle T h (ofCoins a) .init
def realRest (p : Game.Setup L) (H : Bytes → Common.Out) (S : Inputs L) (𝒜 : Adv L) (test : Test) (u : Public) : Coin.P Bool := do
  let τ := inField sidOf (table S.1 (← Coin.unif (S.1 → V L))); let h := table S.2.1 (← Coin.unif (S.2.1 → Ans L))
  let ς := bytes S.2.2.1 (← Coin.unif (S.2.2.1 → Fin (2 ^ 256))); let π := table S.2.2.2 (← Coin.unif (S.2.2.2 → V L))
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p u H h τ ς π x σ)) .init
  test (fun x => pure (H x)) (keysIn p u (game p u H h τ π) σ) f
def Eager : Prop := ∀ (E : Coupling.Env L) H (𝒜 : Adv L) test, Allowed test →
  (∀ (I : Idx L) T, I.H = H → prob (realRest L E.p H (I.S, T, I.R, I.P) 𝒜 test E.u) (fun _ => none) =
    avg I T fun w => worth (realK E w) (fun f z => ind (realPay E w test f z.1)) (𝒜 E.u) (.init, [])) ∧
  ∃ I₀ : Idx L, ∀ (I : Idx L) T, I.H = H → Under I₀ I →
    prob (worldRest E.u (sim E.p H (I.S, T, I.R, I.P) 𝒜 E.u) test) (fun x => some (H x)) =
      avg I T fun w => worth (simK E w) (fun f g => ind (simPay E w test f g.2)) (𝒜 E.u) (rec0, ist0)
def Counts : Prop := ∀ (p : Game.Setup L) H Ex S (𝒜 : Adv L) q a, Bounded 𝒜 q a →
  (∀ u, (sim p H S 𝒜 u).Calls (· matches .commit ..) p.NC ∧ (sim p H S 𝒜 u).Calls (· matches .omega ..) p.NG) ∧
  ∀ i rho A t v, (routed Ex (sim p H S 𝒜) i rho A t v).Calls (· matches .message ..) p.N
end Gyre.Async.Hashed
