import Rust.GlazeLastingSession.Funs
import Refine.GlazeLasting.Statement.Plan
import Refine.GlazeLasting.Statement.Store
import Refine.GlazeLasting.Statement.Matrix
import Refine.GlazeLasting.Statement.Vectors
import Refine.MoulinUnaided.Statement.Boxes
/-! # The session: Upload, Project, the early test and Multiply (section 6 of specs/glaze-lasting.md)

A step gives a refusal, or what it sends and the next state. It has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical Finset
open Common (Bytes)
open Moulin (Fp P)
open Glaze (Runs Words64 cshake draws)
open GlazeJoined (cut zeros)
open MoulinUnaided.Wire (Holding Landed Came Coin coinOf calls Fits FieldsAre Parties pack unpack readMod)
open MoulinUnaided.Ring (big)
open GlazeLasting.Ring (each)
open Draws (chain near)

/-! ## The state -/

/-- The weights of the early test: chi, G^T chi and the rows of weights on the share. -/
structure Early where
  (chi back : List ZQ)
  lasting : List Cols
/-- A session at a party. The verdicts off (K4) and failed (a column test) wait for the write of marks. -/
structure Sess where
  pairs : Pairs
  plan : Plan
  (store sid tossed : Bytes)
  (load stage spent : ℕ)
  draws : Option Bytes
  a : List (List ZQ)
  (weights keyed rest ct masks pads : List ZQ)
  (phase y z : List ℤ)
  (slots squares : List Fp)
  matrix : Option (List (List ℤ))
  early : Option Early
  fresh : List Trees.Fresh
  keys : List (List Cols)
  (off failed : Bool)
instance : Inhabited Trees.Prover := ⟨⟨⟨[], [], [], []⟩, 0, [], []⟩⟩
instance : Inhabited Trees.Verifier := ⟨⟨⟨[], [], [], []⟩, 0, [], [], []⟩⟩
/-- What a loaded store holds toward partner j. -/
def Loaded.prover (l : Loaded) (j : ℕ) : Trees.Prover := l.store.provers[l.place j]!
def Loaded.verifier (l : Loaded) (j : ℕ) : Trees.Verifier := l.store.verifiers[l.place j]!
abbrev Go := ExceptT error.Abort Option
abbrev Step (α : Type) := Go (α × Sess)
def due {α : Type} (x : Option α) : Except error.Abort α := x.elim (.error .State) .ok

namespace Sess
variable (σ : Sess)
def size : ℕ := σ.pairs.set.length
/-- The places of the other members, and their numbers. -/
def others : List ℕ := (List.range σ.size).erase σ.pairs.place
def partners : List ℕ := σ.others.map (σ.pairs.set[·]!)
/-- zeta and zeta' of a group toward a place, and the fresh values Y + zeta and zeta'. -/
def toward (place group : ℕ) : List ZQ := (σ.pads.drop (σ.plan.pads * place + 1 + 2 * σ.plan.lanes * group)).take (2 * σ.plan.lanes)
def held (place group : ℕ) : List ZQ :=
  (σ.toward place group).mapIdx fun l x => if l < σ.plan.lanes then x + σ.masks[σ.plan.lanes * group + l]! else x
def turn (stage : ℕ) : Except error.Abort Unit := need (σ.stage = stage) .State
def admitted (l : Loaded) : Except error.Abort Unit := l.admits σ.load σ.pairs.set
/-- The verdict of column tests opens only when no write is owed. -/
def passed (l : Loaded) (failed : Bool) : Except error.Abort Unit :=
  if failed ∧ (σ.admitted l = .ok () ∨ σ.admitted l = .error .Marked) then .error .Column else σ.admitted l
/-- The handed messages of one size: all tags, and then count residues in each, with the bytes after them. -/
def read (step : ℕ) (context x : Bytes) (size count : ℕ) : Except error.Abort (List (List ZQ × Bytes)) := do
  need (x.length = size * σ.others.length) .Form
  let parts := cut size σ.others.length x
  need (∀ k < σ.others.length, (σ.pairs.handed σ.others[k]! step context parts[k]!).isSome) .Tag
  let bytes := (132 * count + 7) / 8
  need (∀ m ∈ parts, (unpackZ count (m.take bytes)).isSome) .Form
  pure (parts.map fun m => ((unpackZ count (m.take bytes)).getD [], (m.take (size - 32)).drop bytes))
end Sess

/-- The coordinator's part of Multiply: the opened squares, and then the hidden slots of each place. -/
def Plan.handOut (p : Plan) (s : ℕ) (sums : List ℕ) : List (List Fp) := if sums.length ≠ p.n then [] else
  let v := Ring.decode sums (productBits s); p.shown.map (v[·]!) :: (List.range s).map fun j => (p.hidden j s).map (v[·]!)

/-! ## The steps -/

namespace Session
structure Fns where
  upload : Loaded → Pairs → Plan → Bytes → Bytes → Bytes → Step (List Bytes)
  uploaded : Sess → Loaded → Bytes → Landed → ℕ → Step Unit
  project : Sess → Coin → Step (List Bytes)
  projected : Sess → Landed → ℕ → Step Unit
  early : Sess → Loaded → Coin → Bytes → Step (List Bytes)
  testEarly : Sess → Loaded → Bytes → Landed → ℕ → Step (Write × Loaded)
  multiply : Sess → Loaded → Step (List Bytes)
  multiplied : Sess → Landed → ℕ → Step (List Fp)

variable [Ext] (R : Ring.Fns) (T : Trees.Fns)
/-- The fresh rows and the cover of the early test toward a place, and the message on them. -/
def commit (σ : Sess) (l : Loaded) (dg : Bytes) (place : ℕ) : Trees.Fresh × Bytes :=
  let partner := σ.pairs.set[place]!
  let values := σ.y.map Int.cast ++ (List.range σ.plan.groups).flatMap (σ.held place)
  let drawn := T.drawn (l.prover partner) (Trees.sessionLabel σ.store σ.sid σ.pairs.party partner) σ.plan.places
  let rows := drawn.putRows 0 (Code.encode values)
  let cover := rows.1.putCover σ.plan.rows σ.pads[σ.plan.pads * place]!
  (cover.1, σ.pairs.hand place 1 dg (packZ (rows.2 ++ cover.2)))
/-- Step 1, on the digest dg after the nonces and a key of draws. -/
def upload (l : Loaded) (π : Pairs) (p : Plan) (sid dg key : Bytes) : Go (List Bytes × Sess) := do
  let s := π.set.length
  (need (p.Fits ∧ l.store.T ≤ s ∧ s ≤ 32 ∧ π.party = l.store.party) .Task : Except _ _)
  (l.admits l.load π.set : Except _ _)
  let weights := (List.range s).map (lagrange π.set · 0)
  let pads ← (π.padQ "glaze-lasting/toward" [sid] (.replicate (s * p.pads) 0) : Option _)
  let masks := (List.range p.groups).flatMap fun g => (chain key "g" g 39 (208 * 2 ^ 99) p.lanes).map fun x => ((near x 0 : ℤ) : ZQ)
  let a ← (Ring.vectors l.store.name sid (p.n / 256) 32 : Option _)
  let keyed := (R.backward (R.inner 32 a (l.hat.take 8192))).map (· * weights[π.place]!)
  let padded ← (π.padQ "glaze-lasting/sample" [sid] keyed : Option _)
  let nz j i := (chain key "nz" j 18 (185 * 2 ^ 42) 256)[i]!
  let sa j i : ℕ := (padded[256 * j + i]! + ((nz j i : ℤ) : ZQ)).val
  let phase := each p.n fun j i => nz j i - (sa j i % 2 ^ 57 - 2 ^ 56)
  let σ : Sess :=
    { pairs := π, plan := p, store := l.store.name, sid, tossed := zeros 64, load := l.load, stage := 1, spent := 0, draws := some key, a, weights, keyed
      rest := [], ct := [], masks, pads, phase, y := chain key "y" 0 23 (185 * 2 ^ 56) 48, z := [], slots := Ring.slotsOf (phase.map Int.cast)
      squares := [], matrix := none, early := none, fresh := [], keys := [], off := false, failed := false }
  let made := σ.others.map (commit T σ l dg)
  pure ([pack 75 (each p.n fun j i => sa j i / 2 ^ 57), made.flatMap (·.2)], { σ with fresh := made.map (·.1) })
/-- The reply to step 1, from field i on. -/
def uploaded (σ : Sess) (l : Loaded) (dg : Bytes) (y : Landed) (i : ℕ) : Go (Unit × Sess) := do
  (σ.turn 1 : Except _ _); (σ.admitted l : Except _ _)
  let sums := unpack (75 + Nat.clog 2 σ.size) σ.plan.n (y.common.getD i [])
  (need (∀ x ∈ sums, x < σ.size * 2 ^ 75) .Form : Except _ _)
  let ct := sums.map fun x => ((2 ^ 57 * x + σ.size * 2 ^ 56 : ℕ) : ZQ)
  let count := 31 * σ.plan.rows + 9
  let m ← (σ.read 1 dg (y.own.getD (i + 1) []) ((132 * count + 7) / 8 + 32) count : Except _ _)
  let keys := (σ.partners.zip m).map fun (j, d, _) => let V := l.verifier j
    let K := T.keyed V (Trees.sessionLabel σ.store σ.sid j σ.pairs.party) σ.plan.places
    V.takeCover (V.takeRows K 0 (d.take (31 * σ.plan.rows))) σ.plan.rows (d.drop (31 * σ.plan.rows))
  pure ((), { σ with stage := 2, ct, rest := ct.mapIdx fun k x => x - σ.keyed[k]! - (σ.phase[k]! : ℤ), keys })
/-- Step 3, on toss 1: K2 and the own z. -/
def project (σ : Sess) (toss : Coin) : Go (List Bytes × Sess) := do
  let G ← (Matrix.read toss σ.plan.n : Option _)
  (σ.turn 2 : Except _ _); (need (Matrix.Short G) .Matrix : Except _ _)
  let z := List.zipWith (· + ·) σ.y (Matrix.times G σ.phase)
  (need (∀ x ∈ z, -2 ^ 72 ≤ x ∧ x < 2 ^ 72) .OwnProjection : Except _ _)
  pure ([pack 73 (z.map fun x => (x + 2 ^ 72).toNat)], { σ with stage := 3, z, y := [], matrix := some G })
/-- The reply to step 3: K3. The state keeps z less the own z. -/
def projected (σ : Sess) (y : Landed) (i : ℕ) : Go (Unit × Sess) := do
  (σ.turn 3 : Except _ _)
  let z := List.zipWith (fun (x : ℕ) (own : ℤ) => (x : ℤ) - σ.size * 2 ^ 72 - own) (unpack (73 + Nat.clog 2 σ.size) 48 (y.common.getD i [])) σ.z
  (need ((z.map fun x : ℤ => x ^ 2).sum ≤ 36 * 2 ^ 140 * (σ.size - 1)) .Projection : Except _ _)
  pure ((), { σ with stage := 4, z })
/-- The sum that the early test opens, on lasting rows L under the weight c and on the places F of the session. -/
def opening (σ : Sess) (w : Early) (c : ZQ) (L F : List Cols) : Cols :=
  c • Code.dot w.lasting L 0 + Code.dot (Code.encode w.chi) F 0 + F[σ.plan.rows]!
/-- Step 5, on toss 2 and the digest dg after it. -/
def early (σ : Sess) (l : Loaded) (toss : Coin) (dg : Bytes) : Go (List Bytes × Sess) := do
  (σ.turn 4 : Except _ _); (σ.admitted l : Except _ _)
  let (chi, _) ← (draws (drawQ (cshake "glaze-lasting/early" ((toss.stream calls 0 0).first 64))) 48 0 : Option _)
  let G ← (due σ.matrix : Except _ _)
  let back := Matrix.back G σ.plan.n chi
  let w : Early := ⟨chi, back, Code.encode ((R.adjoint 32 σ.a back).map (-·))⟩
  let c := σ.weights[σ.pairs.place]!
  let sent := (σ.others.zip σ.fresh).flatMap fun (place, F) => let j := σ.pairs.set[place]!
    σ.pairs.hand place 5 dg (packZ ((List.ofFn (opening σ w c l.rows F.values)).take 23) ++
      Trees.sums dg σ.pairs.party j [opening σ w c (l.prover j).tags F.tags])
  pure ([sent], { σ with stage := 5, matrix := none, early := some w, tossed := dg })
/-- The reply to step 5: tags and ranges, then the column test of each partner, the marks, and the verdict of K4. -/
def testEarly (σ : Sess) (l : Loaded) (dg : Bytes) (y : Landed) (i : ℕ) : Go ((Write × Loaded) × Sess) := do
  (σ.turn 5 : Except _ _); (σ.admitted l : Except _ _)
  let m ← (σ.read 5 dg (y.own.getD i []) 476 23 : Except _ _)
  let w ← (due σ.early : Except _ _)
  let failed := (List.range m.length).map fun k => let j := σ.partners[k]!; let V := l.verifier j
    decide (Trees.sums dg j σ.pairs.party [V.expected (Code.extend m[k]!.1) (opening σ w σ.weights[σ.others[k]!]! V.keys σ.keys[k]!)] ≠ m[k]!.2)
  let off := (m.map fun x => Code.total x.1).sum + σ.pads[σ.plan.pads * σ.pairs.place]! ≠
    ∑ r ∈ range 48, w.chi[r]! * (σ.z[r]! : ℤ) - ∑ k ∈ range σ.plan.n, w.back[k]! * σ.rest[k]!
  pure (l.mark σ.partners failed, { σ with stage := 6, early := none, off := decide off, failed := true ∈ failed })
/-- The values at the roots of lambda a^T t a - 2 ct ax - ph^2, with ct^2 at place 0. -/
def crossed (σ : Sess) (l : Loaded) : List ZQ :=
  let ct := R.forward σ.ct; let ax := R.forward σ.keyed; let ph := R.forward (σ.phase.map Int.cast)
  (R.quadratic 32 σ.a (l.hat.drop 8192)).mapIdx fun k x =>
    x * σ.weights[σ.pairs.place]! - 2 * ct[k]! * ax[k]! - ph[k]! ^ 2 + if σ.pairs.place = 0 then ct[k]! ^ 2 else 0
/-- Step 6, once the marks are written. -/
def multiply (σ : Sess) (l : Loaded) : Go (List Bytes × Sess) := do
  (σ.turn 6 : Except _ _); (σ.passed l σ.failed : Except _ _); (need (σ.off = false) .Early : Except _ _)
  let key ← (due σ.draws : Except _ _)
  let x ← (σ.pairs.padQ "glaze-lasting/product" [σ.tossed] (R.backward (crossed R σ l)) : Option _)
  let hw ← ((List.range (σ.plan.n / 256)).mapM fun j => drawsP (Draws.stream key "hm" j) 256 : Option _)
  let hidden j i : Fp := if σ.plan.opened[256 * j + i]! then 0 else (hw[j]!)[i]! * 256
  let target j := Ring.unslot ((List.range 256).map fun i => σ.slots[256 * j + i]! ^ 2 + hidden j i)
  let sent := each σ.plan.n fun j i =>
    Ring.topBits (x[256 * j + i]! + (near (chain key "pm" j 44 (190 * 2 ^ 114) 256)[i]! (target j)[i]! : ZQ)) (productBits σ.size)
  pure ([pack (productBits σ.size) sent],
    { σ with stage := 7, draws := none, ct := [], phase := [], squares := each σ.plan.n fun j i => -hidden j i })
/-- The reply to step 6. It gives the opened squares. -/
def multiplied (σ : Sess) (y : Landed) (i : ℕ) : Go (List Fp × Sess) := do
  (σ.turn 7 : Except _ _)
  let hidden := σ.plan.hidden σ.pairs.place σ.size; let v := readMod P (y.own.getD i [])
  pure (y.values P i, { σ with stage := 8, squares := σ.squares.mapIdx fun k x => if k ∈ hidden then x + v[hidden.idxOf k]! else x })
def text : Fns := ⟨upload R T, uploaded T, project, projected, early R, testEarly, multiply R, multiplied⟩
end Session

/-! ## Rust's values as those of the text -/

/-- The lengths and sizes that each stage keeps. -/
structure Sess.Fine (σ : Sess) : Prop where
  (plan : σ.plan.Fits) (size : 2 ≤ σ.size ∧ σ.size ≤ 32) (vectors : 256 * σ.a.length = σ.plan.n)
  (lasting : σ.weights.length = σ.size ∧ σ.keyed.length = σ.plan.n ∧ σ.slots.length = σ.plan.n ∧ σ.masks.length = σ.plan.lanes * σ.plan.groups ∧
    σ.pads.length = σ.size * σ.plan.pads)
  (fresh : σ.fresh.length + 1 = σ.size ∧ ∀ F ∈ σ.fresh, F.values.length = σ.plan.places ∧ F.tags.length = σ.plan.places)
  (keys : if σ.stage ≤ 1 then σ.keys = [] ∧ σ.ct = [] else
    σ.keys.length + 1 = σ.size ∧ (∀ K ∈ σ.keys, K.length = σ.plan.places) ∧ σ.rest.length = σ.plan.n)
  (phase : σ.stage ≤ 6 → σ.phase.length = σ.plan.n ∧ (∀ x ∈ σ.phase, |x| < 2 ^ 60) ∧ (2 ≤ σ.stage → σ.ct.length = σ.plan.n))
  (z : if σ.stage ≤ 2 then σ.z = [] ∧ σ.y.length = 48 ∧ ∀ x ∈ σ.y, |x| < 2 ^ 80 else σ.z.length = 48 ∧ (σ.stage = 3 → ∀ x ∈ σ.z, |x| ≤ 2 ^ 72))
  (early : ∀ w ∈ σ.early, w.chi.length = 48 ∧ w.back.length = σ.plan.n ∧ w.lasting.length = 683)
  (verdict : σ.stage ≤ 5 → σ.failed = false) (squares : 7 ≤ σ.stage → σ.squares.length = σ.plan.n)
def EarlyIs (e : session.Early) (w : Early) : Prop :=
  AreZ e.chi.val w.chi ∧ AreZ e.back.val w.back ∧ List.Forall₂ IsGrouped e.lasting.val [w.lasting] ∧ IsTable e.fresh (Code.encode w.chi)
structure SessionIs (s : session.Session) (σ : Sess) : Prop where
  (pairs : PairsIs s.pairs σ.pairs) (plan : planOf s.plan = σ.plan)
  (names : bytes s.store.val = σ.store ∧ bytes s.sid.val = σ.sid ∧ bytes s.tossed.val = σ.tossed)
  (numbers : s.load.id = σ.load ∧ s.stage.val = σ.stage ∧ s.spent.val = σ.spent)
  (draws : Option.Rel DrawsIs s.draws σ.draws) (vectors : IsVectors s.vectors 32 σ.a)
  (residues : AreZ s.weights.val σ.weights ∧ AreZ s.keyed.val σ.keyed ∧ AreZ s.rest.val σ.rest ∧ AreZ s.ct.val σ.ct ∧
    AreZ s.masks.val σ.masks ∧ AreZ s.pads.val σ.pads)
  (integers : s.phase.val.map (·.val) = σ.phase ∧ s.y.val.map big = σ.y ∧ s.z.val.map (·.val) = σ.z)
  (slots : Holding s.slots.val σ.slots ∧ Holding s.squares.val σ.squares)
  (matrix : Option.Rel (Matrix.Is · σ.plan.n) s.matrix σ.matrix) (early : Option.Rel EarlyIs s.early σ.early)
  (fresh : List.Forall₂ Trees.IsFresh s.fresh.val σ.fresh) (keys : List.Forall₂ (fun k K => IsTable k.keys K) s.keys.val σ.keys)
  (verdict : (s.verdict.val[0]!.val = 0 ↔ σ.off = false) ∧ (s.verdict.val[1]!.val = 0 ↔ σ.failed = false))
  fine : σ.Fine
/-- The load that bears the session's name is that of its party. -/
def Sess.On (σ : Sess) (l : Loaded) : Prop := l.load = σ.load → l.store.party = σ.pairs.party
/-- The step keeps members, plan, load and spent groups, and goes to this stage. -/
def Sess.Then (σ : Sess) (stage : ℕ) (σ' : Sess) : Prop :=
  σ'.pairs = σ.pairs ∧ σ'.plan = σ.plan ∧ σ'.load = σ.load ∧ σ'.spent = σ.spent ∧ σ'.slots = σ.slots ∧ σ'.stage = stage
/-- Both give the same value and state, or the same refusal, which ends the session and keeps its plan. -/
def Goes {α β : Type} (σ : Sess) (stage : ℕ) (R : α → β → Prop) (r : core.result.Result α error.Abort) (s : session.Session)
    (y : Except error.Abort (β × Sess)) : Prop :=
  Alike (fun a b => R a b.1 ∧ SessionIs s b.2 ∧ σ.Then stage b.2) r y ∧ ∀ e, y = .error e → s.stage.val = 255 ∧ planOf s.plan = σ.plan
/-- What is sent, with the lengths of the fields of the step. -/
def Sends (σ : Sess) (m : Move) (d : alloc.vec.Vec (alloc.vec.Vec U8)) (x : List Bytes) : Prop := owned d.val = x ∧
  ∀ ps : Parties, ps.signers.length = σ.size → x.map List.length = (σ.plan.fields σ.size m).map fun f => MoulinUnaided.Wire.len (f.sent ps σ.pairs.place)
def moveOf : session.Step → Move | .Upload => .upload | .Project => .project | .Early => .early | .Multiply => .multiply

namespace Session
/-- **The small calls**, which pool, coordinator and Check use. -/
class Base [Ext] : Prop where
  clone : ∀ p, session.Plan.Insts.CoreCloneClone.clone p = .ok p
  first : ∀ p (g : Usize), (planOf p).Fits → g.val ≤ 64 → session.Plan.first p g ⦃ r => r.val = (planOf p).first g.val ⦄
  rows : ∀ p, (planOf p).Fits → session.Plan.rows p ⦃ r => r.val = (planOf p).rows ⦄
  cover : ∀ p (g e : Usize), (planOf p).Fits → g.val ≤ 64 → e.val < 2 → session.Plan.cover p g e ⦃ r => r.val = (planOf p).cover g.val e.val ⦄
  fields : ∀ m p (s : Usize) (ps : Parties), (planOf p).Fits → 2 ≤ s.val → s.val ≤ 32 → ps.signers.length = s.val →
    session.fields m p s ⦃ v => FieldsAre v.val ps ((planOf p).fields s.val (moveOf m)) ⦄
  handOut : ∀ p (s : Usize) (x : Slice U64), (planOf p).Fits → 2 ≤ s.val → s.val ≤ 32 →
    session.hand_out p s x ⦃ v => List.Forall₂ (fun a b => Holding a.val b) v.val ((planOf p).handOut s.val (nats x.val)) ⦄
  scaled : ∀ {a c x X y Y}, IsZ a c → IsCols x X → IsCols y Y → session.scaled a x y ⦃ r => IsCols r (c • X + Y) ⦄
  others : ∀ {s σ}, SessionIs s σ → s.others ⦃ v => nats v.val = σ.others ⦄
  partners : ∀ {s σ}, SessionIs s σ → s.partners ⦃ v => nats v.val = σ.partners ⦄
  ready : ∀ {s σ}, SessionIs s σ → s.ready ⦃ b => b = true ↔ σ.stage = 8 ⦄
  admitted : ∀ {s σ L l}, SessionIs s σ → IsLoaded L l → s.admitted L ⦃ r => outcome id r = σ.admitted l ⦄
  passed : ∀ {s σ L l} (x : U64) (b : Bool), SessionIs s σ → IsLoaded L l → (x.val = 0 ↔ b = false) → s.passed L x ⦃ r => outcome id r = σ.passed l b ⦄
  toward : ∀ {s σ} (j g : Usize), SessionIs s σ → j.val < σ.size → g.val < σ.plan.groups → s.toward j g ⦃ v => AreZ v.val (σ.toward j.val g.val) ⦄
  held : ∀ {s σ} (j g : Usize), SessionIs s σ → j.val < σ.size → g.val < σ.plan.groups → s.held j g ⦃ v => AreZ v.val (σ.held j.val g.val) ⦄
  read : ∀ {s σ} (step : U8) (context : Std.Array U8 64#usize) (x : Slice U8) (size count : Usize), SessionIs s σ →
    (132 * count.val + 7) / 8 + 32 ≤ size.val → size.val < 2 ^ 20 → s.read step context x size count ⦃ r =>
      Alike (fun v m => List.Forall₂ (fun a b => AreZ a.1.val b.1 ∧ bytes a.2.val = b.2) v.val m) r
        (σ.read step.val (bytes context.val) (bytes x.val) size.val count.val) ⦄
  slots : ∀ {s σ}, SessionIs s σ → session.Session.impl.slots s ⦃ v => Holding v.val σ.slots ⦄
  squares : ∀ {s σ}, SessionIs s σ → session.Session.impl.squares s ⦃ v => Holding v.val σ.squares ⦄

/-- **The steps**, in turn or not, on all replies that have the fields of the step. On an ended session each step refuses and changes nothing, Project once its matrix is drawn. -/
class Laws [Ext] (O : outParam Fns) : Prop where
  upload : ∀ {L l a π} p (sid dg : Std.Array U8 64#usize) {d key}, IsLoaded L l → PairsIs a π → DrawsIs d key →
    Runs (session.Session.upload L a p sid dg d) (O.upload l π (planOf p) (bytes sid.val) (bytes dg.val) key).run fun r y =>
      Alike (fun x y => SessionIs x.1 y.2 ∧ Sends y.2 .upload x.2 y.1 ∧ y.2.pairs = π ∧ y.2.plan = planOf p ∧ y.2.load = l.load ∧
        y.2.stage = 1 ∧ y.2.spent = 0 ∧ l.store.party = π.party) r y
  uploaded : ∀ {s σ L l} (dg : Std.Array U8 64#usize) {Y y} (i : Usize), SessionIs s σ → IsLoaded L l → σ.On l →
    Came Y y σ.size i.val (σ.plan.fields σ.size .upload) →
    Runs (s.uploaded L dg Y i) (O.uploaded σ l (bytes dg.val) y i.val).run fun r => Goes σ 2 (fun _ _ => True) r.1 r.2
  project : ∀ {s σ} t, SessionIs s σ → Runs (s.project t) (O.project σ (coinOf t)).run fun r => Goes σ 3 (Sends σ .project) r.1 r.2
  projected : ∀ {s σ Y y} (i : Usize), SessionIs s σ → Came Y y σ.size i.val (σ.plan.fields σ.size .project) →
    Runs (s.projected Y i) (O.projected σ y i.val).run fun r => Goes σ 4 (fun _ _ => True) r.1 r.2
  early : ∀ {s σ L l} t (dg : Std.Array U8 64#usize), SessionIs s σ → IsLoaded L l → σ.On l →
    Runs (session.Session.impl.early s L t dg) (O.early σ l (coinOf t) (bytes dg.val)).run fun r => Goes σ 5 (Sends σ .early) r.1 r.2
  testEarly : ∀ {s σ L l} (dg : Std.Array U8 64#usize) {Y y} (i : Usize), SessionIs s σ → IsLoaded L l → σ.On l →
    Came Y y σ.size i.val (σ.plan.fields σ.size .early) →
    Runs (s.test_early L dg Y i) (O.testEarly σ l (bytes dg.val) y i.val).run fun r y =>
      Goes σ 6 (fun w x => IsWrite w x.1 ∧ IsLoaded r.2.2 x.2 ∧ ∃ failed, x = l.mark σ.partners failed) r.1 r.2.1 y ∧ ∀ e, y = .error e → r.2.2 = L
  multiply : ∀ {s σ L l}, SessionIs s σ → IsLoaded L l →
    Runs (s.multiply L) (O.multiply σ l).run fun r => Goes σ 7 (Sends σ .multiply) r.1 r.2
  multiplied : ∀ {s σ Y y} (i : Usize), SessionIs s σ → Came Y y σ.size i.val (σ.plan.fields σ.size .multiply) →
    Fits [.mod P (σ.plan.hidden σ.pairs.place σ.size).length] (y.own.getD i.val []) →
    Runs (s.multiplied Y i) (O.multiplied σ y i.val).run fun r =>
      Goes σ 8 (fun v x => Holding v.val x ∧ x.length = σ.plan.shown.length) r.1 r.2
  ended : ∀ (s : session.Session) L dg Y i t, s.stage.val = 255 → (planOf s.plan).Fits →
    s.uploaded L dg Y i = .ok (.Err .State, s) ∧ Runs (s.project t) (Matrix.read (coinOf t) (planOf s.plan).n) (fun r _ => r = (.Err .State, s)) ∧
    s.projected Y i = .ok (.Err .State, s) ∧ session.Session.impl.early s L t dg = .ok (.Err .State, s) ∧ s.test_early L dg Y i = .ok (.Err .State, s, L) ∧
    s.multiply L = .ok (.Err .State, s) ∧ s.multiplied Y i = .ok (.Err .State, s)

/-- **The small calls are those of the text**, on the laws of residues, pairs, slots and marks. -/
def Small : Prop := ∀ [Ext], Words64 → ∀ [Arith.Laws] [Streams.Laws] [Ring.Slots] [Store.Laws], Base
/-- **The steps of a session are those of the text**, on the laws of the layers below. -/
def Claim : Prop := ∀ [Ext], Words64 → ∀ R T [Arith.Laws] [Streams.Laws] [Streams.Wide] [Code.Laws] [Ring.Slots] [Ring.Laws R] [Ring.Drawn]
  [Trees.Laws] [Trees.Expands T] [Store.Laws] [Matrix.Laws] [Matrix.Drawn], Laws (text R T)
end Session

end Refine.GlazeLasting
