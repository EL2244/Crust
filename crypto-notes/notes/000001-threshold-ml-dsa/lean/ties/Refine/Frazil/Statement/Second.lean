import Refine.Frazil.Statement.Coordinator
import Refine.Frazil.Statement.Keygen
import Refine.Frazil.Statement.Party
import Refine.Frazil.Statement.SecondDraw
/-! # The move of the key to fixed signers

Section 3 of specs/moulin-on-coverings.md. The calls of the engine are taken as they return, and Statement.SecondDraw says what the masks
are. No witness meets the premises, since none shows keys on the family of a row. -/
noncomputable section
namespace Refine.Frazil.Second
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical Script
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.name (Request)
open seed_engine.program (Wire Public Plan Program)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.SeedEngine.Large (P Fp RedP)
open Common (Bytes)
open Keygen (Outcome size Takes Shows residuesIn)

/-! ## What a holder stores -/
def namesBytes (n : fixed.Names) : Bytes := le 4 n.signers.val ++ bytes n.setup.val ++ bytes n.last.val
/-- A signer keeps T - f lanes, and in three rounds g₀ Γ. A helper keeps no vector. -/
def keptLanes (p : Profile) (S j : ℕ) : ℕ := if S.testBit j then lanes p else 0
def keptGamma (p : Profile) (S j : ℕ) : ℕ := if S.testBit j ∧ Three p then 128 else 0
structure FitMove (sh : Share) (m : Moved) : Prop where
  lanes : m.lanes.val.length = keptLanes sh.group.profile m.names.signers.val sh.me.val ∧ ∀ v ∈ m.lanes.val, v.val.length = 1280 ∧ Red v.val
  gamma : m.gamma.val.length = keptGamma sh.group.profile m.names.signers.val sh.me.val ∧ RedP m.gamma.val
def vectors (m : Moved) : Bytes := (m.lanes.val.flatMap fun v => pack 23 (nats v.val)) ++ pack 49 (nats m.gamma.val)
def storedMove (m : Moved) : Bytes := namesBytes m.names ++ bytes m.digest.val ++ vectors m
/-- The digest b of kid, the number and the second keys, and the digest that a move holds. -/
def boundOf (sh : Share) (k' : Keys) : Bytes := digest "frazil/second" (bytes sh.group.kid.val ++ le 1 sh.me.val ++ stored k')
def sealed (b : Bytes) (m : Moved) : Bytes := digest "frazil/moved" (b ++ namesBytes m.names ++ vectors m)
def Whole (sh : Share) (k' : Keys) (m : Moved) : Prop := Fixed sh.group.profile ∧ bytes m.digest.val = sealed (boundOf sh k') m
/-- The share was made on these first keys, which lie on the family of its row. -/
def Fits (sh : Share) (k : Keys) : Prop := OnFamily k sh.group.profile ∧ MadeOn sh k
/-- The group with its signers named. -/
def signing (g : Group) (S : U32) : Group := { g with profile := { g.profile with signers := S } }
/-- For each kept lane and polynomial, minus and then plus its points times the weight of the lane. -/
def Turns (sh : Share) (m : Moved) (v : List U32) : Prop := v.length = 2560 * m.lanes.val.length ∧
  ∀ l < m.lanes.val.length, ∀ i : Fin (5 * 256),
    let x := laneWeight sh.group.profile l sh.me.val * lanePoints { sh with lanes := m.lanes } l i
    let n := 2560 * l + 512 * (i.val / 256) + i.val % 256
    IsQ v[n]! (-x) ∧ IsQ v[n + 256]! x

/-! ## The program -/
/-- Piece k of s₁ opens from the arc of d' + 1 from k, and in three rounds g₀ Γ from the arc from 0. -/
def calls (p : Profile) : Calls Layout := do
  let key ← (List.range p.n.val).mapM fun k => do
    let w ← given .Residue (size p 1280 k) 0
    pure (w, ← opens (linear w) (arc p k (secondSenders p)))
  let gamma ← (if Three p then do
      let w ← given .Large 128 0
      pure (some (w, ← opens (linear w) (arc p 0 (secondSenders p))))
    else pure none)
  pure ⟨vec key, gamma⟩
/-- The plan, on a covering, and its wires. All holders prepare. -/
def planned (p : Profile) (t : Terms) (S : ℕ) : Result (Outcome (Plan × Layout)) :=
  if Tabled p ∧ Serving p S ∧ Serves t p then do
    let c ← Program.new t ⟨set (everyone p), 0#u32, set (everyone p), set (arc p 0 (p.f.val + 1)), decide (Folds p)⟩
    let c ← seed_engine.program.covering.Program.on_covering c
    let x ← calls p c
    let y ← Program.finish x.2
    pure (match y with | .Ok plan => .Ok (plan, x.1) | .Err e => .Err e)
  else pure (.Err .Order)
def Laid (p : Profile) (l : Layout) : Prop := l.key.val.length = p.n.val ∧ (l.gamma.isSome ↔ Three p)
/-- The body of the request, and the request that the bytes hold, which must have this body. -/
def body (n : fixed.Names) : Bytes := List.replicate 8 255 ++ le 4 n.signers.val ++ bytes n.setup.val
def requestOf (n : fixed.Names) (b : Bytes) : Except Abort Request :=
  if h : ∃ r, Formed r ∧ requestBytes r = b then if bytes h.choose.body.val = body n then .ok h.choose else .error .Order else .error .Malformed

/-! ## The values -/
/-- The lengths and ranges of the masks of holder j. -/
def Masked (p : Profile) (S j : ℕ) (x : Masks) : Prop :=
  (x.long.val.val.length = (1 + keptLanes p S j) * 1280 ∧ ∀ y ∈ x.long.val.val, y.val < q) ∧
  x.large.val.val.length = (if Three p then 128 else 0) + keptGamma p S j ∧ ∀ y ∈ x.large.val.val, y.val < P
/-- After Join: the pieces of s₁ and g₀ Γ, less the wide forms of their masks. -/
def gifts (sh : Share) (l : Layout) (x : Masks) : List (Wire × Data) :=
  let p := sh.group.profile
  (l.key.val.mapIdx fun k w => Keygen.small w.1 ((List.range (size p 1280 k)).map fun i =>
    ((nats (sh.lanes.val[0]!).val)[cut p 1280 k + i]! - (nats x.long.val.val)[cut p 1280 k + i]! : Fq))) ++
  l.gamma.toList.map fun w => Keygen.large w.1 ((List.range 128).map fun i => (((nats sh.gamma.val)[i]! : ℕ) - ((nats x.large.val.val)[i]! : ℕ) : Fp))
/-- **Premises on the engine.** After Join the run takes these wires, and after a pass it holds their replies. -/
def Accepts (p : Profile) (l : Layout) (r : Run) : Prop :=
  (∀ w ∈ l.key.val.zipIdx, Takes r .Residue (w.1.1, size p 1280 w.2)) ∧ ∀ w ∈ l.gamma, Takes r .Large (w.1, 128)
def Replied (p : Profile) (l : Layout) (r : Run) : Prop :=
  (∀ w ∈ l.key.val.zipIdx, w.1.2.val < r.store.publics.val.length ∧ (residuesIn r.store.publics.val[w.1.2.val]?).length = size p 1280 w.2 ∧
    Red (residuesIn r.store.publics.val[w.1.2.val]?)) ∧ ∀ w ∈ l.gamma, Shows r (w.2, 128)
/-- The replies plus the signers' forms of the masks, in each lane that is kept. -/
structure Added (l : Layout) (x : Masks) (r : Run) (m : Moved) : Prop where
  lanes : ∀ v ∈ m.lanes.val.zipIdx, nats v.1.val = residues 1280 fun i => ((nats x.long.val.val)[1280 * (v.2 + 1) + i]! +
    (l.key.val.flatMap fun w => nats (residuesIn r.store.publics.val[w.2.val]?))[i]! : Fq)
  gamma : ∀ w ∈ l.gamma, Keygen.Hold m.gamma.val ((List.range m.gamma.val.length).map fun i =>
    (((nats x.large.val.val)[128 + i]! : ℕ) : Fp) + (Keygen.shown r w.2)[i]!)
/-- The share fits the first keys, and kid, the number and the second keys give the digest b of the first call, which fixes neither the vectors of the share nor
the first keys. Each refusal ends the holder for good. -/
def Same (M : Mover) (sh : Share) (k k' : Keys) : Prop := Fits sh k ∧ boundOf sh k' = bytes M.bound.val.val
def ended (M : Mover) : Mover := { M with waiting := none, run := none, masks := none }

/-! ## Claims -/
variable [X : Ext]
/-- **Stored moves.** decode returns on all bytes, and fits tests the row and the digest. -/
def Stores : Prop := Words64 → (∀ n, fixed.Names.encode n ⦃ r => bytes r.val = namesBytes n ⦄) ∧ ∀ sh, ShareOn Tabled sh →
  (∀ m, FitMove sh m → Moved.encode m ⦃ r => bytes r.val.val = storedMove m ⦄ ∧
    ∀ on k', FitBy on k' → Moved.fits m sh k' ⦃ r => (r = true ↔ Whole sh k' m) ⦄) ∧
  (∀ m m', FitMove sh m → FitMove sh m' → storedMove m = storedMove m' → m = m') ∧
  ∀ b : Slice U8, Moved.decode sh b ⦃ r => match r with
    | .Ok m => FitMove sh m ∧ storedMove m = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ m, FitMove sh m ∧ storedMove m = bytes b.val ⦄

/-- **Parties and coordinators for fixed signers.** new refuses such rows. A party takes a whole move to signers that the row serves, on keys
that fit. It names these signers, weighs its lanes and holds no item. A coordinator takes signers that the row serves, and holds their names. -/
def Serve : Prop := ∀ aes, Real X aes →
  (∀ sh on k, ShareOn Tabled sh → FitBy on k → (Fixed sh.group.profile → party.Party.new sh k = .ok (.Err .Order)) ∧
    ∀ on' k' m, FitBy on' k' → FitMove sh m → party.Party.for_signers sh k k' m ⦃ r => match r with
      | .Ok A => (Serving sh.group.profile m.names.signers.val ∧ Fits sh k ∧ Whole sh k' m) ∧
          A.signer.share = { sh with group := signing sh.group m.names.signers } ∧ A.signer.keys = k ∧
          A.signer.second = some (k', m) ∧ keyList A.signer.layer.val = layerKeys k (bytes sh.group.kid.val) ∧ HasTable A.signer.table sh.group ∧
          Turns sh m A.signer.turns.val.val ∧ A.salt = none ∧ A.work = none ∧ Holder.memory A = ⟨[], []⟩ ∧ A.used.val = 0 ∧
          A.signer.sealed = none ∧ A.named.val = 0 ∧ A.admitted.val = [] ∧ A.drawn.val = []
      | .Err e => e = .Order ∧ ¬ (Serving sh.group.profile m.names.signers.val ∧ Fits sh k ∧ Whole sh k' m) ⦄) ∧
  ∀ g t s, GroupOn Tabled g → (Fixed g.profile → coordinator.Coordinator.new g t s = .ok (.Err .Order)) ∧
    ∀ n, coordinator.Coordinator.for_signers g t s n ⦃ r => match r with
      | .Ok c => (Serving g.profile n.signers.val ∧ Serves t g.profile ∧ Desk.Suits s) ∧ c.group = signing g n.signers ∧ c.terms = t ∧
          c.schedule = s ∧ HasTable c.table g ∧ bytes c.held.val = namesBytes n ∧ c.batches.val = [] ∧ c.work = none ∧ c.task = none ∧ c.run = none ∧
          c.index = false
      | .Err e => e = .Order ∧ ¬ (Serving g.profile n.signers.val ∧ Serves t g.profile ∧ Desk.Suits s) ⦄

/-- **Such a party meets the premises of Statement.List** if it signs, the row serves its signers, and both keys hold seeds for the row. -/
def Meets : Prop := ∀ sh k k' m (s : list.Signer), let p := sh.group.profile
  ShareOn Tabled sh → FitMove sh m → Fits sh k → Whole sh k' m → Seeded k → Seeded k' → Serves k'.terms p → Serving p m.names.signers.val →
  m.names.signers.val.testBit sh.me.val → s.share = { sh with group := signing sh.group m.names.signers } → s.keys = k →
  s.second = some (k', m) → keyList s.layer.val = layerKeys k (bytes sh.group.kid.val) → HasTable s.table sh.group →
  Turns sh m s.turns.val.val → s.sealed = none → ServedSigner s

/-- **A signer that for_signers takes meets the premises of Statement.Party,** if both keys hold seeds and the second keys have the terms
of the row. -/
def Enters : Prop := ∀ aes, Real X aes → ∀ sh on k on' k' m A, ShareOn Tabled sh → FitBy on k → FitBy on' k' → FitMove sh m →
  Seeded k → Seeded k' → Serves k'.terms sh.group.profile → m.names.signers.val.testBit sh.me.val →
  party.Party.for_signers sh k k' m = .ok (.Ok A) → Holder.FitParty A

/-- **A new holder** has the plan of the script. It refuses unless its share fits the first keys, and the second keys have their pair keys
and lie on the family F, which has the bound on cheaters of the row and signers that the row serves. Its salt names another set-up if the fresh
bytes are all zero. -/
def Starts : Prop := Words64 → ∀ sh on k on' k' F (fresh : Array U8 64#usize) x, ShareOn Tabled sh → FitBy on k → FitBy on' k' →
  planned sh.group.profile k.terms F.signers.val = .ok x → Mover.new sh (k, k') F fresh ⦃ r => match x with
    | .Err e => r = .Err e
    | .Ok (plan, l) =>
      if Fits sh k ∧ F.f = sh.group.profile.cheaters ∧ (k'.terms = k.terms ∧ k'.me = k.me ∧ k'.pairs = k.pairs) ∧ k'.tag.digest.val = F.digest.val then
        ∃ M out s, r = .Ok (M, out) ∧ Same M sh k k' ∧ M.layout = l ∧ Laid sh.group.profile l ∧ M.names.signers = F.signers ∧
          M.names.setup = k'.«name» ∧ M.waiting = some (s, plan) ∧ M.run = none ∧ M.masks = none ∧ s.kid = sh.group.kid ∧
          (s.setup = k.«name» ↔ bytes fresh.val ≠ List.replicate 64 0) ∧ out.val = s.bytes.val ∧
          bytes s.bytes.val = digest "seed-engine/salt" (bytes fresh.val ++ bytes sh.group.kid.val ++ bytes k.«name».val ++ le 1 k.me.val)
      else r = .Err .Order ⦄

/-- **The draw returns** masks of these lengths and ranges. -/
def Draws : Prop := ∀ aes, Real X aes → ∀ p k' (rid : Digest) S j, Tabled p → Seeded k' →
  fixed.draw p k' rid (word (keptLanes p S j), word (keptGamma p S j)) ⦃ Masked p S j ⦄

/-- **step,** where the run returns. It tests the share and both keys at each call, and the body of the request. After Join it draws the masks
from the second keys and gives its points less the masks. -/
def Steps : Prop := Words64 → ∀ M sh on k on' k' (b : Slice U8), ShareOn Tabled sh → FitBy on k → FitBy on' k' →
  let p := sh.group.profile; let S := M.names.signers.val; let j := sh.me.val
  let Refuses e := Mover.step M sh (k, k') b ⦃ r M' => r = .Err e ∧ M' = ended M ⦄
  let Sends (r : Run) (x : Option Masks) := ∀ y r', Run.send r k = .ok (y, r') → match y with
    | .Err e => Refuses e
    | .Ok out => Mover.step M sh (k, k') b ⦃ z M' => z = .Ok out ∧ M' = { M with run := some r', masks := x } ⦄
  (¬ Same M sh k k' → Refuses .Order) ∧ (Same M sh k k' →
    (∀ s plan, M.waiting = some (s, plan) → match requestOf M.names (bytes b.val) with
      | .error e => Refuses e
      | .ok q => ∀ (nothing : Slice U8) x, nothing.val = [] → Run.start k s q nothing plan = .ok x → match x with
        | .Err e => Refuses e
        | .Ok (r, out) => Mover.step M sh (k, k') b ⦃ y M' => y = .Ok out ∧ M' = { M with waiting := none, run := some r } ⦄) ∧
    (M.waiting = none → (M.run = none → Refuses .Order) ∧ ∀ r₀ x r, M.run = some r₀ → Run.take r₀ k b = .ok (x, r) → match x with
      | .Err e => Refuses e
      | .Ok _ => if r.done.val = 0 then
          ∀ x, fixed.draw p k' r.rid (word (keptLanes p S j), word (keptGamma p S j)) = .ok x → Fixed p → Masked p S j x → Laid p M.layout →
            Accepts p M.layout r → Sends ((gifts sh M.layout x).foldl Keygen.give r) (some x)
        else Sends r M.masks))

/-- **finish,** where the run returns. A holder that passes stores the names with the last digest, the replies plus its masks, and the digest
of all these under the second keys. -/
def Finishes : Prop := Words64 → ∀ M sh on k on' k' (b : Slice U8), ShareOn Tabled sh → FitBy on k → FitBy on' k' →
  let p := sh.group.profile
  (M.run = none → Mover.waits_for_verdict M = .ok false) ∧ (∀ r, M.run = some r → Mover.waits_for_verdict M = Run.waits_for_verdict r) ∧
  (M.run = none ∨ M.masks = none ∨ ¬ Same M sh k k' → Mover.finish M sh (k, k') b ⦃ y => y = .Err .Order ⦄) ∧
  ∀ r₀ x a r, M.run = some r₀ → M.masks = some x → Same M sh k k' → Run.finish r₀ b = .ok (a, r) → match a with
    | .Err e => Mover.finish M sh (k, k') b ⦃ y => y = .Err e ⦄
    | .Ok last => Fixed p → Masked p M.names.signers.val sh.me.val x → Laid p M.layout → Replied p M.layout r →
      Mover.finish M sh (k, k') b ⦃ y => ∃ m, y = .Ok m ∧ m.names = { M.names with last } ∧ FitMove sh m ∧ Whole sh k' m ∧ Added M.layout x r m ⦄

/-- **The coordinator of a move.** It asks once, on one salt from each holder, and then relays. Each refusal ends it. -/
def Hosts : Prop := Words64 →
  (∀ g t (S : U32) setup x, planned g.profile t S.val = .ok x → Host.new g t S setup ⦃ r => match x with
    | .Err e => r = .Err e
    | .Ok (plan, _) => ∃ H, r = .Ok H ∧ H.group = g ∧ H.names.signers = S ∧ H.names.setup = setup ∧ H.plan = some plan ∧ H.relay = none ⦄) ∧
  ∀ H : Host, Tabled H.group.profile → let n := H.group.profile.n.val
    (∀ m : Slice (alloc.vec.Vec U8), let Refuses e := Host.round H m ⦃ r H' => r = .Err e ∧ H' = { H with plan := none, relay := none } ⦄
      (∀ v x v', H.relay = some v → seed_engine.relay.Relay.round v m = .ok (x, v') → Host.round H m ⦃ r H' => r = x ∧
        H' = { H with relay := match x with | .Ok _ => some v' | .Err _ => none } ⦄) ∧
      (H.relay = none → (H.plan = none ∨ m.val.length ≠ n → Refuses .Order) ∧
        ∀ plan, H.plan = some plan → m.val.length = n → ((∃ x ∈ m.val, x.val.length ≠ 64) → Refuses .Malformed) ∧
          ∀ (q : Request) (id : Array U8 64#usize) v, q.kid = H.group.kid → q.setup = H.group.setup → q.preparers.val = everyone H.group.profile →
            q.outsiders.val = 0 → bytes q.body.val = body H.names → q.salts.val.map (·.val) = m.val.map (·.val) →
            bytes id.val = rid q [] → seed_engine.relay.Relay.new plan id = .ok v → Host.round H m ⦃ r H' =>
              (∃ out, r = .Ok out ∧ out.val.map (bytes ·.val) = List.replicate n (requestBytes q)) ∧
              H' = { H with plan := none, relay := some v } ⦄)) ∧
    (H.relay = none → Host.impl.names H = .ok none) ∧ ∀ v c, H.relay = some v → seed_engine.relay.Relay.ended v = .ok c →
      Host.impl.names H = .ok (if c then some { H.names with last := v.g } else none)

end Refine.Frazil.Second
