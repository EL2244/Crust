import Refine.SeedEngine.Statement.Run
import Refine.SeedEngine.Statement.Setup
/-! # An honest batch goes through

These claims read no code, and they cover the plans on fields (OnFields), with keys on all sets, no seal, no guards, no parts of replies and one slot if the check folds. They speak of the machine of a target and of the coordinator, step by step: Join, the draws, the sums that a
party forms by itself, a round and Verdict. Messages and replies are listed by rising holders. On other plans (runs, and batches with a
dot, pick, part, mask in a further slot or another ring) no claim shows an honest Join, sum of bits, wire of a kept or input place, form over q, K
or F, term over K or F, bundle of bits or of residues modulo q, round or Verdict of a batch. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Polynomial
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-! ## Keys of one set-up -/
/-- Holder j has the keys k j. All hold one name, two holders hold one pair key, and seeds and keys for covers depend on their set alone. -/
structure Agree (t : keys.Terms) (setup : Bytes) (seed : ℕ → Bytes) (k : ℕ → keys.Keys) : Prop where
  fit : ∀ j < t.n.val, Fit (k j) ∧ (k j).terms = t ∧ (k j).me.val = j ∧ bytes (k j).«name».val = setup
  pairs : ∀ j < t.n.val, ∀ l < t.n.val, l ≠ j → (keyList (k j).pairs)[l]! = (keyList (k l).pairs)[j]!
  seeds : ∀ j < t.n.val, keyList (k j).seeds = (nats (k j).sets.val).map seed
  covers : ∃ cover : ℕ → Bytes, ∀ j < t.n.val, keyList (k j).covers = (nats (k j).crews.val).map cover
/-- **The dealer and an honest set-up give such keys.** -/
def Agrees : Prop := ∀ (t : keys.Terms) (k : ℕ → keys.Keys),
  (∀ d s, (∀ j < t.n.val, Dealt t d s j (k j)) → ∃ setup seed, Agree t setup seed k) ∧
  ∀ κ d s l, κ.Sized → Sound κ t d s → honest κ t d s = .ok l → (∀ j (h : j < l.length), Stocked (k j) l[j]) →
    ∃ setup seed, Agree t setup seed k

/-! ## Points on polynomials -/
/-- The vector holds count elements of the ring. For bits they lie in E and have this many coefficients, so one plane holds 0 and 1.
It holds for bits, residues modulo q, K and F alone, so Typed holds on the other rings only where no such vector is there, and Shares never holds on them. -/
def Vec.Fills (m planes : ℕ) (ring : Ring) (count : ℕ) : Vec → Prop
  | .k l => l.length = count ∧ (ring = .K ∨ ring = .Bit ∧ ∀ y ∈ l, ∃ a < 2 ^ planes, inE m a = y)
  | .f l => l.length = count ∧ ring = .F
  | .q l => l.length = count ∧ ring = .Residue
  | _ => False
/-- Each vector that is there has the ring and the count that the plan gives it. -/
structure Typed (P : Plan) (x : Mem) : Prop where
  points : ∀ w < P.nodes.val.length, (x.points w).There → (x.points w).Fills (deg P) (deg P) (node P w).ring (node P w).count.val
  values : ∀ w < P.nodes.val.length, (x.values w).There → (x.values w).Fills (deg P) 1 (node P w).ring (node P w).count.val
  publics : ∀ p < P.publics.val.length, (x.publics p).There → (x.publics p).Fills (deg P) 1 (shown P p).ring (shown P p).count.val
  handed : ∀ p < P.steps.val.length, (x.handed p).There → (x.handed p).Fills (deg P) 1 (step P p).ring (step P p).count.val
/-- The values y j at the points x j of the holders in S lie on a polynomial of degree at most d with the value v at a. -/
def OnCurve {R : Type} [CommRing R] (x : ℕ → R) (a : R) (S d : ℕ) (y : ℕ → R) (v : R) : Prop :=
  ∃ g : R[X], g.natDegree ≤ d ∧ g.eval a = v ∧ ∀ j ∈ members S, g.eval (x j) = y j
/-- Lane by lane, the vectors y j of the holders in S share the values v in slot s with degree d. -/
def Shares (P : Plan) (ring : Ring) (count s S d : ℕ) (y : ℕ → Vec) (v : Vec) : Prop :=
  v.Fills (deg P) 1 ring count ∧ (∀ j ∈ members S, (y j).Fills (deg P) (deg P) ring count) ∧ ∀ i,
    OnCurve (pointE (deg P)) (slotE P.terms s) S d (fun j => (y j).ks.getD i 0) (v.ks.getD i 0) ∧
    OnCurve (fun j => inF (pointQ j)) (inF (slotQ s)) S d (fun j => (y j).fs.getD i 0) (v.fs.getD i 0) ∧
    OnCurve pointQ (slotQ s) S d (fun j => (y j).qs.getD i 0) (v.qs.getD i 0)
/-- **These notions are those of the code and of the model.** What a store holds is typed, and OnCurve is Points.Shares. -/
def Notions : Prop := (∀ P s x, OnFields P → Stands P s x → Typed P x) ∧
  ∀ n ≤ 32, ∀ (R : Type) [CommRing R] (π : SeedEngine.Points (Fin n) R) (x : ℕ → R), (∀ j, π.x j = x j) →
    ∀ a, ∀ S < 2 ^ n, ∀ d y v, OnCurve x a S d y v ↔ π.Shares a (among n S) d (fun j => y j) v

/-! ## Join -/
/-- **Join passes.** Let all targets join one request. The coordinator answers each with the sum that it kept. The target then draws
sources and masks, unless a value that the link reads is missing, which Safe excludes in the states of Reached, on plans under RunOk and FlowOk. -/
def JoinPasses : Prop := ∀ aes P setup seed k (s : ℕ → name.Salt) q held (x : ℕ → Party) (m : ℕ → Bytes) u, OnFields P →
  Agree P.terms setup seed k → (∀ j ∈ allTargets P, start (k j) (s j) q held P = .ok (x j, m j)) → let id := rid q held
  coordinate P ⟨id, some 0, u⟩ ((allTargets P).map m) = (.ok ((allTargets P).map fun j => (x j).kept), ⟨id, some 1, u⟩) ∧
  ∀ j ∈ allTargets P, (x j).take aes (k j) (x j).kept = .error .missing ∨ ∃ x', (x j).take aes (k j) (x j).kept = .ok (.ok (), x') ∧
    x'.stage = .Ready ∧ x'.g = id ∧ x'.done = 0 ∧ x'.mem.points = (drawn aes P (k j) .Mask id (drawn aes P (k j) .Source id (x j).mem)).points

/-! ## Wires -/
/-- The sum of g over all sets of the family of a region, where g reads the key of the stream of the set. -/
def overAll {R : Type} [AddCommMonoid R] (t : keys.Terms) (setup : Bytes) (seed : ℕ → Bytes) (rid : Bytes) (G : Region) (g : Bytes → R) : R :=
  (((sets t.n.val t.f.val 0).filter (InFamily G.family)).map fun U => g (kappa (seed U) G.stream setup U rid)).sum
/-- The sum of all pieces of the wire n at place a of the region G. -/
def pieceSum (aes : Cipher) (t : keys.Terms) (setup : Bytes) (seed : ℕ → Bytes) (rid : Bytes) (G : Region) (n : Node) (a : ℕ) : Vec :=
  let lanes := List.range n.count.val
  let s := 4 * G.start.val + a
  match n.ring with
  | .Residue => .q (lanes.map fun i => overAll t setup seed rid G fun κ => residueAt aes t.long κ (s + i))
  | .F => .f (lanes.map fun i => overAll t setup seed rid G fun κ => pieceF (residueAt aes t.long κ) s i)
  | _ => .k (lanes.map fun i => overAll t setup seed rid G fun κ => pieceK n.ring (longTape aes t.long κ) (2 * G.start.val + a) i)
/-- **Drawn points share the sum of the pieces** with degree f, and a holder that knows the values holds this sum. -/
def DrawShares : Prop := ∀ aes P setup seed k u rid (x : ℕ → Mem), OnFields P → Agree P.terms setup seed k →
  ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → (region P r.val).stream = u →
    let n := node P w
    let v := pieceSum aes P.terms setup seed rid (region P r.val) n a.val
    (∀ S < 2 ^ P.terms.n.val, Shares P n.ring n.count.val n.slot.val S P.terms.f.val (fun j => (drawn aes P (k j) u rid (x j)).points w) v) ∧
    ∀ j < P.terms.n.val, Owns (region P r.val).family j → (drawn aes P (k j) u rid (x j)).values w = v
/-- **Local operations keep sharing.** The values of a set of at most f holders are shared, and a sum of bits shares the same sum of
the values v, if its operands stand in its slot and all hold the public vectors u. -/
def LocalShares : Prop := ∀ P (x : ℕ → Mem) (v u : ℕ → Vec), OnFields P → ∀ S < 2 ^ P.terms.n.val, ∀ w < P.nodes.val.length,
  let n := node P w
  let out := Shares P .Bit n.count.val n.slot.val S P.terms.f.val fun j => (formed P (x j) w j).points w
  (∀ U, n.op = .OfSet U → (members U.val).card ≤ P.terms.f.val → (v w).Fills (deg P) 1 .Bit n.count.val →
    (∀ j ∈ members S, Knows P w j → (x j).values w = v w) → out (v w)) ∧
  (Local n.op → (∀ U, n.op ≠ .OfSet U) →
    (∀ a ∈ operands n.op, Shares P .Bit (node P a).count.val n.slot.val S P.terms.f.val (fun j => (x j).points a) (v a)) →
    (∀ p ∈ coefficients n.op, (u p).Fills (deg P) 1 .Bit n.count.val ∧ ∀ j ∈ members S, (x j).publics p = u p) → out (linear n v u))
/-- **A form less its mask is shared.** If the wires share the values v with degree f, the points of a form less the mask share the
same expression in v with degree 2f, or f if it has no product. Points that are handed in keep their degree. After the reply e, the wire of an input or kept place
shares the mask plus e, which is the value y for e = y less the mask. -/
def FormShares : Prop := ∀ P (x : ℕ → Mem) (v : ℕ → Vec) slot S, OnFields P → ∀ p < P.steps.val.length,
  let s := step P p
  let On := Shares P s.ring s.count.val slot S
  (∀ a ∈ s.mask, On P.terms.f.val (fun j => (x j).points a.val) (v a.val)) →
  (∀ d h, P.terms.f.val ≤ d → (s.form.elim (On d (fun j => (x j).handed p) h) fun f =>
      (f.products.val ≠ [] → 2 * P.terms.f.val ≤ d) ∧ ∀ w ∈ formWires f, On P.terms.f.val (fun j => (x j).points w) (v w)) →
    On d (fun j => masked (x j).points s ((x j).handed p)) (masked v s h)) ∧
  ∀ a ∈ s.mask, ∀ o ∈ s.out, ∀ y z, y.Fills (deg P) 1 s.ring s.count.val →
    On P.terms.f.val (fun j => (Party.shows P p (y.sub (v a.val), z) (x j)).points o.val) y

/-! ## A round -/
/-- All targets have prepared message r after the digest g, on keys of one set-up, and send m. -/
structure Sending (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (g : Bytes) (x x' : ℕ → Party) (m : ℕ → Bytes) : Prop where
  plain : OnFields P
  keys : ∃ setup seed, Agree P.terms setup seed k
  state : ∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).done + 1 = r ∧ (x j).g = g ∧ (x j).stage = .Prepared ∧ Typed P (x j).mem
  sent : ∀ j ∈ allTargets P, (x j).send aes (k j) = .ok (.ok (m j), x' j)
/-- The sum of the parts of place p before their pads. -/
def partSum (P : Plan) (x : ℕ → Party) (p : ℕ) : Vec :=
  (listed (step P p).senders.val).foldl (fun sum j => sum.add ((x j).part p)) (.zero (step P p).ring (step P p).count.val)
/-- **Pads cancel.** All messages have their lengths and are well formed, and the padded parts of a place add up to the sum of the parts. -/
def PadsCancel : Prop := ∀ aes P k r g x x' m, Sending aes P k r g x x' m → r ≤ rounds P → let M := (allTargets P).map m
  Passes P r M ∧ ∀ i < (places P r).length, let s := step P (places P r)[i]!
    s.packed = none → (∀ c, s.kind ≠ .Cut c) →
      sumOf s.ring s.count.val ((sendersOf P s).map (partIn P r M i)) = some (partSum P x (places P r)[i]!)
/-- **Terms add up to the value.** At a kept, open or loose place, let the points of the form less the mask share e with a degree under
the number of senders. Then the parts add up to e. -/
def TermsAdd : Prop := ∀ P (x : ℕ → Party) e d, OnFields P → ∀ p < P.steps.val.length, let s := step P p
  (s.kind = .Kept ∨ s.kind = .Open ∨ IsLoose s) → (∀ j ∈ members s.senders.val, (x j).plan = P ∧ (x j).me = j) →
  d < (members s.senders.val).card →
  Shares P s.ring s.count.val s.slot.val s.senders.val d (fun j => masked (x j).mem.points s ((x j).mem.handed p)) e → partSum P x p = e
/-- **Bundles open to the values.** If all packed places of the round share their values e with degree 2f, the covers vanish and each
packed place gets its value. -/
def BundlesOpen : Prop := ∀ aes P k r g x x' m (e : ℕ → Vec), Sending aes P k r g x x' m → r ≤ rounds P →
  (∀ p ∈ places P r, let s := step P p; s.packed.isSome →
    Shares P s.ring s.count.val s.slot.val (preparers P) (2 * P.terms.f.val) (fun j => masked (x j).mem.points s .none) (e p)) →
  ∀ i < (places P r).length, (step P (places P r)[i]!).packed.isSome → unpacked P r ((allTargets P).map m) i = e (places P r)[i]!
/-- **A round passes.** The coordinator answers. All targets that get a place read one vector from it, which is the sum of the parts or
the value from the bundles unless the place is cut, and all get the digest of the coordinator. Only the test of a coin can refuse, at a
target that holds claims. -/
def RoundPasses : Prop := ∀ aes P k r g x x' m u, Sending aes P k r g x x' m → r ≤ rounds P → let M := (allTargets P).map m
  ∃ (reply : ℕ → Bytes) (c : Coordinator) (e : ℕ → Vec × Vec),
    coordinate P ⟨g, some r, u⟩ M = (.ok ((allTargets P).map reply), c) ∧ c.next = some (r + 1) ∧
    (∀ i < (places P r).length, let s := step P (places P r)[i]!
      ((∀ c, s.kind ≠ .Cut c) → e i = (if s.packed.isSome then unpacked P r M i else partSum P x (places P r)[i]!, .none)) ∧
      ∀ j ∈ allTargets P, (IsLoose s → Gets s j) → (x' j).openedAt (reply j) i = some (e i)) ∧
    ∀ j ∈ allTargets P, ∀ a, (x' j).take aes (k j) (reply j) = .ok a →
      a.2.g = c.g ∧ a.2.done = r ∧ (a.1 = .ok () ∨ a.1 = .error .Test ∧ (x j).claims ≠ [])

/-! ## Verdict -/
/-- The state of a preparer after it has drawn the blinds, and its blinded sum in ring number i toward the target with rank v. -/
def Party.withBlinds (aes : Cipher) (k : keys.Keys) (x : Party) : Party := { x with mem := drawn aes x.plan k .Blind x.rid x.mem }
def Party.blindedIn (x : Party) (v i : ℕ) : Vec := ((x.plan.folds.val.zip x.claims).map (x.blinded v))[i]!
/-- The blinded sums of all preparers add up to zero, toward each target and in each ring. -/
def Silent (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (x : ℕ → Party) : Prop := ∀ v ∈ ranks P, ∀ i < P.folds.val.length,
  let b (j : ℕ) := ((x j).withBlinds aes (k j)).blindedIn v i
  ∑ j ∈ members (preparers P), (b j).ks.getD 0 0 = 0 ∧ ∑ j ∈ members (preparers P), (b j).fs.getD 0 0 = 0
/-- **Verdict passes** at each target if the blinded sums add up to zero. -/
def VerdictPasses : Prop := ∀ aes P k g x x' m u, Sending aes P k (rounds P + 1) g x x' m → Silent aes P k x →
  ∃ reply : ℕ → Bytes, coordinate P ⟨g, some (rounds P + 1), u⟩ ((allTargets P).map m) =
      (.ok ((allTargets P).map reply), ⟨g, some (rounds P + 2), u⟩) ∧
    ∀ j ∈ allTargets P, ((x' j).finish (reply j)).1 = .ok g ∧ ((x' j).finish (reply j)).2.stage = .Passed

end Refine.SeedEngine.Batch
