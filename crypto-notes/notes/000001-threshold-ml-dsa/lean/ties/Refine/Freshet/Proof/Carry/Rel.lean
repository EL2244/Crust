import Refine.Freshet.Proof.Carry.Run
import Refine.Freshet.Proof.Carry.Joint
import Refine.Freshet.Proof.Carry.Values
/-! # The relation between the code's run and the reduction's run -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

variable (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (g : Group) (κ : Fin Y.U) (l : Party Y)
/-- The true rows of party l from the honest dealer i. -/
def lowTrue (i : Party Y) : Vals := lowOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l)
def highTrue (i : Party Y) : Vals := highOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l)
/-- What party l holds (x), what the reduction holds for it (z), the notes N of the session and the model's process p. -/
structure HeldRel (N : Party Y → Notes Y) (p : Dealing.Process Y.G) (z x : Held) : Prop where
  (same : z.digests = x.digests ∧ z.headers = x.headers ∧ z.links = x.links ∧ z.sieves = x.sieves)
  (sizes : z.low.length = Y.s.n ∧ z.high.length = Y.s.n ∧ x.low.length = Y.s.n ∧ x.high.length = Y.s.n)
  (rows : z.rows = .replicate (Y.s.f + 1) (.replicate (36 * Y.G.V) 0) ∧
    x.rows = .ofFn fun e : Fin (Y.s.f + 1) => rowVals fun v c => (coinsOf T κ l).rows v c e)
  (none : ∀ i, (N l).got i = none → p.got i = none ∧ x.low[i.val]! = [] ∧ x.high[i.val]! = [] ∧ z.low[i.val]! = [] ∧ z.high[i.val]! = [] ∧
    x.links.heard[i.val]! = false)
  (some : ∀ i, ∀ y ∈ (N l).got i, ∃ h m, p.got i = some (y.1, y.2, h, true) ∧ x.low[i.val]! = lowOf h m ∧ x.high[i.val]! = highOf h m ∧
    x.digests[i.val]! = ((List.ofFn fun b => List.ofFn (y.2 b)).take Y.shape.keyLots).flatten ∧ (i ≠ l → x.links.heard[i.val]! = true) ∧
    (∃ front, frontStrings g (N l).sid (i + 1) front ⊆ (N l).hashed ∧ x.headers[i.val]! = headerDig Y.O (N l).sid (i + 1) (front.take g.headerLen) ∧
      front.take 64 = digestsDig Y.O (front.drop (g.headerLen + 7219)) ∧ g.headerLen ≤ front.length ∧
      (i ∈ Y.C → y = ((T (headerPoint g κ i front), scoresIn g (i + 1) front), digestsIn (front.drop (g.headerLen + 7219))))) ∧
    if i ∈ Y.C then z.low[i.val]! = x.low[i.val]! ∧ z.high[i.val]! = x.high[i.val]! else
      h = heldOf T κ i l ∧ m = (coinsOf T κ i).maskAt l ∧ y = DealOut.got (outOf T a.2 κ i) ∧
      z.low[i.val]! = .replicate (Y.shape.low g) 0 ∧ z.high[i.val]! = .replicate (Y.shape.high g) 0 ∧
      ∃ e ∈ (N i).links l, e.sid = (N l).sid ∧ x.sieves[i.val]! = sieve Y.O e.sid (i + 1) (l + 1) e.secret ∧
        (i ≠ l → x.links.back[i.val]! = link Y.O e.sid (i + 1) (l + 1) e.secret))
  (out : x.links.me = l + 1 ∧ ∀ j : Party Y, ∃ e ∈ (N l).links j, e.sid = (N l).sid ∧ x.links.out[j.val]! = link Y.O e.sid (l + 1) (j + 1) e.secret)
  (linked : ∀ i : Party Y, if x.links.heard[i.val]! = true then i ≠ l ∧ pair (N l).sid (i + 1) (l + 1) <+: x.links.back[i.val]!
    else x.links.back[i.val]! = zeros 98)
  (sieved : ∀ i : Party Y, x.links.heard[i.val]! = true → pair (N l).sid (i + 1) (l + 1) <+: x.sieves[i.val]!)
/-- The session of a process. -/
def SessionRel (n : Notes Y) (s : Session) : Prop := s = ⟨g.mark, l + 1, shapeOf (Y.sh κ), n.sid⟩
/-- The first decision: the deal as a value, with the string whose digest the party echoed. -/
def DealRel (n : Notes Y) (p : Dealing.Process Y.G) (counted : List ℕ) (deal : Bytes) (headers : List Bytes) : Prop :=
  ∃ d ∈ n.deal, p.deal = some d ∧ d.Ok ∧ DealIs g ⟨⟨[], 0, Y.shape, []⟩, ⟨[], [], [], [], ⟨0, [], [], []⟩, [], []⟩, counted, deal⟩ n.got d ∧
    deal ∈ n.echoed ∧ ∃ req, Refine.RangeKeys.Spec.numbers (req.drop 32) = counted ∧ 32 ≤ req.length ∧
      deal = dealDig Y.O n.sid req (counted.flatMap (headers[· - 1]!)) ∧ ("freshet/deal", n.sid ++ req ++ counted.flatMap (headers[· - 1]!)) ∈ n.hashed
structure EchoedRel (N : Party Y → Notes Y) (p : Dealing.Process Y.G) (z x : DealEchoed) : Prop where
  (session : SessionRel g κ l (N l) x.session ∧ z.session = x.session) (same : z.counted = x.counted ∧ z.deal = x.deal)
  (held : HeldRel T a g κ l N p z.held x.held) (deal : DealRel g (N l) p x.counted x.deal x.held.headers)
/-- After the spares: the deal is held, the points at the spares are filled in, and the columns are sent. -/
structure SparedRel (t : Kept Y) (m : Dealing.State Y.G) (z x : Spared) : Prop where
  (earlier : EchoedRel T a g κ l (t.notes κ) (m.proc κ l) z.earlier x.earlier) (same : z.sorted = x.sorted ∧ z.base = x.base)
  (sorted : x.sorted = sortAll Y.O g Y.shape x.earlier.deal x.earlier.counted ∧ x.base = x.earlier.counted.take Y.s.t)
  (holds : ∀ d ∈ (t.notes κ l).deal, m.HoldsDeal κ l d)
  (filled : ∀ i : Party Y, i.val + 1 ∈ x.earlier.counted → (i ∈ Y.C → (t.filled κ l)[i.val]! = x.earlier.held.high[i.val]!) ∧
    ∀ b ∈ x.sorted[i.val]!.spare, cut (t.filled κ l)[i.val]! (Y.s.width * b) Y.s.width = cut x.earlier.held.high[i.val]! (Y.s.width * b) Y.s.width)
/-- The second decision. -/
def PlanRel (n : Notes Y) (p : Dealing.Process Y.G) (deal : Bytes) (plan : Plan) (digest : Bytes) : Prop := ∃ π ∈ n.plan, p.plan = some π ∧ π.Ok ∧
  n.deal = some π.deal ∧ plan.passing = .ofFn (fun i => (π.P i).val + 1) ∧ (∀ c, plan.makers = .ofFn fun i => (π.Kd c i).val + 1) ∧
  (∀ c, π.sum c = plan.sums[c.val]!) ∧ (∀ v j, π.rot v j = spin Y.O digest v j) ∧ digest ∈ n.echoed ∧
  ∃ req, digest = planDig Y.O deal req ∧ ("freshet/plan", deal ++ req) ∈ n.hashed ∧ ∃ counted, readPlan g Y.shape counted req = .ok plan
/-- The shares that the model's party adds, for key c and for nonce v. -/
def keyPart (p : Dealing.Process Y.G) (π : Dealing.Plan Y.G) (c : Fin Y.K) : Dealing.Share Y.G :=
  ∑ i, p.packed (π.place (.inl c) i).1 (π.place (.inl c) i).2
def noncePart (p : Dealing.Process Y.G) (π : Dealing.Plan Y.G) (v : Fin Y.G.V) : Dealing.Share Y.G :=
  ∑ i, rot (π.rot v i) (p.packed (π.place (.inr v) i).1 (π.place (.inr v) i).2)
structure OpenedRel (t : Kept Y) (m : Dealing.State Y.G) (z x : Prepare.Opened) : Prop where
  (session : SessionRel g κ l (t.notes κ l) x.session)
  (same : z.session = x.session ∧ z.links = x.links ∧ z.digests = x.digests ∧ z.sorted = x.sorted ∧ z.base = x.base ∧ z.plan = x.plan ∧
    z.digest = x.digest ∧ z.keys.length = x.keys.length ∧ z.nonces.map List.length = x.nonces.map List.length)
  (plan : ∃ π ∈ (t.notes κ l).plan, m.HoldsPlan κ l π ∧ m.HoldsDeal κ l π.deal ∧ π.Ok ∧ π.deal.Ok ∧ let p := m.proc κ l
    x.base = (π.deal.base.sort (· ≤ ·)).map (·.val + 1) ∧ x.nonces.length = π.size ∧ x.digest.length = 64 ∧
    (∀ c, x.plan.makers = .ofFn (fun i => (π.Kd c i).val + 1) ∧ π.sum c = x.plan.sums[c.val]! ∧ ∀ j, let e := π.place (.inl c) j
      x.sorted[e.1.val]!.keys[c.val]! = e.2 ∧ cut x.digests[e.1.val]! (64 * e.2.val) 64 = .ofFn (π.deal.cm e.1 e.2)) ∧
    (∀ c : Fin Y.K, cut x.keys (Y.s.width * c) Y.s.width = addVals (.ofFn (keyPart p π c)) (cut z.keys (Y.s.width * c) Y.s.width)) ∧
    (∀ v : Fin Y.G.V, v.val < π.size → x.nonces[v.val]! = addVals (.ofFn (noncePart p π v)) z.nonces[v.val]!) ∧
    (∀ b : Party Y, x.columns[b.val]! = (if b ∈ π.deal.base then rowVals (p.pt b) else []) ∧
      z.columns[b.val]! = (if b ∈ π.deal.base then rowVals (if b ∈ Y.C then p.pt b else 0) else []) ∧
      (b ∈ π.deal.base → b ∉ Y.C → p.pt b = (heldOf T κ b l).rows ∧ (t.out κ b).isSome)) ∧
    (if l ∈ π.deal.base then z.rows = .replicate (Y.s.f + 1) (.replicate (36 * Y.G.V) 0) ∧
        x.rows = .ofFn fun e : Fin (Y.s.f + 1) => rowVals fun v c => (coinsOf T κ l).rows v c e
      else x.rows = [rowVals fun v c => p.column π.deal v c (Y.G.x l)] ∧
        z.rows = [blend (rowsAt z.columns x.base) (lagrange (points x.base) (l.val + 1 : ℕ)) 0 (36 * Y.G.V)]) ∧
    p.keys = (fun _ => none) ∧ p.table = none ∧ p.rows = none)
  (back : ∀ j ∉ Y.C, x.links.heard[j.val]! = true → ∃ e ∈ (t.notes κ j).links l, e.sid = (t.notes κ l).sid ∧
    x.links.back[j.val]! = link Y.O e.sid (j + 1) (l + 1) e.secret)
  (linked : ∀ i : Party Y, if x.links.heard[i.val]! = true then i ≠ l ∧ pair (t.notes κ l).sid (i + 1) (l + 1) <+: x.links.back[i.val]!
    else x.links.back[i.val]! = zeros 98)
/-- A voter: the true holding x has the model's rows plus the kept offsets, its columns, and its shares plus those of z. -/
structure VoterRel (t : Kept Y) (m : Dealing.State Y.G) (τ : Table) (z x : Holding) : Prop where
  (same : z.me = l + 1 ∧ x.me = l + 1 ∧ z.tab = τ.tab ∧ x.tab = τ.tab ∧ z.first = x.first ∧ z.second = x.second ∧ cut z.bytes 65 32 = cut x.bytes 65 32 ∧
    x.first.length = Y.G.V ∧ x.second.length = Y.G.V)
  (table : τ.Ok ∧ τ.s = Y.s ∧ τ.tab.length = 64 ∧
    τ.terms = (shapeOf (Y.sh κ)).terms (List.ofFn fun c => (PK.of a (t.keys κ l c)).encode).flatten ∧ (κ, l, τ.tab ++ τ.terms.bytes) ∈ t.vouched)
  (plan : ∃ π r, m.HoldsDeal κ l π.deal ∧ let p := m.proc κ l
    p.plan = some π ∧ p.table = some (fix 64 τ.tab, entriesOf τ) ∧ (∀ c, p.keys c = some (t.keys κ l c)) ∧
    τ.base = (π.deal.base.sort (· ≤ ·)).map (·.val + 1) ∧ (if l ∈ π.deal.base then r = (coinsOf T κ l).rows else p.rows = some r) ∧
    ∀ v : Fin Y.G.V, (∀ c : Fin 4, ∃ row : Fin (Y.s.f + 1) → F, Locks.evalRow row = Locks.evalRow (r v c) + t.rows κ l v c ∧
        x.parts τ v c 1 = .ok (.ofFn row, τ.base.map fun b => ((partyAt Y b).map fun b => p.pt b v c).getD 0)) ∧
      List.ofFn (x.keyShare τ v) = addVals (.ofFn (keyPart p π (Dealing.keyOf v))) (.ofFn (z.keyShare τ v)) ∧
      ∀ e ∈ entriesOf τ v, List.ofFn (x.nonceShare τ v) = addVals (.ofFn (noncePart p π e.1)) (.ofFn (z.nonceShare τ v)))
  (first : ∀ v : Fin Y.G.V, match t.sent κ l false v with
    | none => (m.proc κ l).v1 v = none
    | some u => u = ([], plain, []) ∧ (m.proc κ l).v1 v = none ∨
        τ.placeOf u.1 = .ok v ∧ u.2.1 = .ofFn (T (.g (.digest (τ.tab ++ u.1))) : Dig) ∧ (m.proc κ l).v1 v = some (u.1, fix 64 u.2.1, fix 32 u.2.2) ∧
        ∃ h', { x with first := .replicate Y.G.V (zeros 64), second := [] }.notarize (tabled a T κ (t.notes κ l).sid (cut x.bytes 65 32) 0 fun _ _ => none) τ u.1 = .ok (u.2.2, h'))
  (second : ∀ v : Fin Y.G.V, match t.sent κ l true v with
    | none => (m.proc κ l).v3 v = none
    | some u => u = ([], plain, []) ∧ (m.proc κ l).v3 v = none ∨ τ.placeOf u.1 = .ok v ∧ (m.proc κ l).v3 v = some u.1 ∧ ∀ o : Spec.Opened, let O := tabled a T κ (t.notes κ l).sid (cut x.bytes 65 32) 0 fun _ _ => none
        o.message = u.1 → o.dig = digest O τ.tab u.1 → (∃ ch, o.challenge O τ = .ok ch ∧ ch.mu = u.2.1) →
          ∃ h', { x with first := [], second := .replicate Y.G.V (zeros 64) }.finalize O τ u.1 o = .ok (u.2.2, h'))
/-- The model's process has not yet voted, and not yet gone past the named steps. -/
def Before (p : Dealing.Process Y.G) (deal plan : Bool) : Prop := (deal = false → p.deal = none) ∧ (plan = false → p.plan = none) ∧
  p.keys = (fun _ => none) ∧ p.table = none ∧ p.rows = none
/-- The process of party l in session κ, in the game (x) and in the reduction (z). -/
def Lifts (t : Kept Y) (m : Dealing.State Y.G) : Local → Local → Prop := let n := t.notes κ l; let p := m.proc κ l; fun
  | .idle, .idle => ¬ m.dealt κ l ∧ (∀ i, n.got i = none ∧ p.got i = none) ∧ Before p false false ∧ n.seeds = []
  | .joined z, .joined x => z = x ∧ SessionRel g κ l n x.session ∧ n.seeds = x.seeds ∧ ¬ m.dealt κ l ∧ (∀ i, n.got i = none ∧ p.got i = none) ∧
      Before p false false
  | .dealt z, .dealt x => z = { x with held := z.held } ∧ SessionRel g κ l n x.session ∧ n.seeds = x.seeds ∧
      HeldRel T a g κ l (t.notes κ) p z.held x.held ∧ (∀ i : Party Y, x.verdicts[i.val]! = 0 ↔ (n.got i).isSome) ∧ Before p false false ∧
      (n.got l).isSome
  | .checked z, .checked x => z.session = x.session ∧ SessionRel g κ l n x.session ∧ HeldRel T a g κ l (t.notes κ) p z.held x.held ∧ Before p false false
  | .echoed z, .echoed x => EchoedRel T a g κ l (t.notes κ) p z x ∧ Before p true false
  | .spared z, .spared x => SparedRel T a g κ l t m z x ∧ Before p true false
  | .planned z, .planned x => SparedRel T a g κ l t m z.earlier x.earlier ∧ z.plan = x.plan ∧ z.digest = x.digest ∧
      PlanRel g n p x.earlier.earlier.deal x.plan x.digest ∧ Before p true true
  | .opened z, .opened x => OpenedRel T g κ l t m z x
  | .voter τ z, .voter τ' x => τ = τ' ∧ VoterRel T a κ l t m τ z x
  | .gone, .gone => True
  | _, _ => False
/-- What a party took from dealer i, under a header with the digest hd. -/
def Took (n : Notes Y) (i : Party Y) (hd : Bytes) : Prop := ∃ front, frontStrings g n.sid (i + 1) front ⊆ n.hashed ∧
  hd = headerDig Y.O n.sid (i + 1) (front.take g.headerLen) ∧ front.take 64 = digestsDig Y.O (front.drop (g.headerLen + 7219)) ∧
  g.headerLen ≤ front.length ∧ n.got i = some (if i ∈ Y.C then
    ((T (headerPoint g κ i front), scoresIn g (i + 1) front), digestsIn (front.drop (g.headerLen + 7219))) else DealOut.got (outOf T a.2 κ i))
/-- A string hashed for a decision stands for the noted value, which the model's party echoed as its deal or plan. -/
def Decided (n : Notes Y) (deal : Option (Dealing.Deal Y.G)) (plan : Option (Dealing.Plan Y.G)) : Prop :=
  (∀ x, ("freshet/deal", x) ∈ n.hashed → ∃ d ∈ n.deal, deal = some d ∧ n.sid.length = 64 ∧ ∃ (req : Bytes) (hd : ℕ → Bytes) (y : DealEchoed),
    32 ≤ req.length ∧ y.counted = Refine.RangeKeys.Spec.numbers (req.drop 32) ∧ g.s.Rising y.counted ∧ x = n.sid ++ req ++ y.counted.flatMap hd ∧
    y.deal = bytesG Y.O "freshet/deal" x 64 ∧ DealIs g y n.got d ∧ ∀ i : Party Y, i.val + 1 ∈ y.counted → Took T a g κ n i (hd (i + 1))) ∧
  ∀ x, ("freshet/plan", x) ∈ n.hashed → ∃ π ∈ n.plan, plan = some π ∧ n.deal = some π.deal ∧ ∃ (x' req : Bytes) (counted : List ℕ) (y : PlanEchoed),
    ("freshet/deal", x') ∈ n.hashed ∧ x = bytesG Y.O "freshet/deal" x' 64 ++ req ∧ readPlan g Y.shape counted req = .ok y.plan ∧
    y.digest = bytesG Y.O "freshet/plan" x 64 ∧ PlanIs y π.deal π
/-- Before both echoes a party may note anything but a string for a decision. -/
theorem Decided.early {n n' : Notes Y} (h : Decided T a g κ n none none) {more : List (String × Bytes)} (e : n'.hashed = more ++ n.hashed)
    (hm : ∀ y ∈ more, y.1 ≠ "freshet/deal" ∧ y.1 ≠ "freshet/plan") : Decided T a g κ n' none none := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> rcases List.mem_append.1 (e ▸ hx) with c | c
  · exact absurd rfl (hm _ c).1
  · obtain ⟨_, _, c, _⟩ := h.1 x c; cases c
  · exact absurd rfl (hm _ c).2
  · obtain ⟨_, _, c, _⟩ := h.2 x c; cases c
section Facts
variable (s : State Y) (t : Kept Y) (m : Dealing.State Y.G) (i : Party Y)
abbrev NamedAt : Prop := (t.notes κ i).seeds ≠ [] → s.hall.names κ = some (t.notes κ i).sid ∧ (t.notes κ i).sid.length = 64
abbrev LinksAt : Prop := ∀ j, ∀ e ∈ (t.notes κ i).links j, i ∉ Y.C ∧ m.dealt κ i ∧ t.out κ i = some (outOf T a.2 κ i) ∧ e.sid = (t.notes κ i).sid ∧
    e.sid.length = 64
abbrev OutAt : Prop := ∀ o ∈ t.out κ i, i ∉ Y.C ∧ o = outOf T a.2 κ i
/-- A genuine dealing passes at its receiver and gives the true points. -/
abbrev PassesAt : Prop := ∀ j, j ∉ Y.C → i ≠ j → ∀ e ∈ (t.notes κ i).links j, ∀ seed, e.parcel ≠ [] → Y.O.decaps seed (e.parcel.take 1568) = e.secret →
    receive (tabled a T κ e.sid [] 0 (.any [streamMark e.sid e.secret i j (s.streams κ i j), e.leaves i j,
        weightMark (T (.weights κ i (outOf T a.2 κ i).hd))])) g (shapeOf (Y.sh κ)) e.sid (i + 1) (j + 1) (e.front.take g.headerLen) e.parcel seed =
      .ok ⟨lowTrue T κ j i, highTrue T κ j i, link Y.O e.sid (i + 1) (j + 1) e.secret, sieve Y.O e.sid (i + 1) (j + 1) e.secret⟩ ∧
    e.front.drop (g.headerLen + 7219) = ((List.ofFn fun b => List.ofFn ((outOf T a.2 κ i).cm b)).take Y.shape.keyLots).flatten
/-- An echoed digest is that of a hashed string, and the model's party holds the matching value. -/
abbrev EchoedAt : Prop := ∀ d ∈ (t.notes κ i).echoed, ∃ e ∈ (t.notes κ i).hashed, d = bytesG Y.O e.1 e.2 64 ∧
    (e.1 = "freshet/deal" ∧ (m.proc κ i).deal = (t.notes κ i).deal ∧ (t.notes κ i).deal.isSome ∨
      e.1 = "freshet/plan" ∧ (m.proc κ i).plan = (t.notes κ i).plan ∧ (t.notes κ i).plan.isSome)
abbrev DecidedAt : Prop := Decided T a g κ (t.notes κ i) (m.proc κ i).deal (m.proc κ i).plan
/-- Columns between honest parties: the bytes are the true values under the game's pad, and the part of corrupt dealers under the reduction's. -/
abbrev ColumnsAt : Prop := ∀ j, j ∉ Y.C → (t.notes κ i).columns j ≠ [] → ∃ d e y, m.HoldsDeal κ i d ∧ j ∉ d.base ∧ (t.notes κ i).links j = some e ∧
    (∀ b ∈ d.base, b ∉ Y.C → (m.proc κ i).pt b = (heldOf T κ b i).rows) ∧
    let key := link Y.O e.sid (i + 1) (j + 1) e.secret; let v := fun v c => (m.proc κ i).column d v c (Y.G.x j)
    y.length = 36 * Y.G.V ∧ (t.notes κ i).columns j = pack y ++ stamp Y.O key (pack y) ∧ (m.proc κ j).inbox i = some v ∧
      subVals y (s.pads κ i j) = rowVals v ∧ (s.pads κ i j).length = 36 * Y.G.V ∧ subVals y (t.pads κ i j) = t.parts κ i j ∧
      (t.pads κ i j).length = 36 * Y.G.V ∧ fieldsOf (t.parts κ i j) = fun v c => ∑ b ∈ d.base.filter (· ∈ Y.C),
        Locks.lag Y.G.x d.base b (Y.G.x j) * (m.proc κ i).pt b v c
abbrev FinalsAt : Prop := ∀ v M u, (m.proc κ i).v3 v = some M → (m.proc κ i).keys (Dealing.keyOf v) = some u → (i, (PK.of a u).encode, M) ∈ s.finals
/-- No vote comes before the table. -/
abbrev UnvotedAt : Prop := (m.proc κ i).table = none → (m.proc κ i).v1 = (fun _ => none) ∧ (m.proc κ i).v3 = (fun _ => none) ∧
    t.sent κ i = fun _ _ => none
/-- Each vote of the game is the one that the reduction keeps for its place, and the game notes each notarize vote of the model. -/
abbrev VotesAt : Prop := (∀ b M, (κ, i, b, M) ∈ s.votes → M ≠ [] ∧ ∃ u ∈ t.sent κ i b (Y.view M), u.1 = M) ∧
    (∀ b p, (κ, i, b, p) ∈ s.plains → t.sent κ i b p = some ([], plain, [])) ∧
    ∀ v M d c, (m.proc κ i).v1 v = some (M, d, c) → (κ, i, false, M) ∈ s.votes
/-- The facts on party i of a session that outlast its process. -/
structure Lasting : Prop where
  (named : NamedAt κ s t i) (links : LinksAt T a κ t m i) (out : OutAt T a κ t i) (passes : PassesAt T a g κ s t i) (echoed : EchoedAt κ t m i)
  (decided : DecidedAt T a g κ t m i) (columns : ColumnsAt T κ s t m i) (finals : FinalsAt a κ s m i)
  (unvoted : UnvotedAt κ t m i ∧ VotesAt κ s t m i)
/-- The facts on a session that outlast its processes. -/
structure SessionFacts : Prop where (apart : Apart (t.notes κ)) (each : ∀ i, Lasting T a g κ s t m i)
/-- A reserved string that party i signed is a join, its vouch or its notarize vote. -/
abbrev SignedAt (b : Bytes) : Prop := (∃ κ, (t.notes κ i).seeds ≠ [] ∧
        b = stringOf g (i + 1) (joinBody Y.O (t.notes κ i).sid (i + 1) ((t.notes κ i).keys g i))) ∨
      (∃ e ∈ t.vouched, e.2.1 = i ∧ b = stringOf g (i + 1) (13 :: g.m.hash ++ e.2.2)) ∨
      ∃ κ v M d c, ∃ e ∈ t.vouched, e.1 = κ ∧ e.2.1 = i ∧ (m.proc κ i).v1 v = some (M, d, c) ∧ Y.view M = v.val ∧
        d = T (.g (.digest (e.2.2.take 64 ++ M))) ∧ b = stringOf g (i + 1) (statement (e.2.2.take 64) (.ofFn c) M)
/-- A vouch is that of an honest party with a table, for the kept keys. -/
abbrev VouchedAt (e : Fin Y.U × Party Y × Bytes) : Prop := e.2.1 ∉ Y.C ∧ (∃ tab : Dig, e.2.2 = .ofFn tab ++
      ((shapeOf (Y.sh e.1)).terms (List.ofFn fun c => (PK.of a (t.keys e.1 e.2.1 c)).encode).flatten).bytes ∧
      ∀ c, (e.2.1, (PK.of a (t.keys e.1 e.2.1 c)).encode ++ (.ofFn tab ++ zeros c)) ∈ m.vouched) ∧ (m.proc e.1 e.2.1).table ≠ none
/-- The vouches of the game are those of the reduction, and a digest of a table belongs to one session. -/
abbrev Vouches : Prop := s.vouched = t.vouched.map (·.2.2) ∧
    (∀ e ∈ t.vouched, ∀ e' ∈ t.vouched, e.2.2.take 64 = e'.2.2.take 64 → e.1 = e'.1) ∧ ∀ e ∈ t.vouched, VouchedAt a t m e
variable {T a g κ s t m} (h : SessionFacts T a g κ s t m)
include h
theorem SessionFacts.named : NamedAt κ s t i := (h.each i).named
theorem SessionFacts.links : LinksAt T a κ t m i := (h.each i).links
theorem SessionFacts.out : OutAt T a κ t i := (h.each i).out
theorem SessionFacts.passes : PassesAt T a g κ s t i := (h.each i).passes
theorem SessionFacts.echoed : EchoedAt κ t m i := (h.each i).echoed
theorem SessionFacts.decided : DecidedAt T a g κ t m i := (h.each i).decided
theorem SessionFacts.columns : ColumnsAt T κ s t m i := (h.each i).columns
theorem SessionFacts.finals : FinalsAt a κ s m i := (h.each i).finals
theorem SessionFacts.unvoted : UnvotedAt κ t m i := (h.each i).unvoted.1
theorem SessionFacts.votes : VotesAt κ s t m i := (h.each i).unvoted.2
end Facts
/-- No two sessions bear one name. -/
def Hall.Named {α : Type} (H : Hall Y α) : Prop := ∀ κ κ' x, H.names κ = some x → H.names κ' = some x → κ = κ'
/-- The three states agree, as long as all links hold and the reduction has not stopped. -/
structure Rel (s : State Y) (t : Kept Y) (m : Dealing.State Y.G) : Prop where
  (ok : Y.Ok) (running : ¬ t.Stopped) (whole : ¬ s.broke) (notes : s.notes = t.notes) (names : s.hall.names = t.hall.names)
  (pool : s.hall.pool.map (fun e => (e.1, e.2.read)) = t.hall.pool) (members : s.group.map (fun grp => membersOf grp.members) = t.members)
  (idle : s.group = none → s.hall.pool = [] ∧ (∀ κ l, s.hall.proc κ l = .idle ∧ t.hall.proc κ l = .idle) ∧ m = .empty ∧
    t = { (Kept.start : Kept Y) with signed := t.signed } ∧ s.streams = (fun _ _ _ => []) ∧ (s.finals = [] ∧ s.votes = [] ∧ s.plains = []) ∧
    ∀ e ∈ t.signed, ¬ Reserved e.1 e.2)
  (group : ∀ grp ∈ s.group, let g := groupOf Y a grp
    GroupIs grp g ∧ g.m.frame = .ofFn Y.frame ∧ g.m.hash.length = 64 ∧ g.m.keys.length = 1952 * Y.s.n ∧ (∀ i ∉ Y.C, keyAt g.m.keys i = (k i).1) ∧
    (∀ e ∈ s.hall.pool, e.2.Good g ∧ (e.2.read = .gone ∨ ∃ x, e.2.read = .greeted x ∧ x.me = e.1 + 1)) ∧
    (∀ κ l, (s.hall.proc κ l).Good g ∧ (l ∉ Y.C → Lifts T a g κ l t m (t.hall.proc κ l) (s.hall.proc κ l).read)) ∧
    (∀ κ, SessionFacts T a g κ s t m) ∧ ∀ i b, (i, b) ∈ t.signed → Reserved i b → SignedAt T g t m i b)
  (corrupt : ∀ κ, ∀ i ∈ Y.C, t.notes κ i = .empty ∧ t.out κ i = none)
  (vouched : Vouches a s t m) (fair : ¬ s.fooled) (truly : ¬ s.misled) (single : s.hall.Named)
/-- While the relation holds, no party has voted twice. -/
theorem Rel.once {T : Y.Table} {a k s t m} (h : Rel T a k s t m) : ¬ s.Twice := by
  rintro ⟨κ, i, b, M, hM, c⟩
  cases hg : s.group with
  | none => rw [(h.idle hg).2.2.2.2.2.1.2.1] at hM; cases hM
  | some grp =>
    obtain ⟨v, w, -⟩ := ((h.group grp hg).2.2.2.2.2.2.2.1 κ).votes i
    obtain ⟨ne, u, hu, rfl⟩ := v b M hM
    rcases c with c | ⟨M', ne', c, e⟩
    · cases (w b _ c).symm.trans hu; exact ne rfl
    · obtain ⟨-, u', hu', rfl⟩ := v b M' c
      rw [e] at hu'
      cases hu.symm.trans hu'; exact ne' rfl
theorem Rel.unvouched {T : Y.Table} {a k s t m} (h : Rel T a k s t m) : ∀ e ∈ t.vouched, (m.proc e.1 e.2.1).table ≠ none :=
  fun e he => (h.vouched.2.2 e he).2.2
/-- The reduction answers the move y as the game does, or a link fails, or it stops. -/
def Follows (y : Move Y) : Prop := ∀ s t m, Rel T a k s t m → s.sound →
  Coupled (fun u v => ¬ u.2.sound ∨ v.1.2.Stopped ∨ u.1 = v.1.1 ∧ Rel T a k u.2 v.1.2 v.2) 1 0
    (Common.fixed (fun _ => ()) (host T a k y s)) (below T a k (relay a (fun i => (k i).1) y t) m)

end Refine.Freshet.Whole
