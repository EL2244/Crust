import Refine.Nilas.Statement.Seeded
import Refine.Nilas.Proof.Game.Plan
import Common.Hops.Main
/-! # The plan of the proof on the streams of draws

The game is split into a core, which runs the crate on bytes that it is given, and a box that gives them. The real box reads the
streams. The ideal box draws fresh bytes, and draws each hidden value when it is shown. -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function MeasureTheory
open Refine.Nilas.Code

/-! ## The box -/
/-- A call of a stream, the draw of the next share under the hidden input `h`, a draw of a nonce of run `ℓ`, and the hidden input
`h` with the hedges of its runs. -/
inductive Ask | ask (s : Spot) | share (h : ℕ) (r : Bytes) | nonce (ℓ : ℕ) (r : Bytes) | «show» (h : ℕ)
abbrev Ask.Reply : Ask → Type | .show _ => Dig × (ℕ → Dig) | _ => Fresh
def Ask.isAsk : Ask → Bool | .ask _ => true | _ => false
structure Desk where (shares nonces : List (ℕ × Bytes × Fresh)) (shown : List ℕ)
def hedgeOf (D : Fresh) : Dig := fun j => D ⟨48 + j.val, by omega⟩
variable (weak : Bool) (K : ℕ)
def Desk.Share (d : Desk) (h : ℕ) (r : Bytes) : Prop :=
  d.shares.length < K ∧ h < K ∧ place weak false ≤ r.length ∧ h ∉ d.shown ∧ ∀ e ∈ d.shares, (e.1, e.2.1) ≠ (h, r)
def Desk.Nonce (d : Desk) (ℓ : ℕ) (r : Bytes) : Prop :=
  (∃ e ∈ d.shares[ℓ]?, e.1 ∉ d.shown) ∧ 64 ≤ r.length ∧ ∀ e ∈ d.nonces, (e.1, e.2.1) ≠ (ℓ, r)
def Desk.Under (d : Desk) (h ℓ : ℕ) : Prop := ∃ e ∈ d.shares[ℓ]?, e.1 = h
def Desk.bytes (d : Desk) (ℓ : ℕ) : Fresh := (d.shares[ℓ]?).elim 0 (·.2.2)
def realHost : (x : Ask) → Desk → Prog Cell Cell.Ans (x.Reply × Desk)
  | .ask s, d => .ask (.inl s) fun y => .ret (y, d)
  | .share h r, d => if d.Share weak K h r then .ask (.inr h) fun n => .ask (.inl (false, put (place weak false) n r)) fun D =>
      .draw (unif Dig) fun hedge => .ret (patch D hedge, { d with shares := d.shares ++ [(h, r, D)] }) else .ret (0, d)
  | .nonce ℓ r, d => if d.Nonce ℓ r then .ask (.inl (true, put 64 (hedgeOf (d.bytes ℓ)) r)) fun D =>
      .ret (D, { d with nonces := (ℓ, r, D) :: d.nonces }) else .ret (0, d)
  | .show h, d => if h < K then .ask (.inr h) fun n =>
      .ret ((n, fun ℓ => if d.Under h ℓ then hedgeOf (d.bytes ℓ) else 0), { d with shown := h :: d.shown }) else .ret (0, d)
def real : Game Unit Ask.Reply Bool := box Cell.law ⟨[], [], []⟩ (realHost weak K) fun _ => True

abbrev Names := Bool → List (ℕ × Dig)
def nameOf (l : List (ℕ × Dig)) (k : ℕ) : Dig := ((l.find? (·.1 = k)).map (·.2)).getD 0
def namedAll {Q : Type} {R : Q → Type} : List ℕ → List (ℕ × Dig) → Prog Q R (List (ℕ × Dig))
  | [], l => pure l
  | k :: ks, l => named k l >>= fun r => namedAll ks r.2
/-- The value that a draw put at a cell. -/
def Desk.held (d : Desk) (N : Names) : Bool × ℕ × Bytes → Option Fresh
  | (false, h, r) => (d.shares.zipIdx.find? fun e => e.1.1 = h ∧ e.1.2.1 = r).map fun e => patch e.1.2.2 (nameOf (N true) e.2)
  | (true, ℓ, r) => (d.nonces.find? fun e => e.1 = ℓ ∧ e.2.1 = r).map (·.2.2)
def idealHost : (x : Ask) → Desk × Names → Prog Own (fun _ => Fresh) (x.Reply × Desk × Names)
  | .ask z, s => let o := place weak z.1
    match (s.2 z.1).find? fun e => o + 64 ≤ z.2.length ∧ e.2 = fix 64 (z.2.drop o) with
    | some e => let c := (z.1, e.1, z.2.take o ++ z.2.drop (o + 64))
      (s.1.held s.2 c).elim (.ask (.inr c) fun y => .ret (y, s)) fun y => .ret (y, s)
    | none => .ask (.inl z) fun y => .ret (y, s)
  | .share h r, s => if s.1.Share weak K h r then
      .draw (unif Fresh) fun D => .ret (D, { s.1 with shares := s.1.shares ++ [(h, r, D)] }, s.2) else .ret (0, s)
  | .nonce ℓ r, s => if s.1.Nonce ℓ r then
      .draw (unif Fresh) fun D => .ret (D, { s.1 with nonces := (ℓ, r, D) :: s.1.nonces }, s.2) else .ret (0, s)
  | .show h, s => if h < K then named h (s.2 false) >>= fun n =>
      namedAll ((List.range s.1.shares.length).filter (s.1.Under h ·)) (s.2 true) >>= fun l =>
        .ret ((n.1, fun ℓ => if s.1.Under h ℓ then nameOf l ℓ else 0), { s.1 with shown := h :: s.1.shown },
          fun b => if b then l else n.2) else .ret (0, s)
def ideal : Game Unit Ask.Reply Bool := box (fun _ : Own => unif Fresh) (⟨[], [], []⟩, fun _ => []) (idealHost weak K) fun _ => True
/-- Two steps that hide names lead from the real box to the ideal one. -/
def Nested : Prop := ∀ (weak : Bool) (K : ℕ) (B : Caller Ask.Reply) (v : Gains), v.Bounds Ask.isAsk B → let μ : ℝ := K / 2 ^ 512
  0 ≤ v.hideX 1 0 μ → 0 ≤ v.hideE 1 0 μ →
  Near ((real weak K).chance B) ((ideal weak K).chance B) (2 * v.hideX 1 0 μ) (2 * v.hideE 1 0 μ + K ^ 2 / 2 ^ 512)

/-! ## The core -/
variable {Y : Setting} (C : Calls Y) (g : Y.Table)
structure Core where (a : Rho × Mat) (ok : Prop) (code : Code.State) (lines : List Line)
abbrev Over := Prog (Ask ⊕ Empty) (Two Ask.Reply Nothing)
def box' (x : Ask) : Over x.Reply := call (R := Two Ask.Reply Nothing) (.inl x)
/-- A step of the game on fresh bytes, at the tables `g`. -/
def step (s : Core) (x : Code.Move Y) : Over (x.Reply × Code.State) := (Code.host C.X (C.O g s.a) x s.code).via fun z => pure (g z)
/-- Commit will give a nonce. -/
def Live (Y : Setting) (s : Code.State) (ℓ : ℕ) : Prop :=
  ∃ r ∈ s.runs ℓ, r.p ∉ s.corrupt ∧ ∃ x ∈ shareOf r.stage, x.made.val < Y.row.cap
def coreHost : (x : Move Y) → Core → Over (x.Reply × Core)
  | .stream z, s => (·, s) <$> box' (.ask z)
  | .code (.offer ..), s => pure (none, s)
  | .code (.commit _), s => pure (none, s)
  | .offer p x i named, s =>
    let O := C.O g s.a; let r := rest named (g (.list (listOf (bytes x.val)).1)) (Nilas.le 1 i.val)
    if weak ∧ (p, r) ∈ s.lines.map fun L => (L.p, L.rest) then pure (none, s) else match s.code.parties[p]? with
    | some ⟨_, lasting, some id⟩ => if p ∉ s.code.corrupt ∧ Listed Y (bytes x.val) i.val (bytes id.public.val) then do
        let seed ← sample (unif Dig); let D ← box' (.share (handle weak p s.code.next) r)
        pure (match @offer (C.X (drawing O seed D)) O.domain (seed, D) lasting p id x i with
          | some (y, some v) => (y, { s with
              code := { s.code with runs := update s.code.runs s.code.next (some v), next := s.code.next + 1 }
              lines := s.lines ++ [⟨p, r, 0, []⟩] })
          | some (y, none) => (y, s)
          | none => (none, { s with code := { s.code with broke := true } }))
      else (fun y => (y.1, { s with code := y.2 })) <$> step C g s (.offer p x i)
    | _ => pure (none, s)
  | .commit ℓ named, s => do
    let seed ← sample (unif Dig)
    let D ← if Live Y s.code ℓ then box' (.nonce ℓ ((s.lines[ℓ]?).elim [] fun L => rest named L.kid (Nilas.le 4 L.seeds.length)))
      else sample (unif Fresh)
    let y := onRun ℓ s.code (@commit (C.X (drawing (C.O g s.a) seed D)) (seed, D))
    pure (y.1, { s with
      code := y.2
      lines := if passed y.1 then s.lines.modify ℓ fun L => { L with seeds := L.seeds ++ [named] } else s.lines })
  | .code (.open ℓ request τ), s => (fun y => (y.1, { s with
      code := y.2
      lines := match s.lines[ℓ]?, (termsOf (bytes request.val)).bind fun e => openOf Y.T ((bytes request.val).drop e.2) with
        | some L, some (S, ds, salt, _) => if passed y.1 then s.lines.modify ℓ fun L' =>
            { L' with kid := g (.key (fix 64 (L.rest.drop 64)) S ds salt (terms τ)) } else s.lines
        | _, _ => s.lines })) <$> step C g s (.open ℓ request τ)
  | .code (.corrupt p), s => do
    let y ← step C g s (.corrupt p)
    match y.1 with
    | none => pure (none, { s with code := y.2 })
    | some v =>
      let n ← if weak then (·.1) <$> box' (.show p) else pure 0
      let out ← ((s.lines.zipIdx.filter (·.1.p = p)).zip v.2.2).mapM fun x =>
        (fun r => x.1.1.drawn weak r.1 (r.2 x.1.2) x.2) <$> box' (.show (handle weak x.1.1.p x.1.2))
      pure (some ({ v.1 with lasting := n }, v.2.1, out), { s with code := y.2 })
  | .code x, s => (fun y => (y.1, { s with code := y.2 })) <$> step C g s x
/-- The core starts as the game on fresh bytes does, and counts a win only if all identities are good. -/
def core (n : ℕ) : Layer ((Rho × Mat) × List Bytes) (Move.Reply (Y := Y)) Output Unit Ask.Reply Bool where
  σ := Core
  Z := Empty
  V := Nothing
  ν := fun z => z.elim
  first _ := do
    let a ← sample (unif (Rho × Mat))
    let coins ← each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
    let made := (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids); let ps := made.getD []
    pure ((a, ps.map Party.key), ⟨a, made.isSome ∧ Good C g a ps, ⟨ps, [], fun _ => none, 0, [], false, []⟩, []⟩)
  host := coreHost weak C g
  last o s := pure (decide (s.ok ∧ @wins Y (C.X (C.O g s.a)) o s.code))

/-- At each table of the model, the game on the streams is the core on the real box. -/
def RealSide : Prop := ∀ (Y : Setting) (C : Calls Y) (weak : Bool) (n U : ℕ) (A : Adversary Y) (g : Y.Table), Y.Ok →
  Streams C.toOutside → (∀ i, (A i).Calls Move.isOffer U) →
  letI : ∀ c : Cell, MeasurableSpace c.Ans := fun _ => ⊤
  ∫⁻ u, Common.fixed g (game weak u C.toOutside g n A) True ∂Measure.infinitePi (fun c => (Cell.law c).toMeasure) ≤
    ENNReal.ofReal ((real weak (n + U)).chance ((core weak C g n).run A)) + n / 2 ^ 256
/-- The core on the ideal box is the game on fresh bytes at the reduction. -/
def IdealSide : Prop := ∀ (Y : Setting) (C : Calls Y) (weak : Bool) (n U : ℕ) (A : Adversary Y) (g : Y.Table), Y.Ok →
  (∀ i, (A i).Calls Move.isOffer U) → ENNReal.ofReal ((ideal weak (n + U)).chance ((core weak C g n).run A)) ≤
    Common.fixed g (Code.game C.toOutside g n (toCode weak A)) True

/-! ## What the core's lines say of its runs -/
def Sound (a : Rho × Mat) (ps : List Party) (s : Code.State) : Prop := ∃ t m, Code.Rel (Y := Y) (C.O g a) ps s t m
/-- One line for each run, with its party, the hash of its list, its key id and the count of its nonces. -/
structure Booked (Y : Setting) (lines : List Line) (s : Code.State) : Prop where
  length : lines.length = s.next
  none : ∀ ℓ, s.runs ℓ = none ↔ s.next ≤ ℓ
  runs : ∀ ℓ, ∀ r ∈ s.runs ℓ, ∃ L ∈ lines[ℓ]?, L.p = r.p ∧ L.rest.length = 129 ∧
    fix 64 (L.rest.drop 64) = fixed 64 r.grp.list.hash.val ∧ L.seeds.length ≤ Y.row.cap ∧
    (∀ x, r.stage = .offer x → L.seeds = []) ∧ (∀ x ∈ shareOf r.stage, fixed 64 x.kid.val = L.kid ∧ x.made.val = L.seeds.length) ∧
    ∀ j, (r.nonces j).isSome ↔ j < L.seeds.length
end Refine.Nilas.Seeded
