import Graupel.Flat.Statement.Game
import Graupel.Flat.Statement.Reductions.Signer
/-! # Flat Graupel's reductions: from sums over honest signers to one ideal signer

Once pads are taken away, the messages on one input show a sum over the honest signers alone. This file gives the
requests for such sums, their rules (Code.serve), and the layer toSigner, which answers them by calls to the ideal
signer. It holds no key and no share of one. -/
noncomputable section
namespace Graupel.Flat.Sums
open Classical Finset Function Common
open Graupel.Proof.Sign (Caps)
open Graupel.Flat.Signer (TopReply)
variable {Q' Y : Type} {R : Q' → Type}

/-- A request for the sum of w in the attempt τ of block number no. strings names each signer's string, which only the
games of the proof read, as they read the contexts in the requests below. -/
structure Fix where (τ : Name) (no : ℕ) (signers : Finset Party) (strings : Party → Seed)
abbrev Fix.k (x : Fix) : Fin 7 := x.τ.2.position
/-- An oracle call, a new batch, and the sums of an attempt. agreed says that all honest signers sent the lock on one input. -/
inductive Call
  | ora (z : Top) | more (x : Signer.Batch) | fix (x : Fix) | opens (τ : Name) (c : Context) (msg : Bytes) (W : Rounded)
  | tell (τ : Name) (c : Context) (r : Report) | close (τ : Name) (m : Mark) (agreed : Prop)
abbrev Call.Reply : Call → Type
  | ora z => z.Ans | more _ => Option Digest | fix _ => Option (Vec 6 Fq) | opens .. => Option KeyShare
  | tell .. => Option ValueShare | close .. => Option (LockShare × ResponseShare)
def Call.isOra : Call → Bool | ora _ => true | _ => false
/-- What an attempt keeps: its first request, the identifier and the streams of its block, and a value y of the code. -/
structure Kept (Y : Type) where (x : Fix) (id : Seed) (α : Streams) (y : Y)
inductive Stage (Y : Type)
  | new | fixed (h : Kept Y) | opened (h : Kept Y) (μ : Bytes) (W : Rounded)
  | told (h : Kept Y) (μ : Bytes) (r : Report) (o : Pick) | over
/-- The blocks' identifiers and streams, the positions used, the stages, and the marks of agreed locks. -/
structure Tries (Y : Type) where
  (blocks : List (Seed × Streams)) (used : List (ℕ × Fin 7)) (stage : Name → Stage Y) (closed : List Mark)
def Tries.start : Tries Y := ⟨[], [], fun _ => .new, []⟩
def Tries.put (t : Tries Y) (τ : Name) (x : Stage Y) : Tries Y := { t with stage := update t.stage τ x }
/-- The parts in which games and the layer differ: the oracles, the last piece of a coin, and the sums. skip runs where the
sum for v is left out. -/
structure Code (R : Q' → Type) (Y : Type) where
  up : (z : Top) → Prog Q' R z.Ans
  piece : Signer.Batch → Prog Q' R Digest
  shown : Fix → Streams → Prog Q' R (Vec 6 Fq × Y)
  keyed : Kept Y → Context → Bytes → Rounded → Prog Q' R KeyShare
  told : Kept Y → Context → Report → Pick → Prog Q' R ValueShare
  skip : Kept Y → Report → Prog Q' R Unit
  closed : Kept Y → Mark → Prop → Prog Q' R (LockShare × ResponseShare)
variable (E : Evaluator) (C : Caps) (T : ℕ) (bad : Finset Party) (table : Table)
/-- The least honest signer, whose build names the ciphertexts of a sum. -/
def lead (S : Finset Party) : Party := (S \ bad).min.getD 0
/-- The block of an attempt in that build. -/
def block (x : Fix) (α : Streams) : E.Block := E.eval (lead bad x.signers) table.toTable α
/-- The rules. A batch within the cap gets a piece of the coin, and its identifiers and streams are read and stored. The
first sum of an attempt needs a new name, an unused position, room under the cap, T or more signers and a block that
passes. The later sums come once each and in order, for a well-formed report with a good challenge. The sum for v may
be left out, as when builds form different encryptions of v, and then the lock is not agreed. The last request's mark
is read for its contexts and its value, and the rules fill in μ, the streams, the pick and the report. -/
def Code.serve (c : Code R Y) : (x : Call) → Tries Y → Prog Q' R (x.Reply × Tries Y) :=
  let H y := c.up (.inner (.inl (.H y)))
  let steer μ W (r : Report) := pick H table.A μ (unmasked table.wMatrix W r.key)
  let close (t : Tries Y) τ (h : Kept Y) (m : Mark) (agreed : Prop) := (fun y => (some y, { t.put τ .over with
    closed := if agreed then m :: t.closed else t.closed })) <$> c.closed h m agreed
  fun
  | .ora z, t => (·, t) <$> c.up z
  | .more x, t => if t.blocks.length + x.extra < C.blocks then do
      let u ← c.piece x; let coin ← c.up (.label (.coin x.tid x.commitments (x.pre ++ u :: x.post)))
      (fun b => (some u, { t with blocks := t.blocks ++ List.ofFn b })) <$> each (x.extra + 1) fun b => do
        let id ← c.up (.label (.blockId coin (b.castLE x.extra.2))); (id, ·) <$> c.up (.label (.streams id))
    else pure (none, t)
  | .fix x, t => match t.blocks[x.no]?, t.stage x.τ with
    | some b, .new => if (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries ∧ T ≤ #x.signers ∧
          E.passes (block E bad table x b.2) then
        (fun r => (some r.1, { t.put x.τ (.fixed ⟨x, b.1, b.2, r.2⟩) with used := (x.no, x.k) :: t.used })) <$> c.shown x b.2
      else pure (none, t)
    | _, _ => pure (none, t)
  | .opens τ x msg W, t => match t.stage τ with
    | .fixed h => do let μ ← digest H table.pk msg; (fun y => (some y, t.put τ (.opened h μ W))) <$> c.keyed h x msg W
    | _ => pure (none, t)
  | .tell τ x r, t => match t.stage τ with
    | .opened h μ W => if r.Formed then steer μ W r >>= fun
        | none => pure (none, t)
        | some o => (fun y => (some y, t.put τ (.told h μ r o))) <$> c.told h x r o
      else pure (none, t)
    | _ => pure (none, t)
  | .close τ m agreed, t => match t.stage τ with
    | .told h μ r o => close t τ h { m with μ := μ, streams := h.α, pick := o, report := r, lock.attempt := τ.2 } agreed
    | .opened h μ W => if m.report.Formed ∧ ¬ agreed then steer μ W m.report >>= fun
        | none => pure (none, t)
        | some o => c.skip h m.report >>= fun _ => close t τ h { m with μ := μ, streams := h.α, pick := o } agreed
      else pure (none, t)
    | _ => pure (none, t)

/-! ## The layer -/
/-- The kind of noise on value i of a message. -/
def draw : Masked → ℕ → NoiseDraw | .w, i => if i < 1280 then .wide else .narrow | .lock, _ => .place | _, _ => .two
variable (S : Finset Party) (z : Party → RQ)
/-- The amount by which the honest signers' sum falls short of the whole phase, scaled to the modulus, less one fresh
rounding coin for each honest signer. v j x is the value of party j on the share x, and party j's share is a public
multiple of the opening key plus z j. It reads public data and z alone. -/
def known (m : Masked) (v : Party → RQ → Fin m.size → ZQ) : PMF (Fin m.size → ℝ) := each _ fun i =>
  (each #(S \ bad) fun _ => roundCoin (draw m i).bits).map fun e =>
    m.modulus * (((∑ j ∈ S, v j 0 - ∑ j ∈ S \ bad, v j (z j)) i).val / realQ) - ∑ a, (e a : ℝ) / 2 ^ (draw m i).bits
/-- The width of the honest signers' summed noise. -/
def width (d : NoiseDraw) : ℝ := d.deviation * √(#(S \ bad) : ℕ)
/-- Their summed noise on the key or on v, centred at minus the amount known. -/
def flood (m : Masked) (v : Party → RQ → Fin m.size → ZQ) : PMF (Fin m.size → ℤ) :=
  (known bad S z m v).bind fun u => each _ fun i => gauss (width bad S .two) (-u i)
/-- The width that is left on z once the errors of the masks are split off. -/
def restWidth : ℝ := √(width bad S .two ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2)
/-- One call to the ideal signer. -/
def below (x : Signer.Call Top Signer.Batch) : Prog (Signer.Call Top Signer.Batch ⊕ Empty) (Two TopReply Nothing) (TopReply x) :=
  call (Sum.inl x)
/-- The code of toSigner. For w, the lock and z it sends the amounts known and the widths below, and the signer draws the
noise. For the key and v it adds noise of its own to the value from below. One honest signer passes the tests on
widths, and a refusal from below counts as 0. -/
def calling : Code (Two TopReply Nothing) Unit where
  up y := below (.ora y)
  piece x := (·.getD 0) <$> below (.more x)
  shown x α := let S := x.signers; let d := (width bad S .wide, width bad S .narrow)
    if w : Rejection.WideEnough d then do
      let u ← sample (known bad S z .w (nonceValues E table (block E bad table x α) x.k S))
      (·.getD 0, ()) <$> below (.use (.fix ⟨x.τ, x.no, d, w, (fun i => u (i.castAdd _), fun i => u (i.natAdd _))⟩))
    else pure 0
  keyed h _ msg W := do
    let gk ← below (.use (.opens h.x.τ msg W))
    (fun y n => (2 ^ 8 * (gk.getD 0 n).val : ℕ) + (y n : ℤ)) <$>
      sample (flood bad h.x.signers z .key (keyValues E (block E bad table h.x h.α) h.x.k h.x.signers))
  told h _ r o := let S := h.x.signers; do
    let v ← below (.use (.tell h.x.τ r))
    (fun y => (2 ^ 8 * (v.getD 0).val : ℕ) + (y 0 : ℤ)) <$> sample (flood bad S z .value fun j x =>
      valueValues S j x (E.value (lead bad S) table.toTable (block E bad table h.x h.α) h.x.k o.2))
  skip h r := (fun _ => ()) <$> below (.use (.tell h.x.τ r))
  closed h m agreed := let S := h.x.signers; let b := block E bad table h.x h.α
    let rest := restDeviation (NoiseDraw.deviation .place) #(S \ bad)
    if w : 0 < rest ∧ 0 < restWidth bad S then do
      let B ← matrices (fun y => below (.ora (.inner y))) h.x.τ h.id m.pick.1 m.report m.value
      let u ← sample (known bad S z .lock fun j x => lockValues E b h.x.k S j x B.1 B.2
        (E.products table b h.x.k (lead bad S) m.pick.2 m.report m.value))
      let u' ← sample (known bad S z .response fun j x => responseValues E table b h.x.k S j x m.pick.2)
      let y ← below (.use (.close ⟨h.x.τ, m.value, agreed, #S, rest, _, w, fun π => u (π.castLE (lockLength_le _)), u'⟩))
      pure (fun π => if h : π.val < lockLength #S then (y.getD 0).1 ⟨π, h⟩ else 0, (y.getD 0).2)
    else pure 0
/-- From sums over honest signers to one ideal signer. The layer expands the table by five oracle calls and draws z, a
sharing of 0. It runs the evaluator on the attempt's block at each step, where an implementation keeps the block. -/
def toSigner (name : Published → Digest) : Layer (Table × (Party → RQ)) Call.Reply Signer.Output Published TopReply Signer.Output where
  σ := (Table × (Party → RQ)) × Tries Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pub := do
    let y := (← expand (fun x => below (.ora (.inr x))) name pub, ← sample (zeroShares T)); pure (y, y, .start)
  host x s := (fun r => (r.1, s.1, r.2)) <$> (calling E bad s.1.1 s.1.2).serve E C T bad s.1.1 x s.2
  last o _ := pure o
end Graupel.Flat.Sums
