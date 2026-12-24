import Graupel.Flat.Statement.Claim
import Graupel.Proof.UpPadSpec
import Common.Hops.Statement.Boxes
/-! # Flat Graupel: the games from the real game to sums over honest signers, and the hops between them -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold
open Common.Hop (once)
open Graupel.Proof
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {Q' : Type} {R : Q' → Type}

/-! ## The game with random functions -/
def Apart (l : List (HashInput E)) : Prop := ∀ x ∈ l, ∀ y ∈ l, F.hash x = F.hash y → x = y
/-- Openers of the coin are fresh draws, and all other values under keys of honest parties come from random functions. -/
def freshly : (c : PrfCall) → Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) c.Ans
  | (_, .coins _ _ .opener _) => sample (unif Opener)
  | c => call (Sum.inr (Sum.inr c))
/-- The game is lost at a collision of the hash. If strict holds, it is also lost if the forged message has the μ of
another message on which an honest party ran R1. -/
def ideal (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  playing F T N C Cell.dist ora (listing F C ora freshly) [] fun f g l => do
    let b ← verdict F T N ora f g
    let μ (m : Bytes) := digest (fun x => ora (.inl (.inner (.inl (.H x))))) g.log.pub.pk m
    let own ← μ f.msg
    let others ← (g.log.events.filterMap fun
      | .step _ _ (.inl (.sign r)) (.keyShares _) _ => if r.msg = f.msg then none else some r.msg | _ => none).mapM μ
    pure (b && decide (Apart F l ∧ (strict → own ∉ others)))

/-! ## The acts on shares -/
/-- The value at party j of the polynomial with 1 at 0 and 0 at each corrupt party. -/
def away (j : Party) : ZQ := ∏ c ∈ C, (1 - Ring.inverse ((c.val + 1 : ℕ) : ZQ) * (j.val + 1 : ℕ))
/-- The dealer's keys, the table and a sharing z of 0. -/
structure Dealt where (κ : Keys) (table : Table) (z : Party → RQ)
def Dealt.share (d : Dealt) (j : Party) : RQ := away C j • ringElement d.κ.ok + d.z j
def Dealt.origin {β : Type} (d : Dealt) (b : β) (k : Fin 7) (S : Finset Party) (j : Party) : Origin β :=
  ⟨d.table, b, k, S, j, d.share C j⟩
def dealing (up : (z : Top) → Prog Q' R z.Ans) : Prog Q' R Dealt := do
  let κ ← keyGen (fun z => up (.inr z)) F.name; pure ⟨κ.1, κ.2, ← sample (zeroShares T)⟩
/-- The cell of a party's noise. -/
abbrev noiseCell (j : Party) (string : Seed) (m : Masked) (c : Context) : PrfCall := ((j, j), .coins j string (.noise m) c)
section
variable (d : Dealt) (up : (z : Top) → Prog Q' R z.Ans) (draw : (c : PrfCall) → Prog Q' R c.Ans)
  (pad : (m : Masked) → Context → Finset Party → Party → Prog Q' R m.Pad) (j : Party) (x : Place E)
def noised (m : Masked) (c : Context) (v : RQ → Fin m.size → ZQ) : Prog Q' R (Fin m.size → ℤ) :=
  noisy E (d.origin C x.block x.k x.signers j) m (v (d.share C j)) <$> draw (noiseCell j x.string m c)
def halved (y : Fin (5 * 256 + 6 * 256) → ℤ) : Pair := (fun i => y (i.castAdd _), fun i => y (i.natAdd _))
def dithered : Prog Q' R Pair := halved <$> noised C d draw j x .w x.first (nonceValues E d.table x.block x.k x.signers j)
def sendW : Prog Q' R (Vec 6 Fq) := do
  let y ← dithered C d draw j x; (Common.image d.table.A y + ·) <$> pad .w x.first x.signers j
def sendKey (c : Context) : Prog Q' R KeyShare := do
  let y ← noised C d draw j x .key c (keyValues E x.block x.k x.signers j)
  (fun v i => y i + v i) <$> pad .key c x.signers j
def sendValue (c : Context) (o : Pick) : Prog Q' R ValueShare := do
  let y ← noised C d draw j x .value c fun s => valueValues x.signers j s (E.value j d.table.toTable x.block x.k o.2)
  (y 0 + ·) <$> pad .value c x.signers j
def sendLast (m : Mark) : Prog Q' R (LockShare × ResponseShare) := do
  let B ← matrices (fun z => up (.inner z)) x.name x.id m.pick.1 m.report m.value
  let f ← noised C d draw j x .lock m.lock fun s => lockValues E x.block x.k x.signers j s B.1 B.2
    (E.products d.table x.block x.k j m.pick.2 m.report m.value)
  let z ← noised C d draw j x .response m.response fun s => responseValues E d.table x.block x.k x.signers j s m.pick.2
  let y ← dithered C d draw j x
  let v ← pad .lock m.lock x.signers j; let w ← pad .response m.response x.signers j
  pure (fun π => (if π.val < lockLength #x.signers then (f π : ZMod (2 ^ 11)) else 0) + v π,
    fun i => (2 ^ 8 * (modq y.1 i).val : ℕ) + z i + w i)
end
/-- The hashed inputs, and each last message with its party, signers and mark. -/
structure Notes (E : Evaluator) where (listed : List (HashInput E)) (closed : List (Party × Finset Party × Mark))
/-- The values μ of true marks that all honest signers have sent. -/
def Notes.freed (l : Notes E) (κ : Keys) : List Bytes :=
  (l.closed.filter fun e => decide (e.2.2.Holds κ ∧ ∀ k ∈ e.2.1 \ C, (k, e.2) ∈ l.closed)).map (·.2.2.μ)
/-- The requests, where lot answers the calls on commitments with a state σ. -/
def sending {σ : Type} (d : Dealt) (lot : (x : Commit.Call seals) → σ → Prog Q' R (x.Reply × σ))
    (up : (z : Top) → Prog Q' R z.Ans) (draw : (c : PrfCall) → Prog Q' R c.Ans)
    (pad : (m : Masked) → Context → Finset Party → Party → Prog Q' R m.Pad) :
    (x : Op E) → Notes E × σ → Prog Q' R (x.Reply × Notes E × σ)
  | .ora z, s => (fun y => (y.1, s.1, y.2)) <$> lot (.ora z) s.2
  | .hash x, s => pure (F.hash x, { s.1 with listed := x :: s.1.listed }, s.2)
  | .coin n j _ tid, s => (handle n).elim (pure (none, s)) fun h =>
      (fun y => (y.1.map (·.1), s.1, y.2)) <$> lot (.lot h (tid, j) none) s.2
  | .reveal n .., s => (handle n).elim (pure (none, s)) fun h => (fun y => (y.1, s.1, y.2)) <$> lot (.opens h) s.2
  | .test tid j c o, s => (fun y => (y.1, s.1, y.2)) <$> lot (.test (tid, j) c o) s.2
  | .fix _ j _ _ x, s => (·, s) <$> sendW C d draw pad j x
  | .opens j x c .., s => (·, s) <$> sendKey C d draw pad j x c
  | .tell j x c _ o, s => (·, s) <$> sendValue C d draw pad j x c o
  | .close j x m, s => (·, { s.1 with closed := (j, x.signers, m) :: s.1.closed }, s.2) <$> sendLast C d up draw pad j x m
def ending (d : Dealt) (up : (z : Top) → Prog Q' R z.Ans) (o : Signer.Output) (l : Notes E) : Prog Q' R Bool :=
  (· && decide (Apart F l.listed)) <$> Signer.forges d.table.pk (fun y => up (.inner (.inl (.H y)))) (l.freed C d.κ) o
abbrev Caller (E : Evaluator) := Table × (Party → RQ) → Prog (Op E) Op.Reply Signer.Output
/-- The dealer and the acts on shares, over the game on commitments. -/
def shares : Layer (Table × (Party → RQ)) (Op.Reply (E := E)) Signer.Output Unit (Commit.Call.Reply seals) Bool :=
  let lot (x : Commit.Call seals) : Prog (_ ⊕ PrfCall) (Two (Commit.Call.Reply seals) PrfCall.Ans) x.Reply := call (Sum.inl x)
  let up (z : Top) := lot (.ora (.inl z))
  { σ := Dealt × Notes E × Unit, Z := PrfCall, V := PrfCall.Ans, ν c := c.2.dist
    first _ := (fun d => ((d.table, d.z), d, ⟨[], []⟩, ())) <$> dealing F T up
    host x s := (fun r => (r.1, s.1, r.2)) <$> sending F C s.1 (fun x u => (·, u) <$> lot x) up (fun c => call (Sum.inr c))
      (fun m c S j => (fun v => ∑ k, Up.signed j k (v k)) <$> each 128 fun k =>
        if j ∈ S \ C ∧ k ∈ (S \ C).erase j then call (Sum.inr ((min j k, max j k), PrfInput.pad (min j k) (max j k) m c)) else pure 0) x s.2
    last o s := ending F C s.1 up o s.2.1 }
/-- One entry for each masked value. -/
abbrev Pads := Vec 6 Fq × KeyShare × ValueShare × LockShare × ResponseShare
instance : Fintype Pads := inferInstance
def Masked.read : (m : Masked) → Pads → m.Pad
  | .w, p => p.1 | .key, p => p.2.1 | .value, p => p.2.2.1 | .lock, p => p.2.2.2.1 | .response, p => p.2.2.2.2
abbrev pads : Up.Pad.Setup :=
  { X := (Masked × Context) × Finset Party, M := Masked × Context, V := Pads, name := Prod.fst, hon x := x.2 \ C
    clash x y := x.1 = y.1 ∧ x ≠ y }
abbrev Cells := PrfCall ⊕ Top ⊕ Commit.Own seals
abbrev Cells.Ans : Cells → Type := Two PrfCall.Ans (Commit.Low seals)
/-- The same acts over the game on pads, with late openers. The run is lost if a commitment clashes. -/
def middle : Layer (Table × (Party → RQ)) (Op.Reply (E := E)) Signer.Output Unit (fun _ : (pads C).X × Party => Pads) Bool :=
  let up (z : Top) : Prog (((pads C).X × Party) ⊕ Cells) (Two (fun _ => Pads) Cells.Ans) z.Ans := call (Sum.inr (Sum.inr (Sum.inl z)))
  { σ := Dealt × Notes E × Commit.Late seals, Z := Cells, V := Cells.Ans
    ν := laws (fun c => c.2.dist) (laws Top.dist (Commit.Own.dist seals))
    first _ := (fun d => ((d.table, d.z), d, ⟨[], []⟩, .start _, fun _ => none)) <$> dealing F T up
    host x s := (fun r => (r.1, s.1, r.2)) <$> sending F C s.1
      (fun x u => (Commit.lastHost seals x u).via fun z => call (Sum.inr (Sum.inr z))) up (fun c => call (Sum.inr (Sum.inl c)))
      (fun m c S j => m.read <$> call (Sum.inl (((m, c), S), j))) x s.2
    last o s := (· && !s.2.2.1.clash) <$> ending F C s.1 up o s.2.1 }

/-! ## Sums on the shares -/
/-- The honest parties of S, in rising order. -/
def honest (S : Finset Party) : Fin #(S \ C) → Party := (S \ C).orderEmbOfFin rfl
namespace Dealt
variable (d : Dealt) (α : Streams) (k : Fin 7)
/-! The plaintexts of the five sums over their moduli. -/
def clear : Clear := generate (seedOf d.κ.sk) α
def armed (c : Challenge) : Lock.Picked := let v := rejectionTest (d.clear α).1 k c d.κ.s d.κ.Γ; ⟨0, v.1, v.2⟩
def plainW (i : Fin (5 * 256 + 6 * 256)) : ℝ := let c := scaledNonce (nonce (d.clear α).1 k)
  Fin.append c.1 c.2 i / q + Fin.append (0 : Vec 5 ℝ) (fun i => ((wProduct d.table.wMatrix (gateKey (d.clear α).1 k) i).val : ℝ) / P) i
def plainKey (n : Fin 42) : ℝ := (gateKey (d.clear α).1 k n).val / P
def plainValue (c : Challenge) (_ : Fin 1) : ℝ := (d.armed α k c).v.val / P4
def plainLock (size : ℕ) (B : (Fin 4 → LockMatrix) × LastStream) (c : Challenge) (r : Report) (v' : Fin P4) (π : Fin 1408) : ℝ :=
  Lock.mask (Fin.snoc B.1 0) d.κ.g ((d.armed α k c).delta v') 0 (π.castLE (by decide)) +
    lastTerm B.2 (d.κ.g 4) ((d.armed α k c).rejected v') (gateKey (d.clear α).1 k - r.key) (π.castLE (by decide)) +
    signCode size (unlockKey (d.clear α).2 k) π
def plainZ (c : Challenge) (i : Fin (5 * 256)) : ℝ :=
  (scale c d.κ.s.1 i : ℤ) / q + (zProduct d.table.zMatrix (unlockKey (d.clear α).2 k) i).val / P4
end Dealt
variable (E) in
/-- The sums, where total x b m c v r gives the honest signers' summed noisy values v on the block b. r is the plaintext
over its modulus, which the real sums do not read. -/
def summing (d : Dealt) (up : (z : Top) → Prog Q' R z.Ans) (total : Sums.Fix → E.Block → (m : Masked) →
    Context → (Party → RQ → Fin m.size → ZQ) → (Fin m.size → ℝ) → Prog Q' R (Fin m.size → ℤ)) : Sums.Code R (Vec 5 Fq) :=
  let block (x : Sums.Fix) := Sums.block E C d.table x
  { up := up
    piece _ := sample (unif Digest)
    shown x α := (fun y => (Common.image d.table.A (halved y), modq (halved y).1)) <$>
      total x (block x α) .w ⟨x.τ.1, x.τ.2, 0⟩ (nonceValues E d.table (block x α) x.k x.signers) (d.plainW α x.k)
    keyed h c _ _ := (fun y i => y i) <$>
      total h.x (block h.x h.α) .key c (keyValues E (block h.x h.α) h.x.k h.x.signers) (d.plainKey h.α h.x.k)
    told h c _ o := (fun y => y 0) <$> total h.x (block h.x h.α) .value c (fun j s => valueValues h.x.signers j s
      (E.value (Sums.lead C h.x.signers) d.table.toTable (block h.x h.α) h.x.k o.2)) (d.plainValue h.α h.x.k o.2)
    skip _ _ := pure ()
    closed h m agreed := let S := h.x.signers; let b := block h.x h.α; let k := h.x.k; do
      let B ← matrices (fun z => up (.inner z)) h.x.τ h.id m.pick.1 m.report m.value
      let f ← if agreed then total h.x b .lock m.lock (fun j s => lockValues E b k S j s B.1 B.2
          (E.products d.table b k (Sums.lead C S) m.pick.2 m.report m.value)) (d.plainLock h.α k #S B m.pick.2 m.report m.value)
        else pure 0
      let z ← total h.x b .response m.response (fun j s => responseValues E d.table b k S j s m.pick.2) (d.plainZ h.α k m.pick.2)
      pure (fun π => if π.val < lockLength #S then (f π : ZMod (2 ^ 11)) else 0, fun i => (2 ^ 8 * (h.y i).val : ℕ) + z i) }
variable (E) in
/-- Each honest signer adds noise to its values on its share. -/
def added (d : Dealt) (draw : (c : PrfCall) → Prog Q' R c.Ans) (x : Sums.Fix) (b : E.Block) (m : Masked) (c : Context)
    (v : Party → RQ → Fin m.size → ZQ) (_ : Fin m.size → ℝ) : Prog Q' R (Fin m.size → ℤ) :=
  let j := honest C x.signers
  (fun u => ∑ a, noisy E (d.origin C b x.k x.signers (j a)) m (v (j a) (d.share C (j a))) (u a)) <$>
    each _ fun a => draw (noiseCell (j a) (x.strings (j a)) m c)
/-- The values μ of true marks among the agreed locks. -/
def freedOf (κ : Keys) (l : List Mark) : List Bytes := (l.filter fun m => decide (m.Holds κ)).map (·.μ)
/-- A layer that answers requests for sums with the dealer's keys, by total. ok is a further test on the keys. -/
def summer {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q' ⊕ Z) (Two R V) z.Ans)
    (total : Dealt → Sums.Fix → E.Block → (m : Masked) → Context → (Party → RQ → Fin m.size → ZQ) → (Fin m.size → ℝ) →
      Prog (Q' ⊕ Z) (Two R V) (Fin m.size → ℤ)) (ok : Keys → Prop) :
    Layer (Table × (Party → RQ)) Sums.Call.Reply Signer.Output Unit R Bool where
  σ := Dealt × Sums.Tries (Vec 5 Fq)
  Z := Z
  V := V
  ν := ν
  first _ := (fun d => ((d.table, d.z), d, .start)) <$> dealing F T up
  host x s := (fun r => (r.1, s.1, r.2)) <$> (summing E C s.1 up (total s.1)).serve E caps T C s.1.table x s.2
  last o s := (· && decide (ok s.1.κ)) <$>
    Signer.forges s.1.table.pk (fun y => up (.inner (.inl (.H y)))) (freedOf s.1.κ s.2.closed) o
/-- The sums with noise read from cells below. -/
def holders := summer F T C (R := PrfCall.Ans) Top.dist (fun z => call (Sum.inr z))
  (fun d => added E C d fun c => call (Sum.inl c)) fun _ => True
/-- The game on sums, with fresh noise. -/
def sums : Game (Table × (Party → RQ)) Sums.Call.Reply Signer.Output :=
  summer F T C Top.dist (fun z => call (Sum.inr z)) (fun d => added E C d fun c => sample c.2.dist) fun _ => True
end Graupel.Flat
