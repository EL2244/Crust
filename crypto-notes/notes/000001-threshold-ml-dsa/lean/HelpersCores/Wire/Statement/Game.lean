import HelpersCores.Wire.Statement.Layer
import HelpersCores.Statement.Values
import Mathlib.LinearAlgebra.Lagrange
/-! # Outside helpers on cores, on messages: the game and Theorem 1

This file follows proofs/stored-value-cores.md. The book of the signers and the batch are those of `HelpersCores.Statement.Signers`, whose header holds here but
for the points below. Helpers, points,
shares, the hand-off and the messages of steps 1 to 4 are in the game, on the layer of `Statement.Layer`, and `Q_g` counts all calls of `G`.

**Points, shares and thresholds.** The set `plus` (`C⁺`) of `h` helpers holds the corrupt helpers, and the set `named` of `T - 1` holders holds the corrupt holders. The adversary names their points
and shares, for the keys once before the first hand-off, and for a batch at its first hand-off. It also names the lock keys of corrupt holders. Each other point or share follows from its value
and the named ones, and a corrupt party may see its own (`sees`). So the proof reads both bounds: with one more corrupt party a point would show that reads the value. That a real batch and a
real key generation give points of this form and show no more is their duty, which is granted. One `plus`, one `named` and one rule serve all keys, where
proofs/stored-value-cores.md names `C⁺` for each key, and
the rule reads no name of a key or salt. The premise `w.T = h + 1` ties the range of named masks to `h`, and no proof reads it.

**Messages.** An honest helper hands off once after the pass, and Take needs the hand-off of all honest helpers. Rows, the parts of step 1, `ψ~'` block by block, `ψ~`, subkeys and locks show
as messages. A call of `G` at a seed, a subkey or a cover tells whether it names the true one, at any time. If some call has, the value of `G` shows at no cost (`look`).

**Other forms than in proofs/stored-value-cores.md.** All values lie in one group, so a message also shows pads in the components that it does not use. The row
for `W` holds the whole weighted point, where that file sends coordinate 0. The row for masks is masked modulo `q` and is not packed. `w₁` also shows at the last step 1, with no call of `G`.

**Still ideal or granted.** Key generation, the batch, names, salts, digests, MACs and `F` (step 1 of the proof and `δ_sym`). `G` is a classical random oracle apart from `H`: its values are drawn apart
and tied at a call, targets do not meet, and a part `o_{aj}` under a cover is left out until the cover is named (the first sentence of step 3). All honest parties read one `S`, `R`, `Π`, plan,
`g`, `D` and `J` from one book, helpers test no item, and `kid` is the place of the key (step 6). Streams and pads with a corrupt end, additive errors and the masks of the other helpers of `R` are
known terms, and are left out. So are approvals and the format of `M'`. A label holds the view in place of its digest. The calls of the book after steps 2 and 3 (`opens`) and the release that
`look` asks for serve the claims alone, which the real layer ignores.

**Cost.** `reduce` runs the adversary once, draws `K` keys and searches nothing. It evaluates the rule, the points, the wire maps, the packing and slots of the locks and the named values, so the
claims have content where these are cheap, named values are tables, and `M`, `m`, `n` and the fields are small. -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly Common.Regularity
open Nunatak.Protocol (ModPair)
open NunatakCores (Profile Parties Name Item Plan Request Told View Chal Vault Draw Block onSlot)
open NunatakCores.Plain (Widths Scene Known Ask Seen Adversary Ok keeper newKey bound)
open scoped BigOperators

/-! ## Points -/
section Points
variable {k ι M : Type} [Field k] [AddCommGroup M] [Module k M] (pt : ι → k)
/-- The point of `a` on the sharing of least degree with the value `v` and the points `ν` at `C`. -/
def point (C : Finset ι) (v : M) (ν : ι → M) (a : ι) : M :=
  ∑ o ∈ insertNone C, (Lagrange.basis (insertNone C) (·.elim 0 pt) o).eval (pt a) • o.elim v ν
/-- The weighted points of the members of `R` that lie in `C`. -/
def rest (R C : Finset ι) (ν : ι → M) : M := ∑ a ∈ R ∩ C, weightAt pt R a • ν a
end Points

variable (p : Profile) (Γ : Parties) (L : Locks)
/-- The helpers, the points, the rule for `R` and `Π`, and the wires of `W`. -/
structure Cast where
  (M h : ℕ) (pt : Fin M → Fq) (pt' : Fin M → L.E) (holder : Γ.Party → Fq)
  /-- The corrupt helpers, `C⁺`, and the holders whose shares are named. -/
  (bad plus : Finset (Fin M)) (named : Finset Γ.Party)
  (R : Request p Γ → ℕ → Finset (Fin M)) (panel : Request p Γ → Finset (Fin M))
  /-- The values on the wires, and the map that places them in the elements of the second lock. -/
  (m : ℕ) (enter : High → Fin m → L.E) (place : (Fin m → L.E) →ₗ[L.E] Fin L.n → L.E)
variable {p Γ L} (C : Cast p Γ L)
structure Cast.Ok : Prop where
  points : Injective C.pt ∧ Injective C.pt' ∧ Injective C.holder ∧ (∀ a, C.pt a ≠ 0 ∧ C.pt' a ≠ 0) ∧ ∀ j, C.holder j ≠ 0
  helpers : C.bad ⊆ C.plus ∧ #C.plus = C.h ∧ (∀ r i, #(C.R r i) = C.h + 1) ∧ ∀ r, #(C.panel r) = 2 * C.h + 1
  holders : Γ.C ⊆ C.named ∧ #C.named + 1 = Γ.T
  wires : ∀ W, C.place (C.enter W) = L.top W
abbrev Cast.Helper := Fin C.M

/-! ## The layer -/
abbrev Word := Fin 256 → ZMod 2
/-- Seeds, two vectors of length 5, a vector of length 6, tags, wires, and lock keys. -/
abbrev Cast.U := Word × Vec 5 Fq × Vec 5 Fq × Vec 6 Fq × L.Tag × (Fin C.m → L.E) × L.Key
set_option synthInstance.maxSize 1000 in
instance : Fintype C.U := inferInstanceAs (Fintype (_ × _ × _ × _ × _ × _ × _))
namespace Cast
def five : Vec 5 Fq →+ C.U := .comp (.inr ..) (.inl ..)
def six : Vec 6 Fq →+ C.U := .comp (.inr ..) (.comp (.inr ..) (.comp (.inr ..) (.inl ..)))
def tag : L.Tag →+ C.U := .comp (.inr ..) (.comp (.inr ..) (.comp (.inr ..) (.comp (.inr ..) (.inl ..))))
end Cast
/-- The streams `r_{aj}(ξ)`, the values `V_{aj}`, the streams `r_{aj}(τ_i)`, the values `G(e_a)` and `G(o_a)`, the parts `e_{aj}` and `o_{aj}`, a subkey, and a pair `(g_j, g'_j)`. -/
inductive Row
  | xi (m : Name) (c : Γ.Crew) (a : C.Helper) | stored (α : Name) (c : Γ.Crew) (a : C.Helper) | tag (α : Name) (c : Γ.Crew) (i : Γ.Party) (a : C.Helper)
  | overTop (α : Name) (c : Γ.Crew) (a : C.Helper) | overMask (α : Name) (c : Γ.Crew) (a : C.Helper)
  | top (α : Name) (c : Γ.Crew) (a : C.Helper) | mask (α : Name) (c : Γ.Crew) (a : C.Helper) | sub (α : Name) (a : C.Helper) (j : Γ.Party) | pair (α : Name) (j : Γ.Party)
/-- What a corrupt party holds: the points of a helper for an attempt and for the lock keys of `i`, and the shares of a holder of `s₁` and `σ_i`. -/
inductive Own | points (a : C.Helper) | keys (i : Γ.Party) (a : C.Helper) | share (j : Γ.Party) | sigma (i j : Γ.Party)
/-- The labels of steps 1 to 4. `R` lists honest helpers, `m` is the nonce, and `i` owns the lock. Under `own` a value shows in clear. -/
inductive Label
  | top (α : Name) (c : Γ.Crew) (a : C.Helper) (msg : Bytes) | low (α : Name) (c : Γ.Crew) (A : Mat) (m : Name) (R : Finset C.Helper) (v : Told) (b : p.Slot)
  | resp (α : Name) (c : Γ.Crew) (m : Name) (R : Finset C.Helper) (v : Told) | lock (α : Name) (c : Γ.Crew) (R : Finset C.Helper) (v : Told) (u : ModPair) (i : Γ.Party)
  | own (α : Name) (c : Γ.Crew) (o : Own C)
variable {C}
def Own.Corrupt : Own C → Prop | points a | keys _ a => a ∈ C.bad | share j | sigma _ j => j ∈ Γ.C
def slotHom (b : p.Slot) : Vec 6 Fq →+ Vec 6 Fq := .mk' (onSlot b) fun x y => funext fun i => by simp only [onSlot, Pi.add_apply]; split_ifs <;> simp
def twice (A : Mat) : Vec 5 Fq →+ Vec 6 Fq := .mk' (fun x => 2 • A.app x) fun x y => by rw [app_add, smul_add]
variable (C) (K : ℕ)
/-- The layer for `K` keys. An honest signer stands in as the one holder of a value of `G` under a seed, and as the one sender under `own`. -/
def shape : Shape Γ.Party C.U (Fin K × Row C) (Fin K × Label C) where
  holders r := match r.2 with
    | .xi _ c _ | .stored _ c _ | .tag _ c .. | .top _ c _ | .mask _ c _ => Γ.honest c
    | .overTop _ c _ | .overMask _ c _ => {Γ.hidden c} | .sub _ _ j | .pair _ j => {j}
  secret r := match r.2 with | .top .. | .mask .. | .sub .. | .pair .. => True | _ => False
  test r := match r.2 with
    | .pair .. => C.tag.comp ((AddMonoidHom.fst ..).comp ((AddMonoidHom.snd ..).comp ((AddMonoidHom.snd ..).comp ((AddMonoidHom.snd ..).comp (.snd ..)))))
    | _ => (AddMonoidHom.inl ..).comp (.fst ..)
  members l := match l.2 with | .top _ c .. | .low _ c .. | .resp _ c .. | .lock _ c .. => Γ.honest c | .own _ c _ => {Γ.hidden c}
  reads l := match l.2 with
    | .top .. | .own .. => []
    | .low α c A m R _ b => R.toList.map (fun a => ((l.1, .xi m c a), C.six.comp ((slotHom b).comp ((twice A).comp ((AddMonoidHom.fst ..).comp (.snd ..)))))) ++
        R.toList.map fun a => ((l.1, .stored α c a), C.six.comp ((slotHom b).comp ((AddMonoidHom.fst ..).comp ((AddMonoidHom.snd ..).comp ((AddMonoidHom.snd ..).comp (.snd ..))))))
    | .resp _ c m R _ => R.toList.map fun a => ((l.1, .xi m c a), C.five.comp ((AddMonoidHom.fst ..).comp (.snd ..)))
    | .lock α c R _ _ i => R.toList.map fun a => ((l.1, .tag α c i a), .id _)
  lead l := match l.2 with
    | .top α c a _ => some (l.1, .top α c a)
    | .lock α c _ _ _ i => if i ∈ Γ.honest c then some (l.1, .pair α i) else none
    | _ => none
variable (Γ L) in
/-- The lock keys of all holders under all keys. -/
abbrev Keys := Fin K × Γ.Party → L.Key
abbrev Step := Op Γ.Party C.U (Fin K × Row C) (Fin K × Label C) (Keys Γ L K)

/-! ## What the adversary names, and the record -/
/-- Shares of `s₁` and of each `σ_i`, the lock keys of corrupt holders, and points of all lock keys. -/
structure ForKey where
  (s : Γ.Party → Vec 5 Fq := 0) (σ : Γ.Party → Γ.Party → Fin 256 → L.F := 0) (keys : Γ.Party → L.Key := 0) (points : Γ.Party → C.Helper → L.Key := 0)
/-- Points of the new nonces and blocks, and of `W` and `m₀/W` for each attempt. -/
structure ForBatch where
  (xi : ℕ → C.Helper → Vec 5 Fq := 0) (block : Block p → C.Helper → Vec 6 Fq := 0) (top : ℕ → C.Helper → Fin C.m → L.E := 0) (joint : ℕ → C.Helper → Vec 5 Fq := 0)
/-- What a call of `G` aims at. -/
inductive Target | top (α : Name) (a : C.Helper) | sub (α : Name) (a : C.Helper) (j : Γ.Party) | mask (α : Name) (a : C.Helper) | cover (α : Name) (j : Γ.Party)
structure Desk where
  (key : Option (ForKey C) := none) (batch : ℕ → Option (ForBatch C) := fun _ => none)
  (handed : Set (ℕ × C.Helper) := ∅) (found : Set (Target C) := ∅)
  /-- `V`, where it has shown on different digests. -/
  vals : Name → Option (Vec 6 Fq) := fun _ => none
variable (p) in
/-- What the honest parties hold of the functionalities: the key, each nonce, the draw of each attempt and its `w₁`. -/
structure Secrets where (s : Pair) (xi : Name → Vec 5 Fq) (draw : Name → Draw p) (top : Name → Known p → High)
/-- All that is public of an attempt. -/
structure Front where
  (crew : Γ.Crew) (plan : Plan p) (κ : Scene p) (R panel : Finset C.Helper) (key : ForKey C)
  (xi : C.Helper → Vec 5 Fq) (x : C.Helper → Vec 6 Fq) (top : C.Helper → Fin C.m → L.E) (joint : C.Helper → Vec 5 Fq)
variable {C K} (w : Widths) (H : Bytes → Out) (Q : ℕ) (pub : Public) (z : Secrets p) (B : Book p Γ) (D : Desk C)
def Target.name : Target C → Name | top α _ | sub α .. | mask α _ | cover α _ => α
def Target.row (c : Γ.Crew) : Target C → Row C | top α a => .top α c a | sub α a j => .sub α a j | mask α a => .mask α c a | cover α j => .pair α j
variable (C) in
/-- `R` of a nonce. -/
def helpers (m : Name) : Finset C.Helper := B.requests[m.1]?.elim ∅ (C.R · m.2)
def Desk.points (n : ℕ) : ForBatch C := (D.batch n).getD {}
def front (α : Name) : Option (Front C) := do
  let r ← B.requests[α.1]?; let κ ← B.rounds α; let π := r.plan α.1 α.2
  pure ⟨r.crew, π, κ, helpers C B π.nonce, C.panel r, D.key.getD {}, (D.points π.nonce.1).xi π.nonce.2,
    fun a i => (D.points (π.block (p.slot i)).1.1).block (π.block (p.slot i)) a i + (16 • κ.D) i, (D.points α.1).top α.2, (D.points α.1).joint α.2⟩

/-! ## Inputs and claims -/
namespace Front
variable (X : Front C) (A : Mat)
def offset : Vec 6 Fq := StagedHelpers.offset A X.κ.arc.g
def lockKey (κ : Γ.Party → L.Key) (i : Γ.Party) : L.Key := if i ∈ Γ.C then X.key.keys i else κ i
/-- The weighted product of the points of `a` for a tag. -/
def product (a : C.Helper) (K : L.Key) (ξ : Vec 5 Fq) (x : Vec 6 Fq) (W : Fin C.m → L.E) : L.Tag :=
  (weightAt C.pt X.panel a • ∑ n, K.1 n * L.pack (ξ, x) n, weightAt C.pt' X.panel a * ∑ n, K.2 n * C.place W n)
/-- The row of `a` for masks, from `8 m̂ + u`. The first member of `R` outside `C⁺` is the hidden helper. -/
def masks (a : C.Helper) (rel : Vec 5 ℤ) : C.U := (0, if (X.R \ C.plus).min = a then modq fun i => rel i % (8 * w.W) else 0,
  weightAt C.pt X.R a • point C.pt C.plus (modq fun i => rel i / (8 * w.W)) X.joint a, 0, 0, 0)
def wires (a : C.Helper) (w₁ : High) : C.U := (0, 0, 0, 0, 0, weightAt C.pt' X.R a • point C.pt' C.plus (C.enter (w₁ - turns X.κ)) X.top a, 0)
/-- The weighted share of `j` of a value `v` with the named shares `ν`. -/
def share {M : Type} [AddCommGroup M] [Module Fq M] (v : M) (ν : Γ.Party → M) (j : Γ.Party) : M :=
  weightAt C.holder (Γ.signers X.crew) j • point C.holder C.named v ν j
/-- The known terms in the sums on `ψ`, on `2 A ψ + V` and on the locks of `i`. -/
def knownResp (c : Chal) : Vec 5 Fq := rest C.pt X.R C.bad X.xi + 8 • scale c (rest C.holder (Γ.signers X.crew) Γ.C X.key.s)
def knownLow (c : Chal) : Vec 6 Fq := 2 • A.app (X.knownResp c) + rest C.pt X.R C.bad fun a => X.x a - 2 • A.app (X.xi a) - X.offset A
def knownLock (c : Chal) (i : Γ.Party) : L.Tag := ∑ a ∈ X.panel ∩ C.bad, X.product a (X.key.points i a) (X.xi a) (X.x a) (X.top a) +
  (StagedHelpers.along c (rest C.holder (Γ.signers X.crew) Γ.C (X.key.σ i)), 0)
end Front
/-- The input of a row. -/
def rowIn (r : Row C) (κ : Γ.Party → L.Key) : C.U :=
  let use (α : Name) (f : Front C → Vec 5 Fq → Vec 6 Fq → C.U) (a : C.Helper) := (front B D α).elim 0 fun X =>
    f X (point C.pt C.plus (z.draw α).items.1.xi X.xi a) (point C.pt C.plus ((z.draw α).xi' + 16 • X.κ.D) X.x a)
  match r with
  | .xi m _ a => C.five (weightAt C.pt (helpers C B m) a • point C.pt C.plus (z.xi m) ((D.points m.1).xi m.2) a)
  | .stored α _ a => use α (fun X ξ x => C.six (weightAt C.pt X.R a • (x - 2 • pub.1.2.app ξ - X.offset pub.1.2))) a
  | .tag α _ i a => use α (fun X ξ x => C.tag (X.product a (point C.pt C.plus (X.lockKey κ i).1 (X.key.points i · |>.1) a,
      point C.pt' C.plus (X.lockKey κ i).2 (X.key.points i · |>.2) a) ξ x (point C.pt' C.plus (C.enter (z.top α X.κ.known - turns X.κ)) X.top a))) a
  | .overTop α _ a => use α (fun X _ _ => X.wires a (z.top α X.κ.known)) a
  | .overMask α _ a => use α (fun X _ _ => X.masks w a (z.draw α).release) a
  | _ => 0
/-- The input of signer `j` under a label, beside its streams. -/
def sendIn (j : Γ.Party) (l : Label C) (κ : Γ.Party → L.Key) : C.U := match l with
  | .top .. => 0
  | .low α _ A _ _ v b => (front B D α).elim 0 fun X => C.six (onSlot b (2 • A.app (8 • scale v.chal (X.share (modq z.s.1) X.key.s j))))
  | .resp α _ _ _ v => (front B D α).elim 0 fun X => C.five (8 • scale v.chal (X.share (modq z.s.1) X.key.s j))
  | .lock α _ _ v u i => (front B D α).elim 0 fun X =>
      C.tag ((StagedHelpers.along v.chal (X.share ((X.lockKey κ i).1 * L.pack (8 • modq z.s.1, 16 • pub.1.2.app (modq z.s.1))) (X.key.σ i) j), 0) -
        if j = i then L.tag (X.lockKey κ i) (value X.κ pub.2 v.chal (v.top, u.2, u.1)) else 0)
  | .own α _ o => (front B D α).elim 0 fun X => match o with
    | .points a => (0, point C.pt C.plus (z.draw α).items.1.xi X.xi a, point C.pt C.plus (modq fun i => (z.draw α).release i / (8 * w.W)) X.joint a,
        point C.pt C.plus ((z.draw α).xi' + 16 • X.κ.D) X.x a, 0, point C.pt' C.plus (C.enter (z.top α X.κ.known - turns X.κ)) X.top a, 0)
    | .keys i a => (0, 0, 0, 0, 0, 0, point C.pt C.plus (X.lockKey κ i).1 (X.key.points i · |>.1) a, point C.pt' C.plus (X.lockKey κ i).2 (X.key.points i · |>.2) a)
    | .share j => C.five (point C.holder C.named (modq z.s.1) X.key.s j)
    | .sigma i j => (0, 0, 0, 0, 0, 0, point C.holder C.named ((X.lockKey κ i).1 * L.pack (8 • modq z.s.1, 16 • pub.1.2.app (modq z.s.1))) (X.key.σ i) j, 0)
/-- The told values are those that have shown. -/
def Agrees (α : Name) (v : Told) (u : ModPair) : Prop := (v.top, u.2, u.1) = B.truth α
/-- The sum of all inputs under a label, from values that have shown. -/
def claim : Label C → Option C.U
  | .top .. => some 0
  | .low α _ A _ _ v b => (front B D α).map fun X => C.six (onSlot b ((B.truth α).2.1 + 16 • scale v.chal pub.2 - X.offset A - X.knownLow A v.chal))
  | .resp α _ _ _ v => (front B D α).map fun X => C.five ((B.truth α).2.2 - X.knownResp v.chal)
  | .lock α _ _ v u i => (front B D α).bind fun X =>
      if i ∈ Γ.C then some (C.tag (L.tag (X.key.keys i) (value X.κ pub.2 v.chal (B.truth α)) - X.knownLock v.chal i))
      else if Agrees B α v u then some (C.tag (-X.knownLock v.chal i)) else none
  | .own α _ o => (front B D α).map fun X => match o with
    | .points a => (0, X.xi a, X.joint a, X.x a, 0, X.top a, 0) | .keys i a => (0, 0, 0, 0, 0, 0, X.key.points i a)
    | .share j => C.five (X.key.s j) | .sigma i j => (0, 0, 0, 0, 0, 0, X.key.σ i j, 0)
/-- The weighted point of `V`, from values that have shown. -/
def storedPoint (α : Name) (a : C.Helper) (X : Front C) : C.U :=
  let A := pub.1.2; let c := ((B.replies α (Γ.hidden X.crew)).map (·.chal)).getD 0
  let V := (D.vals α).getD ((B.truth α).2.1 + 16 • scale c pub.2 - X.offset A - 2 • A.app (B.truth α).2.2)
  C.six (weightAt C.pt X.R a • point C.pt C.plus V (fun a => X.x a - 2 • A.app (X.xi a) - X.offset A) a)

/-! ## The moves -/
variable (C) in
inductive Act | row (r : Row C) | send (j : Γ.Party) (l : Label C) | part (r : Row C) (j : Γ.Party) (claim : C.U)
variable (C) in
/-- A call of the game on ideal messages, the names for the key, a hand-off, a call of `G`, the value of `G` at a target that a call has named, and the view of a corrupt party. -/
inductive Move | call (x : Call p Γ L) | name (ν : ForKey C) | hand (n : ℕ) (a : C.Helper) (ν : ForBatch C) | ask (t : Target C) (γ : C.U) | look (t : Target C)
  | sees (α : Name) (o : Own C)
abbrev Move.Reply : Move C → Type | call x => Option x.Reply × List C.U | name _ => Unit | ask .. => Prop | _ => List C.U
def Move.isAsk : Move C → Bool | ask .. => true | _ => false
/-- The calls that messages replace. -/
def Replaced : Call p Γ L → Prop
  | .cover .. | .move _ (.low ..) | .move _ (.resp _) | .move _ (.stored _) | .move _ (.locks ..) | .move _ (.uncover ..) | .move _ (.release _) => True
  | _ => False
variable (C K) in
/-- Code that calls the batch and the layer. -/
abbrev Wired := Prog (Need p Γ L ⊕ Step C K) (Two Need.Reply Op.Reply)
def onBatch {β : Type} (x : Code p Γ L β) : Wired C K β := x.via fun y => call (R := Two Need.Reply Op.Reply) (.inl y)
def onLayer (x : Step C K) : Wired C K x.Reply := call (R := Two Need.Reply Op.Reply) (.inr x)
variable (k : Fin K)
def Act.run : Act C → Wired C K C.U
  | .row r => onLayer (.row (k, r) fun κ => rowIn w pub z B D r fun i => κ (k, i))
  | .send j l => onLayer (.send j (k, l) (fun κ => sendIn w pub z B D j l fun i => κ (k, i)) (claim pub B D l))
  | .part r j T => onLayer (.part (k, r) j T)
def runAll : List (Act C) → Wired C K (List C.U)
  | [] => pure []
  | y :: l => do let o ← y.run w pub z B D k; pure (o :: (← runAll l))
/-- The rows of helper `a` for batch `n`. -/
def handOff (n : ℕ) (r : Request p Γ) (a : C.Helper) : List (Act C) := (List.range r.size).flatMap fun i =>
  (if r.nonce i = none ∧ a ∈ C.R r i then [.row (.xi (n, i) r.crew a)] else []) ++
  (if a ∈ helpers C B (r.plan n i).nonce then [.row (.stored (n, i) r.crew a), .row (.overTop (n, i) r.crew a), .row (.overMask (n, i) r.crew a)] else []) ++
  if a ∈ C.panel r then (Γ.signers r.crew).toList.map fun o => .row (.tag (n, i) r.crew o a) else []
/-- The messages of a move that the book has taken, where `B` is the book after it. -/
def messages (n : ℕ) (x : HelpersCores.Move p Γ) : List (Act C) :=
  let use (i : ℕ) (j : Γ.Party) (f : Front C → Finset C.Helper → Told → List (Act C)) :=
    (front B D (n, i)).elim [] fun X => (B.replies (n, i) j).elim [] (f X (X.R \ C.bad))
  match x with
  | .same (.top i j msg) => (front B D (n, i)).elim [] fun X => (X.R \ C.bad).toList.map fun a => .send j (.top (n, i) X.crew a msg)
  | .bits i j b => use i j fun X R v => [.send j (.low (n, i) X.crew pub.1.2 X.plan.nonce R v b)]
  | .third i j => use i j fun X R v => (List.finRange p.slots).map (fun b => .send j (.low (n, i) X.crew pub.1.2 X.plan.nonce R v b)) ++
      .send j (.resp (n, i) X.crew X.plan.nonce R v) :: R.toList.map fun a => .part (.sub (n, i) a j) j 0
  | .fourth i j u => if B.answers (n, i) j = some u then
      use i j fun X _ v => (Γ.signers X.crew).toList.map fun o => .send j (.lock (n, i) X.crew (X.panel \ C.bad) v u o) else []
  | _ => []
/-- After steps 2 and 3 the book takes note of each sum that may show. -/
def opens (n i : ℕ) : Code p Γ L (Book p Γ × Desk C) := do
  let B ← (List.finRange p.slots).foldlM (fun B b => (·.2) <$> Book.step w H Q pub (.move n (.low i b)) B) B
  let (_, B) ← Book.step w H Q pub (.move n (.resp i)) B
  let (v, B) ← Book.step w H Q pub (.move n (.stored i)) B
  pure (B, v.elim D fun v => { D with vals := update D.vals (n, i) (some v) })
/-- All honest signers have answered step 4 on the true values. -/
def TrueRelease (α : Name) : Prop := ∃ r v u, B.requests[α.1]? = some r ∧ (∀ l ∈ Γ.honest r.crew, B.replies α l = some v ∧ B.answers α l = some u) ∧
  (∀ y, r.Names α.1 α.2 y → y ∈ B.opened α) ∧ Agrees B α v u
/-- One move under the key at place `k`. -/
def step : (x : Move C) → Book p Γ × Desk C → Wired C K (x.Reply × Book p Γ × Desk C)
  | .call x, (B, D) => if Replaced x then pure ((none, []), B, D) else match x with
    | .move n y => do
      let gate := match y with | .take _ => ∀ a ∉ C.bad, (n, a) ∈ D.handed | _ => True
      let (o, B') ← onBatch (if gate then Book.step w H Q pub (.move n y) B else match y with
        | .take j => Book.step w H Q pub (.move n (.same (.fail j))) B | _ => pure (none, B))
      if o = none then pure ((some none, []), B', D) else do
        let (B', D) ← onBatch (match y with | .bits i .. | .third i _ => opens w H Q pub B' D n i | _ => pure (B', D))
        (fun m => ((some o, m), B', D)) <$> runAll w pub z B' D k (messages pub B' D n y)
    | x => (fun r => ((some r.1, []), r.2, D)) <$> onBatch (Book.step w H Q pub x B)
  | .name ν, (B, D) => pure ((), B, { D with key := D.key.getD ν })
  | .hand n a ν, (B, D) => B.requests[n]?.elim (pure ([], B, D)) fun r =>
    if a ∉ C.bad ∧ n ∈ B.passed ∧ (n, a) ∉ D.handed ∧ D.key ≠ none then
      let D := { D with batch := update D.batch n ((D.batch n).getD ν), handed := insert (n, a) D.handed }
      (·, B, D) <$> runAll w pub z B D k (handOff B n r a)
    else pure ([], B, D)
  | .ask t γ, (B, D) => B.requests[t.name.1]?.elim (pure (False, B, D)) fun r =>
    (fun o : Prop => (o, B, if o then { D with found := insert t D.found } else D)) <$> onLayer (.peek (k, t.row r.crew) γ)
  | .look t, (B, D) => if t ∉ D.found then pure ([], B, D) else B.requests[t.name.1]?.elim (pure ([], B, D)) fun r => do
    let use (f : Front C → C.U) := (front B D t.name).elim 0 f
    let acts : List (Act C) ← match t with
      | .top α a => pure [.part (.overTop α r.crew a) (Γ.hidden r.crew) (use fun X => X.wires a (B.truth α).1)]
      | .sub α a j => pure [.part (.stored α r.crew a) j (use (storedPoint pub B D α a))]
      | .cover α j => pure ((helpers C B (r.plan α.1 α.2).nonce \ C.bad).toList.map fun a => .part (.mask α r.crew a) j 0)
      | .mask α a => (fun o => [.part (.overMask α r.crew a) (Γ.hidden r.crew) (use fun X => X.masks w a (o.getD 0))]) <$>
          if TrueRelease B α then Option.join <$> onBatch (need (.old (.release α))) else pure none
    (·, B, D) <$> runAll w pub z B D k acts
  | .sees α o, (B, D) => (·, B, D) <$> runAll w pub z B D k
      (if o.Corrupt ∧ ∃ a, (α.1, a) ∈ D.handed then (front B D α).elim [] fun X => [.send (Γ.hidden X.crew) (.own α X.crew o)] else [])

/-! ## The game -/
variable (p Γ L) in
/-- The cells of `Statement.Locks` stay idle. -/
abbrev Below := Cells Γ L × Seen p × Vault p
variable (C) in
abbrev State := (Book p Γ × Desk C) × Below p Γ L
/-- The batch with no rule. -/
def batch (key : Key) : (y : Need p Γ L) → Below p Γ L → PMF (y.Reply × Below p Γ L)
  | .old x, u => (keeper w H key x u.2).map fun r => (r.1, u.1, r.2)
  | .stored π κ, u => .pure (stored κ key.1.2 (u.2.2.items π), u.1, u.2.1.mark π.Names .shown, u.2.2)
  | .lock y, u => (onCells (fun _ => Cell.ideal) y u.1).map fun r => (r.1, r.2, u.2)
def secrets (key : Key) (u : Below p Γ L) : Secrets p :=
  ⟨key.2, fun m => (u.2.2.nonces m).xi, u.2.1.draw u.2.2, fun α ν => (u.2.1.scene w key.1.2 α ν).top (u.2.1.draw u.2.2 α)⟩
def blank : Secrets p := ⟨0, 0, fun _ => ⟨(⟨0, default, 0⟩, fun _ => ⟨0, default⟩), 0, 0⟩, 0⟩
variable (C K) in
abbrev Player := (Fin K → Public) → Prog (Fin K × Move C) (fun x => x.2.Reply) (Fin K × Bytes × Sig)
variable (expandA : Rho → Mat)
/-- The game with `K` keys, as code on the layer. -/
def play (A : Player C K) : Prog (Step C K) Op.Reply Prop := do
  let key ← sample (each K fun _ => newKey expandA)
  let ((k, msg, σ), st) ← (A fun k => (key k).pub).serve (σ := Fin K → State C) (fun x st =>
    (fun r => (r.1.1, update st x.1 (r.1.2, r.2))) <$> (step w H Q (key x.1).pub (secrets w (key x.1) (st x.1).2) x.1 x.2 (st x.1).1).serve (σ := Below p Γ L) (fun
      | .inl y, u => sample (batch w H (key x.1) y u) | .inr y, u => (·, u) <$> call y) (st x.1).2) fun _ => (({}, {}), fun _ => {}, {}, {})
  pure ((← accepts (fun x => pure (H x)) 55 (key k).pub.pk msg σ) ∧ msg ∉ (st k).1.1.signed)
def wins (A : Player C K) : ℝ := (shape C K).real (unif _) (play w H Q expandA A)

/-! ## The reduction and the claims -/
/-- An adversary in the game of `NunatakCores/Plain`. It guesses a place for its key, runs the other keys itself, and answers all calls on the layer by `sim`,
with no secret. It runs `A` once. -/
def reduce [NeZero K] (A : Player C K) : Adversary p := fun pub => do
  let k ← sample (unif (Fin K)); let key ← sample (each K fun _ => newKey expandA); let pubs := update (fun j => (key j).pub) k pub
  (·.1.2) <$> (A pubs).serve (σ := (Fin K → State C) × Shape.Shown Γ.Party C.U (Fin K × Row C) (Fin K × Label C)) (fun x s =>
    (fun r => (r.1.1, update s.1 x.1 (r.1.2, r.2.1), r.2.2)) <$> (step w H Q (pubs x.1) blank x.1 x.2 (s.1 x.1).1).serve (σ := Below p Γ L × _) (fun
      | .inl y, u => (fun r => (r.1, r.2, u.2)) <$> if x.1 = k then (fun r => (r.1, r.2, u.1.2)) <$> relay pub.1.2 y u.1.1 else sample (batch w H (key x.1) y u.1)
      | .inr y, u => (fun r => (r.1, u.1, r.2)) <$> sample ((shape C K).sim y u.2)) ((s.1 x.1).2, s.2)) (fun _ => (({}, {}), fun _ => {}, {}, {}), {})
/-- At most `Q_g` calls of `G`, over all keys. -/
def Player.Asks (A : Player C K) (Qg : ℕ) : Prop := ∀ pk, (A pk).Calls (·.2.isAsk) Qg
/-- **Theorem 1 on messages,** less `δ_sym`, for `K = n_key` keys and each function in place of the hash and of ExpandA. `bound` is the bracket, with `7/4` for `κ₀/2`. -/
def Unforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (C : Cast p Γ L) (ε : ℝ) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q P K Qg : ℕ)
  [NeZero K] (A : Player C K), Ok p w → w.T = C.h + 1 → Γ.Ok → L.Ok ε → C.Ok → A.Asks Qg → 6 ≤ P →
  wins w H Q expandA A ≤ K * bound w H expandA Q (reduce w H Q expandA A) P + Qg * ε
/-- **In numbers.** At `ε = q^-11` the last term is at most `Q_g/(q^11 - Q_g)`. At `2^64` attempts a key and `2^128` calls, let `η` bound each term of Mask and `δ` the term for the matrix,
both premises on ExpandA. -/
def InNumbers : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (C : Cast p Γ L) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q P K Qg : ℕ)
  [NeZero K] (A : Player C K) (η δ : ℝ), Ok p w → w.T = C.h + 1 → Γ.Ok → L.Ok (1 / q ^ 11) → C.Ok → A.Asks Qg → 6 ≤ P →
  let W := World.plain H expandA; let A' := reduce w H Q expandA A; let B := NunatakCores.Plain.wrap w H expandA Q A'; let prep := NunatakCores.Plain.prep p w
  (Qg < q ^ 11 → wins w H Q expandA A ≤ K * bound w H expandA Q A' P + Qg / (q ^ 11 - Qg)) ∧
  (Q ≤ 2 ^ 64 → Qg ≤ 2 ^ 128 → (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) ≤ δ →
    (∀ k < Q, (∀ copies, |W.mlwe w.mask (NunatakCores.Plain.detach w H expandA Q A' copies k)| ≤ η) ∧ W.mlwe w.mask (prep.test H expandA P B k) ≤ η) →
    wins w H Q expandA A ≤ K * (W.euf65 true P (prep.toStock H expandA P B) + 3 * Q * η + Q * δ + 1 / 2 ^ 235) + 1 / 2 ^ 124)
/-- **Claims are true.** With the true secrets as inputs, each call beside the layer with no key fits: rows and messages add to the values that have shown, and the locks of an honest owner on false values
are hard to guess. -/
def AllFit : Prop := ∀ (p : Profile) (Γ : Parties) (L : Locks) (C : Cast p Γ L) (ε : ℝ) (w : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q K : ℕ) (A : Player C K),
  Γ.Ok → L.Ok ε → C.Ok → ∀ r ∈ (lawWith ((shape C K).late (unif _) ε) (play w H Q expandA A) ({}, {})).support, ¬ r.2.2.unfit
end HelpersCores.Wire
