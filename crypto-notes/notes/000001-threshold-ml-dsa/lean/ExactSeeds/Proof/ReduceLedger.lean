import ExactSeeds.Proof.RulesPlan
import Common.Tools.Coupled
/-! # The ledger of reads

The parties read the values behind the engine through seven kinds of call. A ledger records each call with its answer. It
admits a call only in the order that the rules of the parties keep, and it admits each read once. -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal

/-- The fixed data of one game: the function in place of the hash, the profile, the rule, the matrix and the key. -/
structure Ctx where (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (a : Rho × Mat) (s : Pair)
/-- A place of the low part. -/
abbrev Place := Fin (6 * 256)
namespace Ctx
variable (X : Ctx)
/-- The key is short, and a gate stays far below `q`. -/
structure Ok : Prop where (k1 : size X.s.1 ≤ 4) (k2 : size X.s.2 ≤ 4) (f : X.Γ.f ≤ 127)
abbrev pk : Online.Key := (X.a, image X.a.2 X.s)
/-- `c~` and `c` for a message and high bits. -/
def chal (msg : Bytes) (w : Tops) : Bytes × Chal :=
  let ct := take 48 (X.H (take 64 (X.H (take 64 (X.H (PK.of X.pk.1 X.pk.2).encode) ++ msg)) ++ w1Encode w))
  (ct, sampleInBall (X.H ct))
/-- The largest value of a gate. -/
abbrev B : ℤ := X.Γ.setting.B
/-- `c t₀`. -/
abbrev hint (c : Chal) : Vec 6 ℤ := scale c (low X.pk.2)
end Ctx

/-- A call to the values. Low names the places that show. -/
inductive VCall (X : Ctx)
  | go (b : ℕ) (r : BatchReq X.Γ.N) (z : X.ρ.Z) (named : ℕ → Vec 6 ℤ)
  | spoil (b : ℕ) (r : BatchReq X.Γ.N)
  | settle (a : Name) (msg : Bytes)
  | shift (a : Name) (side : Bool) (c : Chal) (δ : PerSlot (ℕ → Fp))
  | mark (a : Name) (side : Bool) (w : Tops) (c : Chal) (v : PerSlot Fp)
  | low (a g : Name) (w : Tops) (c : Chal) (P : Finset Place)
  | release (a : Name) (c : Chal)
variable {X : Ctx}
/-- The answers. Settling gives the high bits. Low gives its new places, and the band once all places show. -/
abbrev VCall.Ans : VCall X → Type
  | .go .. => Unit
  | .spoil .. => Option X.ρ.Spoils
  | .settle .. => Tops
  | .shift .. => PerSlot Fp
  | .mark .. => PerSlot (ZMod 2)
  | .low .. => Vec 6 Fq × Vec 6 Fq
  | .release .. => Vec 5 Fq

/-- The record of the calls so far. A batch is `used` once something has read an output of it. -/
structure Ledger (X : Ctx) where
  batch : ℕ → Option (BatchReq X.Γ.N × X.ρ.Z × (ℕ → Vec 6 ℤ))
  spoils : ℕ → Option (Option X.ρ.Spoils)
  used : ℕ → Prop
  owner : Name → Option Name
  settled : Name → Option (Bytes × Tops)
  shift : Name → Bool → Option (Chal × PerSlot (ℕ → Fp) × PerSlot Fp)
  mark : Name → Bool → Option (Tops × Chal × PerSlot Fp × PerSlot (ZMod 2))
  low : Name → Option Name
  shown : Name → Place → Option Fq
  whole : Name → Option (Vec 6 Fq × Vec 6 Fq)
  response : Name → Option (Vec 5 Fq)

namespace Ledger
def empty (X : Ctx) : Ledger X :=
  ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none, fun _ => none, fun _ _ => none, fun _ _ => none,
    fun _ => none, fun _ _ => none, fun _ => none, fun _ => none⟩
variable (L : Ledger X)
/-- The request of a batch that went on. -/
def req (b : ℕ) : Option (BatchReq X.Γ.N) := (L.batch b).map (·.1)
/-- The kept and the fresh part of an attempt. -/
def parts (a : Name) : Name × Name := (L.req a.1).elim default (·.attempts.getD a.2 default)
/-- `a` is an attempt of a batch that went on. -/
def Att (a : Name) : Prop := ∃ r, L.req a.1 = some r ∧ a.2 < r.attempts.length
/-- `x` is a new item of a batch that went on. -/
def Made (k : Item) (x : Name) : Prop := ∃ r, L.req x.1 = some r ∧ x.2 < newOf r k
/-- The adversary's summands of a gate. -/
def named (g : Name) : Vec 6 ℤ := (L.batch g.1).elim 0 (·.2.2 g.2)
/-- The attempt is the newest on its kept part. -/
def Owns (a : Name) : Prop := ∃ y, L.owner y = some a
/-- Shift and Mark ran on this side with no error, on true replies, and all marks were 0. -/
def Clean (a : Name) (side : Bool) : Prop := ∃ m w v, L.settled a = some (m, w) ∧
  L.shift a side = some ((X.chal m w).2, 0, v) ∧ L.mark a side = some (w, (X.chal m w).2, v, 0)
/-- The places of Low that have shown, with the new values `y` on `P`. -/
def merge (a : Name) (P : Finset Place) (y : Vec 6 Fq) : Place → Option Fq :=
  fun k => (L.shown a k).or (if k ∈ P then some (y k) else none)
/-- The same as a vector, with 0 at the other places. -/
def merged (a : Name) (P : Finset Place) (y : Vec 6 Fq) : Vec 6 Fq := fun k => (L.merge a P y k).getD 0
/-- The places on which Band may open. -/
def doubtOf (a : Name) (w : Tops) (c : Chal) (V : Vec 6 Fq) : Finset Place :=
  if L.Clean a true ∧ Banded X.B w (X.hint c) (lift V) then doubt X.B w (X.hint c) (lift V) else ∅

/-- The calls that the ledger admits. -/
def Allowed : VCall X → Prop
  | .go b r _ named => L.batch b = none ∧ (∀ g k, 0 ≤ named g k ∧ named g k ≤ X.Γ.f * 1023) ∧ (∀ k, (partsOf r k).Nodup) ∧
      (∀ k, ∀ x ∈ partsOf r k, if x.1 = b then x.2 < newOf r k else L.Made k x ∧ L.spoils x.1 = none) ∧
      (∀ x ∈ partsOf r .kept, ∀ a, L.owner x = some a → X.Γ.carry = true ∧ L.spoils a.1 = none ∧ L.shift a true = none) ∧
      ∀ x ∈ partsOf r .fresh, ∀ a, L.Att a → (L.parts a).2 ≠ x
  | .spoil b r => L.req b = some r ∧ L.spoils b = none ∧ ¬ L.used b
  | .settle a _ => L.Att a ∧ L.spoils a.1 = none ∧ L.Owns a ∧ L.settled a = none
  | .shift a side _ _ => L.settled a ≠ none ∧ L.Owns a ∧ (side = true → L.mark a false ≠ none) ∧ L.shift a side = none
  | .mark a side w c _ => (∃ m w1, L.settled a = some (m, w1) ∧ c = (X.chal m w).2) ∧ L.Owns a ∧
      (∃ δ v, L.shift a side = some (c, δ, v)) ∧ L.mark a side = none
  | .low a g w c P => (∃ m, L.settled a = some (m, w) ∧ c = (X.chal m w).2) ∧ L.Clean a false ∧ L.mark a true ≠ none ∧
      L.Made .gate g ∧ L.spoils g.1 = none ∧ (∀ g', L.low a = some g' → g' = g) ∧
      ∀ k ∈ P, ∀ a', a' ≠ a → L.low a' = some g → L.shown a' k = none
  | .release a c => L.Clean a false ∧ L.Clean a true ∧ L.response a = none ∧ ∃ m w V mm, L.settled a = some (m, w) ∧
      c = (X.chal m w).2 ∧ L.whole a = some (V, mm) ∧ Releases X.B w (X.hint c) (lift V) (lift mm)
/-- The ledger after a call and its answer. -/
def record : (x : VCall X) → x.Ans → Ledger X
  | .go b r z named, _ => { L with
      batch := update L.batch b (some (r, z, named))
      used := fun b' => L.used b' ∨ (∃ k, ∃ x ∈ partsOf r k, x.1 ≠ b ∧ x.1 = b') ∨
        ∃ x ∈ partsOf r .kept, ∃ a, L.owner x = some a ∧ a.1 = b'
      owner := fun x => if x ∈ partsOf r .kept then some (b, (partsOf r .kept).idxOf x) else L.owner x }
  | .spoil b _, y => { L with spoils := update L.spoils b (some y) }
  | .settle a msg, w => { L with settled := update L.settled a (some (msg, w)), used := fun b => L.used b ∨ a.1 = b }
  | .shift a side c δ, v => { L with shift := update L.shift a (update (L.shift a) side (some (c, δ, v))) }
  | .mark a side w c v, φ => { L with mark := update L.mark a (update (L.mark a) side (some (w, c, v, φ))) }
  | .low a g _ _ P, y => { L with
      low := update L.low a (some g), used := fun b => L.used b ∨ g.1 = b, shown := update L.shown a (L.merge a P y.1)
      whole := update L.whole a ((L.whole a).or (if P = univ then some (L.merged a P y.1, y.2) else none)) }
  | .release a _, z => { L with response := update L.response a (some z) }

/-- What admitted calls keep. -/
structure Wf : Prop where
  range : ∀ b r z named, L.batch b = some (r, z, named) →
    (∀ g k, 0 ≤ named g k ∧ named g k ≤ X.Γ.f * 1023) ∧ ∀ k, (partsOf r k).Nodup
  kept : ∀ a, L.Att a → L.Made .kept (L.parts a).1 ∧ ((L.parts a).1.1 = a.1 ∨ L.used (L.parts a).1.1)
  fresh : ∀ a, L.Att a → L.Made .fresh (L.parts a).2 ∧ ((L.parts a).2.1 = a.1 ∨ L.used (L.parts a).2.1)
  owner : ∀ x a, L.owner x = some a → L.Att a ∧ (L.parts a).1 = x
  owned : ∀ a, L.Att a → ∃ a', L.owner (L.parts a).1 = some a' ∧ (a' = a ∨ (L.used a.1 ∧ L.shift a true = none))
  once : ∀ a a', L.Att a → L.Att a' → (L.parts a).2 = (L.parts a').2 → a = a'
  used : ∀ b, L.used b → L.batch b ≠ none ∧ L.spoils b = none
  spoils : ∀ b, L.spoils b ≠ none → L.batch b ≠ none
  settled : ∀ a, L.settled a ≠ none → L.Att a ∧ L.used a.1
  shift : ∀ a side, L.shift a side ≠ none → L.settled a ≠ none ∧ (side = true → L.mark a false ≠ none)
  mark : ∀ a side w c v φ, L.mark a side = some (w, c, v, φ) →
    ∃ m w1 δ v₀, L.settled a = some (m, w1) ∧ c = (X.chal m w).2 ∧ L.shift a side = some (c, δ, v₀)
  low : ∀ a g, L.low a = some g → L.Clean a false ∧ L.mark a true ≠ none ∧ L.Made .gate g ∧ L.used g.1
  shown : ∀ a k, L.shown a k ≠ none → L.low a ≠ none
  apart : ∀ a a' g k, L.low a = some g → L.low a' = some g → a ≠ a' → L.shown a k = none ∨ L.shown a' k = none
  whole : ∀ a V m, L.whole a = some (V, m) → ∀ k, L.shown a k = some (V k)
  response : ∀ a, L.response a ≠ none → L.Clean a true ∧ L.whole a ≠ none
end Ledger

/-! ## Games on the ledger -/

/-- A way to answer calls, from the ledger and a state. -/
abbrev Op (X : Ctx) (τ : Type) := (x : VCall X) → Ledger X → τ → PMF (x.Ans × τ)
/-- A program that makes calls and sees the ledger after each. -/
abbrev Reader (X : Ctx) := Prog (VCall X) fun _ => Ledger X
variable {τ κ Q α : Type} {R : Q → Type}
/-- The host that answers admitted calls, records them, and ignores the others. -/
def guard (op : Op X τ) (x : VCall X) (s : Ledger X × τ) : PMF (Ledger X × Ledger X × τ) :=
  if s.1.Allowed x then (op x s.1 s.2).map fun r => (s.1.record x r.1, s.1.record x r.1, r.2) else .pure (s.1, s)
/-- The mean of a test on the result of a reader. -/
def worth (op : Op X τ) (t : τ) (D : Reader X α) (φ : α → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (guard op) D (Ledger.empty X, t)) fun r => φ r.1
/-- No reader does better under the first way than under the second. -/
def Under {τ' : Type} (op : Op X τ) (t : τ) (op' : Op X τ') (t' : τ') : Prop :=
  ∀ (α : Type) (D : Reader X α) (φ : α → ℝ≥0∞), (∀ a, φ a ≤ 1) → worth op t D φ ≤ worth op' t' D φ
/-- A call, answered by values. -/
def rawOp (val : Values Q R X.Γ.N X.ρ τ) : (x : VCall X) → Ledger X → τ → Prog Q R (x.Ans × τ)
  | .go b r z named, _, t => ((), ·) <$> val.go b r z named t
  | .spoil b r, _, t => val.spoil b r t
  | .settle a msg, _, t => (fun t' => (val.top a t', t')) <$> val.settle a msg t
  | .shift a side c δ, _, t => val.shift a side c δ t
  | .mark a side w c v, _, t => val.mark a side w c v t
  | .low a g w c P, L, t => (fun r =>
      let y : Vec 6 Fq := fun k => if k ∈ P ∧ L.shown a k = none then r.1 k else 0
      ((y, if P = univ ∧ L.whole a = none then val.band a g (L.doubtOf a w c (L.merged a P y)) r.2 else 0), r.2)) <$>
        val.low a g w c t
  | .release a c, _, t => val.release a c t
/-- The same, where the host `g` answers the calls that the values make. -/
def opOf (val : Values Q R X.Γ.N X.ρ τ) (g : (y : Q) → κ → PMF (R y × κ)) : Op X (τ × κ) :=
  fun x L t => (lawWith g (rawOp val x L t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)
/-- Values whose reads repeat what the ledger holds, under an invariant `Ag`. -/
structure Stable (val : Values Q R X.Γ.N X.ρ τ) (g : (y : Q) → κ → PMF (R y × κ)) (Ag : Ledger X → τ × κ → Prop) : Prop where
  keep : ∀ x L t, L.Wf → L.Allowed x → Ag L t → ∀ r ∈ (opOf val g x L t).support, Ag (L.record x r.1) r.2
  top : ∀ L t a m w, L.Wf → Ag L t → L.settled a = some (m, w) → val.top a t.1 = w
  shift : ∀ L t a side c δ v, L.Wf → Ag L t → L.shift a side = some (c, δ, v) →
    lawWith g (val.shift a side c δ t.1) t.2 = .pure ((v, t.1), t.2)
  mark : ∀ L t a side w c v φ, L.Wf → Ag L t → L.mark a side = some (w, c, v, φ) →
    lawWith g (val.mark a side w c v t.1) t.2 = .pure ((φ, t.1), t.2)
  low : ∀ L t a y w c P, L.Wf → Ag L t → L.Allowed (.low a y w c P) →
    ∀ r ∈ (lawWith g (val.low a y w c t.1) t.2).support, ∀ k V, L.shown a k = some V → r.1.1 k = V
  band : ∀ L t a y m w V mm, L.Wf → Ag L t → L.settled a = some (m, w) → L.low a = some y → L.whole a = some (V, mm) →
    val.band a y (L.doubtOf a w (X.chal m w).2 V) t.1 = mm
  release : ∀ L t a m w z, L.Wf → Ag L t → L.settled a = some (m, w) → L.response a = some z →
    lawWith g (val.release a (X.chal m w).2 t.1) t.2 = .pure ((z, t.1), t.2)
end ExactSeeds.Proof.Reduce
