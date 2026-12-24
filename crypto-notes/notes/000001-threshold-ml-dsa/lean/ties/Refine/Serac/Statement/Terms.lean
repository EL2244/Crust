import Refine.Serac.Statement.Release
import MoulinCores.Statement.Engine.First.Game
/-! # The rings, points and pads of the code in the model

The model MoulinCores computes the messages after the message for any rings that meet its premises. This file gives the rings of
the code, and reads a signer's values, view and pads as those of the model. Terms/Second and Terms/First compare the messages. -/
noncomputable section
namespace Refine.Serac.Terms
open Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.profile (Profile)
open Refine.NunatakCores (block deg slotE slotOf inSlot atCore)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes Prog Two Vec Out)
open Common.KeyOnly (High)
open Fips204 (Rq ntt intt)
open Refine.Mldsa (rq read)
open _root_.SeedEngine (Points)
open _root_.MoulinCores (Place View bits)
open _root_.MoulinCores.Wire (Rings)
open _root_.MoulinCores.Circuits (bitAt)

abbrev Model := MoulinCores.Profile
/-- An entry by its number, or zero. -/
def entry {n : ℕ} {β : Type} [Zero β] (v : Fin n → β) (i : ℕ) : β := if h : i < n then v ⟨i, h⟩ else 0
def entry₂ {m n : ℕ} {β : Type} [Zero β] (v : Fin m × Fin n → β) (i k : ℕ) : β := entry (fun i => entry (fun k => v (i, k)) k) i

/-! ## Profiles -/
/-- The block that holds place l. -/
def blockAt (p : Profile) (S l : ℕ) : Part := ((blocks p S).find? fun x => l % block p.cores < x.1 + x.2.1).getD default
/-- The crew c has the signers S and their openers. -/
def Crew (p : Profile) {π : Model} (c : π.Crew) (S : ℕ) : Prop := Chosen p S ∧ (∀ j, j ∈ π.signers c ↔ S.testBit j.val) ∧
  ∀ i j, j ∈ π.openers c (π.slot i) ↔ (blockAt p S i.val).2.2.testBit j.val
/-- π is in bounds, and has the numbers, stages, ranges and crews of p. -/
structure Models (p : Profile) (π : Model) : Prop where
  ok : π.Ok
  sizes : π.N = N p ∧ π.f = f p ∧ π.T = T p ∧ π.k = p.scale.val ∧ π.last + 1 = stages p ∧ π.r = p.cores.cell_bits.val ∧ π.r₂ = kept p
  places : ∀ i, π.stage (π.slot i) = i.val / block p.cores ∧ ((π.below i : ℤ), (π.above i : ℤ)) = (atCore p.cores i.val).block
  crews : (∀ c : π.Crew, ∃ S, Crew p c S) ∧ ∀ S, Chosen p S → ∃ c : π.Crew, Crew p c S

/-! ## Rings -/
/-- The points of the code, maps that take coordinate 0, and the first f + 1 signers as keepers. -/
structure Tools (p : Profile) (π : Model) where
  [finK : Fintype K] [finF : Fintype F] [finSix : Fintype Six]
  (ptsK : Points π.Party K) (ptsF : Points π.Party F) (ptsSix : Points π.Party Six)
  (prK : K →+ ZMod 2) (prF : F →+ Fq) (prSix : Six →+ Fp)
  keeper : π.Crew → Fin (π.f + 1) ↪ π.Party
  points : ∀ j, ptsK.x j = pointE (deg p.cores) j.val ∧ ptsF.x j = inF (pointQ j.val) ∧ ptsSix.x j = inSix (pointP j.val)
  back : (∀ a < 2 ^ deg p.cores, prK (inE (deg p.cores) a) = a) ∧ (∀ v, prF (inF v) = v) ∧ ∀ v, prSix (inSix v) = v
  keepers : ∀ c S, Crew p c S → ∀ n, (keeper c n).val = (listed S)[n.val]!
/-- The bits of the top in slot s, by digit, stage and place. Bit e of place l has the number 1536 e + l. -/
def lanes (p : Profile) (s : ℕ) : List ℕ :=
  (List.range (4 * stages p)).flatMap fun b => (inSlot p.cores (block p.cores) s).map (b * block p.cores + ·)
/-- A weight serves 256 bits of one slot along the powers of x. -/
def alongBits (p : Profile) (s g : ℕ) (e : Place × Fin 4) : K :=
  let i := (lanes p s).idxOf (1536 * e.2.val + e.1.val)
  if i < (lanes p s).length ∧ i / 256 = g then gen ^ (i % 256) else 0
/-- In the second kind a weight serves eleven residues, and in the first an element of a tag key serves six values at one root. -/
def elevens (g : Fin 140) (i : Place) : F := if i.val / 11 = g.val then genF ^ (i.val % 11) else 0
def power (k : ℕ) : Rq := Vector.ofFn fun i => if i.val = k then 1 else 0
def atRoots (g : Fin 256) (i : Place) : F := inF (ntt (power (i.val % 256)))[g] * genF ^ (5 + i.val / 256)
/-- The rings of the code, with n weights on the low part that have the factors b. -/
@[reducible] def rings {p : Profile} {π : Model} (M : Tools p π) {n : ℕ} (b : Fin n → Place → F) : Rings π :=
  letI := M.finK; letI := M.finF; letI := M.finSix
  { Slot := Fin (slots p - 1 + 1), Digit := ZMod 2, Weights := (Fin (slots p - 1 + 1) × Fin 24 → K) × (Fin n → F), digits := 4
    Λ := fun | .top | .pass => K | .low => F | .mask => Six
    ring := fun | .top | .pass | .low | .mask => inferInstance
    fin := fun | .top | .pass | .low | .mask => inferInstance
    pts := fun | .top | .pass => M.ptsK | .low => M.ptsF | .mask => M.ptsSix
    slot := fun | .top | .pass => fun s => slotE p.cores s.val | .low => fun s => inF (-s.val) | .mask => fun s => inSix (-s.val)
    split := fun v i => bitAt v.val i.val
    upTop := fun d => d.val, prTop := M.prK, upLow := AdjoinRoot.of _, prLow := M.prF, upMask := AdjoinRoot.of _, prMask := M.prSix
    weighTop := fun χ e => ∑ g, χ.1 g * alongBits p g.1.val g.2.val e
    weighLow := fun χ i => ∑ g, χ.2 g * b g i
    keeper := M.keeper }

/-! ## Values and views -/
/-- Coefficient i of polynomials, from their transforms. -/
def plain (s : List Mldsa.Poly) (i : ℕ) : Fq := (intt (rq s[i / 256]!))[i % 256]!
/-- 256 values with the symmetry of Γ from the first 128, and the 64 cell bits from the products of six bits. -/
def spread {β : Type} [AddGroup β] (g : ℕ → β) (i : Fin 256) : β := if i.val < 128 then g i else if i.val = 128 then 0 else -g (256 - i.val)
def cells (g : ℕ → K) (c : Fin 64) : K := ∑ a ∈ Finset.range 64 with a &&& c.val = c.val, g a
section
variable {π : Model} (sh : key.Share) (M : Tools sh.group.profile π) {n : ℕ} (b : Fin n → Place → F)
/-- The points of a holder: of W, of the value x on cores, of the key, of û and Γ, and of a kit. -/
def points (a : attempts.Attempt) (x : Vec 6 Fq) (u : List Fp) (κ : items.Kit) : (rings M b).Values :=
  let m := deg sh.group.profile.cores
  { top e := lane m 24 (a.w.val[e.2.val]!).val e.1.val
    point i := inF (x i), s₁ i := inF (plain sh.s1.val i.val), s₂ i := inF (plain sh.s2.val i.val)
    product i := inSix u[i.val]!, gamma := spread fun i => inSix (resPs sh.gamma.val)[i]!, mask := inSix (resP κ.mask)
    cells := cells fun a => inE m (nats κ.products.val)[a]! }
/-- Bits of W lie in the slot of their place, the products of a kit in its slot, and residues in slot 0. -/
def InSlots (h : (rings M b).Holds) (κ : items.Kit) : Prop :=
  let c := sh.group.profile.cores
  (∀ e, (h.top e).1.val = slotOf c (block c) (e.1.val % block c)) ∧ (∀ i, (h.cells i).1.val = κ.slot.val) ∧ (∀ i, (h.point i).1 = 0) ∧
  (∀ i, (h.s₁ i).1 = 0) ∧ (∀ i, (h.s₂ i).1 = 0) ∧ (∀ i, (h.product i).1 = 0) ∧ (∀ i, (h.gamma i).1 = 0) ∧ h.mask.1 = 0
end
/-- The view v holds what s has shown. The model's low part holds the public term μ = x - ξ' beside the sums. -/
def Views (k : Shown) (lead : High) (μ : Vec 6 Fq) (v : View) : Prop := v.chal = chal k.c ∧ (∀ i, v.low i = (k.low[i.val]! : ℕ) + μ i) ∧
  v.mask.val = k.d ∧ ∀ (i : Place) (e : Fin 4), bitAt (v.top i - lead i).val e.val = (k.top.testBit (1536 * e.val + i.val)).toNat
/-- Holder j of π has the share sh, and c is the crew of S. -/
structure At (π : Model) (sh : key.Share) (c : π.Crew) (S : ℕ) (j : π.Party) : Prop where
  share : FitShare sh
  models : Models sh.group.profile π
  crew : Crew sh.group.profile c S
  me : j.val = sh.me.val
/-- The program x returns a if the table T answers its calls. -/
def Returns {Z α : Type} {V : Z → Type} (T : ∀ z, V z) (x : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) α) (a : α) : Prop :=
  ∀ H : Bytes → Out, x.via (Q' := Empty) (R' := fun _ => Unit) (fun | .inl z => .ret (H z) | .inr z => .ret (T z)) = .ret a

/-! ## Byte forms and pads -/
section
variable (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes)
/-- The entries on the block x, of the top in all stages and of the low part in stage s. -/
def topOn (x : Part) (m : Place × Fin 4 → ZMod 2) : ℕ := let p := sh.group.profile
  Nat.ofBits fun i : Fin (4 * stages p * x.2.1) =>
    entry₂ m (i.val / x.2.1 % stages p * block p.cores + x.1 + i.val % x.2.1) (i.val / x.2.1 / stages p) = 1
def lowOn (s : ℕ) (x : Part) (m : Vec 6 Fq) : List Fq := (List.range x.2.1).map fun k => entry m (s * block sh.group.profile.cores + x.1 + k)
def writeTop (m : Place × Fin 4 → ZMod 2) : Bytes := (own sh S).flatMap fun x => le (topBytes sh.group.profile x) (topOn sh x m)
def writeStage (s : ℕ) (m : Vec 6 Fq) : Bytes := qBytes ((own sh S).flatMap fun x => lowOn sh s x m)
/-- The blocks that the holder and l both open. -/
def common (l : ℕ) : List Part := (own sh S).filter (·.2.2.testBit l)
/-- The streams with signer l give the pad y of the top, of stage s or of Mask. -/
def TopPad (l : ℕ) (y : Place × Fin 4 → ZMod 2) : Prop := let p := sh.group.profile
  ∀ b, ∀ x ∈ (common sh S l)[b]?, topOn sh x y = number (read ((padsOf sh layer S d).tape "serac/top" 0 l)
    (((common sh S l).take b).map (topBytes p)).sum (topBytes p x)) % 2 ^ (4 * stages p * x.2.1)
def StagePad (s l : ℕ) (y : Vec 6 Fq) : Prop :=
  ((common sh S l).mapM fun x => padQ ((padsOf sh layer S d).tape "serac/stage" s l) 1 (.replicate x.2.1 0)).run' 0 =
    some ((common sh S l).map fun x => lowOn sh s x y)
def MaskPad (l : ℕ) (y : Fp) : Prop := (belowWide ((padsOf sh layer S d).tape "serac/mask" 0 l) 0).map (fun x => (x.1 : Fp)) = some y
/-- The weighted public term, which the model's signer adds to the sums of a stage. -/
def weighted (μ : Vec 6 Fq) : Vec 6 Fq := fun i => weight pointQ 0 (blockAt sh.group.profile S i.val).2.2 sh.me.val * μ i
end
/-- A test holds for the pad of j with each other signer. -/
def Padded {π : Model} {β : Type} (c : π.Crew) (j : π.Party) (y : Sym2 π.Party → β) (test : ℕ → β → Prop) : Prop :=
  ∀ l ∈ π.signers c, l ≠ j → test l.val (y s(j, l))

/-! ## Claims -/
/-- **Each row has a profile and tools in the model, and its rings meet the premises of its kind** at 2^-252, with all holders as the panel. -/
def Meets : Prop := ∀ p, Row p → (∃ π, Models p π) ∧ ∀ π, Models p π → Nonempty (Tools p π) ∧ ∀ M : Tools p π,
  (p.kind = .Second → (rings M elevens).Ok (bits 252)) ∧
  (p.kind = .First → MoulinCores.Wire.First.Ok (rings M atRoots) (fun _ => Finset.univ) (bits 252))
/-- **The reply to the top holds the digits of w₁ less its public part.** -/
def Digits : Prop := ∀ p (k : Shown) top (i : Place) (e : Fin 4), let k' := afterTop p k top
  bitAt (((NunatakCores.place k'.w1 i.val : ℤ) : ZMod 16) - (k.difference[i.val]! / 2 ^ (kept p - 4) : ℕ)).val e.val = (k'.top.testBit (1536 * e.val + i.val)).toNat
/-- **Both ends of a pair read the same blocks from the same streams,** so one table of pads serves all signers. -/
def Even : Prop := ∀ (sh sh' : key.Share) (layer layer' : List Bytes) S d, sh.group = sh'.group → layer[sh'.me.val]! = layer'[sh.me.val]! →
  common sh S sh'.me.val = common sh' S sh.me.val ∧ ∀ label,
    (∀ i, (padsOf sh layer S d).tape label i sh'.me.val = (padsOf sh' layer' S d).tape label i sh.me.val) ∧
    pairTape sh layer d label sh'.me.val = pairTape sh' layer' d label sh.me.val
/-- **The streams give pads** of the top, and of a stage unless too few strings lie under q. -/
def Tables : Prop := ∀ (sh : key.Share) layer S d l, Row sh.group.profile → (∃ y, TopPad sh layer S d l y) ∧ ∀ s < stages sh.group.profile,
  (((common sh S l).mapM fun x => padQ ((padsOf sh layer S d).tape "serac/stage" s l) 1 (.replicate x.2.1 0)).run' 0).isSome →
    ∃ y, StagePad sh layer S d s l y
/-- **The points of the low part and of D are the model's forms.** -/
def Forms : Prop := ∀ π sh (M : Tools sh.group.profile π) n (b : Fin n → Place → F) a x (u : List Fp) κ (c : Rq),
  let p := sh.group.profile
  FitShare sh → π.k = p.scale.val → u.length = 256 →
  (points sh M b a x u κ).masked (chal c) = inSix (statistic p.scale.val (chal c) u (resPs sh.gamma.val) + resP κ.mask) ∧
  ∀ y (μ : Vec 6 Fq), FitBlock p y → ∀ i : Place, i.val / block p.cores = y.stage.val → x i = (resQ y.points.val)[i.val % block p.cores]! + μ i →
    (points sh M b a x u κ).low (chal c) i = inF ((restOf sh c y)[i.val % block p.cores]! + μ i)

end Refine.Serac.Terms
