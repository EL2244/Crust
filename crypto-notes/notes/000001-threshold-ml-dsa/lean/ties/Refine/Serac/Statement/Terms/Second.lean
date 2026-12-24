import Refine.Serac.Statement.Terms
/-! # The messages of the second kind are the model's

Each message of the specification is the byte form of MoulinCores.Run.ownSend, with pads toward all other signers, where the
model's tables give the values that the streams give. The top and the stages are compared before their seals. The claims hold for each set C' and all named points. -/
noncomputable section
namespace Refine.Serac.Terms.Second
open Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (block)
open Common (Bytes Vec)
open Refine.Mldsa (read)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire (Table Setting Last Tested)
open _root_.MoulinCores.Run (ownSend)

variable {π : Model} (sh : key.Share) (M : Tools sh.group.profile π) (layer : List Bytes) (S : ℕ) (d : Bytes) (j : π.Party)
abbrev R := rings M elevens
/-- One value for each wire. -/
def four (k : ∀ t, (R sh M).Λ t) : Four := (k .top, k .low, k .mask, k .pass)
def fours (m : ∀ t, Fin (π.f + 1) → (R sh M).Λ t) : List Four := List.ofFn fun n => four sh M (m · n)
def writeRelease (m : Last (R sh M)) : Bytes :=
  (fours sh M m.1).flatMap (fun y => three (front y)) ++ (fours sh M m.1).flatMap (fun y => kBytes y.2.2.2) ++ qBytes (List.ofFn m.2)
/-- The streams with signer l give the pad y of a release. -/
def ReleasePad (l : ℕ) (y : Last (R sh M)) : Prop := let P := padsOf sh layer S d
  ((List.range (π.f + 1)).mapM fun _ => padFour (P.tape "serac/release-pad" 0 l) 1 0).run' 0 = some (fours sh M y.1) ∧
  (padQ (P.tape "serac/response" 0 l) 1 (.replicate 1280 0)).run' 0 = some (List.ofFn y.2)
/-- The stream of weights gives χ, slot by slot and then for the low part. -/
def Weights (χ : (R sh M).Weights) : Prop :=
  let t := oracle "serac/weights" d
  let groups (s : ℕ) := List.range (((lanes sh.group.profile s).length + 255) / 256)
  let all := List.range (slots sh.group.profile)
  (do let top ← all.mapM fun s => (groups s).mapM fun _ => nextK t
      let low ← (List.range 140).mapM fun _ => nextF t
      pure (top, low) : Draws _).run' 0 = some (all.map fun s => (groups s).map (entry₂ χ.1 s), List.ofFn χ.2)
/-- What the signer draws are the model's points of the keys and blinds s, with keys in slot 0 and the last blind in the slot of the kit. -/
def Marked (C' : Finset π.Party) (σ : Setting (R sh M)) (s : (R sh M).Secrets) (κ : items.Kit) (x : Secrets) : Prop := ∀ n : Fin (π.f + 1),
  let blind (t : Tested) (a : (R sh M).Slot) := (R sh M).pointOf C' j t (a, (σ.marks t n).2.2 a) (s t n).2
  let keys := (R sh M).keys C' σ.crew s σ.marks n
  (∀ t, (σ.marks t n).2.1.1 = 0) ∧ x.keys n.val = four sh M (fun t => (R sh M).pointOf C' j t (σ.marks t n).2.1 (keys t)) ∧
  (∀ a, x.top a.val n.val = blind .top a) ∧ (∀ a, a.val = κ.slot.val → x.blinds n.val = (blind .low 0, blind .mask 0, blind .pass a)) ∧
  (M.keeper σ.crew n = j → x.own = four sh M keys)
/-- The table gives the wrap under all keys, and the lock under the own keys of a keeper. -/
def Covers (T : (z : Table (R sh M)) → z.Val) (a : Name) (v : View) (x : Secrets) : Prop :=
  (∀ k, List.ofFn (T (.hash (.wrap a v j k))) =
    (List.range (π.f + 1)).map fun n => kOf (read (oracle "serac/wrap" (d ++ le 1 j.val ++ three k)) (32 * n) 32)) ∧
  ∀ k, four sh M k = x.own → j.val ∈ keepers sh S →
    underLock d j.val (three (front x.own) ++ kBytes x.own.2.2.2) 1 (.replicate 1280 0) = some (List.ofFn (T (.hash (.lock a v j k))))

/-- **Top, stages with Mask, and Release.** A stage is sent without the public term, which all add to the reply. -/
def Sends : Prop := ∀ π sh (M : Tools sh.group.profile π) layer S d j (T : (z : Table (R sh M)) → z.Val) C' (σ : Setting (R sh M)) a x
    (u : List Fp) κ α, let p := sh.group.profile
  At π sh σ.crew S j → S.testBit j.val → p.kind = .Second → FitAttempt p a → FitKit p κ → InSlots sh M elevens σ.holds κ →
  let send := ownSend ∅ C' σ (points sh M elevens a x u κ) (fun i => (resQ a.y.val)[i.val]!) j
  (∀ msg, Padded σ.crew j (T (.pads (.top α msg))) (TopPad sh layer S d) →
    ∃ m, Returns T (send (.top α msg)) m ∧ topMessage sh layer S d a = writeTop sh S m) ∧
  ∀ (μ : Vec 6 Fq) (v : View) point, (points sh M elevens a x u κ).masked v.chal = inSix point →
    (∀ s (rest : List Fq), s < stages p → rest.length = block p.cores →
      (∀ i : Place, i.val / block p.cores = s → (points sh M elevens a x u κ).low v.chal i = inF (rest[i.val % block p.cores]! + μ i)) →
      Padded σ.crew j (T (.pads (.stage α s v))) (fun l y => StagePad sh layer S d s l y.1 ∧ (s + 1 = stages p → MaskPad sh layer S d l y.2)) →
      ∃ m, Returns T (send (.stage α s v)) m ∧ stageMessage sh layer S d s rest = some (writeStage sh S s (m.1 - weighted sh S μ)) ∧
        (s + 1 = stages p → maskMessage sh layer S d point = some (pBytes [m.2]))) ∧
    ∀ k (rest : List Fq) drawn, Views k σ.lead μ v → rest.length = 1536 → k.low.length = 1536 →
      (∀ i : Place, (points sh M elevens a x u κ).low v.chal i = inF (rest[i.val]! + μ i)) →
      Padded σ.crew j (T (.pads (.release α v))) (ReleasePad sh M layer S d) → Weights sh M d (T (.hash (.weights α v))) →
      Marked sh M j C' σ (T (.secrets α v)) κ drawn → Covers sh M S d j T α v drawn →
      ∃ m, Returns T (send (.release α v)) m ∧ releaseMessage sh layer S d k a rest point κ drawn = some (writeRelease sh M m)

end Refine.Serac.Terms.Second
