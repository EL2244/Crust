import MoulinMajority.Counted.Proof.Forgery.LawAt
import MoulinMajority.Counted.Proof.Forgery.LawSame
open Common MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Counted.Forgery
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open MoulinMajority.Counted.Programs (Lends)
open Quantum (Same)
open Common (Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} (k : Kit G) {α : Type}

theorem kemAt_inj : Injective kemAt := Laws.kemAt_inj
theorem keyAt_inj : Injective keyAt := Laws.keyAt_inj
theorem sisAt_inj : Injective sisAt := Laws.sisAt_inj
section
variable (E : _root_.Cost.Library) (β π M : ℕ) [L : Lends E G k β π]
include L
theorem kemAt_law (last : α → State G → X Bool) (z : KemZ) :
    (E.law (kemAt z).1 (kemAt z).2).map (kemOf z) = (kemFlat k M last).ν z := Laws.kemAt_law k E β π M _ z
theorem keyAt_law (κ : ℕ) (z : UpZ ⊕ Bytes) : (E.law (keyAt z).1 (keyAt z).2).map (keyRead z) = (keyFlat k M κ).ν z :=
  Laws.keyAt_law k E β π M _ z
theorem sisAt_law (κ : ℕ) (z : UpZ ⊕ Empty) : (E.law (sisAt z).1 (sisAt z).2).map (sisOf z) = (sisFlat k M κ).ν z :=
  Laws.sisAt_law k E β π M _ z
end

variable {k} (ok : k.Ok) {M : ℕ}
include ok
theorem kem_same (last : α → State G → X Bool) {A : Adversary G α} (h : Common.Sends Call.isOra A M) (i) (hi : ∀ h, (i h).length ≤ 4096) :
    Same ((ManyKeys.toMany k).run ((safe k false).run ((above k last).run ((plain α).run A))) i) ((kemFlat k M last).run A i) :=
  Laws.kem_same ok last h i hi
theorem key_same (κ : ℕ) {A : Adversary G Win} (h : Common.Sends Call.isOra A M) (i) :
    Same ((toMLWE G.caps).run (inner k κ A) i) ((keyFlat k M κ).run A i) := Laws.key_same ok κ h i
theorem sis_same (κ : ℕ) {A : Adversary G Win} (h : Common.Sends Call.isOra A M) (i) :
    Same ((toSelfTarget G.caps).run (inner k κ A) i) ((sisFlat k M κ).run A i) := Laws.sis_same ok κ h i
end MoulinMajority.Counted.Forgery
