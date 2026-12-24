import LargeRobust.Statement.Wire.Translator

/-! # Robust Frazil for large groups: the calls of the forger by signing moves

`ToLattices` and `OnMessages` charge 544 calls of the hash for each move, calls of H₊ among them. Only Commit, List and Number make the key-only forger call the
hash. The claim here counts these alone, refused ones included, so the number of other moves has no part in it. Running time is not counted. -/
noncomputable section
namespace LargeRobust.Fine
open Common Common.KeyOnly LargeRobust.Wire
open LargeTables (Profile)

/-- **On the steps and on messages:** h calls of the hash and w requests for Commit, List or Number. -/
def SigningCalls : Prop := ∀ (p : Profile) (W : Wires p) (C C' : Finset p.Party) (Q h w : ℕ) (k : Public),
  (∀ A : Adversary W (Bytes × Sig), Law.Calls Sum.isLeft A h →
    Law.Calls (fun | .inr (.commit ..) | .inr (.list ..) | .inr (.number ..) => true | _ => false) A w →
    Law.Calls (fun _ => true) (forger C C' Q A k) (h + 34 * w)) ∧
  ∀ [Fintype W.E] (R : Rings W) (A : Player W (Bytes × Sig)), Law.Calls Sum.isLeft A h →
    Law.Calls (fun | .inr (.call (.commit ..)) | .inr (.list ..) | .inr (.number ..) => true | _ => false) A w →
    Law.Calls (fun _ => true) (forger C C' Q (translate R C C' A) k) (h + 34 * w)

end LargeRobust.Fine
