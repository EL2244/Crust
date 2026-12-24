import LargeFew.Statement.Wire.Sampled

/-! # Frazil for large groups with few signers: the calls of the forger by signing moves

`ForgerCalls` and `LatticesOnMessages` charge 544 calls of the hash for each move, calls of H₊ among them. Only Commit, List and steps 2 to 4 make the key-only forger
call the hash. The claims here count these alone, refused ones included, so the number of other moves has no part in them. Running time is not counted. -/
noncomputable section
namespace LargeFew.Fine
open Common Common.KeyOnly LargeFew.Wire
open MoulinTables (Shift)

/-- **On the ideal steps:** h calls of the hash, c requests for Commit, and s requests for List or for steps 2 to 4. -/
def OnSteps : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h c s : ℕ) (k : Public),
  Law.Calls Sum.isLeft A h → Law.Calls (fun | .inr (.commit ..) => true | _ => false) A c →
  Law.Calls (fun | .inr (.list ..) | .inr (.step ..) => true | _ => false) A s →
  Law.Calls (fun _ => true) (forger C Cs Q A k) (h + 16 * c + 544 * s)
/-- The count on messages, for batches of at most b groups and κ slots: h + (16 b κ + 544) u. -/
def calls {p : Profile} (R : Rings p) (h u : ℕ) : ℕ := h + (16 * (p.most * R.κ) + 544) * u
/-- **On messages,** for the forgers of `UnforgeableOnMessages` and `LatticesOnMessages`, and of `NumbersShown`. The counts g, m and k have no part in the bound. -/
def OnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q h g m u k : ℕ) (pk : Public),
  (∀ A : Player R (Bytes × Sig), A.Calls h g m u k → Law.Calls (fun _ => true) (forger C Cs Q (translate C Cs A) pk) (calls R h u)) ∧
  ∀ (W : Type) (μ : PMF Shift) (fake : PMF W) (A : W → Player R (Bytes × Sig)), (∀ w, (A w).Calls h g m u k) →
    Law.Calls (fun _ => true) (forger C Cs Q (translate C Cs (moving μ (sample fake >>= A))) pk) (calls R h u)
/-- **At the sizes of `LayerNumbers`** this count is at most 2^128 + 2^122. At 2^128 moves the count that charges each move is 2^137 or more. -/
def Figures : Prop := ∀ (p : Profile) (R : Rings p) (h u : ℕ), R.κ ≤ 128 → p.most ≤ 2 ^ 10 → h ≤ 2 ^ 128 → u ≤ 2 ^ 100 →
  calls R h u ≤ 2 ^ 128 + 2 ^ 122 ∧ 2 ^ 137 ≤ h + 544 * passes R (2 ^ 128) u

end LargeFew.Fine
