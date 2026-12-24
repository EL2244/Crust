import Moulin.Model.IdealSigner
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

abbrev Table := (z : Ora) → z.Ans

end Moulin.Proof.Up
