import Refine.SeedEngine.Statement.Further
import Refine.SeedEngine.Proof.Galois
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.Images
import Refine.SeedEngine.Proof.Kernels
import Refine.SeedEngine.Proof.Lam
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.LiftModel
import Refine.SeedEngine.Proof.Pieces
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Short
import Refine.SeedEngine.Proof.WideRoots
/-! # The claims on the further rings -/
namespace Refine.SeedEngine.Further
open Proof
theorem binary : Binary := ⟨galois_holds, images_holds, inG_holds, scaledG_holds, lifts_holds, liftModel_holds, inLam_holds, products_holds,
  narrow_holds, wideSums_holds⟩
theorem short : Short := ⟨fieldP_holds, faithfulP_holds, inS_holds, bytesS_holds, inP26_holds⟩
theorem prime : Prime :=
  ⟨primeFields_holds, Proof.inP_holds, Proof.inSix_holds, drawsP_holds, bytesP_holds, wideRoots_holds, bitsAndTritsP_holds⟩
theorem larger : Larger := ⟨Large.fields_holds, Large.inP_holds, Large.inSix_holds, Large.draws_holds, Large.onBytes_holds,
  Large.addsPads_holds, handsPieces_holds⟩
theorem refines : Claim := ⟨binary, short, prime, larger⟩
end Refine.SeedEngine.Further
