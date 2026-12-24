import Nunatak.Whole.Bytes.Proof.Top
import Nunatak.Whole.Bytes.Proof.Skips
import Nunatak.Whole.Bytes.Proof.Tags
import Nunatak.Engine.Keygen.Proof.Wire.Top
import Nunatak.Engine.Keygen.Main
import Nunatak.Engine.Main
/-! # Nunatak as a whole over bytes: the theorems -/
namespace Nunatak.Whole.Bytes

theorem started' : Started := started_all
theorem skips' : Skips := skips
theorem fewTags' : FewTags := fewTags
theorem realizes' : Realizes := realizes_of (Engine.Keygen.Wire.realizes_of Engine.Keygen.simulation) Engine.wireBounded'
theorem unforgeable' : Unforgeable := unforgeable_of realizes' protocolUnforgeable65' protocolStrongUnforgeable65'
end Nunatak.Whole.Bytes
