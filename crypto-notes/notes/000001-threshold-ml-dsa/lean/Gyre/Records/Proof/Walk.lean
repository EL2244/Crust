import Gyre.Records.Proof.Defs
import Gyre.Keyed.Proof.Walk
/-! # Paths of a program: the general notion and its rules, under their names here -/
namespace Gyre.Records
export Gyre.Keyed (Path lawWith_serve_eq)
namespace Path
export Gyre.Keyed.Path (pure_iff mono imp bind_iff bind map_iff map call sample closed each each' foldlM mapM holds couples)
end Path
end Gyre.Records
