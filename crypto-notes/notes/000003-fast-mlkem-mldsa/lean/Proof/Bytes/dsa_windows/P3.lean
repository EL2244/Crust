import Proof.Bytes.dsa_windows.Worst
namespace PQ.Bytes.dsa_windows
open Isa.Link PQ.Code PQ.Image.dsa_windows
set_option maxRecDepth 100000
theorem piece3 : passes dsa_windows (object dsa_windows) 512 4 worst.1 linked 3 = true := by decide +kernel
end PQ.Bytes.dsa_windows
