import NistP.GoSmall.Asm.Eval
import NistP.GoSmall.Check.ScanFind
/-! # The places and functions of scan384 and scan521 -/
namespace NistP.GoSmall.Asm.Runs
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def_value scanner384 : Scanner := Scanner.find ifma "Lgo_scan384" 8 negation384
def_value scanner521 : Scanner := Scanner.find ifma "Lgo_scan521" 11 negation521

end NistP.GoSmall.Asm.Runs
