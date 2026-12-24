/-! # The texts as lower.sh gives them -/
namespace NistP.Small.Cpu

def smallX86 : String := include_str "small-x86.ll"
def smallA64 : String := include_str "small-a64.ll"
def vecX86 : String := include_str "vec-x86.ll"
def cX86 : String := include_str "cpu-x86.ll"
def cA64 : String := include_str "cpu-a64.ll"

end NistP.Small.Cpu
