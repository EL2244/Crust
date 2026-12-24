import MoulinBinary.ControlX64
/-! Binaries for x86-64 that call out or hash. -/
namespace Threshold.Processor.Control.X

theorem out_differs : Times Machine.x64 (code reply) 1 := times x64_eq (by decide +kernel)
theorem hash_differs : Times Machine.x64 (hashing (test ++ [0x74, 0x00])) 2 := times x64_eq (by decide +kernel)
/-- Without a flaw: a clean call out, a hash function with no branch. -/
theorem clean2 : Passes Machine.x64 (code ([0x33, 0xC0] ++ reply)) 1 := passes x64_eq (by decide +kernel)
theorem clean3 : Passes Machine.x64 (hashing []) 2 := passes x64_eq (by decide +kernel)

end Threshold.Processor.Control.X
