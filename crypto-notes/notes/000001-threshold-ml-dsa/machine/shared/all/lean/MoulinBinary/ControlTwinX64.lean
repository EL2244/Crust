import MoulinBinary.ControlTwin
/-! The binary of the small program for x86-64, as MoulinBinary.ToolBuild compiles it, but for a stack of 512 bytes. -/
namespace Threshold.Processor.Control.Twin.X
open Lang

/-- The calls of commit, reveal and reply, the body, an entry that wipes the store (not used here), and the entry. -/
def parts : List (Nat × Nat) := [
  (176, 0xccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc358017401f88348c08be38b48d0ff5241027400fa834908e28341d48b4cdc8b48f63345ed3345e43345ffef0f4566f6ef0f4566edef0f4566e4ef0f4566dbef0f4566d2ef0f4566c9ef0f4566c0ef0f4566ffef0f66f6ef0f66edef0f66e4ef0f66dbef0f66d2ef0f66c9ef0f66c0ef0f66db3345c9334520478b4d184f8b4910578b4908778b4908408b48388b48078b49),
  (160, 0xccccccccccccccccccccccccccccccccccccccccccccccccc3e38b48d0ff5241027400fa834908e28341d48b4cdc8b48f63345ed3345e43345ffef0f4566f6ef0f4566edef0f4566e4ef0f4566dbef0f4566d2ef0f4566c9ef0f4566c0ef0f4566ffef0f66f6ef0f66edef0f66e4ef0f66dbef0f66d2ef0f66c9ef0f66c0ef0f66db3345c93345c03345184f8b4910578b4908778b4910408b48388b48078b49),
  (160, 0xccccccccccccccccccccccccccccccccccccccccccccccc3e38b48d0ff5241027400fa834908e28341d48b4cdc8b48f63345ed3345e43345ffef0f4566f6ef0f4566edef0f4566e4ef0f4566dbef0f4566d2ef0f4566c9ef0f4566c0ef0f4566ffef0f66f6ef0f66edef0f66e4ef0f66dbef0f66d2ef0f66c9ef0f66c0ef0f66db3345c9334520478b4d184f8b4910578b4908778b4918408b48388b48078b49),
  (192, 0xccccccccccccccccccccccccccccccccccc3c033807f8d4dfffffd68e800000080bf8d4d000000a0878949f87e0f4c66207f7e0f45f300000090878949f87e0f4c66107f7e0f45f300000088878949f87e0f4c66087f7e0f45f300000080878949f87e0f4c663f7e0f45f3000000988789490888cf450f4800fe834800000001bff6b60f40c6940f4000f98348704fb60f41704f884108b60ff87e0f4c66187f7e0f45f3f372c23b4810408d48007f0ff300000080978d4970478d49c0ef0f66),
  (448, 0xccccccccccccccccccccccccccccccccccccccccccccccccccccccccc300f883480000020024a48d4824248d48f57500ff8348ff7f8d485000000040bfffef0f4566f6ef0f4566edef0f4566e4ef0f4566dbef0f4566d2ef0f4566c9ef0f4566c0ef0f4566ffef0f66f6ef0f66edef0f66e4ef0f66dbef0f66d2ef0f66c9ef0f66c0ef0f66db3345d23345c93345c03345ff33f633d233c933c0335f415b5c415d415e410288440373d13b48000000ffb841f572f13b4801768d4806880b73f13b48f372f73b4810768d48067f0ff30d73f73b483e3c8d4804e7c14804efc1483e0c8d48d68b485e5ff572f13b4801768d4806880b73f13b48f372f73b4810768d48067f0ff30d73f73b483e3c8d4804e7c14804efc1483e0c8d485e5ff372f73b4810768d48067f0ff30d73f73b48c033c0ef0f6600000180bf8d483e8d485efffffec0e8604789490000009024848b48584789490000008824848b48504789490000008024848b48484789497824448b48404789497024448b48384789496824448b48304789496024448b48284789495824448b48204f894d1847894d104f8949085789493f8949fe8b4c56514150415152564155415441535741fa1e0ff3),
  (320, 0xccccccccccccccccccccccccccccccccccc300f883480000020024a48d4824248d48f57500ff8348ff7f8d485000000040bfffef0f4566f6ef0f4566edef0f4566e4ef0f4566dbef0f4566d2ef0f4566c9ef0f4566c0ef0f4566ffef0f66f6ef0f66edef0f66e4ef0f66dbef0f66d2ef0f66c9ef0f66c0ef0f66db3345d23345c93345c03345ff33f633d233c933c0335f415b5c415d415e415e5f5e5ff372f73b4810768d48067f0ff30d73f73b48c033c0ef0f6600000180bf8d483e8d485efffffd00e8604789490000009024848b48584789490000008824848b48504789490000008024848b48484789497824448b48404789497024448b48384789496824448b48304789496024448b48284789495824448b48204f894d1847894d104f8949085789493f8949fe8b4c56514150415152564155415441535741fa1e0ff3)]
def entries : List (String × Nat × Nat) := [("small", 1136, 384)]
def binary : Binary Unit := written Machine.x64 parts 512 [] entries prog
/-- je and mov in the place of cmovne: the same result, with a branch on the secret. -/
def branch : Binary Unit := patch binary [(568, [0x74, 0x02, 0x8B, 0xCF])]
/-- r11 is not cleared before the commit: r9 is cleared twice. -/
def out : Binary Unit := patch binary [(31, [0xC9])]
/-- The workspace is not wiped: jmp in the place of jae, past the loop. -/
def work : Binary Unit := patch binary [(1284, [0xEB])]
/-- r11 is not cleared before the return: r10 is cleared twice. -/
def reg : Binary Unit := patch binary [(1333, [0xD2])]
/-- The lowest 8 bytes of the stack are not wiped: 63 pushes of zero in the place of 64. -/
def stack : Binary Unit := patch binary [(1407, [0x3F]), (1430, [0xF8, 0x01])]
theorem passes : Passes binary := Twin.passes x64_eq (by decide +kernel)
theorem branch_fails : Times branch ∧ Fails branch prog := times x64_eq (by decide +kernel)
theorem out_fails : Times out ∧ Fails out prog := times x64_eq (by decide +kernel)
theorem work_fails : Leaves work ∧ Fails work prog := leaves x64_eq (by decide +kernel)
theorem reg_fails : Leaves reg ∧ Fails reg prog := leaves x64_eq (by decide +kernel)
theorem stack_fails : Leaves stack ∧ Fails stack prog := leaves x64_eq (by decide +kernel)

end Threshold.Processor.Control.Twin.X
