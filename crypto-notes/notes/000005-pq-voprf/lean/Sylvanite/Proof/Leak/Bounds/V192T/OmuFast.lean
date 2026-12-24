import Meta.Num
import Sylvanite.Proof.Leak.Bounds.V192T.OmuServe
import Sylvanite.Spec.ParSteps
open sylvanite_core sylvanite_reduce Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_open omu.step omu.ready omu.on_pair omu.on_eval omu.asking omu.coins omu.putting serve.enter
bound_theorem fast_test7 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 128) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 128, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 128⟩
bound_theorem fast_judge7 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 128 → input.val.length ≤ 128 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 128, 2 ^ 30, 1, num(bytesJudge) + 2 * 128⟩
bound_theorem fast_test8 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 256) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 256, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 256⟩
bound_theorem fast_judge8 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 256 → input.val.length ≤ 256 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 256, 2 ^ 30, 1, num(bytesJudge) + 2 * 256⟩
bound_theorem fast_test9 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 512) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 512, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 512⟩
bound_theorem fast_judge9 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 512 → input.val.length ≤ 512 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 512, 2 ^ 30, 1, num(bytesJudge) + 2 * 512⟩
bound_theorem fast_test10 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 1024) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 1024, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 1024⟩
bound_theorem fast_judge10 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 1024 → input.val.length ≤ 1024 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 1024, 2 ^ 30, 1, num(bytesJudge) + 2 * 1024⟩
bound_theorem fast_test11 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 2048) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 2048, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 2048⟩
bound_theorem fast_judge11 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 2048 → input.val.length ≤ 2048 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 2048, 2 ^ 30, 1, num(bytesJudge) + 2 * 2048⟩
bound_theorem fast_test12 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 4096) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 4096, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 4096⟩
bound_theorem fast_judge12 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 4096 → input.val.length ≤ 4096 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 4096, 2 ^ 30, 1, num(bytesJudge) + 2 * 4096⟩
bound_theorem fast_test13 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 8192) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 8192, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 8192⟩
bound_theorem fast_judge13 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 8192 → input.val.length ≤ 8192 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 8192, 2 ^ 30, 1, num(bytesJudge) + 2 * 8192⟩
bound_theorem fast_test14 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 16384) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 16384, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 16384⟩
bound_theorem fast_judge14 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 16384 → input.val.length ≤ 16384 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 16384, 2 ^ 30, 1, num(bytesJudge) + 2 * 16384⟩
bound_theorem fast_test15 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 32768) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 32768, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 32768⟩
bound_theorem fast_judge15 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 32768 → input.val.length ≤ 32768 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 32768, 2 ^ 30, 1, num(bytesJudge) + 2 * 32768⟩
bound_theorem fast_test16 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ 65536) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsTestT) + 75 * 65536, 2 ^ 30, 66, num(bytesTest + bytesTags) + 67 * 65536⟩
bound_theorem fast_judge16 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ num(fpBytes)) m.val → info.val.length ≤ 65536 → input.val.length ≤ 65536 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨num(stepsJudge) + 2 * 65536, 2 ^ 30, 1, num(bytesJudge) + 2 * 65536⟩
bound_theorem fast_long : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (l : ℕ) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w,
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨num(stepsLongT) + 47 * l, 2 ^ 30 + 16 * l, 66, num(bytesTest + bytesTags) + 67 * 65536⟩
end Sylvanite.Leak.Bounds.V192T
