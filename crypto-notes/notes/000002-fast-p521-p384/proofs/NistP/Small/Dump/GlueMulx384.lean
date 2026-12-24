import NistP.Small.Api
import NistP.Small.Dump.Mulx384
namespace NistP.Small.Dumps

/-- The programs of mulx384 on the machine of tapeFn (OnTape.of). -/
#control mulx384_tape : ((List.range 15).all { mulx384 with narrow := 1, zeros := 0, form.fresh := false }.tapeOk && (List.range 4).all { mulx384 with narrow := 1, zeros := 0, form.fresh := false }.writerOk) = true
/-- The functions of fastp.h on the model of the glue: signing for all lengths of the digest up to the size of n, verification for two (OnGlue.of). -/
#control mulx384_glue : ([(0, 0), (1, 0), (5, 0), (3, 32), (3, 48), (4, 32), (4, 48)] ++ (List.range 49).map (2, ·)).all (fun x : ℕ × ℕ => { mulx384 with form.fresh := false }.glueOk x.1 x.2) = true

end NistP.Small.Dumps
