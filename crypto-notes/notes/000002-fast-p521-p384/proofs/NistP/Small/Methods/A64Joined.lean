import NistP.Small.Methods.Under
import NistP.Small.Served.A64
import NistP.Small.Served.Paced
/-! # The join to the C under a method, with the words that a feature word sets on AArch64 -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Text

theorem joined_method [Routines] {env p A call C R X} {D E : Dump} (cpu : ℕ) (l : D.combs.length = 4) (w : ∀ v, Cleans env p A (call (wipeRun (forCpu D cpu v))) false)
    (h : ∀ v, ∀ i ∈ D.numbers, Serves env p A call C (forCpu D cpu v) R X i) (m : ∀ v, ∀ i ∈ [1, 17], Serves env p A call C (forCpu (D.under E) cpu v) R X i)
    (c : Text.fit (D.under E)) (e : ∀ r, (call r).nArg = r.all) :
    Text.JoinedAt env p A call C (Dump.under { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } E) R X false pacesOf :=
  Text.joined_under (by exact l) pacesOf_ne (fun v _ => w v) (fun i hi _ _ v _ => h v i hi) (fun i hi v _ => m v i hi) (Text.fit_with c _) e

end NistP.Small.A64
