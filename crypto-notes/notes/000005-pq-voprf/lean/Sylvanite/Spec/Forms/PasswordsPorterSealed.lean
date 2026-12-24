import Sylvanite.Spec.Forms.PasswordsPorterRaid
import Sylvanite.Spec.Math.Passwords.Sealed.Defs
import Sylvanite.Spec.Code.Pw.YardSealedApi
import Sylvanite.Spec.Lemmas.Witness.PwYardSealed
/-!
The adversary `swap` of the raid: it gives the raid both keys of each pair, and answers `false` once the claim has
lapsed.

The claim. Secrecy of data keys on the web server's machine (Spec/Passwords/YardSealed.lean): with the calls of
PasswordsPorterRaid.lean, keys that code/pw/src/porter.rs draws for the hidden password cannot be told from random
stand-ins. The bound is that of `sealed` at the adversary `swap` (which evaluates `tested`), and twice the bound of
binding. The verifiable term is not capped here; Spec/Code/Pw/YardKept.lean caps it behind honest failure counts. The
claim lapses for all keys: when a tested key begins to move to another password, which in this game is the
adversary's; when a tested key or its stand-in comes out of a call without the hidden password; when drawn keys repeat
(below 2n²/2^256 after n enrolments, argued); at the first forgery (the bound on forging is proved with the true keys
only); when the adversary holds, at any time, a key under which a record was stolen, or the current key at a login on
a retired record. Keys shown to guesses at the web server are replaced too. Not covered: a change to another secret
password, tested accounts with different passwords, offline search, keys that the application chose, theft of a
waiting renewal (it holds the key).
-/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable {Leak : Type} (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape) (M : Reg Final.Bytes)
/-- The adversary of the raid: it gives the raid both keys of each pair, and answers `false` once the claim has lapsed. -/
noncomputable def swap [Raid.Channel] {M : Model Final.Bytes H} (T : Scheme Final.Bytes H Leak) (tenant : Final.Bytes) (tested : Final.Bytes → Bool)
    (A : Adv M Leak Yard.Op Yard.Op.Ans Bool) : Adv M Leak Raid.Op Raid.Op.Ans Bool :=
  (fun x => x.1 && x.2) <$> Yard.swapper shape T hard tenant tested A

end Sylvanite.Headline
