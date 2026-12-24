import Sylvanite.Spec.Math.Quantum.PrfKeys
import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Spec.Leak.RedKey
import Sylvanite.Spec.Final.RedCache
import Sylvanite.Spec.Lemmas.Math.Protocol.Observe
import Sylvanite.Spec.Lemmas.Math.Leak.Results
/-!
The keys phase of the quantum PRF proof when KeyGen leaks. The proof in Proof/Math/Quantum/Prf* passes a
number from KeyGen to the adversary; here it encodes what KeyGen and the loading of the key show.
-/
open ENNReal
namespace Sylvanite.Final.QPrfL
open Quantum Suite Suite.QPrf QPrf Seeding Leak
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- Binary numbers in base 3, separated by the digit 2: the size is linear. -/
def pack (l : List ℕ) : ℕ := Nat.ofDigits 3 ([2].intercalate (l.map (Nat.digits 2) ++ [[1]]))
def unpack (n : ℕ) : List ℕ := ((Nat.digits 3 n).splitOn 2).dropLast.map (Nat.ofDigits 2)

def code (g : Shown) (ld : Words) : ℕ := pack [g.1, pack (g.2.map pack), pack (ld.map pack)]
def decode (n : ℕ) : Shown × Words :=
  let w i := (unpack ((unpack n).getD i 0)).map unpack
  (((unpack n).getD 0 0, w 1), w 2)
variable (L : N.Shows)

noncomputable def keyGenK (seed : Digest) :
    (C.seeding N).M (ℕ × Option (Fin P.keyTries × (C.suite N).ServerKey)) :=
  Leak.keyGen L seed >>= fun g => g.2.elim (pure (code g.1 [], none)) fun k =>
    (fun ld => (code g.1 ld, some k)) <$> (C.seeding N).lift (loadSk k.2)

/-- `attempts`, except that KeyGen leaks. -/
noncomputable def partiesK (W : (C.suite N).Codec) : Parties C N ℕ :=
  { attempts W with keyGen := keyGenK L }

variable (T : Setting C N)

noncomputable abbrev typK := typed T.W (partiesK L T.W) T.Good
noncomputable def mkK : Comp (Q₂ C N) (R₂ C N) (Made C N) := (typK L T).make.subst (ask₂ C N)
/-- The simulator's keys. -/
noncomputable def parK {u} (d : (C.suite N).ServerKey)
    (Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F) : Par C N u :=
  ⟨d, Pt, fun ks => symsOf (sks u d ks), fun _ => mkK L T⟩

variable (kept : Kept C N)

/-- The leakage for a given public key, from attempts of one's own. -/
noncomputable def ownK (k : (C.suite N).Pub) : Comp (Q₂ C N) (R₂ C N) ℕ :=
  (liftR ((C.seeding N).lift (own L kept k.pk k.π >>= fun g => code g <$> loadShown k.pk)) :
    Comp (TQ C N) (TR C N) ℕ).subst (ask₂ C N)

variable (d : (C.suite N).ServerKey) {u : ℕ} {M : Reg (Q₂ C N)}

/-- The experiment on one key without leakage: it makes the leakage and the other keys itself. -/
noncomputable def single (F : Family C N (u + 1) M) : Family C N 1 M := fun ks _ =>
  (key? ks 0).elim (pure false) fun k => liftR (liftL (ownK L kept k.1.1.pub)) >>= fun l =>
    among (mkK L T) F (l, (blank T d k.1.1.pub).2)

/-- The reduction. -/
noncomputable abbrev afterK (F : Family C N (u + 1) M) := ((single L T kept d F).after T d).restrict

end Sylvanite.Final.QPrfL
