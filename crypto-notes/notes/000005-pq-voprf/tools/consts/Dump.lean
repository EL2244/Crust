/-
lean --run Dump.lean: prints, as JSON, the constants of the translated Rust and the numbers
that Lean theorems certify. tools/consts/check.py compares them with the documents.
-/
import Sylvanite.Spec.Code.NumbersJson
import Sylvanite.Gen.Suites
import Sylvanite.Gen.ParamsPrf
import Sylvanite.Spec.Fips202.Lanes
import Sylvanite.Gen.SampleTable
import Sylvanite.Gen.Tags
import Sylvanite.Gen.Params
import Sylvanite.Spec.Encode
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ntt
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Privacy.Defs
import Sylvanite.Gen.Transcript
import Sylvanite.Proof.Math.Numbers.Table
import Sylvanite.Proof.Math.Numbers.Sizes
open sylvanite_core Sylvanite Sylvanite.Impl.Numbers

def rows (t : List (String × List String)) : Text :=
  arr (t.map fun r => arr ((r.1 :: r.2).map fun s => s.quote.toList))

def main : IO Unit := do
  let S := [("P192T", suites.P192T), ("V192", suites.V192), ("V192T", suites.V192T), ("B192", suites.B192)]
  let tags := [("KID", tags.KID), ("H1", tags.H1), ("H2", tags.H2), ("TAG_HASH", tags.TAG_HASH), ("CHECK", tags.CHECK),
    ("KEYGEN_SEED", tags.KEYGEN_SEED), ("RHO", tags.RHO), ("BLIND_HEDGE", tags.BLIND_HEDGE), ("BLIND_SEED", tags.BLIND_SEED),
    ("X_A", tags.X_A), ("X_KEY", tags.X_KEY), ("X_PRF_KEY", tags.X_PRF_KEY), ("X_GUARD", tags.X_GUARD),
    ("X_SLOTS", tags.X_SLOTS), ("X_W", tags.X_W), ("X_BETA", tags.X_BETA), ("X_R", tags.X_R), ("X_E", tags.X_E), ("X_Y", tags.X_Y),
    ("client", tags.SYS_CLIENT), ("key", tags.SYS_PK), ("INIT", tags.N_INIT), ("ROOT", tags.N_ROOT), ("LEAF", tags.N_LEAF),
    ("NODE", tags.N_NODE), ("ABSORB", tags.N_ABSORB), ("CHAL", tags.N_CHAL), ("QUERY", tags.N_QUERY), ("COINS", tags.N_COINS)]
  IO.println <| String.ofList <| obj [
    ("suites", obj (S.map fun s => (s.1, json s.2))),
    ("pd", obj (S.map fun s => (s.1, nat (words s.2.pd.val)))),
    ("l_factors", arr (PrimeCert.Cat3.lFactors.map nat)),
    ("caps", obj [("blind", nat params.MAX_BLIND_ATTEMPTS.val), ("keygen", nat params.MAX_KEYGEN_ATTEMPTS.val),
      ("tag", nat params.MAX_TAG_TRIES.val), ("tries", nat transcript.TRIES.val), ("input", nat params.MAX_INPUT_LEN.val),
      ("kappa", nat params.KAPPA.val), ("hw", nat params.HW.val), ("wide", nat params.FP_WORDS.val), ("tag0", nat (tg 0 0 0).toNat)]),
    ("fast", arr (sample_table.FAST.val.map (nat ·.val))), ("slow", arr (sample_table.SLOW.val.map (nat ·.val))),
    ("tags", obj (tags.map fun t => (t.1, nat t.2.val))),
    ("sizes", obj (Suites.sizesText.map fun s => (s.1, obj (s.2.map fun z => (z.1, nat z.2))))),
    ("inputs", rows Numbers.inputsText),
    ("repair", arr [nat Numbers.repairText.1, nat Numbers.repairText.2]),
    ("bounds", rows Numbers.tableText)]
