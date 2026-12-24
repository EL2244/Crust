import Aggregate.Honest.Statement.Pairs
import Aggregate.Honest.Statement.Served
import Aggregate.Honest.Statement.Shown

/-! # Honest provers: order of reading, and controls

Read Complete first: a witness gives an accepted proof. Test, TableValue, MessageValue, Permutation, RegistrationTest and PairsTest are programs. The claims on
them (TestMeaning, Sample, Shown, Registration, Pairs) say that a run that passes gives the model's relation, so nobody has to trust the programs. Served puts one
sample into the built scheme. Registered states the tests on registration at the samples.

Each test script sits next to a record of a pass. In the scripts run/aggregate-sample*.sh the kernel checks Shown of each form at the shipped list;
in run/aggregate-registered*.sh it checks the claims of Registered. The script run/aggregate-register.sh runs the test on registration for the sample's keys as compiled code. The script run/aggregate-forms.sh runs, as compiled code, the tests on
the prover's tables for samples of the module form, of the ring form, near category 3 and for unregistered keys, and the tests on the ring form's header and on the
commitment for unregistered keys. -/

noncomputable section
namespace Aggregate
open Aggregate.Iop Aggregate.Reader Aggregate.Hashed Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Scheme (Fixed closedForm SolverOk Serves AccTrue statement)
open Aggregate.Iop.Mod.Fidelity.End (fixed)

namespace Outer
/-- **Proof words add nothing to a formed claim.** There the relation of the check with its proof words apart is the outer relation. -/
def Apart : Prop := ∀ (F : Fixed Nw) (x : Claim) w, x.Formed → ((opened F).rel x w ↔ Relation F x w)
/-- **A formed claim with no witness is refused.** The claim is fixed before the hash. A classical prover with at most n calls is accepted with at most the
extraction error, which is about 2^-108 at 2^34 calls. -/
def Refused : Prop := ∀ F sol (x : Claim) n ε, SolverOk sol → x.Formed → (∀ w, ¬ Relation (closedForm F sol) x w) →
  Completes (opened (closedForm F sol)) x n ε → 1 - ε ≤ error n
/-- Control: at toy matrices some formed claim passes each test that reads no table, the test of the accumulated claim
among them, and has no witness. In the proof these matrices leave no claim of the system a witness. -/
def Barren : Prop := ∃ F sol, ∃ x : Claim, let G := closedForm F sol; let y := x.bundle 0
  SolverOk sol ∧ x.Formed ∧ x.shown = x.com ∧
  Steps (Mod.Scheme.shape x.cls) (KeyLists.listSize x.com) (Mod.Scheme.innerCount x.cls) x.call x.entries ∧
  Serves x.cls (KeyLists.listSize x.com) ∧ AccTrue G x.cls (statement G x.com x.cls y.nm y.acc) y.nm ∧ ∀ w, ¬ Relation G x w
end Outer

namespace Honest
open Fips204
/-- The tests on keys and streams that come before the tree, for keys with the counts of values that their streams keep. -/
def Reg.Fit (keys : List (Common.Bytes × ℕ)) (least : ℕ) (absent : Common.Bytes) : Prop :=
  keys ≠ [] ∧ keys.length ≤ 256 ∧ (keys.map fun k => Reg.squeeze 136 k.1 8).Nodup ∧
  (∀ k ∈ keys, k.1.length = 1952 ∧ least ≤ k.2) ∧
  ∀ pk ∈ absent :: keys.map Prod.fst, (Reg.matrix (pkDecode ml65 pk).1).isSome
/-- **The tests on registration can pass.** For keys and streams that fit, each test accepts some header, which by the
sound claims is the registered one. One key with a stream of zeros fits. -/
def Reg.Met : Prop :=
  (∀ keys absent σ, Reg.Fit (keys.map fun k => (k.1, (Digest.kept k.2).length)) 9216 absent →
    ∃ com, Reg.test keys absent σ com = true) ∧
  (∀ v keys absent σ, Reg.Fit (keys.map fun k => (k.1, (Digest.Family.keptIn k.2).length)) 8192 absent →
    ∃ com, Reg.Pair.test v keys absent σ com = true) ∧
  Reg.Fit [(Sample.key0, (Digest.kept 0).length)] 9216 Sample.key0 ∧
  Reg.Fit [(Sample.key0, (Digest.Family.keptIn (0 : Digest.Family.Draws 8600)).length)] 8192 Sample.key0
open Sample in
/-- **The runs joined.** Let Shown hold at the list of system 18. If the three tests on the lists pass too, some setting meets
the premises of the built circuit, has the absent key and has a witness on the sample. If the test on registration passes, then
at each setting with the sample's key, ExpandA and the absent key, on some table, the game admits the submission with any proof
words, and its own check accepts some prover's words. The absent key is that of the standard's hash. -/
def Sample.Joined : Prop := (∀ file P sol, Kernel.Shown (file 18) →
  (Mod.Fidelity.End.Passed file P → ∃ F₀ w, Built.Premises F₀ file P ∧ F₀.absent = absent ∧ Outer.Relation (fixed F₀ file P sol) claim w) ∧
  ∀ (x : Fin 3 → Digest.Stream) F₀ b, Reg.test [(key0, x 0), (key1, x 1), (key2, x 2)] absent salt (header.map (·.toFin)) = true →
    (∀ i : Fin 7, F₀.key 18 i = (words.getD (2 + i) 0).toFin) → F₀.eA = Built.expand → F₀.absent = absent →
    let G := Built.form (fixed F₀ file P sol) b Built.onRequest
    ∃ T, ∀ s₀, (∀ π, G.admitted T [(.inl sub.list, salt)] (whole π)) ∧
      Completes (G.proof.apart () fun _ π => G.stmt T s₀ (whole π)) claim (2 ^ 34) (1 / 2 ^ 35)) ∧
  absent = real.h ("aggregate/absent-key".toList.map fun c => .ofNat _ c.toNat) 1952
end Honest
end Aggregate
