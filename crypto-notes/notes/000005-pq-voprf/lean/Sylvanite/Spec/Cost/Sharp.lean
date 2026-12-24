import Sylvanite.Spec.Cost.Data
import Sylvanite.Spec.ParSteps
/-!
The claims with running time, for the machines of Spec/Cost/Claims.lean against Module-LWE and the PRF. Hash calls in
the format of H2, tests and corruptions have their own counts and prices; the prices depend on whether the suite lifts
tags. `Wide` gives the limits on the adversary.
-/
open ENNReal Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Cost
open Final Model Scheme

/-- A string whose first word has the kind of H2. -/
def isOutput (b : Bytes) : Bool := decide (8 ≤ b.length) && decide ((b.getD 4 0).toNat = 2)

/-- Steps for each test and for each of its bytes, and the hash calls that a test counts for. -/
structure Rates where
  (test byte weight : ℕ)

/-- For V192 and B192. -/
def Rates.plain : Rates := ⟨num(priceTest) * 2 ^ 25, 9 * 2 ^ 11, 4⟩
/-- For P192T and V192T. -/
def Rates.tagged : Rates := ⟨num(priceTestT) * 2 ^ 26, 2 ^ 18, 70⟩
/-- More for each test and less for each byte, which suits long strings. -/
def Rates.long (r : Rates) : Rates := ⟨2 ^ 33, 7 * 2 ^ 10, r.weight⟩

/-- The number of tests, their bytes with one more for each string, and the number of corruptions and
enrolments. -/
structure Extra where
  (tests bytes spare : ℕ)

section
variable {G α : Type} {RG : G → Type} (A : timed.Adv G RG α)

/-- The tests are the hash calls in the format of H2; the calls of the game have at most `m` bytes, one
more for each call. -/
structure Asks (strs : G → List Bytes) (spare : G → ℕ) (x : Extra) (m : ℕ) : Prop where
  tests : A.Cost (Sum.elim (Sum.elim (fun _ => 0) fun b => if isOutput b then 1 else 0) fun _ => 0) x.tests
  bytes : A.Cost (Sum.elim (Sum.elim (fun _ => 0) fun b => if isOutput b then b.length + 1 else 0) fun _ => 0)
    x.bytes
  spare : Calls A spare x.spare
  calls : Calls A (fun q => size (strs q) + 1) m

/-- `Effort`, and over all keys fewer than 2^64 requests and at most 2^90 calls of weight `counted`. -/
structure Wide (nums : G → List ℕ) (strs : G → List Bytes) (out : α → List Bytes) (counted : G → ℕ) (n : Count)
    (t l : ℕ) : Prop where
  effort : Effort A nums strs out t l
  calls : Calls A counted (2 ^ 90)
  requests : n.eval < 2 ^ 64
end

/-- The tests are the calls of `check`; the other calls of the game and the output have at most `m` bytes. -/
structure Checks {Leak} (A : timed.Adv Srv (Srv.Ans Leak) Forgery) (x : Extra) (m : ℕ) : Prop where
  tests : Calls A Srv.wCheck x.tests
  bytes : Calls A (fun q => q.wCheck * size (srvStrs q)) x.bytes
  spare : Calls A corrupts x.spare
  calls : A.Bound (Sum.elim (fun _ => 0) fun q => (1 - q.wCheck) * (size (srvStrs q) + 1)) m
    fun f => size (forged f) ≤ m

variable {Z : Suite} {Leak : Type} (r : Rates) (Γ : Play Rom Leak) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak)
  (Y : Simulator Rom Rom Leak) (M : Machines Z Leak) (k : Numbers)

/-- The steps of the machines against Module-LWE and the PRF, besides the adversary's ticks. -/
def Rates.steps (n : Count) (x : Extra) (l m : ℕ) : ℕ :=
  r.test * x.tests + r.byte * x.bytes + 2 ^ 17 * n.hash + 2 ^ 10 * l +
    2 ^ 30 * x.spare + overhead n m

/-- The machines for `F i` are cheap at these prices. -/
def Quick {G α} {RG : G → Type} (A : timed.Adv G RG α) (F : ℕ → Forger Z) (n : Count) (x : Extra) (t l m : ℕ) : Prop :=
  Cheap M A F n.key (t + r.steps n x l m) n.eval x.tests

structure Sharp : Prop where
  omu : ∀ A (n : Count) x T t l m, AtServers A { n with check := x.tests } → Checks A x m →
    Wide A srvNums srvStrs forged (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 → n.value = 0 →
    n.session = 0 → n.close = 0 → strings n + (32 + r.weight) * x.tests ≤ T →
    Γ.servers (S.omu (untimed A)) ≤ server M k (M.omu · A) n.key T ∧ Quick r M A (M.omu · A) n x t l m
  poprf : ∀ A n x T t l m, AtServers A n → Asks A srvStrs corrupts x m →
    Wide A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 →
    strings n + r.weight * x.tests ≤ T →
    gap (Γ.servers (untimed A)) (S.ideal Y (untimed A) true) ≤
      server M k (M.prf n.key · A) n.key T + k.client n.session T ∧ Quick r M A (M.prf n.key · A) n x t l m
  omuAll : ∀ A n x T t l m, AtServers A n → Asks A srvStrs corrupts x m →
    Wide A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 →
    strings n + r.weight * x.tests ≤ T →
    Γ.servers (S.omu (untimed A)) ≤ server M k (M.prf n.key · A) n.key T + k.client n.session T ∧
      Quick r M A (M.prf n.key · A) n x t l m
  password : ∀ g p A B n x T t l m, Within A Pw.srvCalls Pw.cliCalls n → Alike B (drawn A) →
    Within B Told.srvCalls Told.cliCalls n → Asks B toldStrs Told.spare x m →
    Wide B toldNums toldStrs (fun _ => []) (fun _ => 1) n t l →
    0 < n.key → n.key < 2 ^ 60 → strings n + r.weight * x.tests ≤ T →
    Γ.pw g p (untimed A) ≤ p + server M k (M.pw n.key · B) n.key T + k.client n.session T +
      k.client n.start T ∧ Quick r M B (M.pw n.key · B) n x t l m

def _root_.Sylvanite.Final.Data.Sharp {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N)
    (r : Rates) (id : U8) (conf : ℕ → ℕ → omu.Conf) {Leak} (f : ℕ → Leak) (Γ : Play Rom Leak)
    (k : Numbers) : Prop :=
  ∃ cx, api.context id = .ok (some cx) ∧ Cost.Sharp (Z := C.suite N) r Γ (D.spec.mapLeak f)
    ((D.spec.simulator D.last D.sim (M := Rom)).mapLeak f) ((machines id cx conf).seeing f) k

end Sylvanite.Cost
