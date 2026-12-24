import Sylvanite.Spec.Sponge.TimedClaims
import Sylvanite.Spec.Cost.Sharp
/-!
The claims of Spec/Cost/Sharp.lean when only Keccak-f[1600] is ideal. Outside `omu` every call of the hash
function or of the permutation counts as a test.
-/
open ENNReal Aeneas Aeneas.Std
namespace Sylvanite.Cost
open Final Model Scheme

variable {G α : Type} {RG : G → Type} {Z : Suite} {Leak : Type} (r : Rates) (d : Usize) (Γ : Play Rpm Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (Y : Simulator Rom Rom Leak) (M : Machines Z Leak)
  (k : Numbers)

/-- The bytes written by the adversary with the simulator code built in. -/
def bytesP (n : Count) (l : ℕ) : ℕ := l + (136 * d.val + 1) * n.hash

/-- `Quick` for the adversary with the simulator code built in. -/
def QuickP (A : timedP.Adv G RG α) (F : ℕ → Forger Z) (n : Count) (x : Extra) (t l m : ℕ) : Prop :=
  let t' := t + (330000 + 748 * d.val) * n.hash
  CheapP M A F n.key (t' + r.steps n x (bytesP d n l) m) n.eval x.tests

/-- At most `s` corruptions and enrolments, and `m` bytes in the calls of the game, one more for each call. -/
structure Says (A : timedP.Adv G RG α) (strs : G → List Bytes) (spare : G → ℕ) (s m : ℕ) : Prop where
  spare : Calls A spare s
  calls : Calls A (fun q => size (strs q) + 1) m

/-- `Wide` for an adversary that also calls the permutation. -/
structure WideP (A : timedP.Adv G RG α) (nums : G → List ℕ) (strs : G → List Bytes) (out : α → List Bytes)
    (counted : G → ℕ) (n : Count) (t l : ℕ) : Prop where
  effort : EffortP A nums strs out t l
  calls : Calls A counted (2 ^ 90)
  requests : n.eval < 2 ^ 64

structure SharpP : Prop where
  /-- The simulator code calls no oracle of the game, so `Checks` counts the adversary's own calls. -/
  omu : ∀ A (n : Count) x N T t l m, AtServersP d.val (silent A) { n with check := x.tests } N →
    Checks (coded d A) x m → WideP A srvNums srvStrs forged (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 →
    n.value = 0 → n.session = 0 → n.close = 0 → strings n + (32 + r.weight) * x.tests ≤ T →
    Γ.servers (S.omu (silent A)) ≤ server M k (M.omu · (coded d A)) n.key T + slack (N + 2 ^ 22) ∧
      QuickP r d M A (M.omu · (coded d A)) n x t l m
  poprf : ∀ A n N T t l s m, AtServersP d.val (silent A) n N → Says A srvStrs corrupts s m →
    WideP A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 →
    strings n + r.weight * n.hash ≤ T →
    gap (Γ.servers (silent A)) (S.ideal ((Shake.sponge.emul d.val).simulator Y) (silent A) true) ≤
      server M k (M.prf n.key · (coded d A)) n.key T + k.client n.session T + slack N ∧
      QuickP r d M A (M.prf n.key · (coded d A)) n ⟨n.hash, bytesP d n l, s⟩ t l m
  omuAll : ∀ A n N T t l s m, AtServersP d.val (silent A) n N → Says A srvStrs corrupts s m →
    WideP A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n t l → 0 < n.key → n.key < 2 ^ 60 →
    strings n + r.weight * n.hash ≤ T →
    Γ.servers (S.omu (silent A)) ≤ server M k (M.prf n.key · (coded d A)) n.key T +
      k.client n.session T + slack (N + 2 ^ 22) ∧
      QuickP r d M A (M.prf n.key · (coded d A)) n ⟨n.hash, bytesP d n l, s⟩ t l m
  password : ∀ g p A B n N T t l s m, WithinP d.val (silent A) Pw.srvCalls Pw.cliCalls n N →
    AlikeP B (drawnP A) → Within (silent B) Told.srvCalls Told.cliCalls n → Says B toldStrs Told.spare s m →
    WideP B toldNums toldStrs (fun _ => []) (fun _ => 1) n t l → 0 < n.key → n.key < 2 ^ 60 →
    strings n + r.weight * n.hash ≤ T →
    Γ.pw g p (silent A) ≤ p + server M k (M.pw n.key · (coded d B)) n.key T + k.client n.session T +
      k.client n.start T + slack N ∧
      QuickP r d M B (M.pw n.key · (coded d B)) n ⟨n.hash, bytesP d n l, s⟩ t l m

/-- `Data.Sharp` in the permutation model. -/
def _root_.Sylvanite.Final.Data.SharpP {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8)
    (conf : ℕ → ℕ → sylvanite_reduce.omu.Conf) {Leak} (f : ℕ → Leak) (Γ : Play Rpm Leak) (k : Numbers) : Prop :=
  ∃ cx, sylvanite_core.api.context id = .ok (some cx) ∧ Cost.SharpP (Z := C.suite N) r d Γ (D.spec.mapLeak f)
    ((D.spec.simulator D.last D.sim (M := Rom)).mapLeak f) ((machines id cx conf).seeing f) k

end Sylvanite.Cost
