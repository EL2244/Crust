import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Suite
import Sylvanite.Spec.Forms.PasswordsCode
import Sylvanite.Spec.Passwords.Uses
import Sylvanite.Spec.Passwords.CrowdUses
import Sylvanite.Spec.Passwords.LiveWorks
import Sylvanite.Spec.Passwords.YardOffline
import Sylvanite.Spec.Passwords.YardLive
import Sylvanite.Spec.Code.Pw.YardStory
import Sylvanite.Spec.Code.Pw.LimitBlindApi
import Sylvanite.Spec.Code.Pw.LimitRaidJoined
/-! Abbreviations for the claims on code/pw in lean/Challenge/Hardening.lean. -/
namespace Sylvanite.Claim
open Final Final.Uc Suites Pw Impl Impl.Pw Impl.Code ENNReal

/-- The suites under password hardening: with tags, one input. -/
inductive PwId | P192T | V192T

@[reducible] noncomputable def PwId.row : PwId → Row
  | .P192T => SuiteId.P192T.row
  | .V192T => SuiteId.V192T.row

namespace Row
variable (S : Row)

/-- The facts that `pw` needs in order to typecheck. The claims assert them. -/
structure Follows : Prop where
  refines : ∀ O h, @ApiRefines O h S.rust.id S.D.spec
  brief : ∀ O, Brief S.D.spec O
  seed : S.D.spec.seed = bytes num(digestBytes)

/-- code/pw over api.rs, with the hash layer, Argon2id and shapes of keys of `g`. -/
noncomputable def pw (f : S.Follows) (g : Given) : Impl.Pw.Setting :=
  { g with id := S.rust.id, S := S.D.spec, refines := f.refines, brief := f.brief, seed := f.seed }

variable (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)

/-- The OPRF's term (Spec/Uc/Claims.lean), without and with verifiability. -/
noncomputable abbrev plainTerm := S.D.plainOprf noAttempt hard S.plain
noncomputable abbrev verTerm := S.D.verOprf noAttempt hard S.plain

/-- What the reduction behind `verTerm` uses when clients stop after `R` errors. -/
def capUses (R : ℕ) (n : Count) (g : ℕ × ℕ) (t : ℕ) (E : Env Rom free (Option Bool) Bool) : Prop :=
  Uses (S.D.setup fun _ _ => pure (Data.emptyTag, [])) (S.D.ucRed noAttempt (min R n.finish : ℕ) n.key (n.hash + g.1) 0 E) t
    (n.eval + n.finish) (n.hash + g.1 + n.finish * S.D.spec.nOut)

/-- In the game `γ` the reductions behind these terms keep to their queries. -/
def Spares {G RG α} (γ : Game G RG α) (w : Weights G) : Prop :=
  (S.plainTerm hard).FrugalAt hard (S.D.plainUses noAttempt) γ w ∧ (S.verifiable →
    (S.verTerm hard).FrugalAt hard (S.D.verUses noAttempt) γ w ∧ ∀ R, (S.verTerm hard).FrugalAt hard (S.capUses R) γ w)
end Row

/-- An enrolment, checks, a move to a new key and a change of password succeed on porter.rs over a random oracle, except
with probability 2^-66. The account has no record at the start, the clocks stay in their windows from reading 0 to
reading 6, the ledger has one unit, and every name has ten units at the service (`Start`). The costs are valid, the tenant
has fewer than 256 bytes and the other strings fewer than 2^20. -/
def Carries (X : Impl.Pw.Setting) : Prop := ∀ (c₁ c₂ : Stretch) rate rates tenant t account decoy pw pw' (s : YardStory.Home),
  c₁.ok → c₂.ok → List.length tenant < 256 →
  Start (rateV rate) (ratesV rates) t 6 (fun _ => s.view.ledger) s.view.quota 10 → s.records account = none → s.Wf →
  (∀ x ∈ [account, decoy, pw, pw'], x.length < 2 ^ 20) →
  X.Works [c₁, c₂] (fun O => Impl.Pw.ofTwo fun old new =>
      @YardStory.story (X.hs O).toHasher _ _ _ _ (X.host O) rate rates tenant t account decoy pw pw' old new s)
    (Pw.ofTwo fun old new => Yard.story X.shapes (rateV rate) (ratesV rates) tenant t account decoy pw pw' old new s.view)
    (1 / 2 ^ 66)

/-- The web servers' limit on errors (limit.rs): `n` ledgers `J`, maps that start empty and do not fail, calls in turn, and
clock readings from `t₀` to `t₁`. -/
structure Limit where
  T : Type
  J : sylvanite_pw.limit.Ledger T
  spec : LedgerSpec J
  zero : T
  empty : spec.view zero = fun _ => 0
  rate : sylvanite_pw.quota.Rate
  (n t₀ t₁ : ℕ)
  window : Window (rateV rate, rateV rate) t₀ t₁

namespace Limit
variable (l : Limit) (X : Impl.Pw.Setting) {M : Model Final.Bytes H} (N : M.Slices) (o : Oprf M (Option Bool))

/-- The number of errors that the ledgers allow. -/
def errors : ℕ := units 1 (rateV l.rate) l.n l.t₀ l.t₁

/-- The service learns no password, name or data key, no password if it knows the decoy secret, and binds no record twice. -/
def Blinds (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞) : Prop :=
  LimitBlind.OnCode X N l.J l.rate l.zero l.n l.t₀ l.t₁ o work δ ∧
  LimitPlay.Bound X N l.J l.rate l.zero l.n l.t₀ l.t₁ work fun _ => δ

/-- The service cannot have the right password called wrong. -/
def Undenied : Prop := LimitPlay.Undenied X N l.J l.rate l.zero l.n l.t₀ l.t₁ (o.cap l.errors)

/-- These games never crash and end as those on the specification, against the adversary behind the limit. -/
def Plays : Prop := let r := rateV l.rate
  let P (win : ∀ {K St}, Harden.Shop K St → Bool) :=
    X.Behind N (LimitPlay.onRogue X l.J l.rate l.zero l.n l.t₀ l.t₁ win) (Harden.rogue X.shapes win) (Harden.rogueFront r l.n l.t₀ l.t₁)
  (P fun s => (Harden.binding X.shapes).judge (SK := Unit) () s) ∧ (P fun s => (Harden.denying X.shapes).judge (SK := Unit) () s) ∧ ∀ b,
  X.Behind N (LimitBlind.onBlind X l.J l.rate l.zero l.n l.t₀ l.t₁ none b) (Harden.oblivious X.shapes b)
    (Harden.blindFront r l.n l.t₀ l.t₁) ∧ ∀ d, d.length = 32 →
  X.Behind N (LimitBlind.onBlind X l.J l.rate l.zero l.n l.t₀ l.t₁ (some d) b) (Harden.unveiled X.shapes d b)
    (Harden.blindFront r l.n l.t₀ l.t₁)
end Limit

end Sylvanite.Claim
