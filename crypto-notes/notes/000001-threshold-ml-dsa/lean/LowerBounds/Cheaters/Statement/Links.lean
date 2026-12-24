import Common.Tools.Mean
/-! # Silence on links: what no judge can name

A party that owes an answer and stays silent looks, to a judge, like a party that was never asked. This file states
the classical fact in a model of synchronous rounds over point-to-point links, and the exact condition under which
witnesses on the links can name a silent party.

**The model.** Each party runs code: in each round it sends, on each link, one message or none, then reads what reached
it. Coins lie in the first states, which may have any joint distribution. After `n` rounds each party hands the judge a value,
and the judge names one party or nobody, at random if it likes. A corrupt party may run any code. The bounds compare the
chance that the judge names the accused in one world with the chance that it names the same party, now honest, in another
world of the same run, where corrupt parties only cut links. So they hold for judges that read signatures or proofs.

* `CutSame`: a corrupt party can cut a link from either end. It sends nothing on it, or ignores what comes. If two sets
  each hold one end of every cut link, the two worlds run alike, and the judge is handed the same values.
* `SilenceOnALink`: if requests reach party `i` only from the coordinator `c`, a silent `i` and a coordinator that never
  asked but says it did hand the judge the same values. A judge names the silent `i` exactly as often as it names the
  honest `i` in the world where `c` cuts the link.
* `WitnessesNeeded`: the same holds whenever one corruptible set holds `i` but not `c`, and another that misses `i`
  holds every party outside the first. `BelowTwoF`: such sets exist if `f` of `N ≤ 2f` key holders may be corrupt.
* `WitnessThreshold`: let `f` of `N` key holders be corrupt, and the coordinator besides. Let each key holder owe a signal
  with no content. Some protocol names a corrupt party whenever one is silent, and never an honest one, exactly when
  `N ≥ 2f + 1`. A heartbeat does it. A party that sends the signal and never signs follows that protocol.
* `RefusalThreshold`: let the request have one of two contents, and let no honest party answer both, as a signer with one
  nonce answers one challenge. If nothing is signed and the judge never errs, some protocol names a corrupt party
  whenever one refuses the honest coordinator's request, and never an honest one, exactly when `N ≥ 3f + 1`. Then at
  `f = T - 1`, 2 of 3, 3 of 5 and 17 of 25 fail.

The two thresholds ask for a judge that never errs against parties that may guess anything, so signatures play no part in
them, and the second binds no signer whose messages can be checked under public keys. That `2f + 1` suffice with signed requests is a sketch under Proposition 2
(d) of proofs/cheaters.md, and no claim states it. The judge has no links of its own, and every honest key holder, not
only the signers, is online and hands in.

**Ways out.** A log with a bound on inclusion (a witnessed channel and a clock), an honest majority of witnesses, or a
coordinator that judges for itself by a deadline, which names a silent party with no error. -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

/-- The code of one party: what it sends each party from a state, how it reads what reached it, and what it hands the
judge at the end. -/
structure Code (ι St Msg Out : Type) where
  send : St → ι → Option Msg
  recv : St → (ι → Option Msg) → St
  hand : St → Out

variable {ι St Msg Out : Type}

/-- The states after `t` rounds when party `i` runs `w i` from the states `s₀`. -/
def states (w : ι → Code ι St Msg Out) (s₀ : ι → St) : ℕ → ι → St
  | 0 => s₀
  | t + 1 => fun i => (w i).recv (states w s₀ t i) fun j => (w j).send (states w s₀ t j) i

/-- What party `a` sends party `b` in round `t`. -/
def sent (w : ι → Code ι St Msg Out) (s₀ : ι → St) (t : ℕ) (a b : ι) : Option Msg :=
  (w a).send (states w s₀ t a) b

/-- What each party hands the judge after `n` rounds. -/
def handed (w : ι → Code ι St Msg Out) (s₀ : ι → St) (n : ℕ) : ι → Out := fun i => (w i).hand (states w s₀ n i)

/-- Code that sends nothing to the parties in `mute` and ignores what comes from those in `deaf`, and otherwise
runs `c`. -/
def Code.omit (c : Code ι St Msg Out) (mute deaf : ι → Prop) : Code ι St Msg Out where
  send s j := if mute j then none else c.send s j
  recv s m := c.recv s fun j => if deaf j then none else m j
  hand := c.hand

/-- The world in which the parties of `C` are corrupt and cut the links `K` (`K a b`: the link from `a` to `b`). On a
cut link a corrupt sender sends nothing and a corrupt receiver ignores what comes. Otherwise all follow `P`. -/
def cut (P : ι → Code ι St Msg Out) (K : ι → ι → Prop) (C : ι → Prop) : ι → Code ι St Msg Out :=
  fun i => if C i then (P i).omit (K i) (fun j => K j i) else P i

/-- `C` holds one end of each link of `K`. -/
def Covers (C : ι → Prop) (K : ι → ι → Prop) : Prop := ∀ a b, K a b → C a ∨ C b

/-- `w` is a world of the corrupt set `C`: the parties outside `C` run `P`, and those in `C` run any code. -/
def IsWorld (P w : ι → Code ι St Msg Out) (C : ι → Prop) : Prop := ∀ i, ¬ C i → w i = P i

/-- The chance that the judge names a party outside `C` in the world `w`. -/
def frames (J : (ι → Out) → PMF (Option ι)) (init : PMF (ι → St)) (n : ℕ) (w : ι → Code ι St Msg Out)
    (C : ι → Prop) : ℝ≥0∞ :=
  mean init fun s₀ => mean (J (handed w s₀ n)) fun v => ind (∃ i, v = some i ∧ ¬ C i)

/-- The chance that the judge names `i` in the world `w`. -/
def names (J : (ι → Out) → PMF (Option ι)) (init : PMF (ι → St)) (n : ℕ) (w : ι → Code ι St Msg Out) (i : ι) :
    ℝ≥0∞ :=
  mean init fun s₀ => J (handed w s₀ n) (some i)

/-- **Cut links.** Two sets that each hold one end of every cut link give the same run. -/
def CutSame : Prop :=
  ∀ (ι St Msg Out : Type) (P : ι → Code ι St Msg Out) (K : ι → ι → Prop) (C C' : ι → Prop), Covers C K →
    Covers C' K → ∀ s₀ t, states (cut P K C) s₀ t = states (cut P K C') s₀ t ∧
      handed (cut P K C) s₀ t = handed (cut P K C') s₀ t

/-- **Silence on a link.** Let requests reach party `i` only from the coordinator `c`: `i` starts unasked, only a
message from `c` makes it asked, and it sends no answer while unasked. In the world where `i` is corrupt and ignores
`c`, the coordinator runs honest code, with its request if it makes one, and `i` never answers anyone. Yet any judge names
`i` there exactly as often as it names the honest `i` in the world where `c` is corrupt and sends nothing to `i`. -/
def SilenceOnALink : Prop :=
  ∀ (ι St Msg Out : Type) (P : ι → Code ι St Msg Out) (init : PMF (ι → St)) (n : ℕ) (c i : ι), c ≠ i →
    ∀ (asked : St → Prop) (Answer : Msg → Prop),
    (∀ s₀ ∈ init.support, ¬ asked (s₀ i)) →
    (∀ s m, ¬ asked s → m c = none → ¬ asked ((P i).recv s m)) →
    (∀ s j a, ¬ asked s → (P i).send s j = some a → ¬ Answer a) →
    let K := fun a b => a = c ∧ b = i
    (cut P K (· = i) c = P c) ∧
    (∀ s₀ ∈ init.support, ∀ t j a, sent (cut P K (· = i)) s₀ t i j = some a → ¬ Answer a) ∧
    ∀ J, names J init n (cut P K (· = i)) i = names J init n (cut P K (· = c)) i

/-- **Witnesses are needed.** Let one corruptible set `C₁` hold `d` but not the coordinator `c`, and another `C₂`
miss `d` and hold every party outside `C₁`. In the world where `C₁` cuts all links to and from the other parties, the
coordinator is honest and `d` sends nothing to any honest party. Yet any judge names `d` there exactly as often as in the
world where `C₂` cuts the same links and `d` is honest. The same holds for naming some party outside `C₂`, which is corrupt in
the first world and framed in the second. -/
def WitnessesNeeded : Prop :=
  ∀ (ι St Msg Out : Type) (P : ι → Code ι St Msg Out) (init : PMF (ι → St)) (n : ℕ) (c d : ι)
    (C₁ C₂ : ι → Prop), C₁ d → ¬ C₁ c → ¬ C₂ d → (∀ x, ¬ C₁ x → C₂ x) →
    let K := fun a b => (C₁ a ↔ ¬ C₁ b)
    (cut P K C₁ c = P c) ∧
    (∀ s₀ t j, ¬ C₁ j → sent (cut P K C₁) s₀ t d j = none) ∧
    ∀ J, names J init n (cut P K C₁) d = names J init n (cut P K C₂) d ∧
      frames J init n (cut P K C₁) C₂ = frames J init n (cut P K C₂) C₂

/-- A run in which the parties outside `C` follow `P` from `s₀` for `n` rounds, and those in `C` send and hand in
anything: the states of all parties (those of corrupt parties unused), the message on each link in each round, and
the values handed to the judge. This is the widest class of adversaries: they may collude, see all first, and guess. -/
structure Trace (ι St Msg Out : Type) where
  st : ℕ → ι → St
  msg : ℕ → ι → ι → Option Msg
  out : ι → Out

/-- The honest parties follow `P` in the trace. -/
def Trace.Follows (tr : Trace ι St Msg Out) (P : ι → Code ι St Msg Out) (C : ι → Prop) (s₀ : ι → St) (n : ℕ) :
    Prop :=
  ∀ i, ¬ C i → tr.st 0 i = s₀ i ∧ (∀ t j, tr.msg t i j = (P i).send (tr.st t i) j) ∧
    (∀ t, tr.st (t + 1) i = (P i).recv (tr.st t i) fun j => tr.msg t j i) ∧ tr.out i = (P i).hand (tr.st n i)

/-- A judge that names silence: it never names an honest party, and it names some party whenever the coordinator `c` is
honest and a corrupt party sends nothing to any honest one. Both in every trace of every corruptible set. -/
def NamesSilence (P : ι → Code ι St Msg Out) (s₀ : ι → St) (n : ℕ) (J : (ι → Out) → Option ι)
    (corruptible : (ι → Prop) → Prop) (c : ι) : Prop :=
  (∀ C (tr : Trace ι St Msg Out), corruptible C → tr.Follows P C s₀ n → ∀ i, J tr.out = some i → C i) ∧
  (∀ C (tr : Trace ι St Msg Out) d, corruptible C → ¬ C c → C d → tr.Follows P C s₀ n →
    (∀ t j, ¬ C j → tr.msg t d j = none) → ∃ i, J tr.out = some i)

/-- The coordinator is `none` and the key holders are `some k`. A set is corruptible if it holds at most `f` key
holders; the coordinator may be corrupt besides. -/
def Threshold (N f : ℕ) (C : Option (Fin N) → Prop) : Prop := (univ.filter fun k : Fin N => C (some k)).card ≤ f

/-- **Below `2f + 1`.** For each key holder `d`, some corruptible set holds `d` and not the coordinator, and its complement is
corruptible too. So for any code, first states and judge, the chance of naming some member of the set where it is corrupt equals
the chance of framing one where its complement is corrupt. -/
def BelowTwoF : Prop :=
  ∀ (N f : ℕ) (d : Fin N), N ≤ 2 * f → ∃ C : Option (Fin N) → Prop,
    Threshold N f C ∧ Threshold N f (¬ C ·) ∧ C (some d) ∧ ¬ C none ∧
    ∀ (St Msg Out : Type) (P : Option (Fin N) → Code (Option (Fin N)) St Msg Out) (init : PMF (Option (Fin N) → St))
      (n : ℕ) (J : (Option (Fin N) → Out) → PMF (Option (Option (Fin N)))),
      let K := fun a b => (C a ↔ ¬ C b)
      frames J init n (cut P K C) (¬ C ·) = frames J init n (cut P K (¬ C ·)) (¬ C ·)

/-- **A signal with no content needs `2f + 1`.** Some protocol and judge name silence beside `f` corrupt key holders
exactly when `N ≥ 2f + 1`. -/
def WitnessThreshold : Prop :=
  ∀ N f : ℕ, 0 < N →
    ((∃ (St Msg Out : Type) (P : Option (Fin N) → Code (Option (Fin N)) St Msg Out) (s₀ : Option (Fin N) → St) (n : ℕ)
      (J : (Option (Fin N) → Out) → Option (Option (Fin N))), NamesSilence P s₀ n J (Threshold N f) none) ↔
      2 * f + 1 ≤ N)

/-- A judge that names a refusal. The first states `s₀ r` differ only at the coordinator `c`, by the content `r` of its
request, and `Ans r d` holds of the answers of party `d` to `r`. The judge never names an honest party. It names some party whenever `c`
is honest and a corrupt party sends no honest one an answer to `r`. No honest party sends answers to both contents. -/
def NamesRefusal (P : ι → Code ι St Msg Out) (s₀ : Bool → ι → St) (n : ℕ) (J : (ι → Out) → Option ι)
    (corruptible : (ι → Prop) → Prop) (c : ι) (Ans : Bool → ι → Msg → Prop) : Prop :=
  (∀ x, x ≠ c → s₀ true x = s₀ false x) ∧
  (∀ r C (tr : Trace ι St Msg Out), corruptible C → tr.Follows P C (s₀ r) n → ∀ i, J tr.out = some i → C i) ∧
  (∀ r C (tr : Trace ι St Msg Out) d, corruptible C → ¬ C c → C d → tr.Follows P C (s₀ r) n →
    (∀ t j a, ¬ C j → tr.msg t d j = some a → ¬ Ans r d a) → ∃ i, J tr.out = some i) ∧
  (∀ r C (tr : Trace ι St Msg Out) d, corruptible C → ¬ C d → tr.Follows P C (s₀ r) n →
    ¬ ((∃ t j a, tr.msg t d j = some a ∧ Ans true d a) ∧ ∃ t j a, tr.msg t d j = some a ∧ Ans false d a))

/-- **A request with content needs `3f + 1`.** Some protocol and exact judge name a refusal beside `f` corrupt key holders, and
never an honest party, exactly when `N ≥ 3f + 1`. Nothing is signed in this model. -/
def RefusalThreshold : Prop :=
  ∀ N f : ℕ, 0 < N →
    ((∃ (St Msg Out : Type) (P : Option (Fin N) → Code (Option (Fin N)) St Msg Out) (s₀ : Bool → Option (Fin N) → St)
      (n : ℕ) (J : (Option (Fin N) → Out) → Option (Option (Fin N))) (Ans : Bool → Option (Fin N) → Msg → Prop),
      NamesRefusal P s₀ n J (Threshold N f) none Ans) ↔ 3 * f + 1 ≤ N)

end LowerBounds.Cheaters
