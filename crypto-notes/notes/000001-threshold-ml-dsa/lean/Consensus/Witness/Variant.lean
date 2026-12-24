import Consensus.Proof.Run
/-! # The rules with switches

A copy of the rules, premises and claims in which each test can be switched off. At the setting `real` the copy equals the
original (`allowed_real` and the lemmas after it). Each control switches one test or premise off and shows a fork or false evidence. -/
noncomputable section
namespace Consensus.Witness
open Common Classical Finset

/-- On what a settled term may be passed. -/
inductive Pass | quorumAttested | anyAttested | finalized
  deriving DecidableEq
/-- Each field keeps a test (true, or 0) or weakens it. -/
structure Switch where
  /-- The message holds the domain, and the index of the member. -/
  (domain index : Bool := true)
  /-- The signers of a list ascend strictly. -/
  (distinct : Bool := true)
  /-- A notarize vote needs each skipped view nullified, and an accepted origin that is no turn. -/
  (skips origin stops : Bool := true)
  /-- A notarize vote needs a notarized parent, and a block that links to it. -/
  (parent link : Bool := true)
  /-- A header accepted on attestations names the domain of the term, and genesis has no parent. -/
  (own top : Bool := true)
  /-- A finalize vote needs the notarization. -/
  (notarized : Bool := true)
  /-- The quorum and the count of attestations are lowered by these numbers. -/
  (short shortAttest : ℕ := 0)
  /-- More faulty members are allowed, no erasure is asked, or fewer erasures are asked. -/
  (extra : ℕ := 0) (erasure : Bool := true) (shortErased : ℕ := 0)
  (pass : Pass := .quorumAttested)
def real : Switch := {}

variable (v : Switch) (G : Setting) (log : Log) (T : Term)
def quorumV (n : ℕ) : ℕ := quorum n - v.short
def messageV (S : Suite) (T : Term) (j : ℕ) (s : Subject) : Bytes :=
  0 :: 0 :: (ascii "simplex-lists" ++ (bif v.domain then (T.domain S).1 else []) ++ (bif v.index then be 4 j else []) ++
    s.body)
def SignsV (S : Suite) (T : Term) (j : ℕ) (s : Subject) (sig : Bytes) : Prop :=
  ∃ m, T.seats[j]? = some m ∧ S.verify m.key (messageV v S T j s) sig
def PassesV (S : Suite) (T : Term) (s : Subject) (c : Cert) : Prop :=
  (bif v.distinct then c.Pairwise (·.1 < ·.1) else True) ∧ ∀ x ∈ c, SignsV v S T x.1 s x.2
def EvidenceV (S : Suite) (T : Term) (j : ℕ) (s : Subject) (sig : Bytes) (s' : Subject) (sig' : Bytes) : Prop :=
  (∃ e, Conflict e s s') ∧ SignsV v S T j s sig ∧ SignsV v S T j s' sig'
def OriginV (e : ℕ) (y : Header) : Prop :=
  (y = T.turn ∨ (bif v.origin then Accepted log T y else True) ∧ bif v.stops then ¬ y.IsTurn else True) ∧
    epochOf G.length (y.height + 1) = e ∧ (IsLast G.length y.height ∨ y.height = 0)
def RuleV (g : Grounds) : Subject → Prop
  | .notarize p =>
    let seen := g.lists.map (·.1)
    p.payload = (digest (S G) g.block).1 ∧ epochOf G.length g.block.height = p.epoch ∧ p.parent < p.view ∧
    (bif v.skips then ∀ w, p.parent < w → w < p.view → .nullify p.epoch w ∈ seen else True) ∧
    (if p.parent = 0 then OriginV v G log T p.epoch g.parent else bif v.parent then ∃ u,
      let r := ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩; .notarize r ∈ seen ∨ .finalize r ∈ seen else True) ∧
    bif v.link then Link G g.parent g.block ∨ g.block = g.parent ∧ IsLast G.length g.block.height else True
  | .nullify .. => True
  | .finalize p => bif v.notarized then .notarize p ∈ g.lists.map (·.1) else True
  | .attest k d => (Accepted log T g.block ∨ g.block.domain ≠ T.domain (S G)) ∧ k = g.block.height ∧
      d = (digest (S G) g.block).1
def EnoughV (h : Header) : Reason → Prop
  | .finalized _ _ _ c => quorumV v T.size ≤ c.length
  | .attested c => faults T.size < c.length + v.shortAttest ∧ (bif v.own then h.domain = T.domain (S G) else True)
  | .below x => Accepted log T x ∧ x.parent = digest (S G) h ∧ ¬ h.IsTurn
def AllowedV : Call → Prop
  | .draw => True
  | .launch g => g.height = 0 ∧ ∀ g', ¬ Did log (.launch g')
  | .vote i T j s g => Live log i ∧ T.Fits (S G) ∧ Holds log T j i ∧
      (∀ l ∈ g.lists, PassesV v (S G) T l.1 l.2 ∧ quorumV v T.size ≤ l.2.length) ∧ RuleV v G log T g s
  | .other i m => Live log i ∧ bif v.domain && v.index then ¬ VoteShaped m else ∀ T j s, m ≠ messageV v (S G) T j s
  | .erase i | .corrupt i => Live log i
  | .accept T h why => T.Fits (S G) ∧ (Did log (.launch T.turn) ∨ ∃ T', Accepted log T' T.turn) ∧
      (∀ l ∈ why.lists G h, PassesV v (S G) T l.1 l.2) ∧ EnoughV v G log T h why
  | .fetch x y => x.parent = digest (S G) y ∧ bif v.top then x.height ≠ 0 else True
  | .accuse T j s sig s' sig' => T.Fits (S G) ∧ EvidenceV v (S G) T j s sig s' sig'
def showsV : Call → List KeyCall :=
  let one (T : Term) (s : Subject) (x : ℕ × Bytes) : KeyCall :=
    .shown ((T.seats[x.1]?.map (·.key)).getD []) (messageV v (S G) T x.1 s) x.2
  fun
  | .vote _ T _ _ g => g.lists.flatMap fun l => l.2.map (one T l.1)
  | .accept T h why => (why.lists G h).flatMap fun l => l.2.map (one T l.1)
  | .accuse T j s sig s' sig' => [one T s (j, sig), one T s' (j, sig')]
  | _ => []
def SoundV : Prop := ∀ c r early, (c, r) :: early <:+ log → AllowedV v G early c
def CleanV : Prop := ∀ c r early, (c, r) :: early <:+ log → ∀ pk m sig, .shown pk m sig ∈ showsV v G c →
  G.verify pk m sig → ∀ i, (keys log)[i]? = some pk → ¬ Did early (.corrupt i) →
    (∃ T j s g, m = messageV v (S G) T j s ∧ Did early (.vote i T j s g)) ∨ Did early (.other i m)
def FewV : Prop := ∀ e, #{j ∈ range T.size | ¬ ∃ i, Holds log T j i ∧ ¬ Did log (.corrupt i) ∧ ¬ Twice log T e j i} ≤
  faults T.size + v.extra
def SettledV : Prop := ∃ early, early <:+ log ∧ FewV v early T ∧
  faults T.size < #{j ∈ range T.size | ∃ i, Holds early T j i ∧ (bif v.erasure then Did early (.erase i) else True) ∧
    ¬ Did early (.corrupt i)} + v.shortErased
/-- The reason on which a settled term may be passed. -/
def Passable : Pass → Reason → Prop
  | .quorumAttested, .attested c => quorumV v T.size ≤ c.length
  | .anyAttested, .attested _ => True
  | .finalized, .attested c => quorumV v T.size ≤ c.length
  | .finalized, .finalized .. => True
  | _, _ => False
inductive TrustedV : Header → Prop
  | genesis {g} : Did log (.launch g) → TrustedV g
  | few {T h} : TrustedV T.turn → Accepted log T h → FewV v log T → TrustedV h
  | settled {T h why} : TrustedV T.turn → Did log (.accept T h why) → Passable v T v.pass why → SettledV v log T →
      TrustedV h
  | parent {x y} : TrustedV x → Did log (.fetch x y) → TrustedV y
def ForkedV : Prop := ∃ x y, TrustedV v log x ∧ TrustedV v log y ∧ ¬ Above G log x y ∧ ¬ Above G log y x
/-- The claim `Core` under the switches. -/
def CoreV : Prop := ∀ (G : Setting) (log : Log), 2 ≤ G.length →
  SoundV v G log → CleanV v G log → Apart G log → ¬ ForkedV v G log ∧ ¬ Framed log

/-! ## The copy is the original at the real setting -/

theorem allowed_real (c : Call) : AllowedV real G log c = Allowed G log c := by
  cases c with
  | vote i T j s g => cases s <;> rfl
  | accept T h why => cases why <;> rfl
  | _ => rfl
theorem shows_real (c : Call) : showsV real G c = c.shows G := by cases c <;> rfl
theorem sound_real : SoundV real G log = Sound G log := by simp only [SoundV, Sound, allowed_real]
theorem clean_real : CleanV real G log = Clean G log := by simp only [CleanV, Clean, shows_real]; rfl
theorem few_real : FewV real log T = Few log T := rfl
theorem settled_real : SettledV real log T = Settled log T := rfl
theorem trusted_real (h : Header) : TrustedV real log h ↔ Trusted log h := by
  constructor
  · intro t
    induction t with
    | genesis h => exact .genesis h
    | few _ a f ih => exact .few ih a f
    | @settled T h why _ a p s ih =>
      cases why with
      | attested c => exact .settled ih a p s
      | finalized => exact p.elim
      | below => exact p.elim
    | parent _ d ih => exact .parent ih d
  · intro t
    induction t with
    | genesis h => exact .genesis h
    | few _ a f ih => exact .few ih a f
    | settled _ a p s ih => exact .settled ih a p s
    | parent _ d ih => exact .parent ih d
theorem core_real : CoreV real ↔ Core := by
  simp only [CoreV, Core, sound_real, clean_real, ForkedV, Forked, trusted_real]

end Consensus.Witness
