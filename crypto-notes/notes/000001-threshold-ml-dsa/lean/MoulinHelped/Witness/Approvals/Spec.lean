import MoulinHelped.Proof.Approvals.Plan
/-! # Approvals on bytes: witnesses and controls

All speak of paths at fixed tables, over ideal channels, from a reached state with no collision of the hash. -/
noncomputable section
namespace MoulinHelped.Approvals.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (k : Kit G) (o : Oracles) (h : Bytes → Dig)

def At (d : Hosts G) (z : St G) : Prop := k.Ok ∧ Reach k o h (d, z) ∧ ¬ Clash h d.seen
def Each (p : (G : Setup) → Kit G → Oracles → (Bytes → Dig) → Hosts G → St G → Prop) : Prop :=
  ∀ G k o h d z, At k o h d z → p G k o h d z
def Mirrors : Prop := Each fun _ _ _ _ d z => ∀ x ∈ z.1.stored, ∃ r, (x.1, r) ∈ d.disk ∧ r.Reads ∧ r.name = x.2.1 ∧ r.rho = x.2.2.1.rho ∧ r.t = x.2.2.1.t
variable (d : Hosts G) (z : St G)
def Grants (w : OperatorCall G) (d' : Hosts G) : Prop := Takes k o h (.inl w) (d, z) (some ()) (d', z)
def Starts (j : Party G) (data : Bytes) : Prop := ∀ y z', Makes k o h (.start j data) z (some y) z' →
  ∃ d', Takes k o h (.inr (.start j data)) (d, z) (some y) (d', z') ∧ ∃ τ ∈ d'.traces[d.traces.length]?, τ.live
def Certifies (f : File) : Prop := ∃ d', Path (Makes k o h) (certified f d) z (some true, d') z
def Passes : Prop := Each fun G k o h d z =>
  (∀ j v K r s n T x, Starts k o h d z j (encode [v, [2], K, r, s, n, T, x]) ∧
    ∀ w, Starts k o h d z j (encode [v, [4], K, r, s, n, T, w, x])) ∧
  (∀ j roster v K s, let y := hashOf h "cohort" [roster]; d.read k (k.host j) y = none →
    ∃ d', Grants k o h d z (.key (k.host j) roster) d' ∧ Starts k o h d' z j (encode [v, [1], K, y, s, []])) ∧
  (∀ j joins (f : File) old new v K s x, let y := hashOf h "cohort" [new]
    Certifies k o h d z f → f.1.committee = hashOf h "cohort" [old] → titleOf old = titleOf new → labelOf old ≠ labelOf new →
    x = keyOf o h f.1.rho f.1.t → (joins = true ↔ (G.committee j, y) ∈ d.committees) → (∀ g ∈ d.grants, g.new ≠ y) →
    (if joins then d.read k (k.host j) y = none else (j, f.1) ∈ d.disk) →
    ∃ d', Grants k o h d z (.reshare (k.host j) joins f old new 1) d' ∧ Starts k o h d' z j (encode [v, [3], K, f.1.committee, s, f.1.name, y, x])) ∧
  (∀ c a b y z', ∀ τ ∈ d.traces[c]?, τ.live → (τ.joins → d.read k (k.host τ.party) τ.new = none) → Makes k o h (.reply c a b) z y z' →
    ∃ d', Takes k o h (.inr (.reply c a b)) (d, z) y (d', z') ∧ ∃ τ' ∈ d'.traces[c]?, τ'.live) ∧
  (∀ e ∈ d.disk, (∃ d', Grants k o h d z (.vouch (k.host e.1) e.2) d' ∧ (k.host e.1, e.2.name, 255 :: hashOf h "holds" [e.2.write]) ∈ d'.approved) ∧
    ∀ σ m, Certifies k o h d z (e.2, σ) → m.take 1 ≠ [255] →
      ∃ d', Grants k o h d z (.approve (k.host e.1) (e.2, σ) m) d' ∧ (k.host e.1, e.2.name, m) ∈ d'.approved) ∧
  ∀ c a b m x y z', ∀ τ ∈ d.traces[c]?, τ.live → (k.host τ.party, τ.parts.getD 5 [], m) ∈ d.approved → (encode [a, b, m, x]).length < 2 ^ 100 →
    Makes k o h (.sign c (encode [a, b, m, x])) z (some y) z' → ∃ d', Takes k o h (.inr (.sign c (encode [a, b, m, x]))) (d, z) (some y) (d', z')
def Keeper (τ : Trace G) : Prop := (.ofNat 256 (G.point τ.party) : Fin 256) ∈ (τ.parts.getD 6 []).tail
def Stops (x : Call G) (no : Reply x) : Prop := ∀ y z', Takes k o h x (d, z) y z' → ¬ Clash h z'.1.seen → y = no ∧ z'.2 = z
def Refuses : Prop := Each fun _ k o h d z =>
  (∀ j data v kind K r more, decodeParts data = some (v :: [kind] :: K :: r :: more) → kind ≠ 2 → kind ≠ 4 → (∀ g ∈ d.grants, g.host ≠ k.host j) →
    Stops k o h d z (.inr (.start j data)) none) ∧
  (∀ c a b, ∀ τ ∈ d.traces[c]?, τ.joins → τ.n = (if τ.makes then 30 else 7) → d.read k (k.host τ.party) τ.new ≠ none →
    Stops k o h d z (.inr (.reply c a b)) none) ∧
  (∀ c data a b m kd, decodeParts data = some [a, b, m, kd] → (∀ τ ∈ d.traces[c]?, Keeper τ) → (∀ x ∈ d.approved, x.2.2 ≠ m) →
    Stops k o h d z (.inr (.sign c data)) none) ∧
  (∀ j f m, Stops k o h d z (.inl (.approve j f (255 :: m))) none) ∧
  ∀ j r, (∀ e ∈ d.disk, e.2 ≠ r) → Stops k o h d z (.inl (.vouch j r)) none

def looseWave (c : ℕ) (data : Bytes) : D G Bytes := do
  let s ← get
  let (some τ, some [_, _, m, _]) := (s.traces[c]?, decodeParts data) | failure
  let keeps := .ofNat 256 (G.point τ.party) ∈ (τ.parts.getD 6 []).tail
  need (τ.live ∧ ¬ τ.joins)
  if keeps ∧ (k.host τ.party, τ.r.name, m) ∈ s.approved then set { s with opened := (τ.party, m) :: s.opened }
  let y ← pass (.sign c data) id
  modify fun s => { s with traces := s.traces ++ [τ] }; pure y
def looseVouch (j : Party G) (r : Report) : D G Unit := do
  let m ← holding r
  modify fun s => { s with approved := (k.host j, r.name, m) :: s.approved, vouched := (j, r) :: s.vouched }
def Opens (data : Bytes) : List ℕ → St G → St G → Prop
  | [], z, z' => z' = z
  | c :: cs, z, z' => ∃ y z₁, Makes k o h (.sign c data) z (some y) z₁ ∧ Opens data cs z₁ z'
def Ready (cs : List ℕ) (name m : Bytes) (no : ℕ) (σ : Sig) (data : Bytes) (z' : St G) : Prop :=
  (∀ c ∈ cs, ∃ τ ∈ d.traces[c]?, τ.live ∧ ¬ τ.joins ∧ τ.r.name = name) ∧ (∃ a b x, decodeParts data = some [a, b, m, x]) ∧
  Opens k o h data cs z z' ∧ ∃ y ∈ z'.2.2.stored[no]?, (∃ w ∈ z'.2.2.sessions, w.1 = y.2.1.keyNo ∧ w.2.2.1 = m ∧ z'.2.2.Signed w.2.1) ∧
    fixed o (do verify hash (y.2.1.pk (← call (Ora.a y.2.1.rho))) m σ : X Prop) = pure True
def NoT13 : Prop := Each fun _ k o h d z => ∀ cs name m no σ data z', Ready k o h d z cs name m no σ data z' →
  (∀ x ∈ d.approved, x.2.2 ≠ m) → (∀ x ∈ d.opened, x.2 ≠ m) →
  ∃ l d', Path (Makes k o h) (cs.mapM (looseWave k · data) d) z (some l, d') z' ∧ ¬ Clash h d'.seen ∧
    fixed o (unapproved ((no, m, σ), (true, .forged no m σ), d') z'.2.2) = pure true ∧ fixed o (adversaryWins false (.forged no m σ) z'.2.2) = pure false
def NoTest : Prop := Each fun _ k o h d z => ∀ cs (r : Report) no σ data z', let m := 255 :: hashOf h "holds" [r.write]
  Ready k o h d z cs r.name m no σ data z' → (∀ e ∈ d.disk, e.2 ≠ r) → r.Reads → ¬ Clash h (encode [label "holds", r.write] :: d.seen) →
  (∀ y ∈ z'.2.2.stored[no]?, y.2.1.rho = r.rho ∧ high y.2.1.t = high r.t) →
  ∃ l d', Path (Makes k o h) ((do
      let _ ← (cs.filterMap (d.traces[·]?)).mapM fun τ : Trace _ => looseVouch k τ.party r
      cs.mapM fun c => act k (.sign c data)) d) z (some l, d') z' ∧ ¬ Clash h d'.seen ∧ Certifies k o h d' z' (r, σ) ∧
    (∀ j of, ¬ OnDisk d' z'.2.2 j of r) ∧ fixed o (adversaryWins false (.forged no m σ) z'.2.2) = pure false
def Met : Prop := ∃ (G : Setup) (k : Kit G) (o : Oracles) (h : Bytes → Dig) (d : Hosts G) (z : St G), At k o h d z ∧
  (∃ cs name m no σ data z', Ready k o h d z cs name m no σ data z' ∧ (∀ x ∈ d.approved, x.2.2 ≠ m) ∧ ∀ x ∈ d.opened, x.2 ≠ m) ∧
  ∃ cs r no σ data z', Ready k o h d z cs r.name (255 :: hashOf h "holds" [r.write]) no σ data z' ∧ (∀ e ∈ d.disk, e.2 ≠ r) ∧ r.Reads ∧
    ¬ Clash h (encode [label "holds", r.write] :: d.seen) ∧ ∀ y ∈ z'.2.2.stored[no]?, y.2.1.rho = r.rho ∧ high y.2.1.t = high r.t
def All : Prop := Mirrors ∧ Passes ∧ Refuses ∧ NoT13 ∧ NoTest ∧ Met
end MoulinHelped.Approvals.Wit
