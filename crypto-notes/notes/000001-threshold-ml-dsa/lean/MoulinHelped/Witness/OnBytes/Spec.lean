import MoulinHelped.Model.Bytes.Game
/-! # Witnesses on bytes

Each witness is a path of the game on bytes at one table of its oracles. None bounds a chance from below. -/
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Common (Layer Game Nothing)
variable {G : Setup}

abbrev Γ (k : Kit G) : Game (Party G → Bytes) (Reply (G := G)) Unit := onBytes k fun _ _ => pure true
abbrev St (k : Kit G) := (Γ k).σ
abbrev Tab (k : Kit G) := (z : (Γ k).Z) → (Γ k).V z
/-- Each value of the table is a point of the
support of its law. -/
def Fair (k : Kit G) (g : Tab k) : Prop := ∀ z, g z ∈ ((Γ k).ν z).support
def Answers (k : Kit G) (g : Tab k) (s : St k) (x : ByteMove G) (r : x.Reply) (s' : St k) : Prop :=
  (r, s') ∈ (fixed g (raise ((Γ k).host x s))).support
inductive Path (k : Kit G) (g : Tab k) : St k → List (Σ x : ByteMove G, x.Reply) → St k → Prop
  | nil (s : St k) : Path k g s [] s
  | cons (s : St k) (x : ByteMove G) (r : x.Reply) (s' : St k) (l : List (Σ x : ByteMove G, x.Reply)) (s'' : St k) :
      Answers k g s x r s' → Path k g s' l s'' → Path k g s (⟨x, r⟩ :: l) s''
def Reached (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) : Prop :=
  ∃ s₀ l, (pk, s₀) ∈ (fixed g (raise ((Γ k).first ()))).support ∧ Path k g s₀ l s
def funAt (k : Kit G) (f : Fun) : (Γ k).Z := .inr (.inl f)
def rosterHash (k : Kit G) (g : Tab k) (data : Bytes) : Bytes := List.ofFn (g (funAt k (.hash (encode [label "cohort", data]))))

def Kits : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ k.K.fail = 0 ∧ k.K.clash ≤ 1 / 2 ^ 256 ∧ 0 < k.m ∧
  G.n = 3 ∧ G.members 0 = univ ∧ G.threshold 0 = 3 ∧ #(G.members 0 ∩ G.corrupt) = 1

def keyAt (data : Bytes) (p : ℕ) : Bytes := (data.drop (4 + 1568 * p)).take 1568
def ReadRoster (data : Bytes) : Prop := ∃ t n f : ℕ, data.take 4 = [t, n, 72, f].map (.ofNat 256) ∧ (1 ≤ f ∧ f < t ∧ 2 * f + 1 ≤ n) ∧
  t ≤ n ∧ n ≤ 128 ∧ data.length = 4 + 1568 * n + 96 ∧ ((List.range n).map (keyAt data)).Nodup
def CleanAtCorrupt (k : Kit G) (s : St k) (ρ : ℕ) (data : Bytes) : Prop := ∃ j ∈ G.members ρ ∩ G.corrupt, ∃ i, keyAt data (G.point j - 1) = s.1.1.pk (k.host i)
def Refuses : Prop := ∀ (G : Setup) (k : Kit G) (g : Tab k) (s : St k) (ρ : ℕ) (data : Bytes),
  (CleanAtCorrupt k s ρ data ∨ (∃ x ∈ s.1.1.committees, x.1 = ρ) ∨ rosterHash k g data ∈ s.1.1.barred) →
  ∀ r s', Answers k g s (.committee ρ data) r s' → r = none ∧ s' = s
def Takes : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s s' : St k) (data : Bytes), k.Ok ∧ Fair k g ∧ Reached k g pk s ∧
  ReadRoster data ∧ Answers k g s (.committee 0 data) (some []) s' ∧ s'.1.1.committees = (0, data, rosterHash k g data) :: s.1.1.committees ∧
  (∃ data', ReadRoster data' ∧ data' ≠ data ∧ ∃ x ∈ s'.1.1.committees, x.1 = 0) ∧ ∃ data', ReadRoster data' ∧ CleanAtCorrupt k s 0 data'
def Bars : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s s' : St k) (h : Party G) (ct data i j low high : Bytes) (r : Option Bytes), k.Ok ∧ Fair k g ∧
  Reached k g pk s ∧ ReadRoster data ∧ rosterHash k g data ∉ s.1.1.barred ∧ Answers k g s (.outside h ct (.inl data) i j low high) r s' ∧
  rosterHash k g data ∈ s'.1.1.barred

def makeTask (y : Bytes) (ns : List ℕ) : Bytes := encode [text "moulin-h-1", [1], [0], y, counted ns, []]
def points (G : Setup) (ρ : ℕ) : List ℕ := ((G.members ρ).sort (· ≤ ·)).map G.point
def Starts : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s s' : St k) (ρ : ℕ) (data : Bytes) (j : Party G) (m : Bytes), k.Ok ∧ Fair k g ∧ Reached k g pk s ∧
  (ρ, data, rosterHash k g data) ∈ s.1.1.committees ∧ j ∈ G.members ρ \ G.corrupt ∧
  Answers k g s (.start j (makeTask (rosterHash k g data) (points G ρ))) (some m) s' ∧ m.length = 64 + 1568 * (#(G.members ρ) - 1)
def Dealt : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) (ρ : ℕ), k.Ok ∧ Fair k g ∧ Reached k g pk s ∧ (G.members ρ \ G.corrupt).Nonempty ∧
  ∀ j ∈ G.members ρ \ G.corrupt, ∃ l ∈ s.1.1.links, l.party = j ∧ l.task = .keygen ρ ∧ l.n = 3 ∧ l.apart = [] ∧ l.isOpen = true
def Stores : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) (ρ : ℕ), k.Ok ∧ Fair k g ∧ Reached k g pk s ∧ (G.members ρ \ G.corrupt).Nonempty ∧
  ∀ j ∈ G.members ρ \ G.corrupt, ∃ x ∈ s.1.1.stored, ∃ l ∈ s.1.1.links, x.1 = j ∧ x.2.2.1.committee = ρ ∧ l.party = j ∧ l.task = .keygen ρ ∧ x.2.1 = l.digest

def Shows : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s s' : St k) (c : ℕ) (l : Link G) (y : Bytes), k.Ok ∧ Fair k g ∧ Reached k g pk s ∧
  s.1.1.links[c]? = some l ∧ l.seeds ≠ [] ∧ Answers k g s (.abort c) (some y) s' ∧
  y.length = 64 * (l.seeds.length + (l.task.partners l.party).length)
def Hides : Prop := ∀ (G : Setup) (k : Kit G) (g : Tab k) (s : St k) c l e a, s.1.1.links[c]? = some l → l.runBelow = .inl e →
  s.1.2.2.1.runs[e]? = some a → ((∃ y ∈ a.log.head?, y.1.step matches .commit) ∨ a.wait = none) →
  ∀ r s', Answers k g s (.abort c) r s' → r = none

/-- The shape of a committee: its threshold, its parameter set, and for each place the number of the host of an honest
party, or none for a corrupt party. -/
structure Shape (m : ℕ) where (t : ℕ) (cls : Moulin.Proof.Class) (places : List (Option (Fin m))) (f : ℕ)
/-- A valid shape: 1 ≤ f < t ≤ n ≤ 128, 2f + 1 ≤ n, the first parameter set, distinct hosts, and at most f corrupt parties. -/
def Shape.Fit {m : ℕ} (x : Shape m) : Prop := (1 ≤ x.f ∧ x.f < x.t ∧ 2 * x.f + 1 ≤ x.places.length) ∧ x.t ≤ x.places.length ∧
  x.places.length ≤ 128 ∧ x.cls = .c32 ∧ (x.places.filterMap id).Nodup ∧ x.places.count none ≤ x.f
/-- Committee ρ has the shape x, where host number i is the party e i. -/
def Shaped (k : Kit G) {m : ℕ} (e : Fin m → Party G) (ρ : ℕ) (x : Shape m) : Prop := (G.threshold ρ = x.t ∧ G.f ρ = x.f) ∧ G.params ρ = x.cls ∧
  ((G.members ρ).sort (· ≤ ·)).map (fun j => if j ∈ G.corrupt then none else some (k.host j)) = x.places.map (Option.map e)
def Universal : Prop := ∀ m r : ℕ, ∃ (G : Setup) (k : Kit G) (e : Fin m → Party G), k.Ok ∧
  (G.maxRuns, G.maxBatches, G.maxAttempts, G.maxKeys, G.maxReshares, k.m) = (2 ^ 64, 2 ^ 64, 2 ^ 60, 2 ^ 23, 2 ^ 22, 2 ^ 39) ∧ Function.Injective e ∧
  (∀ h, k.host h = h ↔ h ∈ Set.range e) ∧ ∀ x : Shape m, x.Fit → ∃ S : Finset ℕ, r ≤ #S ∧ ∀ ρ ∈ S, Shaped k e ρ x

def HidesPast : Prop := ∀ (G : Setup) (k : Kit G) (g : Tab k) (s : St k) c (l : Link G) (e : ℕ), s.1.1.links[c]? = some l →
  l.runBelow = .inr e → ∀ r s', Answers k g s (.abort c) r s' → r = none

def All : Prop := Kits ∧ Takes ∧ Refuses ∧ Bars ∧ Starts ∧ Dealt ∧ Stores ∧ Shows ∧ Hides ∧ Universal ∧ HidesPast
end MoulinHelped.ByteMove.Wit
