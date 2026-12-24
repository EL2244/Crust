import MoulinUnaided.Whole.Commit.CheckKeys
open Moulin.Engine Moulin.Proof.Box MoulinUnaided.Layout MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Value Bits Bound com sigma fit gap)
open MoulinUnaided.Whole.CheckLayer (Reply Low Log held)
open MoulinUnaided.Whole.CheckKeys (Rings Caller layer naming chance own hides Unlisted)
open scoped ENNReal
open _root_.Common (Layer Nothing onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : MoulinUnaided.Box.Setup} {α ι Y : Type}

def first (a : Account (eng G)) (u : Secrets) (out : Results) (j : MoulinUnaided.Box.Party G) : MoulinUnaided.Box.Stage G :=
  let x := script a u out (placing (kindOf a.t)); let φ := MoulinUnaided.Box.share a.t.old j
  match a.t.kind with
  | .make ρ => (x.out (keygen G ρ (upCoin a.last.g))).elim .idle fun o => .made (o.move.map φ) (o.tee.map φ)
  | .batch _ home _ K => (x.out (MoulinUnaided.Box.batch (G.cls home).row (K / 4))).elim .idle fun o =>
    .entered (o.entry.map φ).key ⟨0, 0, fun _ => none⟩
  | .hand _ _ _ ρ => (x.out (reshare G ρ (upCoin a.last.g))).elim .idle fun o => .resharing (o.entry.map φ).key (o.move.map φ)
def next (rid : Dig) : Item G → MoulinUnaided.Box.Stage G → X (MoulinUnaided.Box.Stage G)
  | .sums _ _ a, .made move tee => pure (.sums (omegaLines move.ω) 0 (.rho (shifted a.1 0) a.2 move.tie tee))
  | .sums d dw _, .entered key pool => pure (.coms 0 (key.sigma d) (.serve d dw pool))
  | .sums d _ a, .resharing key move =>
    pure (.sums (omegaLines move.ω) (key.sigma d) (.weights d (shifted a.1 d.v.s.1) a.2 move.tie))
  | .opened y yq, .sums ls σ k => pure (.coms y (σ + ls.sigma y) (k.took yq))
  | .coms l, .coms y _ k => pure (.opens y l k)
  | .opens .., .opens y _ (.rho dq db tie tee) => do
    let ω := omegaOf y; let A ← call (Ora.a (rhoOf ω)); let g ← call (Ora.tie rid ω)
    pure (.sums (teeLines tie tee A g db) 0 (.tee (rhoOf ω) g dq 0))
  | .opens .., .opens y _ (.weights d dq db tie) => do
    let g ← call (Ora.tie rid (omegaOf y))
    pure (.sums (tieLines tie g d.v.s.1 db) 0 (.tie g dq))
  | _, a => pure a

structure Notes (G : MoulinUnaided.Box.Setup) where
  (sets : List (Finset (MoulinUnaided.Box.Party G))) (rid : ℕ → Dig) (stage : ℕ → MoulinUnaided.Box.Party G → MoulinUnaided.Box.Stage G) (made : ℕ → MoulinUnaided.Box.Party G → Value × Bits)
def Notes.Leads (n : Notes G) (r : ℕ) (j : MoulinUnaided.Box.Party G) : Prop := lead (n.sets.getD r ∅) = some j
def Notes.follow (n : Notes G) : (x : MoulinUnaided.Join.Ask G) → MoulinUnaided.Whole.PadLayer.Reply x → X (Notes G)
  | .gate rid a u out, some _ => pure { n with
    sets := n.sets ++ [a.t.old], rid := update n.rid n.sets.length rid, stage := update n.stage n.sets.length (first a u out) }
  | .up ⟨.net r j y, _⟩, (some _, _) =>
    (fun b => { n with stage := update n.stage r (update (n.stage r) j b) }) <$> next (n.rid r) y (n.stage r j)
  | _, _ => pure n
abbrev Below (G : MoulinUnaided.Box.Setup) := Prog (MoulinUnaided.Join.Ask G ⊕ Empty) (Two MoulinUnaided.Whole.PadLayer.Reply Nothing)
def pass (x : MoulinUnaided.Join.Ask G) : Below G (MoulinUnaided.Whole.PadLayer.Reply x) := call (R := Two MoulinUnaided.Whole.PadLayer.Reply Nothing) (Sum.inl x)
variable (K : ℕ → ComKeys (eng G))
def opensLate : (x : MoulinUnaided.Whole.CheckLayer.Low G) → Notes G → Below G (x.Reply × Notes G)
  | .pass x, n => do
    let m ← pass x
    (m, ·) <$> (n.follow x m).via fun z => Prod.fst <$> pass (.up ⟨.ora z, trivial⟩)
  | .seats r, n => pure (n.sets.getD r ∅, n)
  | .commit r j, n => (fun o : Value × Bits => (o.1, { n with made := update n.made r (update (n.made r) j o) })) <$>
    sample (if n.Leads r j then (unif Value).map (·, 0) else
      (unif Bits).map fun b => (com (K r j) (sigma (coords (held (n.stage r j)))) b, b))
  | .opening r j σ, n => (fun b => ((σ, b), n)) <$>
    if n.Leads r j then sample (fit (K r j) (sigma (coords σ)) (n.made r j).1) else pure (n.made r j).2
  | .waive .., n => pure ((), n)
variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
def late : Layer (Y × Unit) (fun x : MoulinUnaided.Join.Ask G × Option ι => MoulinUnaided.Whole.CheckLayer.Reply x.1) α Unit (MoulinUnaided.Whole.PadLayer.Reply (G := G)) α :=
  ⟨Y × Rings G ι × MoulinUnaided.Whole.CheckLayer.Log G × Notes G, Empty, Nothing, fun z => z.elim,
    fun _ => (fun y => ((y, ()), y, [], [], ⟨[], 0, fun _ _ => .idle, 0⟩)) <$> draws k,
    fun x z => (fun r => (r.1, z.1, r.2)) <$> naming (fun l x w => let K := l.keys (ring z.1 · |>.1)
      (fun r => (r.1.1, r.1.2, r.2)) <$> (layer (l.values ring z.1) K x w.1).serve (opensLate K) w.2) (fun _ i => i) x z.2,
    fun b _ => pure b⟩

variable (Hides : ι → MoulinUnaided.Box.Party G → Prop)
def Good (ε : ℝ) : Prop := 0 ≤ ε ∧ (∀ y ∈ (distM 0 k).support, ∀ i, Bound (ring y i)) ∧
  ∃ γ : Y → ℝ≥0∞, (∀ y i j, Hides i j → .ofReal (gap ((ring y i).1 j)) ≤ γ y) ∧
    mean (distM 0 k) γ ≤ .ofReal ε
def bare : MoulinUnaided.Join.Ask G × Option ι → Bool
  | (.gate _ a .., some i) => decide (∃ h ∈ lead a.t.old, ¬ Hides i h)
  | _ => false
def Covered (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y α) : Prop := ∀ y, Law.Calls (bare Hides) (B y) 0
def Hidden : Prop := ∀ (G : MoulinUnaided.Box.Setup) (α ι Y : Type) ring k Hides ε (last : α → MoulinUnaided.Box.State G → X Bool) (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y α),
  Good ring k Hides ε → Covered Hides B → Unlisted last →
  MoulinUnaided.Whole.CheckKeys.chance ring k last B ≤ (padded false last).ideal.chance ((late ring k).run B) + hides G ε
def Simulated : Prop := ∀ (G : MoulinUnaided.Box.Setup) (ι Y : Type) ring k Hides ε, G.Ok → Good ring k Hides ε →
  (∀ B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y Claim, Covered Hides B → (padded false (MoulinUnaided.Box.verdict Unmet)).ideal.chance ((late ring k).run B) ≤
    (Box.signs G.caps).chance ((own ring k fun o m => pure (Sim.last o m)).run B) + checks G + hides G ε) ∧
  ∀ B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y Leak, Covered Hides B → (padded false leaked).ideal.chance ((late ring k).run B) ≤
    (Box.signs G.caps).chance ((own ring k Sim.leak).run B) + checks G + 1 / q ^ 1280 + hides G ε
def Passing : Prop := ∀ (G : MoulinUnaided.Box.Setup) (α ι Y : Type) (ring : Y → ι → _) k, let o : MoulinUnaided.Join.Ask G × Option ι → Bool := (Ask.isOra ·.1);
  let L := late (G := G) (α := α) ring k;
  (∃ ans, L.Reads o Ask.isOra (fun _ => ()) ans id) ∧
  L.Steps o (Sum.elim Ask.isOra fun _ => true) (fun _ => True) 2 ∧
  L.Steps o (onBelow (!·.isOra)) (fun _ => True) 2
def Split (Whole : Set ι) (i : ι) (j : MoulinUnaided.Box.Party G) : Prop := j ∉ G.C ∧ (i ∈ Whole ∨ lead (G.on (G.home j)) = some j)
def strays (Whole : Set ι) : MoulinUnaided.Join.Ask G × Option ι → Bool
  | (.gate _ a .., some i) => decide (i ∉ Whole ∧ ∀ ρ, a.t.kind ≠ .make ρ)
  | _ => false
def Meets : Prop := ∀ (G : MoulinUnaided.Box.Setup) (α ι Y : Type) (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) k ε,
  (∀ Whole (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y α), (∀ y, Law.Calls (strays Whole) (B y) 0) → Covered (Split Whole) B) ∧
  (MoulinUnaided.Whole.CheckKeys.Good ring k ε → Good ring k (Split Set.univ) ε) ∧ ∀ B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y α, Covered (Split Set.univ) B
def Claims : Prop := Hidden ∧ Simulated ∧ Passing ∧ Meets
end Moulin.Proof.Half
