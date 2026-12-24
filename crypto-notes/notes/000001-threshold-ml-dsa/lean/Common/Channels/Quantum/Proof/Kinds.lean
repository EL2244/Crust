import Common.Channels.Quantum.Proof.Meets
import Common.Hops.Statement.Boxes
import Common.OracleGames.Statement.Hide
/-! # The boxes below the game, and the worlds' answers over them

* `hideHost` and `meetsH`: a host of one-way to hiding. Each context and party has a pair of its own and an opening, both
  hidden cells. A commitment reads the pair, and the release shows the opening. In world true `G` answers the pair at the
  opening from the start, which is the real game: `G` is a uniform function, and the opening a uniform point of it. In
  world false `G` answers the pair there only once the opening is released.
* `meetsF` over the box of a second part that is a function of the first: the same as world false of the host, with the
  pair and the opening drawn by the layer. Over uniform pairs it is world false of the host; over factored pairs it is
  the last real world. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ}

/-- The points of `G`, and their context and party. -/
abbrev Pt (Γ : Suite ρ) := ρ.Cx × τ.Id × Γ.Rnd
def stem (x : Pt Γ) : ρ.Cx × τ.Id := (x.1, x.2.1)

/-! ## One-way to hiding -/
/-- A commitment of party `i` in context `c`, and its release. -/
inductive HMsg (Γ : Suite ρ) | commit (c : ρ.Cx) (i : τ.Id) | release (c : ρ.Cx) (i : τ.Id)
abbrev HMsg.Ans : HMsg Γ → Type | .commit .. => Γ.Com | .release .. => Γ.Rnd
/-- The host's cells: `G` at a point, and the pair and the opening of a context and party. -/
inductive HCell (Γ : Suite ρ) | base (x : Pt Γ) | own (c : ρ.Cx) (i : τ.Id) | name (c : ρ.Cx) (i : τ.Id)
abbrev HCell.Ans : HCell Γ → Type | .base _ => Γ.Com | .own .. => Γ.Com | .name .. => Γ.Rnd
def HCell.law : (z : HCell Γ) → PMF z.Ans | .base _ => unif _ | .own .. => unif _ | .name .. => unif _
def hcell {Γ : Suite ρ} (z : HCell Γ) : Prog (HCell Γ) HCell.Ans z.Ans := .ask z .ret
/-- The host, whose state is the set of released openings. In world `b` a read at the opening of `(c, i)` gives its pair
if `b` holds or the opening is released. The set that `hit` tests is the openings that are not released. -/
def hideHost : Hide.Host (HMsg.Ans (Γ := Γ)) (fun _ : Pt Γ => Γ.Com) (HCell.Ans (Γ := Γ)) where
  σ := ρ.Cx × τ.Id → Prop
  ν := HCell.law
  start := pure fun _ => False
  send x s := match x with
    | .commit c i => (·, s) <$> hcell (.own c i)
    | .release c i => hcell (.own c i) >>= fun _ => (·, fun h => s h ∨ h = (c, i)) <$> hcell (.name c i)
  read b s p := if b ∨ s (stem p) then
      hcell (.name p.1 p.2.1) >>= fun r => if r = p.2.2 then hcell (.own p.1 p.2.1) else hcell (.base p)
    else hcell (.base p)
  hit s p := if ¬ s (stem p) then (fun r => decide (r = p.2.2)) <$> hcell (.name p.1 p.2.1) else pure false
abbrev HCall (Γ : Suite ρ) := Hide.Call (HMsg Γ) (Pt Γ)
abbrev HReply (Γ : Suite ρ) : HCall Γ → Type := Hide.Call.Reply (HMsg.Ans (Γ := Γ)) fun _ => Γ.Com
def meetsH : Meets Γ (HCall Γ) (HReply Γ) Unit where
  get _ x := .ask (.ask x) .ret
  commit a i _ := .ask (.send (.commit (ρ.ctx a.1) i)) fun y => .ret ((default, y), ())
  release a i _ _ := .ask (.send (.release (ρ.ctx a.1) i)) fun r => .ret (r, ())

/-! ## A pad that is a function of the fingerprint -/
abbrev FReply (Γ : Suite ρ) : Pt Γ → Type := fun x => Γ.Fp × (fun _ : ρ.Cx × τ.Id => Γ.W) (stem x)
/-- The pairs and the released openings of contexts and parties, drawn so far. -/
structure FSt (Γ : Suite ρ) where (own : ρ.Cx × τ.Id → Option Γ.Com) (name : ρ.Cx × τ.Id → Option Γ.Rnd)
def FSt.init : FSt Γ := ⟨fun _ => none, fun _ => none⟩
/-- The pair of `h`, drawn at its first use. -/
def FSt.pair (k : FSt Γ) (h : ρ.Cx × τ.Id) : Prog (Pt Γ) (FReply Γ) (Γ.Com × FSt Γ) :=
  match k.own h with
  | some y => pure (y, k)
  | none => (fun y => (y, { k with own := update k.own h (some y) })) <$> sample (unif Γ.Com)
def meetsF : Meets Γ (Pt Γ) (FReply Γ) (FSt Γ) where
  get k x := match k.name (stem x), k.own (stem x) with
    | some r, some y => if r = x.2.2 then pure y else .ask x .ret
    | _, _ => .ask x .ret
  commit a i k := (fun r => ((default, r.1), r.2)) <$> k.pair (ρ.ctx a.1, i)
  release a i _ k := k.pair (ρ.ctx a.1, i) >>= fun r => match r.2.name (ρ.ctx a.1, i) with
    | some n => pure (n, r.2)
    | none => (fun n => (n, { r.2 with name := update r.2.name (ρ.ctx a.1, i) (some n) })) <$> sample (unif Γ.Rnd)
/-- The box of the last hop, with the stem as the class of the second part. -/
abbrev factorBox (Γ : Suite ρ) (b : Bool) := factoring (X := Pt Γ) Γ.Fp (fun _ : ρ.Cx × τ.Id => Γ.W) stem b
end Common.Channels.Quantum
