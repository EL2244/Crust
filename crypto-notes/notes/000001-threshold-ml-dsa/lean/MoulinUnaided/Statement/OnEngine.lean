import MoulinUnaided.Layout.Join
/-! # The programs on the engine give what they give on the black box

For a consistent account on the specification's layout, the script passes the tests of the black box, and its new draw
has the distribution of the functionality's. -/
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout
variable {G : Box.Setup} (a : Account (eng G)) (u : Secrets) (out : Results)
/-- The values modulo `P` that are drawn again: the random cells and the coefficients of `i₀`. -/
abbrev ModP := (Moulin.Engine.Spot → Moulin.Fp) × (Fin 127 → Moulin.Engine.Place → Moulin.Fp)
/-- The secrets `u` with these values put in. -/
def put (u : Secrets) (ω : ModP) : Secrets := (ω.1, ω.2, u.2.2)
/-- The functionality's new draw modulo `P`. -/
def again : PMF Secrets := (pick (fun ω => a.Agrees u (put u ω)) (u.1, u.2.1)).map (put u)
/-- The script of a key generation passes the tests, names the engine's points, and its new draw has the engine's
distribution. -/
def Makes (ρ : ℕ) (rid : Dig) (x : Script G) : Prop :=
  let N := named a u ρ rid x; let P := G.on ρ; let c := keygen G ρ N.g
  ∃ o, x.out c = some o ∧ N.Fits P c (·.deal) x ∧ N.OneCurve o.deal.Y ∧ o.deal.holds P N.off = upPoints (a.points u) ∧
    (N.again P a.h c (·.deal) o).map (fun o' => ((fun j p => o'.deal.holds P N.off (some j) (.inl p) + o'.Δ p : Box.Party G → Auth Moulin.Fp),
      fun j => (o'.move.map (Box.share P j), o'.tee.map (Box.share P j)))) = (again a u).map fun u' => madeOf (a.entry u' out)
/-- The same for a batch. -/
def Batches (P : Finset (Box.Party G)) (r : Moulin.Proof.Row) (nb : ℕ) (x : Script G) : Prop := let c := Box.batch r nb
  ∃ o, x.out c = some o ∧ x.True P c ∧
    (x.again P a.h c o).map (fun o' j => o'.map (Box.share P j)) = (again a u).map fun u' => batchOf nb (a.entry u' out)
/-- The same for a resharing. -/
def Hands (P : Finset (Box.Party G)) (ρ : ℕ) (rid : Dig) (x : Script G) : Prop :=
  let N := named a u ρ rid x; let c := reshare G ρ N.g
  ∃ o, x.out c = some o ∧ N.Fits P c (·.deal) x ∧ N.OneCurve o.deal.Y ∧ o.deal.holds P N.off = upPoints (a.points u) ∧
    (N.again P a.h c (·.deal) o).map (fun o' => ((fun j p => o'.deal.holds P N.off (some j) (.inl p) : Box.Party G → Auth Moulin.Fp),
      fun j => (o'.entry.map (Box.share P j), o'.move.map (Box.share P j)))) = (again a u).map fun u' => reshareOf (a.entry u' out)
/-- What each claim assumes: a sound setup and placing, the layout of the task, a well-formed account, no inputs at the
coordinator, and secrets that fit the view. The coordinator needs no inputs, since errors on dealt values stand for
them. -/
structure Passed (G : Box.Setup) (place : Layout.Kind → Placing) (a : Account (eng G)) (u : Secrets) (out : Results) : Prop where
  (setup : G.Ok) (placing : (place (kindOf a.t)).Ok (kindOf a.t)) (layout : a.L = layoutOf place G.cls a.t)
  (ok : a.Ok out) (hub : a.lo none = 0) (keeps : a.Agrees u u)
/-- For key generation. -/
def KeygenOnEngine : Prop := ∀ G place a u out ρ rid, Passed G place a u out → a.t.kind = .make ρ →
  Makes a u out ρ rid (script a u out (place (kindOf a.t)))
/-- For a batch. -/
def BatchOnEngine : Prop := ∀ G place a u out P home no K, Passed G place a u out → a.t.kind = .batch P home no K →
  Batches a u out P (G.cls home).row (K / 4) (script a u out (place (kindOf a.t)))
/-- For a resharing. -/
def ReshareOnEngine : Prop := ∀ G place a u out P home no ρ rid, Passed G place a u out → a.t.kind = .hand P home no ρ →
  Hands a u out P ρ rid (script a u out (place (kindOf a.t)))
end MoulinUnaided.Join
