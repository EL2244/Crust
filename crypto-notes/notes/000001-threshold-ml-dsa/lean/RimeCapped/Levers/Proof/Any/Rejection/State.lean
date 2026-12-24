import RimeCapped.Levers.Statement.Any.Bound
import RimeCapped.Levers.Proof.Rejection.Engine
/-! # The common state of the games between the core and the simulator, for teams

The games share the books, the table of H and the public records. The public state alone decides what a call does, and this choice is its *plan*. -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Reject (chal)
open RimeCapped.Any (nearest)
open Reject (Deal puts inputs place)
open scoped ENNReal
variable {ρ : Row} {G : Sharing}

/-- What is public of an attempt: the indices modulo the cells, the set of its refinement, the refined point once it is shown, and the challenge and the rest of its flag. -/
structure Seen (ρ : Row) where (low : ρ.Low) (tried : Option (ρ.Places)) (w : Vec 6 Fq) (c : Challenge) (x : Centre)
abbrev Try (G : Sharing) := Attempt G (Seen G.ρ)
abbrev Crew (G : Sharing) := Team G Challenge
/-- The common state. met holds the inputs that were asked or aimed at, old says that an input was met before, long that a shift passed ν_Z, spent is the charge
so far, and taken holds the attempts whose sum was shown. A kept attempt records 0 for its refinement. -/
structure Shared (G : Sharing) where
  (key : Option (Vec 6 Fq)) (books : Party G → Books G.ρ) (log : Record G (Seen G.ρ) Challenge) (met : List Bytes)
  (table : Bytes → Option Out) (old long : Prop) (spent : ℝ) (taken : List (Name G))
/-- The members of a team. -/
def members (T : Crew G) : List (Name G) := T.S.honest.toList.map fun l => (l, T.num l)
/-- What an aim fixes: the team, μ with the sums and the score, and the offset. -/
abbrev Aiming (G : Sharing) := Name G × Crew G × Core.Aim G.ρ × Fin G.ρ.J
/-- The vector a under an aim, the inputs of the candidates, and the input and vector c' of the pick. -/
def spot (z : Aiming G) (I : G.ρ.Places) (k : G.ρ.Index) (r : Vec 6 ℤ) : Vec 6 ℤ := place z.2.2.1 (z.2.1.offsets z.2.2.2 (beta z.2.1.x)) I k r
def asked (z : Aiming G) (I : G.ρ.Places) (k : G.ρ.Index) (r : Vec 6 ℤ) : Fin G.ρ.G → Bytes := inputs z.2.2.1.mu I (spot z I k r)
def chosen (g : Seed → Out) (z : Aiming G) (I : G.ρ.Places) (k : G.ρ.Index) (r : Vec 6 ℤ) (d : Deal G.ρ) : Option (Bytes × Challenge) :=
  picked z.2.2.1.rate z.2.2.1.mu I (spot z I k r) (chal g ∘ d.1) d.2
/-- The names that attempts can have. -/
def names (G : Sharing) : Finset (Name G) := (univ \ G.C.1) ×ˢ range G.ρ.Qa

namespace Shared
variable (κ : Choice) (A : Mat) (g : Seed → Out) (key : Key G) (t : Shared G)
def start : Shared G := ⟨none, fun _ => .empty, .empty, [], preload g, False, False, 0, []⟩
def lost : Prop := t.old ∨ t.long
def next (i : Party G) : Name G := (i, (t.books i).att)
def MayDraw (i : Party G) (ℓ : ℕ) (join : Option (Join G)) : Prop :=
  t.key.isSome ∧ (t.books i).MayDraw ℓ ∧ ∀ x ∈ join, t.log.MayJoin (t.next i) x
def hashed (y : Bytes) (T : Bytes → Option Out) : Shared G := { t with table := T, met := y :: t.met }
def drawn (i : Party G) (ℓ : ℕ) (join : Option (Join G)) (l : G.ρ.Low) (keys : G.ρ.Keys) : Shared G := { t with
  books := update t.books i ((t.books i).drawn 1), log := t.log.drawn (t.next i) ℓ join l keys ⟨l, none, 0, 0, 0⟩ 0
  spent := t.spent + κ.a * (κ.e1 - 1) }
def dropped (n : Name G) (u : Try G) : Shared G := { t with log := t.log.put n { u with stage := .dropped, kept := none } }
def refined (n : Name G) (u : Try G) (e : Option (Fin G.ρ.J)) (I : G.ρ.Places) (b : Bool) : Shared G := { t with
  log := t.log.put n { u with
    stage := if b then .kept else .dropped, kept := if b then some ⟨e, I, 0⟩ else none, val := { u.val with tried := some I } }
  spent := t.spent + κ.a * (2 ^ 22 * (κ.e1 - 1)) }
def ended (n : Name G) (u : Try G) : Shared G := { t with log := t.log.put n { u with stage := .done } }
def shown (n : Name G) (u : Try G) (k : G.ρ.Index) (r : Vec 6 ℤ) : Shared G :=
  { t with log := t.log.put n { u with stage := .shown, val := { u.val with w := point k + modq r } } }
/-- The team m meets the new inputs y, where H has the values os. It is aimed at the pick p, if there is one. -/
def aimed (m : Name G) (T : Crew G) (mu : Bytes) (I : G.ρ.Places) (y : Fin G.ρ.G → Bytes) (os : Fin G.ρ.G → Out) (p : Option (Bytes × Challenge)) : Shared G := { t with
  table := puts _ y os t.table, met := List.ofFn y ++ t.met
  log := { t.log with
    teams := p.elim t.log.teams fun p => update t.log.teams m (some { T with aim := some (I, p.1), val := p.2 }), aimed := mu :: t.log.aimed } }
/-- A kept attempt is shown, with its index k and its refinement r, and may aim its team. -/
def revealed (n : Name G) (u : Try G) (aim : Option (Core.Aim G.ρ)) (I : G.ρ.Places) (k : G.ρ.Index) (r : Vec 6 ℤ) (d : Deal G.ρ) : Shared G :=
  (t.log.aims n u aim).elim (t.shown n u k r) fun z => if ∃ j, asked z I k r j ∈ t.met then { t.shown n u k r with old := True } else
    (t.shown n u k r).aimed z.1 z.2.1 z.2.2.1.mu I (asked z I k r) d.1 (chosen g z I k r d)
/-- The flag is 0 with no test. far says that the pair is admitted with a shift over ν_Z. -/
def refused (n : Name G) (u : Try G) (far : Prop) : Shared G := { t.ended n u with long := t.long ∨ far }
def flagged (n : Name G) (u : Try G) (T : Crew G) (I : G.ρ.Places) (y : Bytes) (b : Bool) : Shared G := { t with
  log := t.log.flag n { u with val := { u.val with c := T.val, x := key.rest n.1 T.S } } T y b
  spent := t.spent + κ.flagCost G.ρ.M (nu I T.val (key.rest n.1 T.S)) }
def answered (n : Name G) (u : Try G) (T : Crew G) (I : G.ρ.Places) : Shared G := { t with
  books := update t.books n.1 ((t.books n.1).answered u.slot I T.val), log := t.log.put n { u with stage := .answered } }
def released (n : Name G) (u : Try G) (T : Crew G) (I : G.ρ.Places) : Shared G := { t.answered n u T I with
  spent := t.spent + ∑ l ∈ T.S.honest, κ.releaseCost G.ρ.M (nu I T.val (key.rest l T.S)), taken := members T ++ t.taken }
/-- The chance that the forgery wins, from the last common state. -/
def win (w : Win) (a : Rho × Mat) (o : Forgery) : ℝ≥0∞ :=
  t.key.elim 0 fun k => law (forged call (.of a k) o (RimeCapped.Core.New w t.log.aimed t.log.flagged)) t.table True
end Shared

/-- What a call does. A calm call changes the vector t and the slots at most. -/
inductive Plan (G : Sharing) : Core.Call G → Type
  | calm {c} (r : c.Reply) (key : Option (Vec 6 Fq)) (books : Party G → Books G.ρ) : Plan G c
  | hash (y) : Plan G (.hash y)
  | draw (i ℓ join) : Plan G (.draw i ℓ join)
  | drop (n how) (u : Try G) : Plan G (.refine n how)
  | refine (n how) (u : Try G) (e : Option (Fin G.ρ.J)) (I : G.ρ.Places) : Plan G (.refine n how)
  | unkept (n aim) (u : Try G) : Plan G (.reveal n aim)
  | reveal (n aim) (u : Try G) (v : Core.Kept G) : Plan G (.reveal n aim)
  | refuse (n) (u : Try G) (far : Prop) : Plan G (.flag n)
  | flag (n) (u : Try G) (T : Crew G) (I : G.ρ.Places) (y : Bytes) (v : Core.Kept G) : Plan G (.flag n)
  | answer (n) (u : Try G) (T : Crew G) (I : G.ρ.Places) : Plan G (.respond n)
  | release (n) (u : Try G) (T : Crew G) (I : G.ρ.Places) : Plan G (.respond n)
variable (A : Mat) (key : Key G)
def plan : (c : Core.Call G) → Shared G → Plan G c
  | .hash y, _ => .hash y
  | .deal rest, t => let v := image A (nearest (key.piece G.C))
    if t.key.isSome then .calm none t.key t.books else .calm (some v) (some (v + rest)) t.books
  | .books i, t => .calm (t.books i) t.key t.books
  | .slot i, t => .calm () t.key (if i ∉ G.C.1 ∧ (t.books i).MayOpen then update t.books i ((t.books i).opened 1) else t.books)
  | .close i ℓ, t => .calm () t.key (update t.books i ((t.books i).closed {ℓ}))
  | .draw i ℓ join, t => if t.MayDraw i ℓ join then .draw i ℓ join else .calm none t.key t.books
  | .refine n how, t => ((t.log.attempts n).filter (·.stage = .drawn)).elim (.calm false t.key t.books) fun u =>
    (t.log.choose u how).elim (.calm false t.key t.books) fun x => x.elim (.drop n how u) fun x => .refine n how u x.1 x.2
  | .reveal n aim, t => ((t.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept])).elim (.calm none t.key t.books) fun u =>
    u.kept.elim (.unkept n aim u) (.reveal n aim u)
  | .flag n, t => (t.log.member n .shown).elim (.calm false t.key t.books) fun x =>
    if G.ρ.admits x.2.2.1.1 x.2.1.val ∧ nu x.2.2.1.1 x.2.1.val (key.rest n.1 x.2.1.S) ≤ G.ρ.level G.ρ.Z then .flag n x.1 x.2.1 x.2.2.1.1 x.2.2.1.2 x.2.2.2
    else .refuse n x.1 (G.ρ.admits x.2.2.1.1 x.2.1.val)
  | .respond n, t => ((t.log.member n .flagged).filter fun x => (t.books n.1).MayAnswer x.1.slot).elim (.calm none t.key t.books) fun x =>
    if t.log.Others x.2.1.S x.2.1.num n.1 (·.stage = .answered) then .release n x.1 x.2.1 x.2.2.1.1 else .answer n x.1 x.2.1 x.2.2.1.1
/-- The attempt n has the record u at the stage s, in the team T that is aimed at (I, y). -/
def Shared.Aimed (t : Shared G) (n : Name G) (u : Try G) (s : Stage) (T : Crew G) (I : G.ρ.Places) (y : Bytes) : Prop :=
  t.log.attempts n = some u ∧ u.stage = s ∧ (∃ m, u.team = some m ∧ t.log.teams m = some T) ∧ T.aim = some (I, y) ∧ u.kept.isSome
/-- What a plan tells of the state. -/
def Plan.Valid (t : Shared G) : {c : Core.Call G} → Plan G c → Prop
  | _, .calm _ _ b => ∀ i, (b i).att = (t.books i).att ∧ (b i).res = (t.books i).res ∧ (i ∈ G.C.1 → (b i).slots ⊆ (t.books i).slots)
  | _, .hash _ => True
  | _, .draw i ℓ join => t.MayDraw i ℓ join
  | _, .drop n _ u => t.log.attempts n = some u ∧ u.stage = .drawn
  | _, .refine n how u e I => t.log.attempts n = some u ∧ u.stage = .drawn ∧ t.log.choose u how = some (some (e, I))
  | _, .unkept n _ u => t.log.attempts n = some u ∧ u.stage ∈ [.drawn, .dropped, .kept] ∧ u.kept = none
  | _, .reveal n _ u v => t.log.attempts n = some u ∧ u.stage ∈ [.drawn, .dropped, .kept] ∧ u.kept = some v
  | _, .refuse n u far => ∃ T I y, t.Aimed n u .shown T I y ∧ (far ↔ G.ρ.admits I T.val) ∧
      ¬ (G.ρ.admits I T.val ∧ nu I T.val (key.rest n.1 T.S) ≤ G.ρ.level G.ρ.Z)
  | _, .flag n u T I y v => t.Aimed n u .shown T I y ∧ u.kept = some v ∧ G.ρ.admits I T.val ∧ nu I T.val (key.rest n.1 T.S) ≤ G.ρ.level G.ρ.Z
  | _, .answer n u T I => (∃ y, t.Aimed n u .flagged T I y) ∧ (t.books n.1).MayAnswer u.slot ∧ ¬ t.log.Others T.S T.num n.1 (·.stage = .answered)
  | _, .release n u T I => (∃ y, t.Aimed n u .flagged T I y) ∧ (t.books n.1).MayAnswer u.slot ∧ t.log.Others T.S T.num n.1 (·.stage = .answered)
/-- The common states that can follow a plan, in any of the games. -/
def Plan.Leads (κ : Choice) (g : Seed → Out) (t : Shared G) : {c : Core.Call G} → Plan G c → Shared G → Prop
  | _, .calm _ k b, t' => t' = { t with key := k, books := b }
  | _, .hash y, t' => ∃ T, t' = t.hashed y T
  | _, .draw i ℓ join, t' => ∃ l keys, t' = t.drawn κ i ℓ join l keys
  | _, .drop n _ u, t' => t' = t.dropped n u
  | _, .refine n _ u e I, t' => ∃ b, t' = t.refined κ n u e I b
  | _, .unkept n _ u, t' => t' = t.ended n u
  | _, .reveal n aim u v, t' => ∃ k r o, t' = t.revealed g n u aim v.I k r o
  | _, .refuse n u far, t' => t' = t.refused n u far
  | _, .flag n u T I y _, t' => ∃ b, t' = t.flagged κ key n u T I y b
  | _, .answer n u T I, t' => t' = t.answered n u T I
  | _, .release n u T I, t' => t' = t.released κ key n u T I

/-- The records fit together. -/
structure Wf (t : Shared G) : Prop where
  holder : ∀ i ∈ G.C.1, (t.books i).slots = ∅
  named : ∀ n u, t.log.attempts n = some u → n ∈ names G ∧ n.2 < (t.books n.1).att
  team : ∀ n u m, t.log.attempts n = some u → u.team = some m → ∃ T, t.log.teams m = some T ∧ n.1 ∈ T.S.honest ∧ T.num n.1 = n.2
  member : ∀ m T, t.log.teams m = some T → m.1 ∈ T.S.honest ∧ T.num m.1 = m.2 ∧
    ∀ l ∈ T.S.honest, ∃ u, t.log.attempts (l, T.num l) = some u ∧ u.team = some m
  untried : ∀ n u, t.log.attempts n = some u → u.stage = .drawn → u.val.tried = none
  unkept : ∀ n u, t.log.attempts n = some u → u.stage ∈ [.drawn, .dropped] → u.kept = none
  kept : ∀ n u, t.log.attempts n = some u → u.stage ∈ [.kept, .shown, .flagged, .answered] → u.kept.isSome
  offset : ∀ n u v e m T, t.log.attempts n = some u → u.kept = some v → v.e = some e → u.team = some m → t.log.teams m = some T →
    ∃ o, offer T.offsets T.x T.keys e = some (o, v.I)
  aimed : ∀ m T I y, t.log.teams m = some T → T.aim = some (I, y) → ∀ l ∈ T.S.honest, ∃ u v, t.log.attempts (l, T.num l) = some u ∧
    u.kept = some v ∧ v.I = I ∧ u.stage ∈ [.shown, .flagged, .answered, .done]
  fit : ∀ m T, t.log.teams m = some T → T.aim ≠ none → ∃ c, G.ρ.Fits c ∧ T.val = c - G.ρ.fixed
  flagged : ∀ n u, t.log.attempts n = some u → u.stage ∈ [.flagged, .answered] → ∃ T I y, t.Aimed n u u.stage T I y ∧ G.ρ.admits I T.val ∧
    nu I T.val (key.rest n.1 T.S) ≤ G.ρ.level G.ρ.Z ∧ u.val.c = T.val ∧ u.val.x = key.rest n.1 T.S
  taken : ∀ n ∈ t.taken, ∃ u m T, t.log.attempts n = some u ∧ u.team = some m ∧ t.log.teams m = some T ∧
    ∀ l ∈ T.S.honest, ∃ u', t.log.attempts (l, T.num l) = some u' ∧ u'.stage = .answered
end RimeCapped.Levers.Any.Teams
