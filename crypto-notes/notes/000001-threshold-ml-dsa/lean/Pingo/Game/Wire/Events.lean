import Pingo.Game.Wire.Mirror
import Common.Tools.Coupled

/-! # Pingo: records of the mirror, the events that end its likeness to the protocol, and the four steps of `WireHop` -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
open scoped ENNReal
variable {Γ : Family} {α : Type}

/-- The calls of the mirror with their answers, the newest first. -/
abbrev Rec (Γ : Family) := List (Σ c : Cal Γ, c.Ans)
/-- A table of all oracles. -/
abbrev Table (Γ : Family) := (z : Ora Γ) → z.Ans
/-- Answers the calls of the mirror by the oracles, and records them. -/
def logged : (c : Cal Γ) → Rec Γ → Common.Prog (Ora Γ) Ora.Ans (c.Ans × Rec Γ)
  | .fips y, L => (fun a : Out => (a, ⟨.fips y, a⟩ :: L)) <$> call (R := Ora.Ans) (.other (.fips y))
  | .mint z, L => (fun a => (a, ⟨.mint z, a⟩ :: L)) <$> call z
  | .bytes, L => (fun a => (a, ⟨.bytes, a⟩ :: L)) <$> sample (unif Salt)
  | .note d, L => pure ((), ⟨.note d, ()⟩ :: L)
/-- A piece of the mirror on a fixed table: its result, the state and the record. -/
def M.run (g : Table Γ) (x : M Γ α) (s : Mir Γ) (L : Rec Γ) : PMF ((α × Mir Γ) × Rec Γ) := fixed g ((x s).serve logged L)

namespace Rec
variable (L : Rec Γ)
def Has (z : Ora Γ) (a : z.Ans) : Prop := ⟨.mint z, a⟩ ∈ L
def Gave (p : Point Γ) (d : Dig) : Prop := L.Has (.other (.digest p)) d
/-- The digest that a call returns. -/
def gives : (Σ c : Cal Γ, c.Ans) → Option Dig
  | ⟨.mint (.other (.digest _)), d⟩ => some d
  | ⟨.mint (.first _), a⟩ | ⟨.mint (.level ..), a⟩ | ⟨.mint (.view _), a⟩ => some (Prod.fst a)
  | _ => none
/-- The digests that a call holds. -/
def holds : Cal Γ → List Dig
  | .mint (.other (.digest (.node _ _ _ _ x y))) => [x, y]
  | .mint (.other (.digest (.list pid _))) => [pid]
  | .mint (.other (.digest (.turn lst ..))) => [lst]
  | .mint (.other (.digest (.content tr _ _ _ g))) => [tr, g]
  | .mint (.other (.twist tr ..)) => [tr]
  | .mint (.first y) => [y.name.pid, y.name.ct]
  | .mint (.level _ h _) | .mint (.last h _) => [h]
  | .mint (.view v) => [v.ct]
  | .note d => d
  | _ => []
/-- A new call returns a digest that an earlier call returned, or that this call or an earlier one held. -/
def Clash : Prop := ∃ A e d, e :: A <:+ L ∧ (∀ e' ∈ A, e'.1 ≠ e.1) ∧ gives e = some d ∧
  (d ∈ holds e.1 ∨ ∃ e' ∈ A, gives e' = some d ∨ d ∈ holds e'.1)
/-- Two runs of step 1 drew the same bytes. -/
def Twice : Prop := ∃ A x, ⟨.bytes, x⟩ :: A <:+ L ∧ ⟨.bytes, x⟩ ∈ A
/-- Two inputs of FIPS 204's hash have answers that begin with the same 64 bytes. -/
def Alike : Prop := ∃ y y' a a', y ≠ y' ∧ ⟨.fips y, a⟩ ∈ L ∧ ⟨.fips y', a'⟩ ∈ L ∧ take 64 a = take 64 a'
/-- A coin of a level is 0 or 1. -/
def Flat : Prop := ∃ l h v, ∃ a : Dig × F, L.Has (.level l h v) a ∧ (a.2 = 0 ∨ a.2 = 1)
/-- No input was minted twice. -/
def Once : Prop := (L.filterMap fun | ⟨.mint z, _⟩ => some z | _ => none).Nodup
/-- The calls of oracles in the record. -/
def calls : Folding.Log Γ.shape F := L.filterMap fun
  | ⟨.mint z, a⟩ => some ⟨z, a⟩ | ⟨.fips y, a⟩ => some ⟨.other (.fips y), a⟩ | _ => none
/-- The digest `tr` stands on the layout, the name and the list of roots. -/
def Turned (tr pid : Dig) (Y : Layout Γ) (m : Place Γ → Roots Γ) : Prop :=
  ∃ list lst g d a, L.Gave (.pool Y list) pid ∧ L.Gave (.list pid m) lst ∧ L.Gave (.turn lst g d a) tr
/-- The item in slot `p` is what a checker reads from the view `v`. -/
def Reads (Y : Layout Γ) (v : View Γ) (p : Slot Γ) (x : Item Γ) : Prop :=
  ∃ pid tr m b mu cm g w o, L.Turned tr pid Y m ∧ L.Gave (.content tr b mu cm g) v.ct ∧ x.p = Γ.seat x.p b p ∧
    x.name = ⟨pid, b, Y.S x.p, v.ct, v.k, v.pick⟩ ∧ x.π = v.π p ∧ x.κ = ((m x.p).kappa (turnOf x.p b)).getD 0 ∧
    L.Has (.other (.twist tr b v.k (Y.S x.p))) w ∧ ⟨.fips (List.ofFn v.pick), o⟩ ∈ L ∧ x.P = publicOf (sampleInBall o) w (v.o p) ∧
    Folding.Chain L.calls ⟨⟨x.name, v.o p, x.π.leaf, x.π.later⟩, x.π.pairs, x.π.last⟩ x.coins
/-- A view clears, and a cheater's proof in it is false. -/
def Duped (C : Finset (Party Γ)) (T : Tapes Γ) : Prop := ∃ Y vw v γ item, L.Has (.view v) (vw, γ) ∧ (∀ p, L.Reads Y v p (item p)) ∧
  Scene.Clears T Y C ⟨v.ct, v.k, γ, item⟩ ∧ ∃ p, Y.S (item p).p ∈ C ∧ ¬ HoldsMod Γ.row (item p).P ((item p).values T Y)
/-- One of the five events. -/
def Flaw (C : Finset (Party Γ)) (T : Tapes Γ) : Prop := L.Clash ∨ L.Twice ∨ L.Alike ∨ L.Flat ∨ L.Duped C T
end Rec

/-- The run of the mirror on the oracles. -/
def mirrored (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) := (mirror C A).serve logged []
/-- The verdict that passes on to the inner game. -/
def Passed (r : (Forgery (types Γ) × Prop × Public Γ.X × Mir Γ) × Rec Γ) : Prop :=
  r.2.Once ∧ (r.1.2.1 ∧ format r.1.1.msg ∉ r.1.2.2.2.truth.msgs ∨ r.1.2.2.2.truth.bad)
def Flawed (C : Finset (Party Γ)) (r : (Forgery (types Γ) × Prop × Public Γ.X × Mir Γ) × Rec Γ) : Prop :=
  r.2.Flaw C r.1.2.2.2.truth.tapes

/-- **On each table, a forgery shows in the mirror.** -/
def Follows : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) (g : Table Γ),
  Lasting.OnLine Γ.row → #C ≤ Γ.row.f → let M : Model (scheme Γ) := .static fun _ => Γ.row.f
  fixed g (M.game C (M.unapproved 4) A) True ≤ fixed g ((fun r => Flawed C r ∨ Passed r) <$> mirrored C A) True
/-- **Values that are minted once are fresh draws.** -/
def Minted : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (A : Adversary (scheme Γ) (Forgery (types Γ))),
  (∀ d ∈ Γ.deal.support, h.Fits C d.2 d.1) → (rom Γ).Pr (Passed <$> mirrored C A) ≤ wins C h (wired C h A)
/-- **The five events are rare.** -/
def Rare : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget),
  Lasting.OnLine Γ.row → N.Holds A →
  (rom Γ).Pr (Flawed C <$> mirrored C A) ≤ N.n ^ 2 / 2 ^ 257 + 4 * N.calls ^ 2 / 2 ^ 512 + N.calls / 2 ^ 252
/-- **The counts in the mirror:** calls of oracles, draws of bytes, and noted digests. -/
def MirrorCounts : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget),
  Lasting.OnLine Γ.row → N.Holds A →
  Law.Calls (fun | .fips _ | .mint _ => true | _ => false) (mirror C A) N.calls ∧
  Law.Calls (fun | .bytes => true | _ => false) (mirror C A) N.n ∧
  Weighs (fun | .note d => d.length | _ => 0) (mirror C A) (17 * (N.w + N.m))
/-- **The join.** -/
def Joins : Prop := Follows → Minted → Rare → WireHop
end Pingo.Game
