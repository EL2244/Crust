import Nunatak.Whole.Late.Statement
import Nunatak.Whole.Late.Proof.Led
import Nunatak.Whole.Bound.Proof.Top
import Nunatak.Engine.Keygen.Proof.Bind.Pair
/-! # The hosts of the two reductions, with given draws -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)

/-- The simulated run, as a host of the asks of key generation's byte game. -/
def lower (x : Bytes.ByteCall G κ L) (u : Simulated G κ L L') : OProg G κ (Bytes.ByteReply G κ L x × Simulated G κ L L') :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Bytes.front c D nm Mac prf expandA 0 (.inl x) u.1).serve (plantedHost c prf expandA pk 0) u.2
/-- The same, with the first start on the draws `new`. -/
def lowerOn (new : OProg G κ (Draws κ)) : (x : Bytes.ByteCall G κ L) → Simulated G κ L L' →
    OProg G κ (Bytes.ByteReply G κ L x × Simulated G κ L L')
  | .inr (.start ρ), u => if u = (([], []), [], fun _ => .init) then (fun w => ((), simulated c (Keygen.Bind.started ρ w))) <$> new
      else lower c D nm Mac prf expandA pk (.inr (.start ρ)) u
  | x, u => lower c D nm Mac prf expandA pk x u
/-- The state on which the front answers. -/
def trim : BindCall G κ L → Kept G κ L L' → Kept G κ L L'
  | .inr (.deliver ..), s => (s.1.mapIdx (forget c (pairAt c k)), update s.2 c none)
  | _, s => s
/-- The reduction for pair `k` over the simulated run that starts on `new`. -/
def plantOn (new : OProg G κ (Draws κ)) (x : BindCall G κ L) (u : Kept G κ L L' × Simulated G κ L L') :
    OProg G κ (BindReply G κ L x × Kept G κ L L' × Simulated G κ L L') :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k) x (trim c k x u.1)).serve
    (lowerOn c D nm Mac prf expandA pk new) u.2
/-- The reduction for one instance, whose real starts are on `new`. -/
def waitingOn (j : ℕ) (spare : Keygen.Run G κ (Both L L')) (new : Instances G κ L L' → OProg G κ (Draws κ)) (x : BindCall G κ L) :
    Waiting G κ L L' → OProg G κ (BindReply G κ L x × Waiting G κ L L')
  | .inl s => match partner c j s x with
    | none => (fun y => (y.1, .inl y.2)) <$> Keygen.Bind.hostOn c D nm Mac prf expandA dg new x s
    | some a => (fun y => (y.1, .inr (Nat.pair j a, y.2))) <$>
      plantOn c D nm Mac prf expandA dg pk (Nat.pair j a) draws x (resume c (pairAt c (Nat.pair j a)) spare s)
  | .inr (k, u) => (fun y => (y.1, .inr (k, y.2))) <$> plantOn c D nm Mac prf expandA dg pk k draws x u
/-- The simulated run that stands for the runs of a byte game. -/
def image' : Wired G κ (Raw L) L' → Simulated G κ L L'
  | [] => (([], []), [], fun _ => .init)
  | W :: _ => simulated c W

variable (w : Draws κ)
/-- The run below, before a party has answered round 2. -/
structure Plain (W : Keygen.Run G κ (Both L L')) : Prop where
  me : ∀ i, (W.party i).me = i
  early : ∀ i, (W.party i).stage ≤ 2
  unkept : ∀ i, (W.party i).kept = none
  idle : W.party c = .init c W.roles (w.1 c)
  coins : W.coins c = w.2.1 c
  key : W.key = w.2.2
  tables : W.tables = (fun _ => none, fun _ _ => none)
  sent : ∀ m i j, W.sent m i j = if i = c ∨ j = i then none else if m ≤ 1 then W.sent m i (third i c) else none
/-- The invariant of the reduction for pair `k`. -/
structure Planted (u : Kept G κ L L' × Simulated G κ L L') : Prop where
  tidy : ∀ r ∈ u.1.1, Tidy r
  owns : Owns c (pairAt c k) w (u.1.1.map (·.note))
  before : u.1.1.length ≤ low c (pairAt c k) → u.2 = image' c []
  kept : low c (pairAt c k) < u.1.1.length → ∀ i ≠ c, ∀ ρ, u.1.2 i = some (plain c i (ahead w ρ i).1)
/-- The pair cannot have met any more. -/
def Lost (u : Kept G κ L L' × Simulated G κ L L') : Prop := Broken c (pairAt c k) w (u.1.1.map (·.note)) ∨
  ∃ a n, (u.1.1.map (·.note))[a]? = some n ∧ n.passed (c + 2) = some (pairAt c k (c + 1)) ∧ a ≠ pairAt c k (c + 2)
/-- The invariant of the reduction for one instance. -/
def Waits (t : Waiting G κ L L') : Prop := ∀ s, t = .inl s → Left c (pairAt c k) w s ∧ Keygen.Bind.Inv c s
/-- The two reductions are in step: no instance of the pair has passed its check, or both are the reduction for the pair. -/
def Level (u : Kept G κ L L' × Simulated G κ L L') (t : Waiting G κ L L') : Prop :=
  (∃ s l, t = .inl s ∧ Near c (pairAt c k) w s (u.1, l) ∧ u.2 = image' c l ∧ (∀ W ∈ l, Plain c w W) ∧
    ∀ i ≠ c, ∀ r, s[pairAt c k i]? = some r → r.note.passed i = none) ∨ t = .inr (k, u) ∧ u.2.1.1 ≠ []
/-- The ask is no delivery in round 2 or later that an instance of the pair takes with a check that passes. -/
def Quiet (s : Instances G κ L L') (x : BindCall G κ L) : Prop := ∀ i bad peer d src xs r,
  x = .inr (.deliver (pairAt c k i) i bad peer d src xs) → s[pairAt c k i]? = some r → i ≠ c → ¬ (r.run.party i).done →
    (r.run.party i).stage ≤ 1 ∨ (r.run.party i).stage = 2 ∧ ¬ Keygen.Bind.Checks c s r i d src
end Nunatak.Whole.Late
