import MoulinHelped.Proof.Packed.Plan
import MoulinHelped.Proof.PostPut
import MoulinHelped.Proof.PostSpec
open Moulin MoulinMajority MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open scoped ENNReal
variable {G : Setup} {α : Type}

structure Scene (G : Setup) where (d : Transcript G) (P : Plan) (own : Party G → Private G × (ℕ → Pair)) (h : Party G) (κ : PrepResult G)
def Task.honest (t : Task G) : Finset (Party G) := (t.parties ∪ t.receivers) \ G.corrupt
def Task.enters (t : Task G) : Finset (Party G) := (t.holders ∪ t.receivers) \ G.corrupt
theorem Task.enters_subset (t : Task G) : t.enters ⊆ t.honest :=
  sdiff_subset_sdiff (union_subset_union t.holders_subset subset_rfl) subset_rfl
theorem Task.enters_plain {t : Task G} (h : t.slots = 0) : t.enters = t.honest := by rw [Task.enters, Task.holders_plain h]; rfl
def carried (t : Task G) (κ : PrepResult G) (j : Party G) (o : PartyState G) (v : OutputShares) : OutputShares :=
  κ.out j o + Pi.single .pad (padOver j (t.padSet j) o.streams .online) + v
namespace Scene
variable (X : Scene G) (ω : Draw G)
def crew : SessionView G := ⟨X.d.task, X.P, X.own⟩
def holds (j : Party G) : PartyState G := if j ∈ X.d.task.honest then
  { X.crew.holds ω.1 j with dither := if j ∈ X.d.task.rounders ∧ X.d.task.attempts ≠ 0 then ω.dith j else (X.own j).2 } else ⟨0, 0, 0⟩
def points (b : Bool) (j : Party G) : Vals := X.P.points X.d.task j (X.holds ω j) b
def dealt (b : Bool) : Vals := MoulinMajority.through G.point (X.d.task.core b) (X.points ω b) 0
def pointsK (b : Bool) (j : Party G) : Vals := Packed.points X.d.task j (X.holds ω j) b
def Sound : Prop := (X.d.task.slots = 0 → X.d.task.receivers = ∅ →
  (∀ b, ∃ c, ∀ j ∈ X.d.task.dealtTo b, j ∉ G.corrupt → X.points ω b j = curve X.d.task.f c (G.point j)) ∧
    ∀ y ∈ X.P.trace X.d, Met (fun b n => (X.dealt ω b n).1) y.2.1) ∧ (X.d.task.slots ≠ 0 → Packed.Sound X.d (X.pointsK ω))
def Doomed : Prop := ¬ X.crew.Keyed X.d.task.parties X.d.task.receivers
def merge (x : Fresh) : Dealt := fun b n => if X.P.Free X.d b n then nth (x b) n else (X.dealt ω b n).1
def totals (x : Output) : Vals := let t := X.d.task; let v (j : Party G) := X.κ.out j (X.holds ω j)
  if x = .keyMask ∧ t.receivers ≠ ∅ then secretOf t.receivers (t.degree true) v x else secretOf t.holders t.f v x
def others (c : ℕ) : Pair := ∑ i ∈ X.d.task.leastHonest.erase X.h, (X.holds ω i).dither c
def mq (τ : ℕ) (x : ℕ → Fp) (δ : Pair) (k : ℕ) : Fq :=
  let t := X.d.task; let tot := X.totals ω (.nonce τ); let o := X.holds ω X.h; let c := candidateOf t (X.d.reply 3) τ
  (tot k).2 - (flat (X.P.roundedShare t X.h o c) k : ℤ) +
    (flat (rounded t (fun g => x g - ((tot g).1 - X.P.additiveShare t X.h o (2816 * c + g))) (δ - X.others ω c)) k : ℤ)
def handAim (u : Fin 5976 → Twin) : OutputShares := fun
  | .keyMask => if X.Doomed then X.totals ω .keyMask else cut (5976, 2736) (nth u) | _ => 0
def runAim (out : Outputs Affine) (x : Fresh) (u : Spare) (δ : Fin 32 → Pair) : OutputShares := fun z k =>
  (out.shared z k (X.merge ω x), match z with
    | .nonce τ => if (out.revealed τ).isSome then X.mq ω τ (out.shared z · (X.merge ω x)) (nth δ τ) k else 0
    | z => X.d.task.spare u z k)
def values : Dealt := Packed.values X.d.task (X.pointsK ω)
def mergeK (x : Fresh) : Dealt := Packed.merge X.d (X.values ω) x
def MetK (x : Fresh) : Prop := Packed.Met X.d.task (X.mergeK ω x) (checked X.d.task X.d.reply) (spent X.d.task X.d.reply)
def packAim (x : Fresh) (u : Spare) (δ : Fin 32 → Pair) : OutputShares := let out := outs X.d.task X.d.reply; fun z k =>
  (out.shared z k (X.mergeK ω x), match z with
    | .nonce τ => if (out.revealed τ).isSome then X.mq ω τ (out.shared z · (X.mergeK ω x)) (nth δ τ) k else 0
    | z => X.d.task.spare u z k)
def redrawK : PMF OutputShares := do
  let x ← Common.given (unif Fresh) (X.MetK ω); let u ← unif Spare; let δ ← each 32 fun _ => X.d.task.summed
  pure (X.packAim ω x u δ)
def redraw : PMF OutputShares :=
  if X.d.task.slots ≠ 0 then X.redrawK ω else if X.d.task.receivers ≠ ∅ then (unif (Fin 5976 → Twin)).map (X.handAim ω) else
  match X.P.trace X.d with
  | some (out, seen, _) => do
    let x ← Common.given (unif Fresh) fun x => Met (X.merge ω x) seen
    let u ← unif Spare; let δ ← each 32 fun _ => X.d.task.summed
    pure (X.runAim ω out x u δ)
  | none => pure 0
def pads (j : Party G) : Finset (Party G) := {i ∈ X.d.task.padSet j \ G.corrupt | j ∈ X.d.task.receivers → i = j ∨ (X.own j).1.named i = none}
def added (aim : OutputShares) (π : Table G) (j : Party G) : OutputShares :=
  shiftTo X.d.task (X.totals ω) aim j + Pi.single .pad (padOver j (X.pads j) (fun i => (π j i, π i j)) .online)
def anew : PMF (Party G → OutputShares) := do pure (X.added ω (← X.redraw ω) (← unif (Table G)))
def takes (v : Party G → OutputShares) (j : Party G) : OutputShares := carried X.d.task X.κ j (X.holds ω j) (v j)
def Same (ω ω' : Draw G) : Prop := ∀ j ∈ X.d.task.honest, ∀ s ∈ (X.P.party X.d.task j).sent X.d.gots,
  s.body (X.holds ω j) = s.body (X.holds ω' j)
structure Ended : Prop where
  ok : X.d.task.Ok
  fits : X.P.Fits X.d.task
  leads : X.d.task.IsLeader X.h
  keyed : X.crew.Keyed X.d.task.parties X.d.task.parties
  ends : ∀ j ∈ X.d.task.honest, (X.P.party X.d.task j).Ends X.d.gots X.κ
structure Packed : Prop where
  ok : Ok X.d.task
  leads : X.d.task.IsLeader X.h
  keyed : X.crew.Keyed X.d.task.parties X.d.task.parties
  goes : Goes X.d.task X.d.reply 17
  out : X.κ = ended X.d.task X.d.reply
  sent : ∀ j, (X.P.party X.d.task j).sent X.d.gots = (List.range' 1 18).map (sentAt X.d.task X.d.reply j)
end Scene

structure Course where
  (out : Outputs Affine) (seen : List OpenedRelation) (flights : List (List (List (Affine × Affine) × Affine)))
  (r₀ : Kp × Kq) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
def Plan.top (P : Plan) (b : Bool) : ℕ := if b then P.kept else P.signs + P.masks
def Course.term (y : Course) (P : Plan) (m : ℕ) (v : Dealt) (k : ℕ) : Fp :=
  if m = y.flights.length + 4 then (if k < 16 * P.k1 - 16 then flatten (P.field2 v y.seen y.r₀.1) k else 0)
  else if m = y.flights.length + 6 then (if k < 16 * P.k2 then flatten (P.field4 v y.seen y.r₀.1 y.τ₂ y.r₁) k else 0)
  else (y.flights.getD (m - 3) [])[k]?.elim 0 (onPoints (read v))
def Plan.vals (P : Plan) (t : Task G) (j : Party G) (o : PartyState G) : Dealt := fun b n => (P.points t j o b n).1
structure Course.Agree (y : Course) (P : Plan) (d : Transcript G) (j : Party G) (o o' : PartyState G) : Prop where
  entry : ∀ b, P.entry d.task j o b = P.entry d.task j o' b
  sums : ∀ m < 32, o.padded d.task j m (2 ^ 21) (y.term P m (P.vals d.task j o)) = o'.padded d.task j m (2 ^ 21) (y.term P m (P.vals d.task j o'))
  field : P.roundingMessage d.task j o = P.roundingMessage d.task j o'
  audit : d.task.attempts ≠ 0 → P.audit d.task j o (d.reply 3) = P.audit d.task j o' (d.reply 3)
  coins : (∀ n < 3, P.coin (P.vals d.task j o) n = P.coin (P.vals d.task j o') n) ∧
    (wide (P.points d.task j o false)).2 = (wide (P.points d.task j o' false)).2
  kept : fitSum (P.kept, P.keptModQ) y.r₀ (P.points d.task j o true) = fitSum (P.kept, P.keptModQ) y.r₀ (P.points d.task j o' true)
  ends : j ∈ d.task.dealers → P.ends (P.vals d.task j o) y.seen y.r₀.1 y.τ₂ y.r₁ y.τ₄ y.r₂ = P.ends (P.vals d.task j o') y.seen y.r₀.1 y.τ₂ y.r₁ y.τ₄ y.r₂ ∧
    fitSum ((P.count d.task false).1 - 8, 0) y.r₀ (P.points d.task j o false) = fitSum ((P.count d.task false).1 - 8, 0) y.r₀ (P.points d.task j o' false)
structure Scene.Ran (X : Scene G) (y : Course) : Prop where
  trace : ∃ γ, X.P.trace X.d = some (y.out, y.seen, γ)
  told : X.κ.revealed = y.out.revealed
  out : ∀ j o x k, X.κ.out j o x k = (y.out.shared x k (X.P.vals X.d.task j o), match x with
    | .tieMask => if X.d.task.attempts = 0 ∧ k < 1301 then (X.P.points X.d.task j o true k).2 else 0
    | .macKeys => let n := if X.d.task.attempts = 0 then (1301, 1328) else (5632 * X.d.task.attempts, X.d.task.macCount.2)
      if k < n.2 then (X.P.points X.d.task j o true (n.1 + k)).2 else 0
    | .tagTest => if X.d.task.attempts = 0 ∧ k < 112 then (X.P.points X.d.task j o true (2629 + k)).2 else 0
    | .nonce τ => if (y.out.revealed τ).isSome ∧ k < 2816 then (X.P.points X.d.task j o true (2816 * candidateOf X.d.task (X.d.reply 3) τ + k)).2 else 0
    | _ => 0)
  audited : #(X.d.reply 3).audited = X.d.task.attempts ∧ (X.d.reply 3).audited ⊆ range (2 * X.d.task.attempts)
  far : ∀ e ∈ Icc 1 X.P.k2, y.r₂ ≠ (e : Kp)
  flights : y.flights.length ≤ 21 ∧ ∀ l ∈ y.flights, ∀ c ∈ l, ∃ v, (c, v) ∈ y.seen
  below : ∀ c ∈ y.seen, Below X.P.top c.1.2 ∧ ∀ z ∈ c.1.1, Below X.P.top z.1 ∧ Below X.P.top z.2
  products : products y.seen ≤ X.P.products
  kept : ∀ x k, Below (if · then X.P.kept else 0) (y.out.shared x k)
  nx : ∀ τ, (y.out.revealed τ).isSome → τ < X.d.task.attempts ∧ ∀ g < 2816, ∃ c, ∀ v : Dealt,
    y.out.shared (.nonce τ) g v = v true (2816 * candidateOf X.d.task (X.d.reply 3) τ + g) + c
  agree : ∀ j ∈ X.d.task.honest, ∀ o o', y.Agree X.P X.d j o o' → ∀ s ∈ (X.P.party X.d.task j).sent X.d.gots, s.body o = s.body o'

def Shapes : Prop := ∀ (G : Setup) (X : Scene G), G.Ok → X.Ended → X.d.task.receivers = ∅ → ∃ y, X.Ran y
def Scene.Swaps (X : Scene G) : Prop := ∀ (K : Draw G → Prop) (Φ : (Party G → OutputShares) → ℝ≥0∞),
  (∀ ω ω', K ω → X.Same ω ω' → K ω') → (∀ e e', (∀ j ∈ X.d.task.enters, Kin X.d.task j (e j) (e' j)) → Φ e = Φ e') →
  ∑' ω, drawLaw ω * (if K ω ∧ X.Sound ω then Φ (X.takes ω 0) else 0) ≤
    ∑' ω, drawLaw ω * if K ω ∧ X.Sound ω then avg (X.anew ω) (fun v => Φ (X.takes ω v)) else 0
def SwapsRun : Prop := ∀ (G : Setup) (X : Scene G) y, G.Ok → X.Ended → X.d.task.receivers = ∅ → X.Ran y → X.Swaps
def SwapsHand : Prop := ∀ (G : Setup) (X : Scene G), G.Ok → X.Ended → X.d.task.receivers ≠ ∅ → X.Swaps
def SwapsPack : Prop := ∀ (G : Setup) (X : Scene G), X.Packed → X.Swaps

variable (ρ : Task G → Plan) {U : Above G}
def World.add (w : World G) (I : SessionId G) (v : Party G → OutputShares) : World G := { w with committed := w.committed ++ [(I, v)] }
abbrev firstOf (U : Above G) (n : ℕ) : First U := (mode' ρ U true (·.redraw ρ) n).firstCommit
def Bridges : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (w : World G) k c r p, G.Ok → Fitting ρ → AtPass k (.reply c r p) w →
  (∃ ω, w.Explains ρ k ω) → ∃ (w₁ : World G) (a : PrepRun G) (I : SessionId G) (X : Scene G) (no of : ℕ),
    a ∈ w₁.runs ∧ w₁.index a.transcript = some k ∧ a.result = some X.κ ∧ a.transcript = X.d ∧ X.d.sid = some I ∧ w₁.committed.lookup I = none ∧
    a.party ∈ X.d.task.enters ∧ (X.Ended ∨ X.Packed) ∧ (∀ ω ω', w.Explains ρ k ω → X.Same ω ω' → w.Explains ρ k ω') ∧
    ∀ ω, w.Explains ρ k ω → (∀ v, (w₁.add I v).Explains ρ k ω) ∧ (w₁.put k ω).holds X.d = X.holds ω ∧
      ∀ (U : Above G) (s : U.σ) (n : ℕ), step ρ ((withFirst ρ (firstOf ρ U n)).given k ω) (.reply c r p) (w.put k ω, s) =
        (if X.Sound ω then (if k < n then X.anew ω else pure 0).map (·, s) else pure (0, U.lose s)).bind fun y =>
          (U.enter ⟨a.party, X.d.afterCommit, no, of, X.κ.revealed, X.takes ω y.1 a.party⟩ y.2).map fun z => (z.1, (w₁.put k ω).add I y.1, z.2)
def Afters : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (pay : Pay U α) k,
  G.Ok → Fitting ρ → U.Ok pay →
  (∀ (w : World G) s A ω, w.Sane ρ → w.Dead k →
    valOn ρ k pay (firstOf ρ U k) ω A (w, s) = valOn ρ k pay (firstOf ρ U (k + 1)) ω A (w, s)) ∧
  (∀ (w : World G) s A ω n, U.Lost s → valOn ρ k pay (firstOf ρ U n) ω A (w, s) = 0) ∧
  ∀ (w : World G) s A ω ω' a κ I v v' n n', a ∈ w.runs → w.index a.transcript = some k → a.result = some κ → a.transcript.sid = some I →
    w.committed.lookup I = none → (w.add I v).Explains ρ k ω → n ∈ ({k, k + 1} : Set ℕ) → n' ∈ ({k, k + 1} : Set ℕ) →
    (∀ j ∈ a.transcript.task.enters, Kin a.transcript.task j (carried a.transcript.task κ j ((w.put k ω).holds a.transcript j) (v j))
      (carried a.transcript.task κ j ((w.put k ω').holds a.transcript j) (v' j))) →
    valOn ρ k pay (firstOf ρ U n) ω A ((w.put k ω).add I v, s) = valOn ρ k pay (firstOf ρ U n') ω' A ((w.put k ω').add I v', s)
end MoulinHelped
