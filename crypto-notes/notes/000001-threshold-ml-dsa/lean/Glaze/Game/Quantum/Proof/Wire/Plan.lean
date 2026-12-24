import Glaze.Game.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.Proof.Tosses.Plan
import Glaze.Game.Proof.Engine.Wire
/-! # From real messages to the engine's network, with calls of `G` in superposition: the parts

The steps after the tosses read little of the ideal host. `Tosser` lists it, and the games of the classical proof are set up again over any such host. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Anew
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
open Tosses (Plan Call State IsLast)

/-- An ideal host for tosses, with what the later steps read of it. -/
class Tosser (P : Plan) where
  host : (x : Call P) → State P → PMF (x.Ans × State P)
  opening : P.S → P.Id → P.κ → P.Fp × P.W → P.V → P.U → State P → PMF (P.Rnd × State P)
  late : ∀ {s j k c z}, z.vowed (s, j) = some (c, none) → host (.reveal s j k) z = P.μ.bind fun v => P.ν.bind fun u => opening s j k c v u z
  hash : ∀ {x z r}, r ∈ (host (.G x) z).support → Tosses.Keeps z r.2
  reading : ∀ {s k o z r}, r ∈ (host (.read s k o) z).support → Tosses.Keeps z r.2 ∧ ∀ v, z.done s = some (k, v) → ∀ v' ∈ r.1, v' = v
  commit : ∀ {s j z r}, r ∈ (host (.commit s j) z).support → r.2.opened = z.opened ∧ r.2.done = z.done ∧
    (∀ x v, z.vowed x = some v → r.2.vowed x = some v) ∧ (∃ o, r.2.vowed (s, j) = some (r.1, o)) ∧
    ∀ x c o, r.2.vowed x = some (c, o) → z.vowed x = some (c, o) ∨ (o = none ↔ x.2 ∈ P.late x.1)
  reveal : ∀ {s j k z r}, (∀ c, z.vowed (s, j) ≠ some (c, none)) → r ∈ (host (.reveal s j k) z).support → r.2 = z
  opens : ∀ {s j k c v u z r}, r ∈ (opening s j k c v u z).support →
    r.2.vowed = update z.vowed (s, j) (some (c, some r.1)) ∧ r.2.opened = update z.opened (s, j) (some k) ∧
    r.2.done = if IsLast z s j k c then update z.done s (some (k, v, if P.seeded s then u else default)) else z.done
  unseeded : ∀ {s}, ¬ P.seeded s → ∀ j k c v u u' z, opening s j k c v u z = opening s j k c v u' z
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} [Tosser Γ.plan]

def gadgets : (x : Prim Γ) → Gadgets Γ → PMF (x.Ans × Gadgets Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then .pure ((z.named.read i j y).1, z) else
      (Tags.host false (.make y) z.tags).map fun r => (r.1, { z with tags := r.2 })
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    .pure (if j ∈ G.C then (z.named.read i j y).1 = t else z.tags y = some t, z)
  | .encrypt s i j m, z => if j ∈ G.C then .pure (m + (z.named.read i j (.inr (s, i, j))).2, z) else
      (Seals.ideal (.encrypt (s, i, j) m) z.sealed).map fun r => (r.1, { z with sealed := r.2 })
  | .receive s i sum, z => (Seals.ideal (.receive (((s.1.old.erase i \ G.C).sort (· ≤ ·)).map (s, ·, i))
      (sum - ∑ j ∈ s.1.old.erase i ∩ G.C, (z.named.read i j (.inr (s, j, i))).2)) z.sealed).map fun r => (r.1, { z with sealed := r.2 })
  | .toss x, z => (Tosser.host x z.toss).map fun r => (r.1, { z with toss := r.2 })
  | .key n i j k, z => .pure ((), { z with named := z.named.set n i j k })
variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)
def mid : (x : Op F ⊕ Prim Γ) → (Parties G × K.σ) × Gadgets Γ →
    Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × (Parties G × K.σ) × Gadgets Γ)
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$> (ofCoins (parties ρ s x z.1.1)).serve K.around z.1.2
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> sample (gadgets x z.2)
set_option maxRecDepth 4000 in
/-- A late opening. -/
def late (n : Name G) (e : Echo) (i : Party G) (d : Digest G) (c : Piece × Γ.W) (z : HybSt K Γ) : Prog K.Z K.V (Piece × HybSt K Γ) := do
  let ((y, w), k) ← (ofCoins (Engine.Shared.answer ρ (fun _ => s) (real ρ s) (.coin e d) z.1.1)).serve K.around z.1.2
  let v : Coins G × Coin ← sample Γ.plan.μ; let u : Matrices ← sample Γ.plan.ν
  let a := earlier ((w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))).take ((n.2 i).elim id id)) + 1
  let (u, T) ← sample (if e = .two then plant (a % (L.tries + 1)) (n.1.new.sort (· ≤ ·)) u z.2.2 else .pure (u, z.2.2))
  (fun r => (r.1, (w, k), { z.2.1 with toss := r.2 }, T)) <$> sample (Tosser.opening (P := Γ.plan) (n, e) i d c
    (mix e y v) u z.2.1.toss)
/-- The simulated primitives that make no move in the network. -/
def tables : (x : Prim Γ) → Tables Γ → PMF (x.Ans × Tables Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then .pure ((z.named.read i j y).1, z) else
      (Tags.host false (.make y) z.tags).map fun r => (r.1, { z with tags := r.2 })
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    .pure (if j ∈ G.C then (z.named.read i j y).1 = t else z.tags y = some t, z)
  | .encrypt s i j m, z => if j ∈ G.C then .pure (m + (z.named.read i j (.inr (s, i, j))).2, z) else
      (value (unif _) z.sealed (s, i, j)).map fun r => (r.1, { z with sealed := r.2 })
  | .receive s i sum, z => .pure (sum - ∑ j ∈ s.1.old.erase i,
      if j ∈ G.C then (z.named.read i j (.inr (s, j, i))).2 else (z.sealed (s, j, i)).getD 0, z)
  | .key n i j k, z => .pure ((), { z with named := z.named.set n i j k })
  | .toss x, z => (Tosser.host x z.toss).map fun r => (r.1, { z with toss := r.2 })
def hyb : (x : Op F ⊕ Prim Γ) → HybSt K Γ → Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × HybSt K Γ)
  | .inl (.start j t _), z => sample (cited s L t z.2.2) >>= fun y =>
    (fun r => (r.1.1, (r.1.2, r.2), z.2.1, y.2)) <$> (ofCoins (plain ρ s (.start j t y.1) z.1.1)).serve K.around z.1.2
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$> (ofCoins (plain ρ s x z.1.1)).serve K.around z.1.2
  | .inr (.toss (.reveal (n, e) i d)), z => match z.2.1.toss.vowed ((n, e), i) with
    | some (c, none) => late ρ s L K n e i d c z
    | _ => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables (.toss (.reveal (n, e) i d)) z.2.1)
  | .inr x, z => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables x z.2.1)
/-- The ideal tosses, where a late opening reads the value from the network and plants the matrices. -/
def tossing (S : Crs (naming L G).N) : (x : Tosses.Call Γ.plan) → Tosses.State Γ.plan → Net F (x.Ans × Tosses.State Γ.plan)
  | .reveal (s, e) i d, z => match z.vowed ((s, e), i) with
    | some (c, none) => do
      let y ← move (.coin e d); let l ← move .look
      let v ← sample Γ.plan.μ; let u ← sample Γ.plan.ν
      let a := earlier (l.take ((s.2 i).elim id id)) + 1
      sample (Tosser.opening (P := Γ.plan) (s, e) i d c
        (y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)) (planted L S a s.1 u) z)
    | _ => sample (Tosser.host (.reveal (s, e) i d) z)
  | x, z => sample (Tosser.host x z)
/-- Tags and ciphertexts between honest parties are uniform, and a tag passes if it was made. -/
def simulated (S : Crs (naming L G).N) : (x : Prim Γ) → Tables Γ → Net F (x.Ans × Tables Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then pure ((z.named.read i j y).1, z) else
      (fun r => (r.1, { z with tags := r.2 })) <$> sample (Tags.host false (.make y) z.tags)
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    pure (if j ∈ G.C then (z.named.read i j y).1 = t else z.tags y = some t, z)
  | .encrypt s i j m, z => if j ∈ G.C then pure (m + (z.named.read i j (.inr (s, i, j))).2, z) else
      (fun r => (r.1, { z with sealed := r.2 })) <$> sample (value (unif _) z.sealed (s, i, j))
  | .receive s i sum, z => pure (sum - ∑ j ∈ s.1.old.erase i,
      if j ∈ G.C then (z.named.read i j (.inr (s, j, i))).2 else (z.sealed (s, j, i)).getD 0, z)
  | .key n i j k, z => pure ((), { z with named := z.named.set n i j k })
  | .toss x, z => (fun r => (r.1, { z with toss := r.2 })) <$> tossing L S x z.toss
def compiling (S : Crs (naming L G).N) : (x : Op F ⊕ Prim Γ) → (ℕ → Option ℕ) × Tables Γ →
    Net F (Two (Op.Ans F) (Prim.Ans Γ) x × (ℕ → Option ℕ) × Tables Γ)
  | .inl x, z => (fun r => (r.1, r.2, z.2)) <$> relay x z.1
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> simulated L S x z.2
variable (W : F.I × Crs G → Code F Γ α)
def midGame : Prog K.Z K.V Prop := do
  let s ← constants
  let (i, k) ← K.init
  let (a, z) ← (W (i, s)).serve (mid ρ s K) ((⟨[], [], 0⟩, k), ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  (· = true) <$> K.last a z.1.2
def hybFrom (s : Crs G) (T : Rows G) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (W (y.1, s)).serve (hyb ρ s L K) ((⟨[], [], [], []⟩, y.2), fresh Γ, T) >>= fun r => (· = true) <$> K.last r.1 r.2.1.2
def hybGame : Prog K.Z K.V Prop := draws crs >>= fun s : Crs G => sample (each 128 fun _ => matrix) >>= fun c : Matrices =>
  hybFrom ρ L K W { s with W := fun j => nth c (G.point j - 1) }
    fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none
def compile (x : F.I × Crs (naming L G).N) : Net F α :=
  Prod.fst <$> (W (x.1, (naming L G).str x.2 ⟨.make L.first⟩)).serve (compiling L x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
omit W
/-- The middle step, from a state of the channel code whose matrices are the constants. -/
def Middle : Prop := ∀ (G : Setup) (Γ : Suite G) [Tosser Γ.plan] (α : Type) (ρ : Rules G) (L : Limits) (K : Rest G α) (A : Attacker K.face Γ α) (n : ℕ), G.Ok → ρ.Ok → Blind K →
  (∀ x, (A x).Calls (· matches .begin .. | .reply .. | .pass ..) n) → n ≤ G.R →
  ∀ (seeded : Crs G → ℕ × ℕ → Option Matrices), (∀ (s : Crs G) h a m, seeded s (h, a) = some m → h = L.first ∧ a = 0 ∧
      ∀ j ∈ G.on h, nth m (G.point j - 1) = s.W j) →
    let W (x : K.face.I × Crs G) : Code K.face Γ α := Prod.fst <$> (A x).serve (wire L x.2.W) ⟨fun _ => none, fun _ => {}, fun _ => [], seeded x.2⟩
    (Env.random K.ν).Pr (midGame ρ (K.after ρ.lay) W) ≤ (Env.random K.ν).Pr (hybGame ρ L (K.after ρ.lay) W)
/-- From the second game to the network. -/
def Ideals : Prop := ∀ (G : Setup) (Γ : Suite G) [Tosser Γ.plan] (F : Face G) (α : Type) (ρ : Rules G) (L : Limits) (K : After F α) (W : F.I × Crs G → Code F Γ α), G.Ok → ρ.Ok →
  (Env.random K.ν).Pr (hybGame ρ L K W) ≤ (Engine.Shared.game (naming L G) ρ K).chance (compile L W)
end MoulinUnaided.EngineWire.Anew

namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Channels Classical OnEngine
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided.EngineWire
open OnWire (limits desk)
/-- At fixed tables, the ideal host on a source is such a host. -/
def Fixes : Prop := ∀ (P : Tosses.Plan) (Z : Type) (V : Z → Type) (σ : Source P V) (g : (z : Z) → V z), ∃ I : Anew.Tosser P,
  (∀ x z, I.host x z = fixed g (host σ false x z)) ∧ ∀ s j k c v u z, I.opening s j k c v u z = fixed g (opening σ s j k c v u z)
variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (ρ : Moulin.Engine.Rules G) (K : After F α)
/-- The parties over ideal tags and ciphertexts, with the calls of the tosses sent below. -/
def midway (s : Crs G) : (x : MoulinUnaided.EngineWire.Op F ⊕ Prim Φ) → (Parties G × K.σ) × Gadgets Φ →
    Prog (Tosses.Call Φ.plan ⊕ K.Z) (Two (Tosses.Call.Ans _) K.V) (Two (MoulinUnaided.EngineWire.Op.Ans F) (Prim.Ans Φ) x × (Parties G × K.σ) × Gadgets Φ)
  | .inr (.toss x), z => .ask (.inl x) fun r => .ret (r, z)
  | x, z => onRight (mid ρ s K x z)
/-- The game above the tosses. -/
def tossLayer : Layer (F.I × Crs G) (Heard F Φ) α Unit (Tosses.Call.Ans Φ.plan) Bool where
  σ := Crs G × MoulinUnaided.EngineWire.Desk G × (Parties G × K.σ) × Gadgets Φ
  Z := K.Z
  V := K.V
  ν := K.ν
  first _ := do let s ← constants; let y ← onRight K.init; pure ((y.1, s), s, desk s, (⟨[], [], 0⟩, y.2), .init Φ)
  host x u := (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (wire limits u.1.W x u.2.1).serve (midway Φ ρ K u.1) u.2.2
  last a u := onRight (K.last a u.2.2.1.2)
/-- The steps for the PRF, the hash and the tags. -/
def RealSide : Prop := ∀ (G : Setup) (F : Face G) (Φ : Suite G) (α : Type) ρ (K : After F α) (A : MoulinUnaided.EngineWire.Attacker F Φ α) (m : ℕ),
  (∀ x, (A x).Calls (· matches .begin .. | .reply .. | .pass ..) m) → let D := OnWire.openGame ρ K A
  OnWire.chance ρ K A ≤ (realGame Φ.plan).chance ((tossLayer Φ ρ K).run A) +
    (prfMany (.random K.ν) Φ.F (toPrf K D) + collision (.random K.ν) (fun y => pure (Φ.hash y)) (toHash K D) + 256 * m / Fintype.card Φ.Tag)
/-- Gains and counts pass to the tosses. -/
def PassesDown : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r (A : OnWire.Attacker M Φ) (v : Gains) m,
  v.Bounds isHashed A → Mailed A m → let D := (tossLayer Φ (rules r) ((rest C R M).after layout)).run A
  (v.under (max · 1) 0).Bounds isG D ∧ Sends isG D (4 * m)
/-- A bound at each fixed table lifts to the two games with private oracles. -/
def IdealSide : Prop := ∀ (G : Setup) (F : Face G) (Φ : Suite G) (α : Type) ρ (K : After F α) (A : MoulinUnaided.EngineWire.Attacker F Φ α),
  (∀ _ : Anew.Tosser Φ.plan, (Env.random K.ν).Pr (Anew.midGame ρ K (OnWire.wired A)) ≤
    (MoulinUnaided.Engine.Shared.game (naming limits G) ρ K).chance (Anew.compile limits (OnWire.wired A))) →
  (idealGame Φ.plan).chance ((tossLayer Φ ρ K).run A) ≤ (MoulinUnaided.Engine.Shared.game (naming limits G) ρ K).chance ((byPoints Φ).run A)
end Glaze.Game.Quantum.Tossing
