import MoulinUnaided.Proof.EngineWire.Core
import MoulinUnaided.Proof.EngineWire.MidToss
/-! # The two games of the engine's channels, for any ideal form of the tosses

These repeat MoulinUnaided.Proof.EngineWire.Core. The host of the tosses is any host with the properties that the steps read. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.At
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}
/-- A host for the tosses and its late opening, with what they leave as it is. -/
class Tossing (P : Tosses.Plan) where
  host : (x : Tosses.Call P) → Tosses.State P → PMF (x.Ans × Tosses.State P)
  opening : P.S → P.Id → P.κ → P.Fp × P.W → P.V → P.U → Tosses.State P → PMF (P.Rnd × Tosses.State P)
  late : ∀ {z s j k c}, z.vowed (s, j) = some (c, none) → host (.reveal s j k) z = P.μ.bind fun v => P.ν.bind fun u => opening s j k c v u z
  unseeded : ∀ {s}, ¬ P.seeded s → ∀ j k c v u u' z, opening s j k c v u z = opening s j k c v u' z
  hash : ∀ {z x r}, r ∈ (host (.G x) z).support → Tosses.Keeps z r.2
  reading : ∀ {z s k o r}, r ∈ (host (.read s k o) z).support → Tosses.Keeps z r.2 ∧ ∀ v, z.done s = some (k, v) → ∀ v' ∈ r.1, v' = v
  commit : ∀ {z s j r}, r ∈ (host (.commit s j) z).support → r.2.opened = z.opened ∧ r.2.done = z.done ∧
    (∀ x v, z.vowed x = some v → r.2.vowed x = some v) ∧ (∃ o, r.2.vowed (s, j) = some (r.1, o)) ∧
    ∀ x c o, r.2.vowed x = some (c, o) → z.vowed x = some (c, o) ∨ (o = none ↔ x.2 ∈ P.late x.1)
  reveal : ∀ {z s j k r}, (∀ c, z.vowed (s, j) ≠ some (c, none)) → r ∈ (host (.reveal s j k) z).support → r.2 = z
  opened : ∀ {z s j k c v u r}, r ∈ (opening s j k c v u z).support →
    (r.2.vowed (s, j) = some (c, some r.1) ∧ ∀ p ≠ (s, j), r.2.vowed p = z.vowed p) ∧
    (r.2.opened (s, j) = some k ∧ ∀ p ≠ (s, j), r.2.opened p = z.opened p) ∧
    (Tosses.IsLast z s j k c → r.2.done s = some (k, v, if P.seeded s then u else default)) ∧
    ∀ p, (Tosses.IsLast z s j k c → p ≠ s) → r.2.done p = z.done p
variable [X : Tossing Γ.plan]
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
  | .toss x, z => (X.host x z.toss).map fun r => (r.1, { z with toss := r.2 })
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
  (fun r => (r.1, (w, k), { z.2.1 with toss := r.2 }, T)) <$> sample (X.opening (n, e) i d c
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
  | .toss x, z => (X.host x z.toss).map fun r => (r.1, { z with toss := r.2 })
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
      sample (X.opening (s, e) i d c
        (y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)) (planted L S a s.1 u) z)
    | _ => sample (X.host (.reveal (s, e) i d) z)
  | x, z => sample (X.host x z)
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
end MoulinUnaided.EngineWire.At
