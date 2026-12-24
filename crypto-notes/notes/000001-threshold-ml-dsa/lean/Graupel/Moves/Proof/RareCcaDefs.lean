import Graupel.Moves.Proof.RareSane
/-! # The reduction to one capsule, at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (s : Seat L) (n : ℕ) (dk : kem.DK) (y : kem.CT × Key)

/-- The calls at which the reduction stops, and the test for a second capsule that equals the problem's. -/
def Stops (v : Vault L kem) : Door L kem → Prop
  | .fall d _ => d = s ∨ .wrapped y.1 y.2 d s true ∈ v.log
  | .key d _ (.link r _ k _ c) => d = s ∧ c = y.1 ∧ ¬ n < v.toward s ∧ ((v.ring d).sent r k).isSome
  | .key _ _ (.send _ me fresh k tid _) => ∃ h κ b, .used h κ (.capsule me fresh k tid) b ∈ v.log
  | _ => False
def equal (c : kem.CT) : Event L kem.CT → Bool | .wrapped c' _ _ _ true => c' = c | _ => false
def Twice (v : Vault L kem) : Prop := 2 ≤ v.log.countP (equal y.1)
/-- Capsules with the problem's capsule y in its place, where dk is the problem's secret key. -/
def swapped : Caps L kem := ⟨fun v d ek u => if d = s ∧ v.toward s = n then y else kem.encaps ek u,
  fun v d c => if d = s then (if c = y.1 then y.2 else kem.decaps dk c) else kem.decaps (v.ring d).dk c⟩
/-- The host of the reduction with its oracle, and its step at fixed tables. -/
def probe : Host L kem (Bool × Vault L kem) := fun x t =>
  if t.1 ∨ Stops s n y t.2 x then (fun r => (r.1, true, t.2)) <$> stores F (tabled call) x t.2
  else (fun r => if Twice y r.2 then (r.1, true, t.2) else (r.1, false, r.2)) <$> stores F (swapped s n dk y).means x t.2
def probed (g : Table L kem) : Fn L kem (Bool × Vault L kem) := fun x t =>
  if t.1 ∨ Stops s n y t.2 x then ((turn F g .own x t.2).1, true, t.2)
  else let r := turn F g (swapped s n dk y) x t.2; if Twice y r.2 then (r.1, true, t.2) else (r.1, false, r.2)
theorem ev_probe (g) : ev g (probe F s n dk y) = probed F s n dk y g := by
  funext x t
  simp only [ev, probe, probed]
  split <;> simp only [eval_map, ← own_means, eval_stores]
theorem noDraw_probe (x t) : NoDraw (probe F s n dk y x t) := by
  unfold probe; split
  exacts [noDraw_map _ (noDraw_stores F .own ..), noDraw_map _ (noDraw_stores ..)]
/-- The reduction accepts. -/
def Accepts (v : Vault L kem) : Prop := n < v.toward s ∧ ∃ x, .asked y.2 x ∈ v.log ∧ sentIn x = some y.1
/-- The stores with the secret keys D. -/
def rekey (D : Seat L → kem.DK) (v : Vault L kem) : Vault L kem :=
  { v with ring := fun a => { v.ring a with dk := D a }, start := fun a => { v.start a with dk := D a } }
/-- The secret keys of κ, with d in the place of s. -/
def junk (κ : Pairs L kem) (d : kem.DK) (a : Seat L) : kem.DK := if a = s then d else (κ a.1 a.2).2
/-- The chance that the reduction accepts, with the capsule's own key or a uniform one. -/
def wins (B : Caller L kem) (b : Bool) : ℝ≥0∞ :=
  mean (pairsLaw L kem) fun κ => mean kem.keygen fun d => mean (unif (Early L → Key)) fun f => mean (unif Key) fun u' => mean (unif Key) fun u =>
    let y := ((kem.encaps (publics κ s) u).1, if b then (kem.encaps (publics κ s) u).2 else u')
    run Spot.law (probe F s n (κ s.1 s.2).2 y) (B (publics κ)) (false, rekey (junk s κ d.2) (start κ f)) fun t => ind (Accepts s n y t.2)
end Graupel.Reshare.Moves.Rare.Cca
