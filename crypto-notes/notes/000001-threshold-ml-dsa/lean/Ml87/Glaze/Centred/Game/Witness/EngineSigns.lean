import Ml87.Glaze.Centred.Game.Statement.HonestWhole
import Ml87.Glaze.Centred.Game.Proof.Engine.SignsPath
import Ml87.Glaze.Centred.Game.Proof.Engine.SignsGlaze
-- A copy of `Glaze.Centred.Game.Witness.EngineSigns` at the constants of ML-DSA-87.
/-! # An honest run on the engine signs -/
noncomputable section
namespace Glaze.Game.OnEngine.Witness
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open MoulinUnaided.Engine.Witness (relays)
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (R Qa Qs Qr : ℕ) (J : Job Γ)

/-- The joined game of `Statement/Engine`, where the network wins if it returns a signature that the verifier accepts. -/
@[reducible] def signing : MoulinUnaided.Engine.Rest (setup Γ C R) (Option Sig) :=
  let K := rest (P := glaze Γ) C R (model₃ Γ Qa Qs Qr)
  ⟨K.σ, K.Z, K.Q, K.I, K.W, K.T, K.V, K.R, K.ν, K.init, K.answer, K.takes, K.enter, fun σ g => (decide ·) <$> returns J.M (fun ok _ => ok) σ g⟩
/-- A reply for the case, which does not come, that the engine's network refuses a move of the later game. -/
def blank : (y : Move (scheme₃ Γ)) → y.Reply
  | .oracle z => ((glaze Γ).ν z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none
/-- The network relays the session of the pool on the engine, and then plays the honest network over ideal coins, whose call that makes the
coins is refused. -/
def network (last : Party Γ.ρ) (x : (signing C R Qa Qs Qr J).I × Moulin.Engine.Crs (setup Γ C R)) :
    Prog (Moulin.Engine.Move (signing C R Qa Qs Qr J).face) Moulin.Engine.Move.Reply (Option Sig) := do
  let t := poolTask J.S J.B
  let _ ← ofCoins (relays (F := (signing C R Qa Qs Qr J).face) t (layout t) (max ((Γ.row J.B.row).chain - 1) 6 + 7) J.id)
  (J.network₃ last x.1).via fun y => (·.getD (blank y)) <$> call (Moulin.Engine.Move.base (F := (signing C R Qa Qs Qr J).face) (.inl y))
/-- **An honest run on the engine signs** with a positive chance, for a set with no corrupt member and an order with no file. -/
def Signs : Prop := ∀ (Γ : Setting) C R Qa Qs Qr r (J : Job Γ) last rate, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R = .spec → Γ.Δ.Sound rate →
  J.Fits Qa Qs → J.B.row < 256 → J.B.file = [] → #J.S ≤ Qr → (Row.request (Γ.row J.B.row) J.B.size).Accepted → 0 < R → Γ.ρ.N ≤ r → #C < Γ.ρ.T → Disjoint J.S C →
  0 < (((signing C R Qa Qs Qr J).after layout).real (rules r)).chance (network C R Qa Qs Qr J last)

theorem signs : Signs := by
  intro Γ C R Qa Qs Qr r J last rate row sized spec sound fits hB bare cap ok h0 hr hC hd
  obtain ⟨G, sup, y, hy, empty, x, hx, go⟩ := Stored.signs_stored row sized spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) hd last
  let K := signing C R Qa Qs Qr J
  obtain ⟨s, hs, o, l, w, he, sums, path⟩ := pool_at (r := r) K G row sized h0 hr hC hd hB fits.1 ok hx
  obtain ⟨i₀, hi⟩ := leads (R := R) sized hC fits.1
  let u k i := coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k
  let g : Config (scheme₃ Γ) := ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩
  let z : Ideal Γ := { y.2.2 with coins := update y.2.2.coins J.id (some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) }
  have stored : store (P := glaze Γ) J.id (poolTask (C := C) (R := R) J.S J.B) u g = { g with shared := z } := by
    simp only [store, g, empty, hi, order_bare sized hB bare ok]; rfl
  obtain ⟨a, ha, win⟩ := go (fun x c => fixed G (K.answer x c)) ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ i₀ u z sums (update_self ..)
  refine chance_pos K (rules r) s G _ (fun z => ?_) hs (y := ((y.1, fun i => if i ∈ C then some (y.2.1 i) else none), g)) (mem_map hy)
    (r := (a.1, w, a.2, l)) ?_ ((congrArg (· ∈ _) (by simp)).mp (mem_map win))
  · rcases z with z | (z | z) | z
    exacts [sup (.inl z), sup (.inr (.inl (.inl z))), sup (.inr (.inl (.inr z))), sup (.inr (.inr z))]
  rw [network, serve_seq]
  refine mem_then _ (path J.id g () { g with shared := z } trivial ((PMF.mem_support_pure_iff ..).2 (congrArg ((), ·) (stored.symm.trans ?_)))) ?_
  · rw [← he]; rfl
  erw [serve_base]
  exact mem_map (Run.fixed_serve .. ▸ ha)

end Glaze.Game.OnEngine.Witness
