import Ml87.Glaze.Game.Witness.EngineSigns
import Ml87.Glaze.Game.Statement.All
import Ml87.Glaze.Game.Proof.Engine.WirePath
-- A copy of `Glaze.Game.Witness.WireSigns` at the constants of ML-DSA-87.
/-! # An honest run on real messages signs -/
noncomputable section
namespace Glaze.Game.OnWire.Witness
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open Finset hiding image
open OnEngine.Witness (task blank)
open MoulinUnaided.EngineWire (Suite)
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) (C : Finset (Party Γ.ρ)) (R : ℕ) (J : Job Γ)

/-- The joined game, where the network wins if it returns a signature that the verifier accepts. -/
@[reducible] def signing : MoulinUnaided.Engine.Rest (setup Γ C R) (Option Sig) :=
  let K := rest C R M
  ⟨K.σ, K.Z, K.Q, K.I, K.W, K.T, K.V, K.R, K.ν, K.init, K.answer, K.takes, K.enter, fun σ g => (decide ·) <$> returns J.M (fun ok _ => ok) σ g⟩
variable {M C R} (Φ : Suite (setup Γ C R))
/-- The network relays the session of the pool on real messages. Then it plays the honest network over ideal coins, whose moves `up` carries
to the joined game. -/
def network (last : Party Γ.ρ)
    (up : (y : Move (scheme₃ Γ)) → Prog (MoulinUnaided.EngineWire.Move (signing M C R J).face Φ) MoulinUnaided.EngineWire.Move.Reply y.Reply) :
    MoulinUnaided.EngineWire.Attacker (signing M C R J).face Φ (Option Sig) := fun x => do
  let t := task J.S J.B
  let _ ← MoulinUnaided.EngineWire.Witness.relay (F := (signing M C R J).face) (Γ := Φ) t (layout t) (max ((Γ.row #J.S).chain - 1) 6 + 7) J.id x
  (J.network₃ last (x.1.1, fun _ => none)).via up
/-- A claim for each key whose sizes name listed rows, the printed rotation, a sound dealer, a listed set and no corrupt party. -/
def Played (claim : ∀ (Γ : Setting) (R : ℕ) (_ : Suite (setup Γ ∅ R)) (_ : Numbers) (_Qr _r : ℕ) (_ : Job Γ), Prop) : Prop :=
  ∀ (Γ : Setting) R (Φ : Suite (setup Γ ∅ R)) (n : Numbers) Qr r (J : Job Γ), Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R = .spec → Γ.Δ.Sound n.R →
    J.Fits n.Qa n.Qs → #J.S ≤ Qr → (Row.request (Γ.row #J.S) (J.B * Γ.ρ.K)).Accepted → Γ.ρ.N ≤ r → claim Γ R Φ n Qr r J
/-- **Glaze signs on real messages** with a positive chance, under any PRF, hash and encoding. -/
def Signs : Prop := Played fun Γ R Φ n Qr r J => ∀ last, let M := model₃ Γ n.Qa n.Qs Qr
  0 < chance (rules r) ((signing (P := glaze Γ) M ∅ R J).after layout) (network (P := glaze Γ) (M := M) J Φ last fun y =>
    (·.getD (blank y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := (signing (P := glaze Γ) M ∅ R J).face) (.inl y)))
/-- **The same with a dealer that reads one key**, in the game of `Statement/All` at exact draws. -/
def SignsAll : Prop := Played fun Γ R Φ n Qr r J => ∀ last d, 0 < d → let M := All.model (.exact Γ.Δ Γ.R) true d n Qr
  let move (y) := call (MoulinUnaided.EngineWire.Move.base (F := (signing M ∅ R J).face) (Γ := Φ) (.inl y))
  0 < chance (rules r) ((signing M ∅ R J).after layout) (network (M := M) J Φ last fun
    | .oracle z => (·.getD (blank (.oracle z))) <$> move (.oracle (.inl z))
    | .step i run x => (·.getD none) <$> move (.step i run x)
    | .corrupt _ => pure none
    | .ideal .. => pure none)

theorem signs : Signs := by
  intro Γ R Φ n Qr r J row sized spec sound fits cap ok hr last M
  obtain ⟨G, sup, y, hy, empty, x, hx, go⟩ := Stored.signs_stored (C := ∅) row sized spec sound fits cap (Nat.pos_of_mul_pos_right ok.1)
    (disjoint_empty_right _) last
  let K := signing (P := glaze Γ) M ∅ R J
  let g : Config (scheme₃ Γ) := ⟨⟨y.1, (∅ : Finset (Party Γ.ρ)).toList.map .corrupt⟩, y.2.1, y.2.2⟩
  obtain ⟨i₀, hi⟩ := OnEngine.Witness.leads (C := ∅) (R := R) sized ((by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row) fits.1 J.B
  refine wire_pos K Φ G (fun z => ?_) row sized hr fits.1 ok hx J.id (y := (_, g)) (OnEngine.Witness.mem_map hy) trivial
    (fun i => J.network₃ last (i.1, fun _ => none)) blank fun o he sums => ?_
  · rcases z with z | (z | z) | z
    exacts [sup (.inl z), sup (.inr (.inl (.inl z))), sup (.inr (.inl (.inr z))), sup (.inr (.inr z))]
  let u k i := coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k
  let z : Ideal Γ := { y.2.2 with coins := update y.2.2.coins J.id (some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) }
  have stored : store (P := glaze Γ) J.id (task (C := ∅) (R := R) J.S J.B) u g = { g with shared := z } := by
    simp only [store, g, empty, hi]; rfl
  obtain ⟨a, ha, win⟩ := go (fun x c => fixed G (K.answer x c)) ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ i₀ u z sums (update_self ..)
  simp only [notMem_empty, if_false] at ha
  exact ⟨(), { g with shared := z }, (PMF.mem_support_pure_iff ..).2 (congrArg ((), ·) (stored.symm.trans (by rw [← he]; rfl))), a,
    Run.fixed_serve .. ▸ ha, (congrArg (· ∈ _) (by simp)).mp (OnEngine.Witness.mem_map win)⟩
theorem signsAll : SignsAll := by
  intro Γ R Φ n Qr r J row sized spec sound fits cap ok hr last d hd M move
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later (R := R) (d := d) row sized spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) last
  have := wire_pos (signing M ∅ R J) Φ g sup row sized hr fits.1 ok hx J.id hy trivial
    (fun i => (J.network₃ last (i.1, fun _ => none)).via AllPath.lift) AllPath.spare fun o he sums =>
      let ⟨r, hr, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) sums
      ⟨(), _, (PMF.mem_support_pure_iff ..).2 (by rw [← he]; rfl), r, hr, (congrArg (· ∈ _) (by simp)).mp (OnEngine.Witness.mem_map win)⟩
  refine Nat.cast_zero.trans_lt (this.trans_eq (congrArg _ (funext fun x => bind_congr fun _ =>
    (via_via ..).trans (congrArg (Prog.via · _) (funext fun y => ?_)))))
  cases y <;> rfl

end Glaze.Game.OnWire.Witness
