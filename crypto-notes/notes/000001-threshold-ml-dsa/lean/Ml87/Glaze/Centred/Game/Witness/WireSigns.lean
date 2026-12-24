import Ml87.Glaze.Centred.Game.Proof.Engine.WirePath
import Ml87.Glaze.Centred.Game.Proof.Engine.AllPath
-- A copy of `Glaze.Centred.Game.Witness.WireSigns` at the constants of ML-DSA-87.
/-! # An honest run on real messages signs -/
noncomputable section
namespace Glaze.Game.OnWire.Witness
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open Finset hiding image
open OnEngine.Witness (poolTask blank)
open MoulinUnaided.EngineWire (Suite)
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} (J : Job Γ) (Φ : Suite (setup Γ C R))

/-- The network relays the session of the pool on real messages. Then it plays the honest network over ideal coins, whose moves `up` carries
to the joined game. -/
def network (last : Party Γ.ρ)
    (up : (y : Move (scheme₃ Γ)) → Prog (MoulinUnaided.EngineWire.Move (wiredSigning C R M J).face Φ) MoulinUnaided.EngineWire.Move.Reply y.Reply) :
    MoulinUnaided.EngineWire.Attacker (wiredSigning C R M J).face Φ (Option Sig) := fun x => do
  let t := poolTask J.S J.B
  let _ ← MoulinUnaided.EngineWire.Witness.relay (F := (wiredSigning C R M J).face) (Γ := Φ) t (layout t) (max ((Γ.row J.B.row).chain - 1) 6 + 7) J.id x
  (J.network₃ last (x.1.1, fun _ => none)).via up
/-- A claim for each key whose numbers name rows, the printed rotation, a sound dealer, a listed set, an order with no file and no corrupt party. -/
def Played (claim : ∀ (Γ : Setting) (R : ℕ) (_ : Suite (setup Γ ∅ R)) (_ : Numbers) (_Qr _r : ℕ) (_ : Job Γ), Prop) : Prop :=
  ∀ (Γ : Setting) R (Φ : Suite (setup Γ ∅ R)) (n : Numbers) Qr r (J : Job Γ), Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R = .spec → Γ.Δ.Sound n.R →
    J.Fits n.Qa n.Qs → J.B.row < 256 → J.B.file = [] → #J.S ≤ Qr → (Row.request (Γ.row J.B.row) J.B.size).Accepted → Γ.ρ.N ≤ r → claim Γ R Φ n Qr r J
/-- **Glaze signs on real messages** with a positive chance, under any PRF, hash and encoding. -/
def Signs : Prop := Played fun Γ R Φ n Qr r J => ∀ last, let M := model₃ Γ n.Qa n.Qs Qr
  0 < chance (rules r) ((wiredSigning (P := glaze Γ) ∅ R M J).after layout) (network (P := glaze Γ) (M := M) J Φ last fun y =>
    (·.getD (blank y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := (wiredSigning (P := glaze Γ) ∅ R M J).face) (.inl y)))
/-- **The same with a dealer that reads one key**, in the game of `Statement/All` at exact draws. -/
def SignsAll : Prop := Played fun Γ R Φ n Qr r J => ∀ last d, 0 < d → let M := All.model (.exact Γ.Δ Γ.R) true d n Qr
  let move (y) := call (MoulinUnaided.EngineWire.Move.base (F := (wiredSigning ∅ R M J).face) (Γ := Φ) (.inl y))
  0 < chance (rules r) ((wiredSigning ∅ R M J).after layout) (network (M := M) J Φ last fun
    | .oracle z => (·.getD (blank (.oracle z))) <$> move (.oracle (.inl z))
    | .step i run x => (·.getD none) <$> move (.step i run x)
    | .corrupt _ => pure none
    | .ideal .. => pure none)

set_option maxRecDepth 2000 in
theorem signs : Signs := by
  intro Γ R Φ n Qr r J row sized spec sound fits hB bare cap ok hr last M
  obtain ⟨G, sup, y, hy, empty, x, hx, go⟩ := Stored.signs_stored (C := ∅) row sized spec sound fits cap (Nat.pos_of_mul_pos_right ok.1)
    (disjoint_empty_right _) last
  let K := wiredSigning (P := glaze Γ) ∅ R M J
  let g : Config (scheme₃ Γ) := ⟨⟨y.1, (∅ : Finset (Party Γ.ρ)).toList.map .corrupt⟩, y.2.1, y.2.2⟩
  obtain ⟨i₀, hi⟩ := OnEngine.Witness.leads (C := ∅) (R := R) sized ((by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row) fits.1
  refine wire_pos K Φ G (fun z => ?_) row sized hr hB fits.1 ok hx J.id (y := (_, g)) (OnEngine.Witness.mem_map hy) blank (fun _ => pure ())
    ((PMF.mem_support_pure_iff ..).2 rfl) trivial (J.network₃ last (y.1, fun _ => none))
    (fun x _ => MoulinUnaided.EngineWire.Witness.relay _ _ _ J.id x >>= fun _ => (J.network₃ last (x.1.1, fun _ => none)).via _) (fun _ => rfl) fun o he sums => ?_
  · rcases z with z | (z | z) | z
    exacts [sup (.inl z), sup (.inr (.inl (.inl z))), sup (.inr (.inl (.inr z))), sup (.inr (.inr z))]
  let u k i := coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k
  let z : Ideal Γ := { y.2.2 with coins := update y.2.2.coins J.id (some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) }
  have stored : store (P := glaze Γ) J.id (poolTask (C := ∅) (R := R) J.S J.B) u g = { g with shared := z } := by
    simp only [store, g, empty, hi, OnEngine.Witness.order_bare sized hB bare ok]; rfl
  obtain ⟨a, ha, win⟩ := go (fun x c => fixed G (K.answer x c)) ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ i₀ u z sums (update_self ..)
  simp only [notMem_empty, if_false] at ha
  exact ⟨(), { g with shared := z }, (PMF.mem_support_pure_iff ..).2 (congrArg ((), ·) (stored.symm.trans (by rw [← he]; rfl))), a,
    Run.fixed_serve .. ▸ ha, (congrArg (· ∈ _) (by simp)).mp (OnEngine.Witness.mem_map win)⟩
theorem signsAll : SignsAll := by
  intro Γ R Φ n Qr r J row sized spec sound fits hB bare cap ok hr last d hd M move
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later (R := R) (d := d) row sized spec sound fits hB bare cap ok last
  have := wire_pos (wiredSigning ∅ R M J) Φ g sup row sized hr hB fits.1 ok hx J.id hy AllPath.spare (fun _ => pure ())
    ((PMF.mem_support_pure_iff ..).2 rfl) trivial ((J.network₃ last (y.1.1, fun _ => none)).via AllPath.lift)
    (fun x _ => MoulinUnaided.EngineWire.Witness.relay _ _ _ J.id x >>= fun _ => ((J.network₃ last (x.1.1, fun _ => none)).via AllPath.lift).via _)
    (fun _ => rfl) fun o he sums =>
      let ⟨r, hr, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) sums
      ⟨(), _, (PMF.mem_support_pure_iff ..).2 (by rw [← he]; rfl), r, hr, (congrArg (· ∈ _) (by simp)).mp (OnEngine.Witness.mem_map win)⟩
  refine Nat.cast_zero.trans_lt (this.trans_eq (congrArg _ (funext fun x => bind_congr fun _ =>
    (via_via ..).trans (congrArg (Prog.via · _) (funext fun y => ?_)))))
  cases y <;> rfl

end Glaze.Game.OnWire.Witness
