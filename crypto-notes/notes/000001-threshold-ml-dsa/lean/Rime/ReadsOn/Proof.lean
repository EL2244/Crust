import Rime.ReadsOn.Statement
import Rime.Proof.Game.MassWork
import Rime.Proof.Game.RareUntil
noncomputable section
namespace Rime.ReadsOn
open Common Common.Hop _root_.ReadsOn
open Model (setting signer code)

theorem sizes {ρ : Row} (h : ρ ∈ allowed) : 1 ≤ ρ.t ∧ ρ.n ≤ 5 ∧ ρ.K ≤ 250 := by
  obtain ⟨r, hr, K, _, k, rfl⟩ := mem_allowed.1 h
  have : ∀ r ∈ rows, 1 ≤ r.t ∧ r.n ≤ 5 ∧ r.K ≤ 250 := by decide
  exact ⟨(this r hr).1, (this r hr).2.1, k.trans (this r hr).2.2⟩
theorem long {ρ : Row} (h : ρ ∈ allowed) {W : World ρ.n} (w : Encoding.Wire (setting ρ W)) : 256 ≤ (code w).L := by
  have b : 1 ≤ bits ρ.t := Nat.size_pos.2 (by have := (sizes h).1; omega)
  show 256 ≤ _ + 192 * bits ρ.t * (ρ.K + 4)
  nlinarith [Nat.zero_le (bits ρ.t * ρ.K)]
theorem work_le {ρ : Row} (h : ρ ∈ allowed) (W : World ρ.n) : Keygen.work (setting ρ W) (Share.work ρ) ≤ 2 ^ 19 := by
  obtain ⟨_, n, K⟩ := sizes h
  have p : (pieceSets (setting ρ W)).length ≤ 32 :=
    (List.length_filterMap_le _ _).trans (by rw [List.length_range]; exact Nat.pow_le_pow_right (by norm_num) n)
  have a : (setting ρ W).width + 1 ≤ 38 := by unfold Setting.width; have : (setting ρ W).n = ρ.n := rfl; omega
  have b : Share.work ρ ≤ 34 * 251 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.pow_le_pow_left a 2
  unfold Keygen.work; omega
theorem step : Step := by
  intro ρ hρ W w k fewest weak A v qM hv hM
  refine ⟨long hρ w, fun F => ?_⟩
  obtain ⟨a, b, c⟩ := Model.work_holds ρ hρ W
  have few {β : Type} {p : X (signer ρ W) β} (h : Law.Calls (fun _ => true) p (Keygen.work (setting ρ W) (Share.work ρ))) :
      Law.Calls (hash w (long hρ w)).isH (p.via (shakes w).text) (2 ^ 19) := by
    refine Law.calls_mono (calls_via (k := 1) h fun z => ?_) (by simpa using work_le hρ W)
    cases z with
    | a rho => 
      have : Law.Calls (hash w (long hρ w)).isH (Wide.expandA (V := (shakes w).V) Wide.shake rho) (6 * (5 * 0)) :=
        calls_each fun r => calls_each fun s => Law.calls_map.2 (calls_call _ le_rfl)
      have e : (shakes w).text (.a rho) = Wide.expandA Wide.shake rho >>= pure := rfl
      rw [e, bind_pure]; exact Law.calls_mono this (by simp)
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
  have := within_on (hash w (long hρ w)) (o := Sum.isLeft) (f := Model.setup.via (shakes w).text) (h := Model.host checks (shakes w))
    (l := fun f s => (Model.final k fewest weak (f, 0) s).via (shakes w).text) (fun x e => ?_) (few a) (fun x s e => ?_)
    (fun f s => few (c ..)) hv hM ⟨F.σ, F.same, F.first, F.host, fun f => F.last (f, 0), F.starts, F.oracle, F.moves, fun f => F.ends (f, 0)⟩
  · unfold forgeChance Model.chance Model.game
    rw [Model.Rarely.chance_map, Model.Rarely.chance_map]
    exact this
  · rcases x with (y | y) | y
    · exact ⟨.inl y, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
    · cases e
  · rcases x with y | y
    · exact (e rfl).elim
    · exact few (b ..)
theorem Wins.mono {ρ : Row} {W : World ρ.n} {w : Encoding.Wire (setting ρ W)} {k f weak A x y} (h : Wins w k f weak A x) (e : x ≤ y) :
    Wins w k f weak A y := h.imp fun _ h => h.mono e
theorem lead_of (h : Claim) : Lead := fun ρ hρ W U i w k p weak =>
  ⟨fun A qH qM hH hM =>
    have s (f) {x} (e : forgeChance w k f weak A ≤ x) := (step ρ hρ W w k f weak A _ qM ((meets _ _ _ _ _).1 A qH hH) hM).mono (add_le_add e (counted_one _ _).le)
    ⟨fun δ d c g => (h.1 ρ hρ W U i w k δ d p c g weak A qH qM hH hM).imp (s _) (s _),
      fun c => (h.2.1 ρ hρ W U i w k p c weak A qH qM hH hM).imp (s _) (s _),
      fun δ d g y ok => s _ (h.2.2.2.1 ρ hρ W U i w k δ d p g y ok weak A qH qM hH hM)⟩,
  fun δ d g y ok F q l c qM hF hM => (step ρ hρ W w k True weak _ _ qM ((meets _ _ _ _ _).2 F q l c hF) hM).mono
    (add_le_add (h.2.2.2.2.1 ρ hρ W U i w k δ d p g y ok weak F q l c qM hF hM) le_rfl)⟩
end Rime.ReadsOn
