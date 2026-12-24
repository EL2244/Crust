import Ml87.Glaze.Game.Witness.EngineSigns
import Ml87.Glaze.Game.Statement.All
import Ml87.Glaze.Game.Proof.Fixed.Copy
import Ml87.Glaze.Game.Proof.Seeded.Same
-- A copy of `Glaze.Game.Proof.Engine.AllPath` at the constants of ML-DSA-87.
/-! # The honest run on stored coins, with a dealer that reads one key -/
noncomputable section
namespace Glaze.Game.OnEngine.AllPath
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open OnEngine.Witness (task blank leads mem_map mem_then)
open MoulinUnaided.Engine (honestPart)

section Tables
variable {τ : Types} {O Z σ α : Type} {RO : O → Type} {V : Z → Type} (G : (x : O) → RO x) (g : (z : Z) → V z)
/-- Two tables as one. -/
def both : (x : O ⊕ Z) → Two RO V x | .inl x => G x | .inr z => g z
theorem fixed_left (p : Prog O RO α) : fixed (both G g) (onOracles p) = fixed G p := fixed_via _ _ _ (fun _ => rfl) p
theorem fixed_right (p : Prog Z V α) : fixed (both G g) (p.via fun z => call (R := Two RO V) (.inr z)) = fixed g p :=
  fixed_via _ _ _ (fun _ => rfl) p
theorem fixed_full (ν : (z : Z) → PMF (V z)) (p : Prog (O ⊕ Z) (Two RO V) α) :
    fixed G (p.serve (Common.keeps ν) fun z => some (g z)) = (fixed (both G g) p).map (·, fun z => some (g z)) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, fun z => some (g z)) a).symm
  | draw l k ih => simp only [Prog.serve, fixed, PMF.map_bind, ih]
  | ask x k ih => rcases x with x | x <;> exact ih _
/-- A step of a scheme with another set-up is the step of the scheme. -/
theorem step_same {S : Scheme τ O RO} {setup : Prog Z V (τ.Pub × (τ.Id → S.State × σ) × S.Shared)} (M : Model S) (i run x)
    (c : Config (reseeded S setup)) : (fixed (both G g) ((sameModel M).answer (.step i run x) c)).map (fun r => (r.1, Seeding.sameState r.2)) =
      fixed G (M.answer (.step i run x) (Seeding.sameState c)) := by
  have e := congrArg (fun p => (fixed G p).map fun r => (r.1.1, r.2))
    (Seeding.answer_eq M (fun z => .pure (g z)) (.step i run x) c fun z => some (g z))
  simp only [passing, serve_map, serve_call, fixed_map, fixed_full, PMF.map_comp] at e
  exact e.trans (PMF.map_id _)
end Tables

variable {Γ : Setting} {d : ℕ}
/-- Glaze with exact draws and a dealer that reads one key. -/
abbrev keyed (Γ : Setting) (d : ℕ) : Above Γ := All.protocol (.exact Γ.Δ Γ.R) true d
/-- The moves of the honest network, with no corruption and no call of the ideal coins. -/
def lift : (y : Move (scheme₃ Γ)) → Prog (Move (keyed Γ d).scheme) Move.Reply y.Reply
  | .oracle z => call (Q := Move (keyed Γ d).scheme) (.oracle (.inl z))
  | .step i run x => call (Q := Move (keyed Γ d).scheme) (.step i run x)
  | .corrupt _ => pure none
  | .ideal .. => pure none
/-- The state of the game with an ideal dealer. -/
def back (c : Config (keyed Γ d).scheme) : Config (scheme₃ Γ) :=
  Fixed.Copy.backAll (Seeding.sameState (setup := All.dealer (.exact Γ.Δ Γ.R) true d) c)
theorem lift_back (G : Run.Table₄ Γ) (g : (z : Ora₄ Γ.ρ) → z.Ans) (C R n Qr) (x : Move (scheme₃ Γ)) (c : Config (keyed Γ d).scheme) :
    (fixed (both G g) ((lift x).serve (rest C R (All.model (.exact Γ.Δ Γ.R) true d n Qr)).answer c)).map (fun r => (r.1, back r.2)) =
      fixed G ((rest (P := glaze Γ) C R (model₃ Γ n.Qa n.Qs Qr)).answer x (back c)) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨a, x⟩
  · exact PMF.pure_map ..
  · have e := congrArg (fixed G) (Fixed.Copy.answer_back n.Qa n.Qs Qr (.step i run x)
      (Seeding.sameState (setup := All.dealer (.exact Γ.Δ Γ.R) true d) c))
    rw [fixed_map, Fixed.Copy.moved, serve_call] at e
    rw [lift, serve_call]
    exact ((PMF.map_comp ..).symm.trans (congrArg _ (step_same G g (setup := All.dealer (.exact Γ.Δ Γ.R) true d) _ i run x c))).trans e
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
/-- A path of the game with an ideal dealer is a path of this game. -/
theorem run_back {α : Type} (G : Run.Table₄ Γ) (g : (z : Ora₄ Γ.ρ) → z.Ans) (C R n Qr) (p : Prog (Move (scheme₃ Γ)) Move.Reply α)
    (c : Config (keyed Γ d).scheme) {r}
    (h : r ∈ (lawWith (fun x c => fixed G ((rest (P := glaze Γ) C R (model₃ Γ n.Qa n.Qs Qr)).answer x c)) p (back c)).support) :
    ∃ r' ∈ (fixed (both G g) ((p.via lift).serve (rest C R (All.model (.exact Γ.Δ Γ.R) true d n Qr)).answer c)).support, (r'.1, back r'.2) = r := by
  rw [serve_via, Run.fixed_serve, ← PMF.mem_support_map_iff (f := fun r' : α × Config (keyed Γ d).scheme => (r'.1, back r'.2))]
  exact (lawWith_abs back (h' := fun x c => fixed G ((rest (P := glaze Γ) C R (model₃ Γ n.Qa n.Qs Qr)).answer x c))
    (lift_back G g C R n Qr) p c).symm ▸ h
theorem returns_back (G : Run.Table₄ Γ) (g : (z : Ora₄ Γ.ρ) → z.Ans) (m P σ) (c : Config (keyed Γ d).scheme) :
    fixed G (returns m P σ (back c)) = fixed (both G g) (returns m P σ c) := by
  rcases σ with _ | σ
  · rfl
  · exact (fixed_map ..).trans ((congrArg _ (fixed_left G g _).symm).trans (fixed_map ..).symm)

/-- The oracles of the deal, where the first deal from one key gives `D`, the matrix `a` and the pair keys `K`. -/
def planted (a : Rho × Mat) (D : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : (z : Ora₄ Γ.ρ) → z.Ans
  | .stream _ => (0, 0, a.1, K) | .whole _ => D | .matrix _ => a.2 | z => z.law.support_nonempty.some
theorem planted_mem (a) {D} (hD : D ∈ (deal Γ.ρ).support) (K) (z) : planted (Γ := Γ) a D K z ∈ z.law.support := by
  cases z
  case whole => exact hD
  case stream => exact PMF.mem_support_uniformOfFintype _
  case matrix => exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
theorem planted_setup (a) {D} (hD : Γ.Δ.pass D) (K) : let k : Public := (a, image a.2 D.secret)
    ((k, D.estimate ∅), fun i => (((dealt k D K i, fun _ => none), 0, fun _ => none), fun _ => none), {}) ∈
      (fixed (planted a D K) (setup₄ Γ true (d + 1))).support := by
  refine mem_then (some (D, 0, 0, a.1, K)) ?_ ((PMF.mem_support_pure_iff ..).2 rfl)
  refine mem_then (some (D, 0, 0, a.1, K)) ?_ ((PMF.mem_support_pure_iff ..).2 rfl)
  refine (if_pos hD : _ = some (D, (0 : PieceSet Γ.ρ → B32), (0 : B32), a.1, K)) ▸ mem_map (a := (D, 0, 0, a.1, K)) ?_
  exact (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
/-- **The later half.** For one table, one deal and one list of values, the honest network gets a valid signature from each session that
stores shares of these values. -/
theorem later {R n Qr} {J : Job Γ} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec) (sound : Γ.Δ.Sound n.R) (fits : J.Fits n.Qa n.Qs)
    (cap : #J.S ≤ Qr) (B : 0 < J.B) (last) : let K := rest ∅ R (All.model (.exact Γ.Δ Γ.R) true (d + 1) n Qr)
    ∃ g : (z : K.Z) → K.V z, (∀ z, g z ∈ (K.ν z).support) ∧ ∃ y ∈ (fixed g K.init).support,
      ∃ x ∈ (each (J.B * Γ.ρ.K) fun _ => (Γ.row #J.S).values).support, ∀ u, (∀ k, ∑ i ∈ J.S, u k.val i = x k) →
        ∃ r ∈ (fixed g (((J.network₃ last (y.1.1, fun _ => none)).via lift).serve K.answer
          (store J.id (task (C := ∅) (R := R) J.S J.B) u y.2))).support, True ∈ (fixed g (returns J.M (fun ok _ => ok) r.1 r.2)).support := by
  intro K
  obtain ⟨G, sup, y, hy, -, x, hx, go⟩ := Stored.signs_stored row sized spec sound fits cap B (disjoint_empty_right _) last
  obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨D, hD, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨κ, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  have pass := given_passes (fun z => by simpa [z] using sound.rate) hD
  obtain ⟨i₀, hi⟩ := leads (C := ∅) (R := R) (S := J.S) sized ((by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row) fits.1 J.B
  refine ⟨both G (planted a D κ), ?_, _, mem_map (fixed_right G _ _ ▸ mem_map (planted_setup a pass κ)), x, hx, fun u sums => ?_⟩
  · rintro ((z | (z | z) | z) | z)
    exacts [sup (.inl z), sup (.inr (.inl (.inl z))), sup (.inr (.inl (.inr z))), sup (.inr (.inr z)), planted_mem a (support_given_subset hD) κ z]
  let z : Ideal Γ := { ({} : Ideal Γ) with coins := update ({} : Ideal Γ).coins J.id (some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) }
  obtain ⟨r, hr, win⟩ := go (fun x c => fixed G ((rest (P := glaze Γ) ∅ R (model₃ Γ n.Qa n.Qs Qr)).answer x c))
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ i₀ u z sums (by simp only [z, update_self])
  simp only [store, hi]
  simp only [notMem_empty, if_false, toList_empty, List.map_nil] at hr ⊢
  obtain ⟨r', hr', rfl⟩ := run_back (d := d + 1) G (planted a D κ) ∅ R n Qr _
    ⟨⟨_, []⟩, fun i => ((((dealt (a, image a.2 D.secret) D κ i, fun _ => none), 0, fun _ => none), {}), fun _ => none), z⟩ hr
  exact ⟨r', hr', returns_back G _ _ _ _ _ ▸ win⟩
/-- A reply for the case, which does not come, that the engine's network refuses a move of the later game. -/
def spare : (y : Move (keyed Γ d).scheme) → y.Reply
  | .oracle (.inl z) => blank (.oracle z) | .oracle (.inr z) => z.law.support_nonempty.some
  | .step .. => none | .corrupt _ => none | .ideal .. => none
/-- A relayed pool on real messages, and then a path of the later protocol on fixed oracles, give a positive chance. -/
def WirePos : Prop := ∀ {Γ : Setting} {R r : ℕ} {α : Type} (K : MoulinUnaided.Engine.Rest (setup Γ ∅ R) α) (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ R))
  (g : (z : K.Z) → K.V z), (∀ z, g z ∈ (K.ν z).support) → ∀ {S B}, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.ρ.N ≤ r → #S = (Γ.row #S).T' →
  (Row.request (Γ.row #S) (B * Γ.ρ.K)).Accepted → ∀ {x}, x ∈ (each (B * Γ.ρ.K) fun _ => (Γ.row #S).values).support → ∀ (v : K.W) {y},
  y ∈ (fixed g K.init).support → K.takes (task S B) y.2 → ∀ (p : K.I → Prog K.Q K.R α) (d : (y : K.Q) → K.R y),
  (∀ o : Moulin.Engine.Outputs (setup Γ ∅ R), o.t = task S B → (∀ k, ∑ i ∈ S, coinAt ((honestPart o).shares i) k.val = x k) →
    ∃ a y', (a, y') ∈ (fixed g (K.enter v (honestPart o) y.2)).support ∧ ∃ r ∈ (fixed g ((p y.1).serve K.answer y')).support,
      true ∈ (fixed g (K.last r.1 r.2)).support) →
  0 < OnWire.chance (rules r) (K.after layout) fun x => MoulinUnaided.EngineWire.Witness.relay (F := K.face) (Γ := Φ) (task S B) (layout (task S B))
    (max ((Γ.row #S).chain - 1) 6 + 7) v x >>= fun _ =>
      (p x.1).via fun y => (·.getD (d y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := K.face) (Γ := Φ) (.inl y))

end Glaze.Game.OnEngine.AllPath
