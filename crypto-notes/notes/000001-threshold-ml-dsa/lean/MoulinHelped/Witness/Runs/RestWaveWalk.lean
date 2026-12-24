import MoulinHelped.Proof.AlgSpread
import MoulinHelped.Proof.Fast.AlgLin
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Runs.WaveAlg
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G)

def chalW (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) (c : ℕ → Vals) (τ : ℕ) : Option Shared.Gauss.Chal := (pickW g t p ts mu c τ).map (·.c)

section walks
variable (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 γ3 : Broadcast G × (Party G → Vals)) {c1 c2 c3 : ℕ → Vals}

theorem wave_sends_two : ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0]).2 = .send f k ∧ f.spread = true ∧
    ∀ o, (f.body o).toCoordinator = cut (0, 1536 * ts.length) (signW p.A ts o) := by
  simp only [walkLogW, servedW, waveQ, signing, openBatched, exchange, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map,
    waveLate_pure]
  exact ⟨_, _, rfl, rfl, fun _ => rfl⟩

theorem wave_sends_three (h1 : fit G.point t.parties t.f γ1.2 = some c1) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1]).2 = .send f k ∧ f.spread = false ∧ ∀ o j, (f.body o).entry j =
      if i ∈ t.parties then cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * ts.length) (t.f + 1)) (c1 0) 0 else 0 := by
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, h1, Option.elim, waveLate_pure]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

theorem wave_sends_four (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2]).2 = .send f k ∧ f.spread = false ∧ ∀ o j, (f.body o).entry j =
      if i ∈ t.parties then gvPoints t p.maskedKey (chalW g t p ts mu c2) (liveW g t p ts mu c2) o else 0 := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, Option.elim, waveLate_pure, require, if_pos hc]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

theorem wave_sends_five (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) (h3 : fit G.point t.parties t.f γ3.2 = some c3) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3]).2 = .send f k ∧ f.spread = false ∧ ∀ o j, (f.body o).entry j =
      if i ∈ t.parties then accPoints t (liveW g t p ts mu c2) (gvOf (liveW g t p ts mu c2) (c3 0)) o else 0 := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, Option.elim, waveLate_pure, require,
    if_pos hc]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩
end walks

variable (S : Finset (Party G)) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lqW_walk (n : ℕ) (j : Party G) :
    lqW g t S own q₀ n j = (walkLogW g (q₀ j) ((List.range n).map fun m => heardAtW g t S own q₀ m j)).2 := by
  show (lateAtW g t S own q₀ n j).2 = _
  rw [lateAtW_walk]

theorem heardW_spread {n : ℕ} {i : Party G} (hi : i ∈ S) {f : Outgoing G OutputShares} {k} (hf : lqW g t S own q₀ n i = .send f k)
    (hs : f.spread = true) (j : Party G) :
    (heardAtW g t S own q₀ n j).2 i = codeword t.f (f.body (own i)).toCoordinator (G.point j) := by
  have hspread : lateSpread S (lqW g t S own q₀ n) := ⟨i, hi, f, k, hf, hs⟩
  simp only [heardAtW, lateGot, if_pos hspread, lateView, honest, formReply, decide_eq_true hspread, if_true, hf]

theorem heardW_list {n : ℕ} {E : Party G → Vals} (hf : ∀ i, ∃ f k, lqW g t S own q₀ n i = .send f k ∧ f.spread = false ∧
    ∀ j, (f.body (own i)).entry j = if i ∈ t.parties then E i else 0) (j : Party G) {i : Party G} (hi : i ∈ t.parties) :
    (heardAtW g t S own q₀ n j).2 i = E i := by
  have hns : ¬ lateSpread S (lqW g t S own q₀ n) := by
    rintro ⟨j', -, f, k, h, hs⟩
    obtain ⟨f', k', h', hs', -⟩ := hf j'
    rw [h'] at h; obtain ⟨rfl, -⟩ := PartySteps.send.inj h
    rw [hs'] at hs; exact Bool.false_ne_true hs
  obtain ⟨f, k, hm, -, he⟩ := hf i
  simp [heardAtW, lateGot, lateView, honest, formReply, hi, hm, he, hns]

theorem lin_on_curve {L : OutputShares → Vals} (hL : Lin L) (x : Output) (hx : ∀ o, L o = L (Pi.single x (o x))) {f e : ℕ}
    {X : ℕ → Vals} {o : OutputShares} (h : o x = curve f X e) : L o = curve f (fun m => L (Pi.single x (X m))) e := by
  rw [hx, h]
  exact map_curve (IsLinearMap.mk' L hL ∘ₗ LinearMap.single Twin (fun _ : Output => Vals) x) f X e
end MoulinHelped.Witness
