import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Proof.Whole.Channels.LateWitSignSpec
import MoulinUnaided.Proof.Whole.Channels.LateWitSignWave
import MoulinUnaided.Proof.Whole.Committees.PlayLowState
import MoulinUnaided.Proof.Whole.Committees.PlayPlan
import MoulinUnaided.Whole.Parts.Marks
open Common Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Whole.Marking MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Few.Even
section
open Classical Finset MoulinUnaided.Join
open Shared.Games
open Moulin.Engine (Task Common Point Val Piece)
open MoulinUnaided.Whole.Pairwise (Drawn Slot Wide)
open MoulinUnaided.Whole.DigestLayer (Started named)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.More (Unfixed table49)
open Moulin.Proof.Wit (cells strOf)
open Moulin.Proof.Late.Wit.Later (Calls Two)
open MoulinUnaided.Whole.PadLayer (vec)
variable {G : Setup} (k : Kit G) (ρ₀ : ℕ) (dr : MoulinUnaided.Whole.Pairwise.Drawn k.N)

variable (OG : Point (E G) → Val (E G))
def Serves [Unfixed] (a b : Party G) (m : Bytes) (z₁ : (W G).K.σ) (X₁ : Board k) (key : StoredShare) (L : List (Started (eng G))) : Prop :=
  let s := strOf Wit.cells G; let P : Finset (Party G) := {a, b}; let n := #(G.on ρ₀)
  ∃ no, let t : Engine.Task (eng G) := ⟨.batch P ρ₀ no 4⟩
  (recOf no = key ∧ Whole no) ∧ ∃ z₂ X₂ f z₃ X₃ d dw, ∃ ts : Finset Tn, (0, 0) ∈ ts ∧ Goes 0 dr table49 OG s z₁ X₁ z₂ X₂ ∧
    Calls 0 dr table49 OG s (.gate n) (.inr (.inl f)) z₂ X₂ z₃ X₃ ∧
    (f a).getD 0 + (f b).getD 0 = vec (opening (G := G) t ⟨d, fun i => if i ∈ ts then some (dw i, 0) else none, 0⟩) ∧
  ∃ z₄ X₄ tie, Goes 0 dr table49 OG s z₃ X₃ z₄ X₄ ∧
    (∀ j ∈ P, ∃ i : ℕ, ∃ y ∈ X₄.w.runs[i]?, y.party = j ∧ y.dg.1 = t ∧ y.dg.2 ≠ []) ∧
    (inside z₄).runs[1]? = some (.batch P key) ∧ (inside z₄).requests = [] ∧
    (∀ j ∈ P, ∃ p, ((inside z₄).place 1 j).stage = .serving d dw p ∧ ∃ t ∈ p.attempts (0, 0), t.rows.test.tie = tie) ∧
  ∃ z₅ X₅ z₆ X₆ z₇ X₇ z₈ X₈ W g sm v,
    Wit.Later.Two 0 dr table49 OG s (.net 1 a (.request {(0, 0)} m)) (.net 1 b (.request {(0, 0)} m)) (List.ofFn (flat fun i => coords (W i))) z₄ X₄ z₅ X₅ ∧
    Wit.Later.Two 0 dr table49 OG s (.turn 0 (.two fun _ => W)) (.turn 1 (.two fun _ => W)) [g] z₅ X₅ z₆ X₆ ∧
    Wit.Later.Two 0 dr table49 OG s (.turn 0 (.three fun _ => inF3 g)) (.turn 1 (.three fun _ => inF3 g)) (List.ofFn (coords sm)) z₆ X₆ z₇ X₇ ∧
    Wit.Later.Two 0 dr table49 OG s (.turn 0 (.four fun _ => sm)) (.turn 1 (.four fun _ => sm)) (List.ofFn v) z₇ X₇ z₈ X₈ ∧
    X₈.v.lost = false ∧ ¬ X₈.b.Lost k.A (stack k idle) ∧ ¬ Unsigned (inside z₈) key m [] ∧
    X₈.b.runs = L ∧ (∃ N N', L = X₁.b.runs ++ [a, b].map fun j => (⟨j, t, MoulinUnaided.Whole.DigestLayer.named (stack k idle) t (N, 0), N'⟩ : Started (eng G))) ∧
    ∃ l : List Box.Ora, ∀ O : (y : Box.Ora) → y.Ans, (∀ y ∈ l, O y = table49 y) →
      Wit.Signed (G := G) O key m tie W v ∧ Heavy (G := G) O key m tie W
def SignPath [Unfixed] : Prop := ∀ (G : Setup) (k : Kit G) ρ₀ (w : Party G → MoulinUnaided.Whole.Pairwise.Wide)
  (m : Slot k.N → MoulinUnaided.Whole.Pairwise.Block), let dr := Drawn.of k.K w m
  Fair k ρ₀ dr → G.t ρ₀ = 2 → #(G.on ρ₀) + 2 ≤ k.nb → 0 < G.B → 0 < G.N → ∀ a ∈ G.on ρ₀, ∀ b ∈ G.on ρ₀, a < b → ∀ msg,
  ∃ OG z X key L, Keeps k ρ₀ dr OG z X key ∧ Serves k ρ₀ dr OG a b msg z X key L
end
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Box.Wit (key1 ones)
open Moulin.Proof.Wit (calm_path enter_made born_apart strOf cells cells_sign lives_one no_wrap pattern)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N}
theorem stored_state (ok : G.Ok) (ht : (task (G := G) ρ₀).Ok) (hR : 0 < G.R) (hc : 0 < G.coins) (K) {sl} (g : Good k ρ₀ dr sl)
    (OK : (y : Box.Ora) → y.Ans) (hA : ∀ r, OK (.a r) = ones) : let s := strOf Wit.cells G
    ∃ vals : Echo → Val (E G), ∃ no, MoulinUnaided.Whole.Marking.Whole no ∧ ∀ OG : Point (E G) → Val (E G), (∀ x n, OG (x, n, 0) = vals n) →
      ∃ cs L X z key a s₀, Goes K dr OK OG s (zero K) (empty k) z X ∧ Beyond k ρ₀ dr sl cs L X ∧
        (∀ j ∈ G.on ρ₀, (j, no, a) ∈ X.b.names) ∧ recOf no = key ∧ (∀ d, z.2.2.2.pads d = none) ∧
        Wrote ρ₀ OK s₀ (inside z) key key1 ∧ s₀.stored = [] ∧ s₀.reports = [] ∧ s₀.fair = [0] ∧ s₀.runs.length = 1 ∧
        s₀.batches = 0 ∧ s₀.reshares = 0 ∧ s₀.requests = [] ∧ s₀.met = 0 := by
  intro s
  obtain ⟨h, hh⟩ : (G.on ρ₀).Nonempty := card_pos.1 (two_pos.trans_le (two_le ok ht))
  obtain ⟨a, out, mem, ho, en⟩ := calm_path (z := Wit.cells) (σ := pattern) ok ht hh k.nb (cells_sign (by simp [MoulinUnaided.Layout.kindOf]))
    ⟨fun _ _ _ => rfl, Wit.cells_source⟩
  obtain ⟨vals, e, he, go⟩ := gateOpens _ k ρ₀ K dr sl OK s a out ok ht hc g mem ho
  obtain ⟨V, E₀⟩ := en e he
  obtain ⟨f, s₀, qm, ω, ent, B, a1, a2, a3, a4, a5⟩ := born_apart (s := .init) (rid := ridAt k ρ₀) ok g.apart hh E₀ hR
  obtain ⟨b1, b2, b3⟩ := enter_made E₀.task.1 hR ent
  have gen : s₀.runs.getLast? = some (.keygen 0 ρ₀ (ridAt k ρ₀)) := by rw [List.getLast?_eq_getElem?, a1]; exact B.run
  let rho := rhoOf (omegaOf (Wit.valW ω))
  refine ⟨vals, Function.invFun recOf ⟨0, 0, ρ₀, rho, reduced (Proof.opened (OK (.a rho)) key1 qm), 0, key1.1 - 0⟩,
    congrArg (Function.invFun recOf) (Function.invFun_eq ((exists_surjective_nat StoredShare).choose_spec _)), fun OG hG => ?_⟩
  obtain ⟨y, p, w, hp, hw⟩ : ∃ y p, Walk OK (MoulinUnaided.Whole.PadLayer.enter true (ridAt k ρ₀) e ⟨(.init, []), fun _ => none, 0⟩) (some y, p) ∧
      p.pads = (fun _ => none) ∧ p.w.1 = s₀ := by
    rw [MoulinUnaided.Whole.PadLayer.enter, ent]
    exact ⟨_, _, (Walk.unif 0).map _, rfl, shared_gen gen _⟩
  obtain ⟨X, cs, π, hB, st₁⟩ := go OG hG y _ (w.map _)
  have ins : inside ((MoulinUnaided.Whole.BaseLayer.side k.pk).refinal (task (G := G) ρ₀).old π (K, (zero K).2.1, (zero K).2.2.1, p)).2 = s₀ :=
    (congrArg (shared · _) hw).trans (shared_gen gen _)
  obtain ⟨L, X', z', key, no, a', st₂, hB', pads, wr, hno, rfl, named⟩ := key_steps (K := K) (OK := OK) (OG := OG) (s := s) netPasses g ok
    ⟨_, hh⟩ (ins.symm ▸ B) (Wit.key_one' ▸ Alg.inRange_keyOf _) (by rw [hA]; exact lives_one _ qm) (no_wrap _) hB
  exact ⟨cs, L, X', z', key, a', s₀, st₁.trans st₂, hB', named, hno, fun d => congrFun (pads.trans hp) d, ins ▸ wr, b1, b2, b3,
    a1, a2, a3, a4, a5⟩
end Moulin.Proof.Late.Wit.Few.Even
