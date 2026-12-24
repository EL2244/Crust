import MoulinHelped.Adaptive.Proof.LinkOldSays
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Moulin.Proof.Box MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Stage)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l₁ : List KeyState} {C : Crowd G} {key : KeyInfo} {σ V v : OutputShares} {τ : ℕ} {k : KeyState} {T : Attempt}
theorem raised_less {s₁ : State G} {no ρ : ℕ} {π : Party G → Vals} (e : γ no = fun j => vanishing ρ j • σ + Pi.single .pad (π j))
    (bk : ∀ n, boxKey l₁ n = boxKey l n) :
    (s₁.down γ l).raised no ρ V = s₁.down (γ.set no fun j => vanishing ρ j • (σ - V) + Pi.single .pad (π j)) l₁ := by
  simp only [State.raised, State.down, List.map_map, fullKey, bk]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  by_cases c : b.own.1 = no
  · simp only [comp, OnlineRun.less, c, if_true, set_self, e, smul_sub]
    congr 2; abel
  · simp only [comp, OnlineRun.less, c, if_false, set_ne c]
variable {π : Party G → Vals}
variable (g w s ds p γ l C key σ π) in
def Midway (V : OutputShares) (l₁ : List KeyState) : Prop :=
  Joined g w s ds p (γ.set C.no fun j => vanishing key.committee j • (σ - V) + Pi.single .pad (π j)) l₁ ∧
    HidesBatch g s C key (σ - V) π (γ.extra C.no) l₁ ∧ Rises (G := G) l l₁
variable (g w s ds p γ l C key σ π) in
def Steps (R : ℕ → ℕ → Prop) (τ : ℕ) (V : OutputShares) (l₁ : List KeyState) (x : OverIdeal OutputShares) : Prop := ∃ v l₂,
  onBox G g x l₁ = PMF.pure (v, l₂) ∧ OnTry τ v ∧ Midway g w s ds p γ l C key σ π (V + v) l₂ ∧ TryMeets C key R τ l₂ ∧
    ∀ τ' < 32, τ' ≠ τ → TryMeets C key R τ' l₁ → TryMeets C key R τ' l₂
variable {R : ℕ → ℕ → Prop} {x : OverIdeal OutputShares}
theorem steps_none (M : Midway g w s ds p γ l C key σ π V l₁) (e : onBox G g x l₁ = PMF.pure (0, l₁)) (h : TryMeets C key R τ l₁) :
    Steps g w s ds p γ l C key σ π R τ V l₁ x := ⟨0, l₁, e, onTry_zero, (add_zero V).symm ▸ M, h, fun _ _ _ => id⟩
theorem steps_stage (W : Well w g s ds) (M : Midway g w s ds p γ l C key σ π V l₁) (hC : (w.crowds ds)[C.no]? = some C) {S K}
    (ht : C.t = .batch S key K) (all : ∀ j ∈ C.t.parties \ G.corrupt, s.Termed C.no j) (hτ : C.told τ ≠ none)
    (hk : l₁[key.keyNo]? = some k) (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T) (hv : OnTry τ v) {y : Moulin.Proof.Box.Stage}
    (hy : 1 ≤ level y) (up : level T.stage ≤ level y) (H : HidesTry g s C key (σ - V - γ.extra C.no - v) τ k.s { T with stage := y }) {mus : List Bytes}
    (hm : mus = k.tries.mus ∨ ∃ mu, mus = mu :: k.tries.mus ∧ (∃ y ∈ s.sessions, y.1 = key.keyNo ∧ s.Signed y.2.1 ∧ y.2.2.2 = mu) ∧
      T.stage = .made ∧ s.Opened C τ)
    (e : onBox G g x l₁ = PMF.pure (v, l₁.set key.keyNo (staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T y mus))) (h : R τ (level y)) :
    Steps g w s ds p γ l C key σ π R τ V l₁ x := by
  obtain ⟨J, B⟩ := M.1.retry W hC ht M.2.1 all hτ hk hT hv hy H hm
  have hl := List.getElem?_set_self (a := staged k (8 * C.no + τ / 4) (.ofNat 4 τ) T y mus) (List.getElem?_eq_some_iff.1 hk).1
  rw [set_set, sub_sub] at J; rw [sub_sub] at B
  refine ⟨v, _, e, hv, ⟨J, B, M.2.2.trans (rises_staged hk hT up mus)⟩,
    meets_of hl ((staged_get hT ..).trans (if_pos ⟨rfl, rfl⟩)) h, fun τ' h32 ne m k' hk' T' hT' => ?_⟩
  obtain rfl := Option.some.inj (hl.symm.trans hk')
  rw [Option.mem_def, staged_get hT, if_neg fun c => ne (place_inj (told_lt W.tidy hC hτ) h32 c.1 c.2).2] at hT'
  exact m k hk T' hT'
theorem before_loop (M : Midway g w s ds p γ l C key σ π 0 l) (f : ℕ → OverIdeal OutputShares)
    (h : ∀ τ < 32, ∀ V l₁, Midway g w s ds p γ l C key σ π V l₁ → V (.nonce τ) = 0 → Steps g w s ds p γ l C key σ π R τ V l₁ (f τ)) :
    ∃ v l', onBox G g (each 32 fun τ : Fin 32 => f τ) l = PMF.pure (v, l') ∧ Midway g w s ds p γ l C key σ π (∑ τ, v τ) l' ∧
      ∀ τ < 32, TryMeets C key R τ l' := by
  obtain ⟨v, l', e, M', m, -⟩ := onBox_loop (G := G) (g := g) 32 (fun τ : Fin 32 => f τ) (fun n V l₁ =>
    Midway g w s ds p γ l C key σ π V l₁ ∧ (∀ τ < n, τ < 32 → TryMeets C key R τ l₁) ∧ ∀ τ, n ≤ τ → V (.nonce τ) = 0) 0 l
    ⟨M, nofun, fun _ _ => rfl⟩ fun i V l₁ ⟨M, m, z⟩ => by
      obtain ⟨v, l₂, e, hv, M', m', keep⟩ := h i i.2 V l₁ M (z i le_rfl)
      refine ⟨v, l₂, e, M', fun τ h1 h2 => ?_, fun τ h1 => ?_⟩
      · by_cases c : τ = i
        exacts [c ▸ m', keep τ h2 c (m τ (by omega) h2)]
      · rw [Pi.add_apply, z τ (by omega), hv (.nonce τ) (fun c => by have := Output.nonce.inj c; omega) nofun, add_zero]
  exact ⟨v, l', e, zero_add (∑ τ, v τ) ▸ M', fun τ h => m τ h h⟩
end MoulinHelped.Adaptive.Link
