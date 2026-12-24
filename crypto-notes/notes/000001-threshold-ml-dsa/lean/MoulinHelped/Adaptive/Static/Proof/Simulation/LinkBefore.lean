-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkBefore`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkStage
open Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Stage)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l₁ : List KeyState} {C : Crowd G} {key : KeyInfo} {σ V v : OutputShares} {τ : ℕ} {k : KeyState} {T : Attempt}

def Sim.one (r : Row) (key : KeyInfo) (no : ℕ) (ts : List ℕ) (msg : Bytes) (tot : OutputShares) (x : Step) (τ : ℕ) : OverIdeal OutputShares :=
  let b := 8 * no + τ / 4; let i := Fin.ofNat 4 τ
  match x with
  | .w A img => if τ ∈ ts then (·.elim 0 (addW τ)) <$>
      under key.keyNo (.use (.commit b i msg (imageOf A (fun k => (tot (.nonce τ) k).2) + img τ))) else pure 0
  | .testValue c => (c τ).elim (pure 0) fun c => (·.elim 0 (addGv τ)) <$> under key.keyNo (.use (.test b i c))
  | .accept gv => (gv τ).elim (pure 0) fun gv => (·.join.elim 0 (addZ r τ gv)) <$> under key.keyNo (.use (.release b i))
  | _ => pure 0
def State.raised (s : State G) (no ρ : ℕ) (V : OutputShares) : State G :=
  { s with runs := s.runs.map fun b => if b.own.1 = no then { b with own := (no, b.own.2 + vanishing ρ b.party • V) } else b }
def State.sum (s : State G) (S : Finset (Party G)) (f no : ℕ) : OutputShares :=
  secretOf S f (s.sharesOf no)
theorem calls_eq (r : Row) (no ts msg tot) (x : Step) : Sim.calls r key no ts msg tot x =
    (∑ τ, · τ) <$> each 32 fun τ => Sim.one r key no ts msg tot x τ := by cases x <;> rfl
theorem before_batch {a : OnlineRun G} {S K} (h : a.transcript.task = .batch S key K) {x : Step} (hx : ¬ x matches .tag ..) (s : State G) :
    Sim.before a x s = (fun v : Fin 32 → OutputShares => s.raised a.own.1 key.committee (∑ τ, v τ)) <$> each 32 fun τ => Sim.one a.transcript.task.row key a.own.1
      (a.transcript.past.getD 1 {}).request.1 (a.transcript.past.getD 1 {}).request.2 (s.sum S a.transcript.task.f a.own.1) x τ := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := h
  refine Eq.trans (b := s.raised own.1 key.committee <$> Sim.calls _ key own.1 _ _ (s.sum S _ own.1) x) ?_ (by rw [calls_eq, Functor.map_map])
  cases x
  case tag => exact absurd rfl hx
  all_goals rfl
theorem raised_less {s₁ : State G} {no ρ : ℕ} {π : Party G → Vals} (e : γ no = fun j => vanishing ρ j • σ + Pi.single .pad (π j))
    (bk : ∀ n, boxKey l₁ n = boxKey l n) :
    (s₁.less γ l).raised no ρ V = s₁.less (γ.set no fun j => vanishing ρ j • (σ - V) + Pi.single .pad (π j)) l₁ := by
  simp only [State.raised, State.less, List.map_map, bk]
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
variable (C key) in
def TryMeets (R : ℕ → ℕ → Prop) (τ : ℕ) (l₁ : List KeyState) : Prop :=
  ∀ k ∈ l₁[key.keyNo]?, ∀ T ∈ k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ), R τ (level T.stage)
variable (g w s ds p γ l C key σ π) in
def Steps (R : ℕ → ℕ → Prop) (τ : ℕ) (V : OutputShares) (l₁ : List KeyState) (x : OverIdeal OutputShares) : Prop := ∃ v l₂,
  onBox G g x l₁ = PMF.pure (v, l₂) ∧ OnTry τ v ∧ Midway g w s ds p γ l C key σ π (V + v) l₂ ∧ TryMeets C key R τ l₂ ∧
    ∀ τ' < 32, τ' ≠ τ → TryMeets C key R τ' l₁ → TryMeets C key R τ' l₂
variable {R : ℕ → ℕ → Prop} {x : OverIdeal OutputShares}
theorem steps_none (M : Midway g w s ds p γ l C key σ π V l₁) (e : onBox G g x l₁ = PMF.pure (0, l₁)) (h : TryMeets C key R τ l₁) :
    Steps g w s ds p γ l C key σ π R τ V l₁ x := ⟨0, l₁, e, onTry_zero, (add_zero V).symm ▸ M, h, fun _ _ _ => id⟩
theorem meets_of (hk : l₁[key.keyNo]? = some k) (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T) (h : R τ (level T.stage)) :
    TryMeets C key R τ l₁ := fun k' hk' T' hT' => by
  obtain rfl := Option.some.inj (hk.symm.trans hk'); obtain rfl := Option.some.inj (hT.symm.trans hT'); exact h
theorem steps_stage (W : Well w g s ds) (M : Midway g w s ds p γ l C key σ π V l₁) (hC : (w.crowds ds)[C.no]? = some C) {S K}
    (ht : C.t = .batch S key K) (all : ∀ j ∈ C.t.parties \ G.corrupt, s.Termed C.no j) (hτ : C.told τ ≠ none)
    (hk : l₁[key.keyNo]? = some k) (hT : k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T) (hv : OnTry τ v) {y : Stage}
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
end MoulinHelped.Adaptive
