import Refine.MoulinMajorityFull.Proof.JoinPlanSpec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {γ δ : Type}

def Heard (r : RunOf G) (x : ℕ → Vals) (r' : RunOf G) : Prop := let w := G.f (G.committee r.party) + 1
  r'.kind = r.kind ∧ r'.party = r.party ∧ r'.round = r.round ∧
  r'.rho = (if r.kind = 1 ∧ r.round = 25 then rhoOf fun l => (x 0 l).1 else r.rho) ∧
  r'.t = if r.kind = 1 ∧ r.round = 27 then Moulin.Proof.reduced fun c => (x (c % w) (c / w)).1 else r.t
def Sched (t : MoulinMajority.Task G) : PostCommit G Unit → RunOf G → Prop
  | .fail, r => ¬ r.Reports
  | .ask (.matrix _) k, r => ∀ y, Sched t (k y) r
  | .ask (.weights ..) k, r => ∀ y, Sched t (k y) r
  | .ask (.store key _) k, r => r.Stores ∧ key.rho = r.rho ∧ key.t = r.t ∧ ∃ e key', k () = .send { echo := e } fun _ _ =>
      .ask (.report key') .done
  | .send s k, r => (if r.kind = 3 then r.round ≤ 5 else r.round < storesAt r.kind) ∧ (¬ (r.kind = 3 ∧ r.round = 5) →
      ∀ y l x r', (s.spread = false → r.kind = 1 → ∀ v, fit G.point t.parties t.f l = some v → x = v) →
        Heard { r with round := r.round + 1 } x r' → Sched t (k y l) r')
  | _, _ => False
variable {t : MoulinMajority.Task G} {r : RunOf G}
theorem sched_fitted {s f l} {k : (ℕ → Vals) → PostCommit G Unit} (n : ¬ r.Reports) (h : ∀ v, fit G.point s f l = some v → Sched t (k v) r) :
    Sched t (fitted s f l >>= k) r := by
  unfold fitted; cases e : fit G.point s f l
  exacts [n, h _ e]
theorem sched_inner {s f l} {g : (ℕ → Vals) → PostCommit G δ} {k : δ → PostCommit G Unit} (n : ¬ r.Reports)
    (h : ∀ v, fit G.point s f l = some v → Sched t (g v >>= k) r) : Sched t (fitted s f l >>= g >>= k) r := by
  unfold fitted; cases e : fit G.point s f l
  exacts [n, h _ e]
theorem sched_require {p} {k : Unit → PostCommit G Unit} (n : ¬ r.Reports) (h : p → Sched t (k ()) r) : Sched t (require p >>= k) r := by
  unfold require; split
  exacts [h ‹_›, n]
theorem not_reports (h : r.round ≠ storesAt r.kind + 1) : ¬ r.Reports := fun u => h u.2

theorem sched_keygen {ρ rid} (home : G.committee r.party = ρ) (k : r.kind = 1) (f : r.round = 23) :
    Sched (.keygen ρ) (keygenFinish (.keygen ρ) r.party rid 0 0) r := by
  refine ⟨by simp [k, f, storesAt], fun _ _ _ _ r₁ _ ⟨k₁, s₁, f₁, _⟩ => ?_⟩
  dsimp only at k₁ s₁ f₁; rw [k] at k₁; rw [f] at f₁
  refine ⟨by simp [k₁, f₁, storesAt], fun _ _ _ x r₂ hx ⟨k₂, s₂, f₂, rho₂, _⟩ => ?_⟩
  dsimp only at k₂ s₂ f₂ rho₂; rw [if_pos ⟨k₁, by omega⟩] at rho₂; rw [k₁] at k₂; rw [f₁] at f₂
  refine sched_inner (not_reports (by simp [k₂, f₂, storesAt])) fun v hv => ?_
  obtain rfl := hx rfl k₁ v hv
  intro A g
  refine ⟨by simp [k₂, f₂, storesAt], fun _ _ _ _ r₃ _ ⟨k₃, s₃, f₃, rho₃, _⟩ => ?_⟩
  dsimp only at k₃ s₃ f₃ rho₃; rw [if_neg (by omega), rho₂] at rho₃; rw [k₂] at k₃; rw [f₂] at f₃
  refine sched_inner (not_reports (by simp [k₃, f₃, storesAt])) fun _ _ => ?_
  refine ⟨by simp [k₃, f₃, storesAt], fun _ _ _ x' r₄ hx ⟨k₄, s₄, f₄, rho₄, T₄⟩ => ?_⟩
  dsimp only at k₄ s₄ f₄ rho₄ T₄
  rw [if_neg (by omega), rho₃] at rho₄; rw [if_pos ⟨k₃, by omega⟩, s₃, s₂, s₁, home] at T₄; rw [k₃] at k₄; rw [f₃] at f₄
  have n : ¬ r₄.Reports := not_reports (by simp [k₄, f₄, storesAt])
  refine sched_inner n fun v hv => ?_
  obtain rfl := hx rfl k₃ v hv
  refine sched_require n fun _ => sched_require n fun _ => ⟨⟨.inl k₄, by simp [k₄, f₄, storesAt]⟩, rho₄.symm, ?_, _, _, rfl⟩
  rw [T₄]
  exact congrArg Moulin.Proof.reduced (funext fun c => if_pos c.isLt)
theorem sched_resharing {S key ρ key' ρ'} (k : r.kind = if r.party ∈ S then 3 else 4) (f : r.round = 3)
    (new : r.party ∉ S → r.rho = key'.rho ∧ r.t = key'.t) :
    Sched (.reshare S key ρ) (resharing (.reshare S key ρ) r.party key' ρ' 0) r := by
  have k34 : r.kind = 3 ∨ r.kind = 4 := by split at k <;> simp [k]
  refine ⟨by rcases k34 with u | u <;> simp [u, f, storesAt], fun _ _ _ _ r₁ _ ⟨k₁, _, f₁, rho₁, T₁⟩ => ?_⟩
  dsimp only at k₁ f₁ rho₁ T₁; rw [if_neg (by omega)] at rho₁ T₁; rw [f] at f₁
  refine ⟨by rcases k34 with u | u <;> simp [k₁, u, f₁, storesAt], fun _ _ _ _ r₂ _ ⟨k₂, _, f₂, rho₂, T₂⟩ => ?_⟩
  dsimp only at k₂ f₂ rho₂ T₂; rw [if_neg (by omega)] at rho₂ T₂; rw [f₁] at f₂; rw [k₁] at k₂
  refine sched_fitted (not_reports (by rcases k34 with u | u <;> simp [k₂, u, f₂, storesAt])) fun _ _ => ?_
  refine ⟨by rcases k34 with u | u <;> simp [k₂, u, f₂, storesAt], fun z _ _ _ r₃ _ ⟨k₃, _, f₃, rho₃, T₃⟩ => ?_⟩
  dsimp only at k₃ f₃ rho₃ T₃; rw [if_neg (by omega)] at rho₃ T₃; rw [f₂] at f₃; rw [k₂] at k₃
  have k4 : r.kind = 4 := by omega
  have n : ¬ r₃.Reports := not_reports (by simp [k₃, k4, f₃, storesAt])
  have := new fun u => by rw [if_pos u] at k; omega
  exact sched_require n fun _ => sched_fitted n fun _ _ => sched_fitted n fun _ _ => sched_require n fun _ =>
    ⟨⟨.inr (k₃.trans k4), by simp [k₃, k4, f₃, storesAt]⟩, by rw [rho₃, rho₂, rho₁, this.1], by rw [T₃, T₂, T₁, this.2], _, _, rfl⟩
end Refine.MoulinMajorityFull.Send
