import Ml87.Glaze.Moulin.Proof.Engine.BaseFlow
-- A copy of `Moulin.Proof.Engine.SoundFlowMost`, cut to what is used here, with no constant changed.
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β τ : Type}

def Returns (H : Network G τ) : Prop := ∀ m s, ∀ r ∈ (H m s).support,
  (m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three) → r.1.coin = m.coin.getD r.1.coin
def most (H : Network G τ) (p : Steps G α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ⨆ s, worth false H p s fun a _ => f a
variable (H : Network G τ)

theorem worth_le_of {p : Steps G α} {s : τ} {g : α → τ → ℝ≥0∞} {ε : ℝ≥0∞} (h : ∀ a s, g a s ≤ ε) :
    worth false H p s g ≤ ε := by
  unfold worth
  calc _ ≤ mean (flows false H p.run s) fun _ => ε := mean_mono _ fun r _ => by
          rcases r with ⟨_ | a, s'⟩
          · exact zero_le
          · exact h a s'
    _ = ε := mean_const _ _
theorem le_most {p : Steps G α} {f : α → ℝ≥0∞} (s : τ) : worth false H p s (fun a _ => f a) ≤ most H p f :=
  le_iSup (fun s => worth false H p s fun a _ => f a) s
theorem most_le_of {p : Steps G α} {f : α → ℝ≥0∞} {ε : ℝ≥0∞} (h : ∀ a, f a ≤ ε) : most H p f ≤ ε :=
  iSup_le fun _ => worth_le_of H fun a _ => h a
theorem most_bind (p : Steps G β) (k : β → Steps G α) (f : α → ℝ≥0∞) :
    most H (p >>= k) f ≤ most H p fun b => most H (k b) f := iSup_le fun s => by
  rw [worth_bind]; exact (worth_mono _ _ _ _ fun b s' => le_most H s').trans (le_most H s)
theorem most_pure (a : α) (f : α → ℝ≥0∞) : most H (pure a) f ≤ f a := iSup_le fun _ => by rw [worth_pure]
theorem most_failure (f : α → ℝ≥0∞) : most H (failure : Steps G α) f = 0 :=
  le_antisymm (iSup_le fun _ => by rw [worth_failure]) zero_le
theorem most_guard_bind (c : Prop) [d : Decidable c] (k : Unit → Steps G α) (f : α → ℝ≥0∞) :
    most H (guard c >>= k) f = if c then most H (k ()) f else 0 := by
  obtain rfl : d = Classical.propDecidable c := Subsingleton.elim _ _
  unfold most; simp only [worth_guard_bind]; split_ifs <;> simp
theorem most_lift_bind {q : PartyProg G β} (hq : Quiet q) (k : β → Steps G α) (f : α → ℝ≥0∞) :
    most H (OptionT.lift q >>= k) f ≤ mean (lawD false q) fun b => most H (k b) f := iSup_le fun s => by
  rw [worth_lift_bind, flows_quiet H hq, mean_map]
  exact mean_mono _ fun b _ => le_most H s
theorem most_toss_bind (β : Type) [Fintype β] [Nonempty β] (k : β → Steps G α) (f : α → ℝ≥0∞) :
    most H (OptionT.lift (Coin.unif β) >>= k) f ≤ mean (PMF.uniformOfFintype β) fun b => most H (k b) f := by
  simpa [lawD_unif] using most_lift_bind H (Quiet.unif β) k f
theorem most_fly_bind (hH : Returns H) (m : Sent G) (k : Got G → Steps G α) (f : α → ℝ≥0∞) :
    most H (OptionT.lift (Coin.call (Port.send m)) >>= k) f ≤ ⨆ (r : Got G)
      (_ : (m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three) → r.coin = m.coin.getD r.coin),
      most H (k r) f := iSup_le fun s => by
  rw [worth_lift_bind, flows_fly]
  calc _ ≤ mean (H m s) fun _ => ⨆ (r : Got G)
          (_ : (m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three) → r.coin = m.coin.getD r.coin),
          most H (k r) f := mean_mono _ fun r hr => (le_most H r.2).trans
        (le_iSup₂_of_le (f := fun (r : Got G) (_ : (m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three) →
          r.coin = m.coin.getD r.coin) => most H (k r) f) r.1 (hH m s r hr) le_rfl)
    _ = _ := mean_const _ _
theorem most_leaf {p : Steps G α} {f : α → ℝ≥0∞} {ε : ℝ≥0∞} (h : ∀ a, Shared.Circuit.Leaf p.run (some a) → f a ≤ ε) :
    most H p f ≤ ε := iSup_le fun s => by
  unfold worth
  calc _ ≤ mean (flows false H p.run s) fun _ => ε := mean_mono _ fun r hr => by
          rcases r with ⟨_ | a, s'⟩
          · exact zero_le
          · exact h a (leaf_of_flows H s hr)
    _ = ε := mean_const _ _
theorem most_bind_sup (p : Steps G β) (k : β → Steps G α) (f : α → ℝ≥0∞) : most H (p >>= k) f ≤ ⨆ b, most H (k b) f :=
  (most_bind H p k f).trans (most_le_of H fun b => le_iSup (fun b => most H (k b) f) b)
theorem most_le_one {p : Steps G α} {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) : most H p f ≤ 1 := most_le_of H hf
theorem mean_split {β : Type} (μ : PMF β) (B : β → Prop) {g : β → ℝ≥0∞} {e : ℝ≥0∞}
    (hg : ∀ b, g b ≤ if B b then 1 else e) : mean μ g ≤ mean μ (fun b => if B b then 1 else 0) + e :=
  calc mean μ g ≤ mean μ fun b => (if B b then 1 else 0) + e := mean_mono _ fun b _ => (hg b).trans (by split_ifs <;> simp)
    _ = _ := by rw [mean_add, mean_const]
end Moulin.Engine.Sound
