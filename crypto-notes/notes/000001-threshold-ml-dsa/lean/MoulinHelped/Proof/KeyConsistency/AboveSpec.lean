import MoulinHelped.Proof.KeyConsistency.Plan
open MoulinMajority
noncomputable section
namespace MoulinHelped
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def State.Agrees (s : State G) (key : KeyInfo) (v : Vals) : Prop := ∃ c : ℕ → Vals, c 0 = v ∧
  ∀ j ∈ G.members key.committee \ G.corrupt, ∀ y, (j, key, y) ∈ s.stored → y = curve (G.f key.committee) c (G.point j)
def Tagged (v : Vals) : Prop := byCoef (369, 81) (fun b => shareBlock v b * tagKey v - tagAt v b) = 0
def State.Anchored (s : State G) (of : ℕ) (u : Vals) : Prop :=
  ∀ x ∈ s.stored, x.2.1.keyNo = of → ∀ a ∈ s.runs, a.own.1 = x.2.1.runNo → a.party = x.1 → a.transcript.task matches .keygen _ →
    ∃ c : ℕ → Vals, c 0 = u ∧ ∀ b ∈ s.runs, b.own.1 = x.2.1.runNo → b.transcript.task matches .keygen _ →
      cut (2944, 1280) (x.2.2 - keyWithMasks a.own.2 + keyWithMasks b.own.2) = curve (G.f x.2.1.committee) c (G.point b.party)
def State.Split (s : State G) : Prop :=
  ∃ of, ¬ ∃ v, Tagged v ∧ s.Anchored of (cut (2944, 1280) v) ∧ ∀ x ∈ s.stored, x.2.1.keyNo = of → s.Agrees x.2.1 v
def State.SharesAgree (s : State G) (key : KeyInfo) (u : Vals) : Prop := ∃ c : ℕ → Vals, c 0 = u ∧
  ∀ j ∈ G.members key.committee \ G.corrupt, ∀ y, (j, key, y) ∈ s.stored → cut (2944, 1280) y = curve (G.f key.committee) c (G.point j)
def State.SplitShares (s : State G) : Prop :=
  ∃ of, ¬ ∃ u, s.Anchored of u ∧ ∀ x ∈ s.stored, x.2.1.keyNo = of → s.SharesAgree x.2.1 u

def State.BrokenAt (g : Oracles) (s : State G) : Prop :=
  ∃ of, ¬ ∃ k, ∀ x ∈ s.reports, x.2.keyNo = of → s.Consistent (g (.a x.2.rho)) x.2 k

def payOn (g : Oracles) (E : State G → Prop) : Pay (later G g) Unit := fun _ s => if s.2 then 0 else if E s.1 then 1 else 0
def afterEngine (g : Oracles) (A : Adversary G Unit) (E : State G → Prop) : ℝ≥0∞ :=
  worth Task.plan (mode' Task.plan (later G g) true World.ideal G.maxRuns) (payOn g E) (A ()) (GameState.init.2, false)
def KeySplits : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok →
  upper g inconsistent A ≤ afterEngine g A State.Split + afterEngine g A fun s => s.BrokenAt g ∧ ¬ s.Split
def HandsSplit : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok → afterEngine g A State.Split ≤ G.maxRuns / 2 ^ 336
def KeyFamily : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok → (G.maxKeys = 0 ∨ Up.Good g) →
  afterEngine g A (fun s => s.BrokenAt g ∧ ¬ s.Split) ≤ G.maxKeys * (3 / 2 ^ 148)

theorem keyAbove_of (splits : KeySplits) (hands : HandsSplit) (family : KeyFamily) : KeyAbove := fun G g A ok h =>
  (splits G g A ok).trans (add_le_add (hands G g A ok) (family G g A ok h))

namespace Fast.Key
theorem cut_curve (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : cut n (curve f c e) = curve f (fun k => cut n (c k)) e := by
  funext i
  simp only [cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp

theorem sharesAgree_of {s : State G} {key : KeyInfo} {v : Vals} (h : s.Agrees key v) : s.SharesAgree key (cut (2944, 1280) v) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨fun k => cut (2944, 1280) (c k), rfl, fun j hj y hy => by rw [hc j hj y hy, cut_curve]⟩
theorem split_of_shares {s : State G} (h : s.SplitShares) : s.Split := by
  obtain ⟨of, hn⟩ := h
  exact ⟨of, fun ⟨v, _, ha, hv⟩ => hn ⟨cut (2944, 1280) v, ha, fun x hx ho => sharesAgree_of (hv x hx ho)⟩⟩
end Fast.Key
end MoulinHelped
