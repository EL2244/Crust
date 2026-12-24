import AllLive.Proof.Plan.Box
import Rime.Proof.Box.ManyLate
/-! # Laws for the late draw of nonces: a nonce by its image, the bit it gives, and its law given the bit -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
variable {α β γ : Type} {n : ℕ}

/-- The law of `y` when `(y, b)` is drawn from `p` and `k`, given that `b` takes the value `v`. -/
def post (p : PMF α) (k : α → PMF β) (v : β) : PMF α := (given (p.bind fun y => (k y).map (y, ·)) (·.2 = v)).map (·.1)
theorem mean_post (p : PMF α) (k : α → PMF β) (G : β → α → ℝ≥0∞) :
    mean p (fun y => mean (k y) fun b => G b y) = mean (p.bind k) fun b => mean (post p k b) (G b) := by
  have e := Rime.Core.split_at (p.bind fun y => (k y).map (y, ·)) Prod.snd fun _ z => PMF.pure z
  simp only [PMF.bind_pure] at e
  have l : mean p (fun y => mean (k y) fun b => G b y) = mean (p.bind fun y => (k y).map (y, ·)) fun z => G z.2 z.1 := by
    simp only [mean_bind, mean_map]
  have m : (p.bind fun y => (k y).map (y, ·)).map Prod.snd = p.bind k := by
    simp only [PMF.map_bind, PMF.map_comp]; congr 1; funext y; exact PMF.map_id _
  rw [l, e, mean_bind, m]
  refine mean_congr _ fun b hb => ?_
  rw [post, mean_map]
  have ne : ∃ z ∈ {z : α × β | z.2 = b}, z ∈ (p.bind fun y => (k y).map (y, ·)).support := by
    rw [← m, PMF.mem_support_map_iff] at hb; obtain ⟨z, hz, e⟩ := hb; exact ⟨z, e, hz⟩
  refine mean_congr _ fun z hz => ?_
  have := Rime.Core.given_mem (by obtain ⟨z, h1, h2⟩ := ne; exact ⟨z, h1, (PMF.mem_support_iff _ _).1 h2⟩) hz
  rw [this]
/-- The joint law of a draw and its bit. -/
def joint (p : PMF α) (k : α → PMF β) : PMF (α × β) := p.bind fun y => (k y).map (y, ·)
theorem joint_snd (p : PMF α) (k : α → PMF β) : (joint p k).map Prod.snd = p.bind k := by
  simp only [joint, PMF.map_bind, PMF.map_comp]; congr 1; funext y; exact PMF.map_id _
theorem joint_split (p : PMF α) (k : α → PMF β) :
    joint p k = (p.bind k).bind fun b => given (joint p k) (·.2 = b) := by
  have e := Rime.Core.split_at (joint p k) Prod.snd fun _ z => PMF.pure z
  simp only [PMF.bind_pure] at e; rw [joint_snd] at e; exact e
theorem given_snd {p : PMF α} {k : α → PMF β} {b : β} (hb : b ∈ (p.bind k).support) {z : α × β}
    (hz : z ∈ (given (joint p k) (·.2 = b)).support) : z.2 = b := by
  rw [← joint_snd, PMF.mem_support_map_iff] at hb
  obtain ⟨z', h1, h2⟩ := hb
  exact Rime.Core.given_mem ⟨z', h2, (PMF.mem_support_iff _ _).1 h1⟩ hz
/-- Independent draws and their bits. -/
theorem mean_post_each (p : Fin n → PMF α) (k : Fin n → α → PMF β) (G : (Fin n → β) → (Fin n → α) → ℝ≥0∞) :
    mean (each n p) (fun y => mean (each n fun i => k i (y i)) fun b => G b y) =
    mean (each n fun i => (p i).bind (k i)) fun b => mean (each n fun i => post (p i) (k i) (b i)) (G b) := by
  have j := Rime.Core.Late.mean_each_two p k (fun _ a b => (a, b)) fun z => G (fun i => (z i).2) (fun i => (z i).1)
  rw [← j]
  have s : (each n fun m => (p m).bind fun a => (k m a).map fun b => (a, b)) =
      each n fun i => ((p i).bind (k i)).bind fun b => (given (joint (p i) (k i)) (·.2 = b)).map id := by
    congr 1; funext i; simp only [PMF.map_id]; exact joint_split (p i) (k i)
  rw [s, Rime.Core.Late.mean_each_two]
  refine mean_congr _ fun b hb => ?_
  have e : (each n fun i => post (p i) (k i) (b i)) = (each n fun i => given (joint (p i) (k i)) (·.2 = b i)).map fun z i => (z i).1 :=
    Rime.Core.each_pmf_map _ _
  rw [e, mean_map]
  refine mean_congr _ fun z hz => ?_
  congr 1; funext i; exact given_snd (Rime.Core.mem_support_each hb i) (Rime.Core.mem_support_each hz i)
end AllLive.Proof.Late
