import Gyre.Party.Many.Witness.Premises
import Gyre.Keyed.Proof.ServiceBase
/-! # The terms that the primitives set can be small, and two rules of the game in small cases -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Sizes Seed32 prims)
open Gyre.Party.Witness (toy)
open scoped ENNReal

/-- The toy functions, with identity keys that carry their seeds. -/
def seeded : Fixed := { toy with keygen := fun s => (s ++ zeros 2560, []) }
theorem hit {n : ℕ} {α : Type} (l : PMF α) {P : α → (Fin n → Fin 256) → Prop} (f : α → Fin n → Fin 256) (h : ∀ a s, P a s → s = f a) :
    (mean l fun a => mean (unif (Fin n → Fin 256)) fun s => ind (P a s)).toReal ≤ 1 / 256 ^ n := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun a _ => (mean_mono _ fun s _ => ind_mono (h a s)).trans ?_)
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
theorem padded {n k : ℕ} {s s' : Fin n → Fin 256} (e : List.ofFn s ++ zeros k = List.ofFn s' ++ zeros k) : s' = s :=
  (List.ofFn_injective (List.append_cancel_right e)).symm
set_option exponentiation.threshold 600 in
/-- Beside the sizes of the code, equal identity keys, one given link key and equal link keys are rare, and the KEM does not fail. -/
theorem rare (wide : Bool) (K : ℕ) : ∃ κ, Sizes κ ∧ alike (setup wide) κ ≤ 1 / 2 ^ 240 ∧ kemSpread κ ≤ 1 / 2 ^ 512 ∧
    (primitives (setup wide) κ K).clash ≤ 1 / 2 ^ 512 ∧ (primitives (setup wide) κ K).failure = 0 := by
  have s := Party.Witness.sizes
  have e : (1 : ℝ) / 256 ^ 64 = 1 / 2 ^ 512 := by norm_num
  refine ⟨seeded, ⟨s.kem, s.wraps, s.decap, fun t => ?_, s.sig⟩, ?_, Real.iSup_le (fun ek => ?_) (by positivity), ?_, ?_⟩
  · simp only [seeded, zeros, List.length_append, List.length_replicate, List.length_ofFn]
  · rw [alike, Keyed.pr_closed]
    simp only [prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, Keyed.dist_pure, mean_bind, mean_map, mean_pure]
    exact (mul_le_mul_of_nonneg_left (hit _ id fun _ _ => padded) (by positivity)).trans (show ((33 : ℕ) : ℝ) ^ 2 * _ ≤ _ by norm_num)
  · rw [Keyed.pr_closed]
    simp only [prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, Keyed.dist_pure, mean_bind, mean_map, mean_pure]
    rw [← mean_pure () fun _ => mean _ _, ← e]
    exact hit _ (fun _ => epsilon fun s : Seed => List.ofFn s ++ zeros 1504 = ek) fun _ s h =>
      padded ((epsilon_spec (p := fun s : Seed => List.ofFn s ++ zeros 1504 = ek) ⟨s, h⟩).trans h.symm)
  · rw [Records.Primitives.clash, Keyed.pr_closed]
    simp only [primitives, prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, Keyed.dist_pure, mean_bind, mean_map, mean_pure]
    exact e ▸ hit _ id fun _ _ => padded
  · simp [Keyed.Primitives.failure, Keyed.pr_closed, primitives, prims, seeded, toy, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, mean_bind,
      mean_map, ind]
/-- With nothing stored, an honest party signs an approval for each record name and each key that a caller can build, and the game notes it. -/
theorem endorses {p : Setup} (κ K ids g) (M : Machine) (links wide) (j : Fin p.N) (hj : j ∉ p.C) (r : Bytes) (hr : r.length = 64)
    (k : Rho × Vec 6 Fq) (hk : M.ends k.1) (m : Bytes) (hm : m.length < 2 ^ 62) : let O := oracles κ g
    answer κ K ids g M links wide (.endorse j r k m) ⟨[], [], [], [], [], []⟩ = (fun v : Seed =>
      (pure ((identity κ ids j (List.ofFn v)).sign O "gyre/approval" (O.digest 21 (r ++ keyName O k.1 k.2 ++ m))),
        ⟨[], [], [], [], [(j, r, k, m)], []⟩)) <$> sample (unif Seed) := by
  have : ¬ (j ∈ p.C ∨ r.length ≠ 64 ∨ ¬ M.ends k.1 ∨ 2 ^ 62 ≤ m.length) := by push Not; exact ⟨hj, hr, hk, hm⟩
  simp only [answer, this, if_false]
/-- Protection lasts while the logs of all processes are empty, whatever committees they have joined to give to, and it ends at a gift. -/
theorem protects {p : Setup} (root : Bytes) : (∀ s : State p Member Share, (∀ x ∈ s.procs, logOf x.member = []) → ¬ s.Broken logOf root) ∧
    ∀ j c job (x : Member) r, x.task.kind = .reshare → x.phase = .running r → r.locked → r.plan = .stop →
      (⟨[], [⟨j, 0, c, job, x⟩], [], [], [], [(0, root)]⟩ : State p Member Share).Broken logOf root :=
  ⟨fun _ h ⟨_, _, x, hx, hl⟩ => hl (h x (List.mem_of_getElem? hx)), fun _ _ _ _ _ k ph lk pl => ⟨0, by simp, _, rfl, by simp [logOf, gifted, ph, k, lk, pl]⟩⟩
end Gyre.Party.Many.Witness
