import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundBase
open MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf.Sl
open Classical Aeneas Aeneas.Std Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum}
theorem per_le (n m : ℕ) : ceilDiv n m ≤ n := by
  unfold ceilDiv
  rcases m with _ | m
  · simp
  · rcases n with _ | n
    · simp
    · exact Nat.div_le_of_le_mul (by simp; nlinarith)
theorem ks_of (P : Plan) (p : P.products ≤ 3900000) : P.k1 + P.k2 ≤ 4000 := by
  unfold Plan.k2 Plan.k1
  cases u : (List.range 17).argmin fun j => 2 ^ j + ceilDiv P.products (2 ^ j) with
  | none => simp at u
  | some a =>
    have := List.le_of_mem_argmin (a := 11) (by simp) u
    have : ceilDiv P.products (2 ^ 11) ≤ 1905 := by unfold ceilDiv; omega
    simp only [Option.getD_some]; omega
theorem attempts_le (h : ByteBlame.Road.Batch t) : t.attempts ≤ 32 := by obtain ⟨ok, b⟩ := h; cases t <;> simp_all [Task.Ok, Task.attempts]
theorem ks_small (h : QuorumFits c t) : t.plan.k1 + t.plan.k2 ≤ 4000 := ks_of _ (by
  obtain ⟨ok, b⟩ := h.batch; cases t <;> simp_all [Task.plan, Task.Ok]; omega)
theorem pack_small (h : QuorumFits c t) (z : t.slots ≠ 0) : 2 ≤ t.slots ∧ t.slots ≤ 128 ∧ polysPerUnit t ≤ 128 ∧ attemptGroups t ≤ 32 ∧ polysPerVector t ≤ 45056 ∧
    (plan t).k1 + (plan t).k2 ≤ 4000 ∧ t.candidates ≤ 64 := by
  have K := attempts_le h.batch
  have few : t.parties.card ≤ 128 := by simpa [Task.partyList] using Out.few h
  have k : 2 ≤ t.slots ∧ t.slots ≤ 128 := by
    obtain ⟨ok, b⟩ := h.batch
    rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> simp_all [Task.Ok, Task.slots, Task.parties]
    omega
  have c' : polysPerUnit t ≤ 128 := by unfold polysPerUnit ceilDiv; exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have T : attemptGroups t ≤ 32 := (per_le _ _).trans K
  have B : polysPerVector t ≤ 45056 := by unfold polysPerVector; nlinarith
  refine ⟨k.1, k.2, c', T, B, ks_of _ (by show max _ _ ≤ _; omega), ?_⟩
  unfold Task.candidates Task.audits; rw [if_neg z]; omega
def Little (x : Form) : Prop := x.length ≤ 5 ∧ ∀ y ∈ x, y.2 < 2 ^ 22
def Slim (t : MoulinMajority.Task G) : MoulinMajority.Field G → Prop
  | .sum _ x | .list x | .toCoordinator _ x => Little x | .echo _ _ _ x more => Little (x ++ more) | .deal b => Little (dealForm t b)
  | .batched _ x => x.2 < 2 ^ 22 ∧ x.2 ≠ 0 | .word k | .image k | .clear k => k < 2 ^ 22 | _ => True
theorem slim_fields (h : QuorumFits c t) {l : Link G} (e : l.task = t) (a : l.attempts ≤ 32) (b : l.live ≤ 32) (d : l.taken ≤ 32) :
    l.fields.length ≤ 4 ∧ ∀ f ∈ l.fields, Slim t f := by
  have ks := ks_small h
  have g (n) : t.groups n ≤ n := per_le _ _
  have g1 := g 2816
  have g2 := g (1536 * l.attempts)
  unfold Link.fields
  rw [e]
  split_ifs with z
  · refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Slim t f) ?_ (by simp)
    by_cases k0 : t.slots = 0
    swap
    · obtain ⟨k2, k1, -, T, -, ks', cd⟩ := pack_small h k0
      have K := attempts_le h.batch
      have cl : t.slots * openedIn t 11 < 2 ^ 22 := by
        have : openedIn t 11 = 244 * attemptGroups t := by simp [openedIn, Packed.ahead, zeroed]; omega
        rw [this]; nlinarith
      obtain ⟨-, u⟩ := h.batch
      revert cl cd ks' K k0
      rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, Task.slots, Task.attempts] at u ⊢
      intro K ks' cd cl
      simp only [Slim, Little]
      simp
      omega
    have df (b) : Little (dealForm t b) := by
      have p1 := per_le (t.plan.count t b).1 t.width
      have p2 := per_le (t.plan.count t b).2 t.width
      have : (t.plan.count t b).1 < 2 ^ 22 ∧ (t.plan.count t b).2 < 2 ^ 22 := by
        obtain ⟨ok, u⟩ := h.batch
        revert ks; cases t <;> cases b <;> simp_all [Task.plan, Task.Ok, Plan.count] <;> omega
      simp only [Little, dealForm]; simp; omega
    have K := attempts_le h.batch
    obtain ⟨-, u⟩ := h.batch
    revert ks g1 df K k0
    rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp [Task.rounds, checkRounds, Task.slots, Task.attempts] at u ⊢
    intro K g1 d0 d1 ks
    simp only [Slim, d0, d1]
    simp [Little]
    omega
  · refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Slim t f) ?_ (by simp)
    simp [onlineRounds, Slim, Little]; omega
end Refine.MoulinMajorityFull.Coordinator.Cf.Sl
