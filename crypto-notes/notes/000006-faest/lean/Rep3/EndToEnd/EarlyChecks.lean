import Rep3.EndToEnd.StreamLengths
/-! The number and the size of the checks of `checkWhen`, and the size of the circuit for plans that mask the first layers. -/
namespace Faest.Rep3.E2E.Paced
open Three Three.Checks
variable {full : List Product → Bool} {g : Nat}

theorem count_le (hf : ∀ ps, full ps → g ≤ packedSize ps) : ∀ (l : List Instr) ps, (∀ i ∈ l, i ≠ .check) →
    g * checkCount (checkWhen full ps l) ≤ packedSize ps + packedSize (products l)
  | [], _, _ => Nat.zero_le _
  | i :: l, ps, no => by
    have ih := fun qs => count_le hf l qs fun j k => no j (.tail _ k)
    rw [checkWhen, Sched.products_cons, Spend.packed_append, ← Nat.add_assoc, ← Spend.packed_append]
    split
    next c =>
      have := hf _ c
      have := ih []
      rw [count_other (no i (.head _)), count_check, Nat.mul_succ]
      rw [show packedSize [] = 0 from rfl] at this
      omega
    next => rw [count_other (no i (.head _))]; exact ih _

theorem early {cut : Scheduler} (hf : ∀ ps, full ps → g ≤ packedSize ps) {N : Netlist} (no : ∀ i ∈ cut N, i ≠ .check)
    (same : (products (cut N)).Perm (products (byRound N))) {c} (h : N.bits < g * (c + 1)) :
    Early (fun N => checkWhen full [] (cut N)) N c := by
  refine ⟨by rw [products_checkWhen, same.length_eq]; exact byRound_le N,
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := g) (Nat.lt_of_le_of_lt ?_ h))⟩
  refine Nat.le_trans (count_le hf _ [] no) ?_
  have := Reads.byRound_packed N
  have := Reads.bits_eq N
  rw [show packedSize (products (cut N)) = packedSize (products (byRound N)) from (same.map _).sum_nat, show packedSize [] = 0 from rfl]
  omega

theorem turns_small (N : Netlist) : ∀ j ∈ (byRound N).flatMap turns, j ≠ .check ∧ j.products.length ≤ 2 ^ 28 := fun j m => by
  obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m
  rcases mem_turns m with ⟨rfl, -, e⟩ | ⟨_, _, -, rfl, e, -⟩
  · exact ⟨(List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => nofun, List.forall_mem_map.2 fun _ _ => nofun⟩ :
      ∀ i ∈ byRound N, i ≠ .check) _ hi, e ▸ Nat.zero_le _⟩
  · exact ⟨nofun, Nat.le_trans e (by decide)⟩

theorem bits_le {N : Netlist} (h : N.length ≤ 1) : N.bits ≤ 256 := by
  match N, h with
  | [], _ => exact Nat.zero_le _
  | [g], _ => show g.2.bits + 0 ≤ _; unfold Gate.bits; cases g.2.field <;> split <;> decide

theorem masked_append (w) : ∀ (p q : List Bool) k, maskedCost w (p ++ q) k = maskedCost w p k + maskedCost w q (k + (p.length + p.count true))
  | [], _, _ => (Nat.zero_add _).symm
  | false :: p, q, k => by
    rw [List.cons_append, maskedCost, maskedCost, masked_append w p, Nat.add_assoc _ (maskedCost ..), show k + 1 + _ = k + _ from ?_]
    simp; omega
  | true :: p, q, k => by
    rw [List.cons_append, maskedCost, maskedCost, masked_append w p, Nat.add_assoc _ (maskedCost ..), show k + 2 + _ = k + _ from ?_]
    simp; omega

theorem direct_le (w) : ∀ d k, planCost w (.replicate d .direct) k ≤ maskedCost w (.replicate d false) k
  | 0, _ => Nat.le_refl _
  | d + 1, k => Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (direct_le w d (k + 1))

/-- Masks on fewer layers cost less. -/
theorem partly_le (w) (p : List Bool) (d) : planCost w (.masked p :: .replicate d .direct) 0 ≤ maskedCost w (p ++ .replicate d false) 0 :=
  masked_append .. ▸ Nat.add_le_add_left (direct_le ..) _

theorem circuit_le {s T sk} (hl : s.params.lam = 128) (P : Presigner (faest s T sk)) (iv) : Few (P.circuit iv)
    (P.batch.size * (planCost (sessionBoxes s.params) (P.plan iv) 0 + (624 * 54410 + 2 ^ 20) + 2688) + (planCost keyBoxes (P.plan iv) 0 + 256)) := by
  refine (Few.bind (m := 128 * 7 * 3 * P.batch.size) (by split; exact Few.timesKeys; exact Few.pure) fun _ => (Few.forestCircuit' hl).bind fun _ =>
    (Few.each (n := 624 * 54410 + 2 ^ 20) (fun _ => (Few.session' hl P).mono (by split <;> decide)) _).bind fun _ =>
      (Few.mulField.bind fun _ => Few.mulField).map).mono ?_
  rw [List.length_range]
  simp only [Nat.mul_add P.batch.size]
  omega

theorem batch_lt {x y z : Nat} (a : x < 2 ^ 27 * z) (b : y ≤ 2 ^ 18) : 1024 * x + (y + 256) < 2 ^ 27 * (1024 * z + 1) := by
  rw [Nat.mul_add, Nat.mul_left_comm]
  generalize 2 ^ 27 * z = w at *
  omega

/-! ## The size of each check, for any plan -/

def Admits (L : Listing) : Prop := ∀ branch, L.Branch branch → Spend.Admitted [] branch

namespace Admits
variable {L : Listing}

theorem done : Admits .done := fun _ k => by cases k; trivial

theorem step {i next} (e : Spend.pend [] i = []) (h : ∀ v, Admits (next v)) : Admits (.step i next) := fun _ k => by
  cases k with | step v _ k => exact ⟨fun _ => by decide, by rw [e]; exact h v _ k⟩

theorem draw {k js} (h : Admits L) : Admits (.drawElements k js L) := by
  suffices ∀ l : List Nat, Admits (.draw l L) from this _
  intro l
  induction l with
  | nil => exact h
  | cons _ _ ih => exact step rfl fun _ => ih

theorem blocks_le {ps qs : List Product} (a : packedSize ps ≤ 2 ^ 31) (b : qs.length ≤ 2 ^ 28) : (single (ps ++ qs)).blocks ≤ 2 ^ 20 := by
  have := Spend.packed_le qs
  have := Plans.large_le ps
  have := Plans.large_le (ps ++ qs)
  rw [single_blocks, List.length_append]
  rw [Spend.packed_append] at *
  omega

theorem body (hf : Paces full) {r} (ok : Spend.Admitted [] r) : ∀ (l : List Instr) ps, packedSize ps ≤ 2 ^ 31 →
    (∀ i ∈ l, i ≠ .check ∧ i.products.length ≤ 2 ^ 28) → Spend.Admitted ps (checkWhen full ps l ++ .check :: r)
  | [], _, u, _ => ⟨fun _ => by simpa using blocks_le (qs := []) u (Nat.zero_le _), ok⟩
  | i :: l, ps, u, h => by
    obtain ⟨no, few⟩ := h i (.head _)
    have e : Spend.pend ps i = ps ++ i.products := by cases i <;> first | rfl | exact absurd rfl no
    rw [checkWhen]
    split
    · exact ⟨(absurd · no), e ▸ ⟨fun _ => blocks_le u few, body hf ok l [] (Nat.zero_le _) fun j k => h j (.tail _ k)⟩⟩
    next c => exact ⟨(absurd · no), by rw [e]; exact body hf ok l _ (Nat.le_of_not_lt fun x => c ((hf _).2 x)) fun j k => h j (.tail _ k)⟩

variable {cut : Scheduler} (hf : Paces full) (small : ∀ N, ∀ i ∈ cut N, i ≠ .check ∧ i.products.length ≤ 2 ^ 28)
include hf small

theorem compute {α stage} {b : Build α} {next} (h : ∀ a, Admits (next a)) :
    Admits (.compute (fun N => checkWhen full [] (cut N)) stage b next) := by
  intro _ k
  obtain ⟨r, hr, rfl⟩ := Reads.branch_seq k
  rw [List.append_assoc]
  exact body hf (h _ r hr) _ [] (Nat.zero_le _) (small _)

theorem presign {s T sk} (P : Presigner (faest s T sk)) (hs : P.sched = fun N => checkWhen full [] (cut N)) : Admits P.listing := by
  rw [Presigner.listing, hs]
  refine draw (step rfl fun _ => draw (compute hf small fun _ => step rfl fun _ => ?_))
  split
  · exact done
  refine step rfl fun _ => step rfl fun _ => ?_
  dsimp only
  unfold Presigner.tickets
  split
  · exact step rfl fun _ => step rfl fun _ => done
  · rw [hs]; exact compute hf small fun _ => step rfl fun _ => done

end Admits
end Faest.Rep3.E2E.Paced
