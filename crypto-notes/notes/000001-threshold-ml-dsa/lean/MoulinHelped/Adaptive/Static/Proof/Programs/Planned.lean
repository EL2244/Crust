-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.Planned`.
import MoulinHelped.Adaptive.Static.Proof.Check.Sized
import MoulinHelped.Adaptive.Static.Proof.Programs.Rules
import MoulinHelped.Adaptive.Static.Proof.Programs.Within
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β : Type}

theorem Program.Within.mono' {p : Program Affine β} {top n : Bool → ℕ} {s cl pr : ℕ} {last last' : β → Prop}
    (h : p.Within top last n s cl pr) (hl : ∀ b, last b → last' b) : p.Within top last' n s cl pr := by
  induction p generalizing n s cl pr with
  | done b => exact hl b h
  | fail => trivial
  | step c k ih =>
    simp only [Within] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun y hy => ih _ (h.2.2.2.2.2.2 y hy)⟩
theorem dataSub_le {n top : Bool → ℕ} (h : ∀ b, n b ≤ top b) : dataSub n ≤ belowSub top := by
  rw [dataSub, Submodule.span_le]
  rintro x (rfl | ⟨b, k, hk, rfl⟩)
  · exact one_mem_below top
  · exact below_cell (lt_of_lt_of_le hk (h b))
theorem live_lt_cands (t : Task G) (r : Broadcast G) (ht : 0 < t.attempts) (k : ℕ) : candidateOf t r k < t.candidates := by
  unfold candidateOf
  rw [List.getD_eq_getElem?_getD]
  rcases h : ((List.range t.candidates).filter (· ∉ r.audited))[k]? with _ | a
  · simp [Task.candidates]; omega
  · have := List.mem_of_getElem? h
    simp only [List.mem_filter, List.mem_range] at this
    simpa using this.1
theorem live_lt (t : Task G) (r : Broadcast G) (ht : 0 < t.attempts) (k : ℕ) (hk : t.slots = 0 := by rfl) : candidateOf t r k < 2 * t.attempts :=
  Task.cands_plain hk ▸ live_lt_cands t r ht k

theorem within_of_shape {p : Program Affine (Outputs Affine)} {top n m : Bool → ℕ} {cl pr cl' pr' a e : ℕ} {A B : Submodule Moulin.Fp Affine}
    {lastU : Outputs Affine → Prop} {last : Outputs Affine → Prop}
    (hu : p.Uses lastU 20 (2 ^ 21) cl pr m) (hr : p.Reads (fun _ B out => ∀ x k, out.shared x k ∈ B ⊔ spareSub a e) A B)
    (hc : cl ≤ cl') (hp : pr ≤ pr') (he : e ≤ top true)
    (hn : ∀ b, n b ≤ top b) (hm : ∀ b, m b ≤ top b - n b) (hA : A ≤ belowSub top)
    (hB : B ≤ belowSub (if · then top true else 0))
    (hl : ∀ out, lastU out → (∀ x k, Below (if · then top true else 0) (out.shared x k)) → last out) :
    p.Within top last n 20 cl' pr' := by
  have hs : spareSub a e ≤ belowSub (if · then top true else 0) := by
    rw [spareSub, Submodule.span_le]
    rintro x ⟨k, -, hk, rfl⟩
    exact below_cell (hk.trans_le he)
  refine (withinOf p top n 20 (2 ^ 21) cl' pr' A B lastU (fun out => ∀ x k, Below (if · then top true else 0) (out.shared x k))
    hn le_rfl (hu.mono le_rfl le_rfl hc hp hm fun _ h => h) (hr.mono le_rfl le_rfl fun C D C' D' out _ hD h hB' x k =>
      sup_le (hD.trans hB') hs (h x k)) hA hB).mono' fun out h => hl out h.1 h.2

theorem planned_of (hm : ShapeMake) (hb : ShapeBatch) : Planned := by
  intro G hG t ht hk
  have hs := Task.sized t ht
  cases t with
  | batch S key K =>
    obtain ⟨K, k, w, T⟩ := K
    have hT : (8 + 8 * #(Task.batch S key ⟨K, k, w, T⟩ : Task G).signers) * K ≤ (8 + 8 * 128) * 32 :=
      Nat.mul_le_mul (by have := Task.keepers_le hG ht; omega) ht.2.2.2.2.1
    obtain ⟨-, -, -, h4, h32, -⟩ := ht
    refine ⟨hs, ?_, ?_, fun y r => ?_, hk⟩
    · have := hs.2.2.2
      simp only [Task.plan, Plan.count, Task.macCount, Task.attempts] at this ⊢; norm_num; omega
    · simp only [Task.plan, Task.macCount, Task.attempts]; omega
    · have hl := fun i => live_lt (Task.batch S key ⟨K, k, w, T⟩) r (by simp [Task.attempts]; omega) i hk
      obtain ⟨u, rd⟩ := hb (Task.batch S key ⟨K, k, w, T⟩).row y K (candidateOf (Task.batch S key ⟨K, k, w, T⟩) r) h4 h32 (by simpa [Task.attempts] using hl)
      simp only [Task.plan, Task.macCount, Task.attempts]
      refine within_of_shape u rd le_rfl (by omega) le_rfl (fun b => by cases b <;> simp [Plan.start]; omega)
        (fun b => by cases b <;> simp [Plan.start]; omega)
        (dataSub_le fun b => by cases b <;> simp; omega) (dataSub_le fun b => by cases b <;> simp; omega)
        fun out h1 h2 => ⟨by simpa using h2, by simpa [Task.attempts] using h1⟩
  | keygen ρ =>
    refine ⟨hs, ?_, ?_, fun y r => ?_, hk⟩
    · have := hs.2.2.2
      simp only [Task.plan, Plan.count] at this ⊢; norm_num; omega
    · simp [Task.plan, Task.attempts]
    · obtain ⟨u, rd⟩ := hm (Task.keygen (G := G) ρ).row y
      show (keygenProgram (Task.keygen (G := G) ρ).row (cell true) (signsOf y)).Within (fun b => if b then 13171 else 30984 + 6151) _
        (fun b => if b then 5665 else 30984) 20 (2 ^ 22 - 30984) (44305 - 30984)
      refine within_of_shape u rd le_rfl (by norm_num) le_rfl (fun b => by cases b <;> simp) (fun b => by cases b <;> simp)
        (dataSub_le fun b => by cases b <;> simp) (dataSub_le fun b => by cases b <;> simp)
        fun out h1 h2 => ⟨h2, fun τ hτ => by simp [h1 τ] at hτ⟩
  | reshare S key ρ =>
    refine ⟨hs, ?_, ?_, fun y r => ?_, hk⟩
    · simp only [Task.plan, Plan.count]; norm_num
    · simp [Task.plan, Task.attempts]
    · obtain ⟨u, rd⟩ := hm (Task.reshare (G := G) S key ρ).row y
      show (keygenProgram (Task.reshare (G := G) S key ρ).row (cell true) (signsOf y)).Within (fun b => if b then 13171 else 30984 + 6151) _
        (fun b => if b then 5665 else 30984) 20 (2 ^ 22 - 30984) (44305 - 30984)
      refine within_of_shape u rd le_rfl (by norm_num) le_rfl (fun b => by cases b <;> simp) (fun b => by cases b <;> simp)
        (dataSub_le fun b => by cases b <;> simp) (dataSub_le fun b => by cases b <;> simp)
        fun out h1 h2 => ⟨h2, fun τ hτ => by simp [h1 τ] at hτ⟩
end MoulinHelped.Adaptive
