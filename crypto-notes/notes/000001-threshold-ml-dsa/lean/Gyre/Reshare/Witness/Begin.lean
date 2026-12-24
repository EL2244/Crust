import Gyre.Reshare.Witness.Drive
/-! # Starting a batch: processes, dealings and tests -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- The honest members of a committee. -/
def honest (c : Committee p) : Finset (Party p) := c.members \ p.C
theorem mem_honest {c : Committee p} {i} : i ∈ honest c ↔ i ∈ c.members ∧ i ∉ p.C := mem_sdiff
/-- The list that names a new process, from number base on, for each honest member of c. -/
def listing (c : Committee p) (base : ℕ) : Members p := fun j =>
  if j ∈ honest c then some (base + (honest c).toList.idxOf j) else none
def fresh (task : Task p) (j : Party p) : Proc p := ⟨j, task, none, [], false, none⟩
theorem starts (task : Task p) (L : List (Party p)) (hL : ∀ i ∈ L, i ∉ p.C ∧ i ∈ task.com.members) (ok : task.Ok) (s : State p)
    (hl : s.procs.length + L.length ≤ p.procs) (hs : ∀ n ∈ task.name, ∀ i ∈ L, (s.stored i n).isSome) :
    Later Γ H E ω s { s with procs := s.procs ++ L.map (fresh task) } := by
  induction L generalizing s with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons i L ih =>
    simp only [List.length_cons] at hl
    refine .head (next_start i task (hL i (by simp)).1 (by omega) ok (hL i (by simp)).2 fun n hn => hs n hn i (by simp)) ?_
    simpa [fresh] using ih (fun j hj => hL j (by simp [hj])) { s with procs := s.procs ++ [fresh task i] } (by simp; omega)
      fun n hn j hj => hs n hn j (by simp [hj])
theorem at_fresh (task : Task p) (c : Committee p) (s : State p) : At (listing c s.procs.length)
    { s with procs := s.procs ++ (honest c).toList.map (fresh task) } (honest c) (fresh task) := fun j hj => by
  refine ⟨_, if_pos hj, ?_, rfl⟩
  have h : j ∈ (honest c).toList := mem_toList.2 hj
  simp [List.getElem?_append_right, List.getElem?_idxOf h]
/-- The batch in which all honest members deal, each with the challenge 0. -/
def whole (ω : Coins p) (task : Task p) (M : Members p) : Bat p where
  task := task
  M := M
  D := honest task.com
  h i := if i ∈ honest task.com then some (header (rowsOf (task, M)) (dealt ω task.com ((M i).getD 0)) 0) else none
  own i := some (header (rowsOf (task, M)) (dealt ω task.com ((M i).getD 0)) 0)
  plain _ hi := ⟨_, if_pos hi, rfl⟩
theorem total_at (c : Committee p) (γ : Ext Fq) (d : Rows p (Poly p)) (j : Party p) :
    ∑ e, c.point j ^ e.val • total γ (fun t => d t e) = total γ fun t => c.at (d t) j := by
  have h (t : ℕ) : nth (fun t => c.at (d t) j) t = ∑ e : Fin (p.f + 1), c.point j ^ e.val * nth (fun t => d t e) t := by
    unfold nth; split <;> simp [Committee.at, mul_comm]
  funext k
  simp only [total, Ext.read, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h, mul_add, sum_add_distrib, mul_sum,
    sum_mul, mul_assoc]
  rw [sum_comm]
theorem listing_some {c : Committee p} {n : ℕ} {i} : (listing c n i).isSome ↔ i ∈ honest c := by
  unfold listing; split <;> simp_all
/-- All honest members of the task's committee start, deal and test. -/
theorem begin {Nx : State p → State p → Prop} (hN : ∀ s s', Next Γ H E ω s s' → Nx s s') (task : Task p) (ok : task.Ok)
    (hT : task.com.T ≤ #(honest task.com)) (hcap : #(honest task.com) ≤ task.com.T + task.com.f)
    (hl : s.procs.length + #(honest task.com) ≤ p.procs)
    (hs : ∀ n ∈ task.name, ∀ i ∈ honest task.com, (s.stored i n).isSome) :
    ∃ s', Relation.ReflTransGen Nx s s' ∧ Mono Γ H E ω s s' ∧ s'.procs.length = s.procs.length + #(honest task.com) ∧
      At (listing task.com s.procs.length) s' (honest task.com) ((whole ω task (listing task.com s.procs.length)).proc []) := by
  set M := listing task.com s.procs.length
  have hh {i} (hi : i ∈ honest task.com) : i ∉ p.C := (mem_honest.1 hi).2
  have hsz : #{i | (M i).isSome} = #(honest task.com) := by
    congr 1; ext i; simp [M, listing_some]
  have l₀ := Relation.ReflTransGen.mono hN _ _ (starts (Γ := Γ) (H := H) (E := E) (ω := ω) task (honest task.com).toList
    (fun i hi => ⟨hh (mem_toList.1 hi), (mem_honest.1 (mem_toList.1 hi)).1⟩) ok s
    (by simpa using hl) fun n hn i hi => hs n hn i (mem_toList.1 hi))
  have hM : task.com.T ≤ #{i | (M i).isSome} := hsz ▸ hT
  have hM' : #{i | (M i).isSome} ≤ task.com.T + task.com.f := hsz ▸ hcap
  have h0 : ∀ i, (M i).isSome → i ∈ task.com.members := fun i hi => (mem_honest.1 (listing_some.1 hi)).1
  obtain ⟨s₁, l₁, m₁, f₁, t₁, -⟩ := each_member (M := M) (Nx := Nx) (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun _ _ => True)
    (b := fun j => ⟨j, task, some M, [], false, (whole ω task M).own j⟩) (fun _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun s' j hj n _ mid e hn => by
      have h5 : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s'.procs[m]?, y.party = i ∧ y.task = task := fun i hi m hm => by
        have hiM : i ∈ honest task.com := listing_some.1 (show (M i).isSome from by rw [Option.mem_def.1 hm]; rfl)
        obtain ⟨m', e', y, hy, h⟩ := mid i hiM
        obtain rfl : m' = m := Option.some.inj ((Option.mem_def.1 e').symm.trans hm)
        exact ⟨y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
      refine ⟨_, .single (hN _ _ (next_deal 0 hn rfl e h0 hM hM' h5)), mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, ?_⟩
      simp only [whole, e, fresh, Option.getD_some]) (show At M _ _ _ from at_fresh task task.com s)
  obtain ⟨s₂, l₂, m₂, f₂, t₂, -⟩ := each_member (M := M) (Nx := Nx) (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun _ _ => True)
    (b := (whole ω task M).proc []) (fun _ => rfl) (fun _ _ _ _ _ => trivial) (fun s' j hj n _ mid e hn => by
      refine ⟨_, .single (hN _ _ (next_test ⟨hn, rfl⟩ rfl (honest task.com) (whole ω task M).h rfl hj hT (fun _ => hh) fun i => ?_)),
        mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, rfl⟩
      split
      · rename_i hi
        obtain ⟨m, e', y, hy, h⟩ := mid i hi
        refine ⟨by rw [Option.mem_def.1 e']; rfl, _, if_pos hi, ?_, ?_⟩
        · rw [if_neg (hh hi)]
          exact ⟨m, e', y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
        · simp only [pointsOf, whole, if_pos hi, header, Option.bind_some, Option.elim_some]
          exact total_at ..
      · rename_i hi; exact if_neg hi) t₁
  exact ⟨s₂, l₀.trans (l₁.trans l₂), .trans (b := { s with procs := s.procs ++ (honest task.com).toList.map (fresh task) })
    (mono_of (fun _ h => h) rfl (fun _ h => h) rfl) (m₁.trans m₂),
    by rw [f₂.1, f₁.1]; simp, t₂⟩
end Gyre.Reshare.Witness
