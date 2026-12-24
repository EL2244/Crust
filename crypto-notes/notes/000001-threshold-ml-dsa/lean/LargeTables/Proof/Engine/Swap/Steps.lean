import LargeTables.Proof.Engine.Swap.Roots

/-! One step of the recursion reads the wires of earlier rounds only. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}
variable {B B' : G.H → G.Drafts} {ρ : G.Rg} {r : ℕ}

theorem Ready.mono {r' : ℕ} (le : r ≤ r') {x : G.Held ρ} (hx : Ready Pr r ρ x) : Ready Pr r' ρ x := by
  cases x <;> first | exact le_trans hx le | exact ⟨hx.1, hx.2.trans le⟩ | exact hx
theorem reads_ready {r' : ℕ} {S : Finset G.σ} {t : G.Term ρ} (a : Pr.Reads r' S t) (le : r' ≤ r + 1) : t.In (Ready Pr r) := by
  cases t with
  | prod x w => exact fun t ht => Nat.le_of_lt_succ ((a t ht).2.1.trans_le le)
  | lifted l c => have b : Pr.liftRound l ≠ 0 ∧ Pr.liftRound l ≤ r := ⟨a.1, Nat.le_of_lt_succ (a.2.1.trans_le le)⟩; exact ⟨b, b, b⟩
variable (Pr e) in
/-- The changes of points agree on the wires that are ready. -/
def Agr (r : ℕ) (B B' : G.H → G.Drafts) : Prop := ∀ j ρ x, Ready Pr r ρ x → Pr.moved (B j) (e j) ρ x = Pr.moved (B' j) (e j) ρ x
variable (C Pr) in
def Near (r : ℕ) (y y' : G.H → G.Pts) : Prop := ∀ j ∉ C, ∀ ρ x, Ready Pr r ρ x → y j ρ x = y' j ρ x
theorem agr_zero (g : Pr.Good) (B B' : G.H → G.Drafts) : Agr Pr e 0 B B' := by
  intro j ρ x hx
  cases x with
  | prog x =>
    have w := (g.wires ρ x).2.2
    simp only [Ready, Setting.Program.round] at hx
    simp only [moved]
    cases c : Pr.role ρ x <;> simp only [c] at hx w ⊢ <;> first | rfl | omega
  | seed l => exact absurd (Nat.le_zero.1 hx.2) hx.1
  | root l | iota l => rfl
  | _ => exact hx.elim

section
variable (g : Pr.Good) (sub : C ⊆ C') (a : Agr Pr e r B B') (n : Near C Pr r y y')
include a n
theorem after_eq {j} (hj : j ∉ C) : ∀ ρ x, Ready Pr r ρ x → after Pr y e B j ρ x = after Pr y' e B' j ρ x := fun ρ x hx => by
  simp only [after, Pi.add_apply, a j ρ x hx, n j hj ρ x hx]
theorem form_eq {j} (hj : j ∉ C) {φ : G.Form ρ} (hφ : ∀ t ∈ φ, t.In (Ready Pr r)) :
    Form.at φ (after Pr y e B j) = Form.at φ (after Pr y' e B' j) ∧ Form.at φ (y j) = Form.at φ (y' j) :=
  ⟨Form.at_congr hφ (after_eq a n hj), Form.at_congr hφ (n j hj)⟩
include g sub
theorem cover_eq {t : G.Cover ρ} (le : ∀ r' φ, Pr.cover ρ t = some (r', φ) → r' ≤ r + 1) : cover C' Pr y e B ρ t = cover C' Pr y' e B' ρ t := by
  funext j; simp only [cover]; split_ifs with c
  · rfl
  rcases e' : Pr.cover ρ t with _ | ⟨r', φ⟩
  · rfl
  · have := form_eq a n (fun x => c (sub x)) fun t ht => reads_ready ((g.covers ρ _ r' φ e').2.2.2 t ht) (le r' φ e')
    simp only [Option.map_some, this.1, this.2]
theorem rise_eq {w u} (hu : Pr.value ρ w = some u) (le : Pr.round u.wire ≤ r + 1) : rise C C' Pr y e B ρ u = rise C C' Pr y' e B' ρ u := by
  obtain ⟨-, -, -, -, rd, cv⟩ := g.values ρ w u hu
  unfold rise
  cases c : u.how with
  | values l =>
    refine sum_congr rfl fun j hj => congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have := form_eq a n (mem_compl.1 hj) (φ := [t.2.2]) (List.forall_mem_singleton.2 (reads_ready (rd t (by rw [c]; exact ht)) le))
    rw [this.1, this.2]
  | elements l =>
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    obtain ⟨φ, hφ⟩ := cv l c t ht
    rw [cover_eq g sub a n fun r' φ' e' => by rw [hφ] at e'; cases e'; exact le]
theorem slots_eq {x : G.Wire ρ} (le : Pr.round x ≤ r + 1) : slots C C' Pr y e δ h B ρ x = slots C C' Pr y' e δ h B' ρ x := by
  unfold slots
  cases Pr.role ρ x with
  | kept _ => ?_
  | _ => rfl
  refine congrArg (-h.1 ρ x + ·) (sum_congr rfl fun w _ => ?_)
  rcases c : Pr.value ρ w with _ | u
  · rfl
  · simp only [Option.map_some, Option.getD_some]; split_ifs with c'
    exacts [by rw [rise_eq g sub a n c (c' ▸ le)], rfl]
theorem bits_eq {l : G.Lift ρ} (le : Pr.liftRound l ≤ r + 1) : bits C' Pr y e B ρ l = bits C' Pr y' e B' ρ l := by
  funext j; simp only [bits]; split_ifs with c
  · rfl
  rcases e' : Pr.lift ρ l with _ | ⟨m, r', _ | φ⟩
  · rfl
  · rfl
  · have := form_eq a n (fun x => c (sub x)) fun t ht => reads_ready ((g.lifts ρ l _ e').2.2.2.2.2.2 φ rfl t ht) ((g.liftRound e').1 ▸ le)
    simp only [Option.bind_some, Option.map_some, this.1, this.2]
theorem parity_eq {l : G.Lift ρ} (le : Pr.liftRound l ≤ r + 1) : parity C' Pr y e h B ρ l = parity C' Pr y' e h B' ρ l := by
  funext s; simp only [parity, bits_eq g sub a n le]
theorem agr_next (sd : ∀ ρ (l : G.Lift ρ), Pr.liftRound l ≤ r + 1 → seed C' Pr y e h B ρ l = seed C' Pr y' e h B' ρ l) :
    Agr Pr e (r + 1) (next C C' Pr y e δ h B) (next C C' Pr y' e δ h B') := by
  intro j ρ x hx
  cases x with
  | prog x =>
    have s := slots_eq (δ := δ) (h := h) g sub a n (x := x) hx
    simp only [Ready, Setting.Program.round] at hx
    simp only [moved]
    cases c : Pr.role ρ x with
    | parity ρ' l b => simp only [c] at hx; simp only [next, sd _ _ hx]
    | drawn | chosen _ | kept _ => simp only [next, s]
    | _ => rfl
  | seed l => simp only [moved, next, sd _ _ hx.2]
  | root l | iota l => simp only [moved]
  | _ => exact hx.elim
end
/-- At the last round all of the step agrees. -/
theorem next_eq (g : Pr.Good) (sub : C ⊆ C') (a : Agr Pr e Pr.depth B B') (n : Near C Pr Pr.depth y y')
    (sd : ∀ ρ (l : G.Lift ρ), seed C' Pr y e h B ρ l = seed C' Pr y' e h B' ρ l) : next C C' Pr y e δ h B = next C C' Pr y' e δ h B' := by
  have sq (ρ) (l : G.Lift ρ) : squared C' y ρ l (seed C' Pr y' e h B' ρ l) = squared C' y' ρ l (seed C' Pr y' e h B' ρ l) := by
    funext j; simp only [squared]; split_ifs with c
    · rfl
    by_cases z : Pr.liftRound l = 0
    · simp [seed, z]
    · rw [n j (fun x => c (sub x)) ρ (.seed l) ⟨z, g.liftRound_le l⟩]
  funext j
  refine Prod.ext (funext₂ fun ρ x => ?_) (Prod.ext (funext₂ fun ρ t => ?_) (funext₂ fun ρ l => ?_))
  · cases x <;> simp only [next, sd]
    rw [slots_eq g sub a n ((g.round_le _).trans (Nat.le_succ _))]
  · cases t <;> simp only [next, square, sd, sq]
    rw [cover_eq g sub a n fun r' φ e' => (g.covers ρ _ r' φ e').2.2.1.trans (Nat.le_succ _)]
  · simp only [next, bits_eq g sub a n ((g.liftRound_le l).trans (Nat.le_succ _))]
theorem seed_same (g : Pr.Good) (sub : C ⊆ C') (a : Agr Pr e r B B') {l : G.Lift ρ} (le : Pr.liftRound l ≤ r + 1) :
    seed C' Pr y e h B ρ l = seed C' Pr y e h B' ρ l := by simp only [seed, parity_eq (y := y) (y' := y) g sub a (fun _ _ _ _ _ => rfl) le]
theorem agr_iterate (g : Pr.Good) (sub : C ⊆ C') (k : ℕ) : Agr Pr e k ((next C C' Pr y e δ h)^[k] 0) ((next C C' Pr y e δ h)^[k + 1] 0) := by
  induction k with
  | zero => exact agr_zero g _ _
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply' _ (k + 1)]
    exact agr_next g sub ih (fun _ _ _ _ _ => rfl) fun _ _ le => seed_same g sub ih le
theorem early_fix' (g : Pr.Good) (sub : C ⊆ C') : next C C' Pr y e δ h (early C C' Pr y e δ h) = early C C' Pr y e δ h := by
  have a : Agr Pr e Pr.depth ((next C C' Pr y e δ h)^[Pr.depth + 1] 0) ((next C C' Pr y e δ h)^[Pr.depth + 2] 0) :=
    fun j ρ x hx => agr_iterate g sub (Pr.depth + 1) j ρ x (hx.mono (Nat.le_succ _))
  conv_rhs => rw [early, iterate_succ_apply']
  exact (next_eq g sub a (fun _ _ _ _ _ => rfl) fun _ l => seed_same g sub a ((g.liftRound_le l).trans (Nat.le_succ _))).symm
/-- Off y₀ the base change is the early one. -/
theorem moved_base (j : G.H) {x : G.Held ρ} (hx : ∀ t, x ≠ .y₀ t) :
    Pr.moved (base C C' Pr y e δ h v j) (e j) ρ x = Pr.moved (early C C' Pr y e δ h j) (e j) ρ x := by
  cases x with
  | prog x => simp only [moved]; split <;> rfl
  | y₀ t => exact absurd rfl (hx t)
  | _ => rfl
theorem ready_ne {x : G.Held ρ} (hx : Ready Pr r ρ x) (t) : x ≠ .y₀ t := by rintro rfl; exact hx
end LargeTables.Engine.Swap
