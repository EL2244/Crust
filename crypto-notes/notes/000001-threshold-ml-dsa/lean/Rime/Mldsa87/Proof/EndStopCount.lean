import Common.Hops.Proof.Eval
import Rime.Mldsa87.Proof.EndStopFirst
open Common.Hop Rime.Keygen
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {T : ℕ} {Cn : Type} {α β : Type}

def watch : Cell ρ T → Bool
  | .seed x => x.1.isSome
  | _ => false
def watchFirst (σ : Slots ρ T) : Cell ρ T → Bool
  | .seed x => (σ x.2.1).isSome
  | _ => false
theorem calls_route (σ : Slots ρ T) (z : Cell ρ T) :
    Law.Calls watch (route (Cn := Cn) σ z) (1 * (watchFirst σ z).toNat) := by
  cases z <;> exact calls_call _ (by simp [watch, watchFirst])
theorem calls_zero {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} (h : Asks (fun z => c z = false) p) :
    Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨by simp [h.1], fun v => by simpa [h.1] using ih v (h.2 v)⟩
theorem weigh_lower {Z : Type} {V : Z → Type} {p : Prog Z V α} {n k : ℕ} (h : Law.Calls (fun _ => true) p n) (d : NoDraw p) :
    Weigh (fun _ : Empty => false) k (lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact d.elim
  | ask z f ih => exact ⟨by simpa using h.1, fun r => ih r (h.2 r) (d r)⟩
variable [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn}
omit [Fintype Cn] [Nonempty Cn] in
theorem reading_one (σ : Slots ρ T) (x : Call ρ T) (hx : x.isOra) :
    Law.Calls (fun _ => true) (reading O .first σ x) 1 ∧ NoDraw (reading O .first σ x) := by
  cases x <;> simp [Call.isOra] at hx
  · simp only [reading, read_first]; exact ⟨calls_one _, fun _ => trivial⟩
  · exact ⟨calls_one _, fun _ => trivial⟩
  · show Law.Calls _ ((σ _).elim _ _) 1 ∧ NoDraw ((σ _).elim _ _)
    rename_i tk mu k
    cases σ tk with
    | none => exact ⟨trivial, trivial⟩
    | some d =>
      simp only [Option.elim, hidden_first]
      exact ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => trivial⟩
  · show Law.Calls _ ((σ _).elim _ _) 1 ∧ NoDraw ((σ _).elim _ _)
    rename_i tk mu k
    cases σ tk with
    | none => exact ⟨trivial, trivial⟩
    | some d => exact ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => trivial⟩
theorem mid_profile : (mid T O).Profile Call.isOra (fun _ => false) (fun _ => 2) := by
  intro x s hx
  refine ⟨lower ((reading O .first s.slots x).via (route s.slots)), ?_, fun k => ?_⟩
  · cases x <;> simp [Call.isOra] at hx <;>
      exact (congrArg lower (Hop.via_map _ _ _)).trans (Hop.via_map _ _ _)
  · obtain ⟨c, d⟩ := reading_one (O := O) s.slots x hx
    have hc : Law.Calls (fun _ => true) ((reading O .first s.slots x).via (route s.slots)) 1 := by
      have := calls_via (k := 1) (c' := fun _ => true) (r := route (Cn := Cn) s.slots) c fun z => by
        cases z <;> exact calls_one _
      simpa using this
    have hd : NoDraw ((reading O .first s.slots x).via (route s.slots)) :=
      noDraw_via d fun z => by cases z <;> exact fun _ => trivial
    exact weigh_lower (Law.calls_mono hc (by norm_num)) hd
omit [Fintype Cn] [Nonempty Cn] in
theorem view_count (σ : Slots ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) :
    Law.Calls (watchFirst σ) (view O .first d tk mu) 1 := by
  unfold view
  rw [hidden_first]
  refine calls_le (calls_call _ (Bool.toNat_le _)) (fun _ => calls_zero ?_) (by norm_num : 1 + 0 ≤ 1)
  repeat' (first | exact trivial | exact asks_pure _ | exact asks_sample _ | refine asks_ite (fun _ => ?_) (fun _ => ?_) | refine asks_dite (fun _ => ?_) (fun _ => ?_) | refine asks_elim (fun _ => ?_) (fun _ _ => ?_) | refine asks_each fun _ => ?_ | refine asks_map ?_ _ | refine asks_call ?_ | refine asks_bind ?_ fun _ => ?_)
  all_goals rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem answer_count (σ : Slots ρ T) (x : Call ρ T) (s : State ρ T) (hx : x.isOra = false) :
    Law.Calls (watchFirst σ) (answer O .first x s) 1 := by
  cases x <;> simp [Call.isOra] at hx
  · simp only [answer]; split_ifs <;> exact calls_pure _
  · simp only [answer]; split
    · split_ifs <;> exact calls_pure _
    · exact calls_pure _
  · simp only [answer]
    split
    · refine calls_ite (calls_le (calls_call _ (by simp [watchFirst])) (fun g => calls_ite ?_ (calls_pure _))
        (by norm_num : 0 + 1 ≤ 1)) (calls_pure _)
      refine calls_le (view_count σ _ _ _) (fun v => calls_zero ?_) (by norm_num : 1 + 0 ≤ 1)
      repeat' (first | exact trivial | exact asks_pure _ | exact asks_sample _ | refine asks_ite (fun _ => ?_) (fun _ => ?_) | refine asks_dite (fun _ => ?_) (fun _ => ?_) | refine asks_elim (fun _ => ?_) (fun _ _ => ?_) | refine asks_each fun _ => ?_ | refine asks_map ?_ _ | refine asks_call ?_ | refine asks_bind ?_ fun _ => ?_)
      all_goals first | contradiction | rfl
    · exact calls_pure _
omit [Fintype Cn] [Nonempty Cn] in
theorem ending_count (σ : Slots ρ T) (o : Dig × Bytes) (s : State ρ T) :
    Law.Calls (watchFirst σ) (ending O .first .given o s) 0 := by
  refine calls_zero ?_
  simp only [ending, read_first, accepted]
  repeat' (first | exact trivial | exact asks_pure _ | exact asks_sample _ | refine asks_ite (fun _ => ?_) (fun _ => ?_) | refine asks_dite (fun _ => ?_) (fun _ => ?_) | refine asks_elim (fun _ => ?_) (fun _ _ => ?_) | refine asks_each fun _ => ?_ | refine asks_map ?_ _ | refine asks_call ?_ | refine asks_bind ?_ fun _ => ?_)
  all_goals rfl
end Rime.Mldsa87.Ideal.Stopping
