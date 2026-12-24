import Graupel.LockHides.Proof.Rows
import Graupel.LockHides.Proof.Serve
/-! # Samples drawn early or late -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {S : Setting} {σ E : Type} (G : Table S) (real : Bool) (m : Fin 5)
theorem moment_support (C : Rules S PMF σ E) {t : Attempts S E} {τ} (h : t.Opens τ) {x s r}
    (hr : r ∈ (C.serve (.challenge τ x) (t, s)).support) : ∃ y, r.2.1 = t.mark τ y := by
  rw [serve_opens _ h] at hr
  obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases b with
  | none => exact ⟨_, congrArg (·.2.1) ((PMF.mem_support_pure_iff ..).1 hr)⟩
  | some a => obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨_, rfl⟩
variable (S) in
abbrev Mid := Attempts S Family × (Fin 5 → LockSecret) × Written S
def early : (x : Call S) → Mid S × (S.Attempt → Hidden S.N m) → PMF (x.Reply × Mid S × (S.Attempt → Hidden S.N m))
  | .oracle z, s => ((middle G (late (S := S) real m)).serve (.oracle z) s.1).map fun r => (r.1, r.2, s.2)
  | .challenge τ x, s => if s.1.1.Opens τ then ((middle G (late (S := S) real m)).serve (.challenge τ x) s.1).bind fun r =>
      (hidden S.N real m).map fun y => (r.1, r.2, update s.2 τ y) else .pure (none, s)
  | .lock τ q, s => ((middle G (given (S := S) real m (s.2 τ))).serve (.lock τ q) s.1).map fun r => (r.1, r.2, s.2)
theorem early_defers (x : Call S) (s : Mid S) : Defers (hidden S.N real m) (fun s : Mid S => s.1.Waits)
    (early G real m x) ((middle G (late (S := S) real m)).serve x) s := by
  obtain ⟨t, s⟩ := s
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · refine .inl ⟨fun _ => rfl, fun r hr k => ?_⟩
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact id
  · by_cases h : t.Opens τ
    · refine .inr (.inl ⟨τ, fun _ => if_pos h, fun r hr k hk => ?_⟩)
      obtain ⟨y, e⟩ := moment_support _ h hr
      exact waits_mark (x := y) (by rw [← e]; exact hk)
    · rw [Defers, serve_late _ h]
      refine .inl ⟨fun _ => (if_neg h).trans (by rw [pmf_pure, PMF.pure_map]), fun r hr k => ?_⟩
      rw [(PMF.mem_support_pure_iff ..).1 hr]; exact id
  · by_cases h : t.Waits τ
    · obtain ⟨c, a, e, h⟩ := h
      refine .inr (.inr ⟨τ, fun y => (middle G (given (S := S) real m y)).serve (.lock τ q) (t, s), ⟨c, a, e, h⟩, ?_, fun _ => rfl,
        fun y r hr k hk => ?_⟩)
      · simp only [serve_ready _ h]; exact PMF.map_bind ..
      · simp only [serve_ready _ h] at hr
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact waits_close hk
    · rw [Defers, serve_idle _ h]
      refine .inl ⟨fun _ => by rw [early, serve_idle _ h], fun r hr k => ?_⟩
      rw [(PMF.mem_support_pure_iff ..).1 hr]; exact id
theorem early_eq (B : Prog (Call S) (Call.Reply S) Bool) (s) (g : S.Attempt → Hidden S.N m) :
    Hop.val (early G real m) (fun b _ => indB b) B ((.start, s), g) =
      Hop.val (middle G (late (S := S) real m)).serve (fun b _ => indB b) B (.start, s) :=
  val_defer (hidden S.N real m) _ (fin := fun b _ => indB b) (fin' := fun b _ => indB b) (fun _ _ _ => rfl)
    (early_defers G real m) B (.start, s) [] g
    fun _ ⟨_, _, _, h⟩ => by cases h
end Graupel.Lock
