import Common.Hops.Proof.HiddenRelay
/-! # Hidden names: the proof of Keys -/
noncomputable section
namespace Common.Hop.Key
open Classical Function Keyed
open scoped ENNReal
variable {N H X α σ : Type} {Y : X → Type} (may : H → X → Prop)

variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
omit [Fintype N] [Nonempty N] [Fintype H] in
theorem stays (b : Bool) (f : H → N) (p : Prog _ (Up may N Y) α) :
    ∀ l, Leaves (fun r => r.2.1 = f) (p.serve (world may b) (f, l)) := by
  have one (x : X) (n : N) (l : List (H × N)) (o : Option H) (k : Y x × _ → Code N H Y (α × (H → N) × List (H × N)))
      (u : ∀ y, Leaves (fun r => r.2.1 = f) (k (y, f, l))) : Leaves (fun r => r.2.1 = f) ((rd n x (f, l) o).bind k) := by
    cases o <;> exact u
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun l b => ih b l
  | ask c k ih =>
    intro l
    rcases c with (⟨n, x⟩ | _ | h) | p | p
    · exact one x n l _ _ fun y => ih y l
    · exact fun y => ih y l
    · show Leaves _ ((send may (.show h) (f, l)).bind _)
      rw [send]; split <;> exact ih _ _
    · exact one p.2 p.1 l _ _ fun y => ih y l
    · exact one p.2 p.1 l _ _ fun y => ih y l
/-- The verdict, or two equal names. -/
def wide (a : Bool) (s : (H → N) × List (H × N)) : Bool := a || decide (¬ Injective s.1)
theorem wide_eq (b : Bool) (f : H → N) (p : Prog _ (Up may N Y) Bool) (l T) :
    lv (Cell.law ν) (world may b) (fun a s => indB (wide a s)) p (f, l) T =
      lv (Cell.law ν) (world may b) (fun a _ => indB (wide a (f, l))) p (f, l) T := by
  have (r) (m : r ∈ (lazy (Cell.law ν) (p.serve (world may b) (f, l)) T).support) : wide r.1 r.2 = wide r.1 (f, l) := by
    rw [lazy_eq_map, PMF.mem_support_map_iff] at m
    obtain ⟨u, m, rfl⟩ := m
    simp only [wide, leaves_of_path (stays may b f p l) u m]
  exact le_antisymm (avg_le_avg fun r m => (congrArg indB (this r m)).le) (avg_le_avg fun r m => (congrArg indB (this r m)).ge)
theorem finite (h : (c : Hide.Call (Keyed.Call N may) (N × X)) → _ → Code N H Y (Up may N Y c × _)) (p : Prog _ (Up may N Y) Bool)
    (out : Bool → (H → N) × List (H × N) → Bool) : avg (unif (H → N)) (fun f =>
      lv (Cell.law ν) h (fun a s => indB (out a s)) p (f, []) fun _ => none) ≠ ⊤ :=
  (((avg_mono _ fun _ => lv_le_one _ fun _ _ => ind_le _).trans_eq (avg_const _ _)).trans_lt ENNReal.one_lt_top).ne
theorem early_le (B : Caller (Keyed.Call.Reply (N := N) Y may)) : (early may ν).chance B ≤
    Hide.chance (host may ν) true ((B ()).via (pass may)) fun a s => .ret (wide a s) := by
  have e : early may ν = box (Cell.law ν) () (earlyCall (N := N) may) fun _ => True := by
    unfold early; congr 1
  rw [e, box_eq, chance_eq may ν true _ wide]
  refine ENNReal.toReal_mono (finite may ν _ _ _) ?_
  rw [lv, planted ν _ _ Finset.univ]
  refine avg_mono _ fun f => ?_
  rw [wide_eq]
  by_cases inj : Injective f
  · simp only [wide, inj, not_true, decide_false, Bool.or_false]
    rw [lv, serve_pass may (h' := trueCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]
    exact (early_eq ν inj indB (B ()) [] _ _ (by simp) ⟨fun h => by simp [plant], fun n x => by cases who may f n x <;> rfl⟩).le
  · simp only [wide, inj, not_false_eq_true, decide_true, Bool.or_true]
    exact (lv_le_one (B ()) fun a _ => ind_le a).trans_eq (avg_const _ _).symm
theorem late_le (B : Caller (Keyed.Call.Reply (N := N) Y may)) :
    Hide.chance (host may ν) false ((B ()).via (pass may)) (fun a s => .ret (wide a s)) ≤
      (late may ν).chance B + Fintype.card H ^ 2 / (2 * Fintype.card N) := by
  have e : late may ν = box (Cell.law ν) [] (lateCall (N := N) may) fun _ => True := by
    unfold late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  have u := late_eq may ν (fun a _ => indB a) (fun _ _ _ _ _ => rfl) ((B ()).via (pass may)) [] (fun _ => none) (fun f => f)
    fun _ _ _ => rfl
  have top := finite may ν (world may false) ((B ()).via (pass may)) fun a _ => a
  simp only [avg_const] at u
  rw [u, lv, serve_pass may (h' := lateCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl] at top
  rw [lv, serve_pass may (h' := lateCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl] at u
  rw [e, box_eq, chance_eq may ν false _ wide]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), lv, ENNReal.ofReal_toReal top, ← u]
  refine le_trans ?_ (add_le_add le_rfl clash)
  rw [← avg_add]
  refine avg_mono _ fun f => ?_
  rw [wide_eq, lv, lv, ← avg_const _ (indB (decide (¬ Injective f))), ← avg_add]
  refine avg_mono _ fun r => ?_
  simp only [wide]; cases r.1 <;> simp [indB]
theorem keyed : Keys := fun N H X Y may _ _ _ _ ν b B v few bounds => by
  intro μ
  have near := ((bounds 1 0).1 μ (by positivity)).1 _ _ _ _ (relay may)
    (relay_fits may B (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _ (host may ν)
    (fun a s => .ret (wide a s)) (host_ok may ν) (hidden may ν b few)
  rw [relay_run] at near
  have u := late_le may ν B
  exact (Real.sqrt_le_sqrt (early_le may ν B)).trans (near.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))
end Common.Hop.Key
