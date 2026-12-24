import RobustTables.Proof.Chain.Over.FirstForms
import RobustTables.Proof.Batches.Over.Eager

/-! # The secrets of items and the streams of the copy may be drawn first, also beside the run -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}
  {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key}
open Short
namespace Short

theorem form_same (x : Act E R) (r : HallR E R σ) (ω ω') (h : Early.Off r.1 ω ω') :
    formBy code g sd key (ahead X N g key false ω) x r = formBy code g sd key (ahead X N g key false ω') x r := by
  rcases kinds x with ⟨y, rfl, hy⟩ | o
  · rw [form_batch _ hy, form_batch _ hy, Early.same y r.1 ω ω' h]
  · exact congrFun (form_other o _ _) r
theorem form_grows (x : Act E R) (r : HallR E R σ) (ω ω') (h : Early.Off r.1 ω ω') :
    ∀ a ∈ (formBy code g sd key (ahead X N g key false ω) x r).support, Early.Off a.2.1 ω ω' := by
  intro a m
  rcases kinds x with ⟨y, rfl, hy⟩ | o
  · rw [form_batch _ hy] at m
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact Early.grows y r.1 ω ω' h b hb
  · obtain ⟨-, G, e⟩ := other_keeps o _ r a m
    exact h.mono (fun _ _ d => by rwa [e] at d) (by rewrite [e]; exact fun _ => id)
theorem form_keeps (ok : F.Ok) (names : Y.Ok) (x : Act E R) (r : HallR E R σ) (i : Early.Inv r.1) :
    ∀ a ∈ (formBy code g sd key (right X N g key) x r).support, Early.Inv a.2.1 := by
  intro a m
  rcases kinds x with ⟨y, rfl, hy⟩ | o
  · rw [form_batch _ hy] at m
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact Early.keeps ok names y r.1 i b hb
  · obtain ⟨d, G, e⟩ := other_keeps o _ r a m
    unfold Early.Inv
    rw [e, d]
    exact i
theorem form_step (ok : F.Ok) (names : Y.Ok) (x : Act E R) (r : HallR E R σ) (i : Early.Inv r.1) (ψ : Drawn F → x.Reply × HallR E R σ → ℝ≥0∞)
    (h : ∀ a ω ω', Early.Off a.2.1 ω ω' → ψ ω a = ψ ω' a) :
    mean (unif (Drawn F)) (fun ω => mean (formBy code g sd key (ahead X N g key false ω) x r) (ψ ω)) =
      mean (formBy code g sd key (right X N g key) x r) fun a => mean (unif (Drawn F)) fun ω => ψ ω a := by
  rcases kinds x with ⟨y, rfl, hy⟩ | o
  · simp only [form_batch _ hy, mean_map]
    exact Early.step ok names y r.1 i (fun ω a => ψ ω (a.1, a.2, r.2)) fun a ω ω' d => h _ ω ω' d
  · have e (ω) := form_other (code := code) (g := g) (sd := sd) (key := key) o (ahead X N g key false ω) (right X N g key)
    simp only [e]
    exact mean_comm ..
/-- The early draw, for whole games. -/
theorem chance_early {τ Ω : Type} (o : Ora Y) (μ : PMF Ω) {k : Ω → (x : Act E R) → τ → PMF (x.Reply × τ)} {k₀ : (x : Act E R) → τ → PMF (x.Reply × τ)}
    {Inv : τ → Prop} {Off : τ → Ω → Ω → Prop} (same : ∀ x s ω ω', Off s ω ω' → k ω x s = k ω' x s)
    (grows : ∀ x s ω ω', Off s ω ω' → ∀ r ∈ (k ω x s).support, Off r.2 ω ω') (keeps : ∀ x s, Inv s → ∀ r ∈ (k₀ x s).support, Inv r.2)
    (step : ∀ x s, Inv s → ∀ ψ : Ω → x.Reply × τ → ℝ≥0∞, (∀ r ω ω', Off r.2 ω ω' → ψ ω r = ψ ω' r) →
      mean μ (fun ω => mean (k ω x s) (ψ ω)) = mean (k₀ x s) fun r => mean μ fun ω => ψ ω r)
    (P : Player E R (Bytes × Sig)) (book : τ → Book p) (won : τ → Prop) (s : τ) (i : Inv s) :
    mean μ (fun ω => chance o key P (k ω) book won s) = chance o key P k₀ book won s := by
  refine Early.run (k := fun ω => hostBy o (k ω)) (k₀ := hostBy o k₀) (Inv := Inv) (Off := Off) μ ?_ ?_ ?_ ?_ P _ s i
  · rintro (z | x) r ω ω' h
    exacts [rfl, same x r ω ω' h]
  · rintro (z | x) r ω ω' h a m
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
    · exact grows x r ω ω' h a m
  · rintro (z | x) r i a m
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
    · exact keeps x r i a m
  · rintro (z | x) r i ψ h
    · simp only [hostBy, mean_pure]
    · exact step x r i ψ h
end Short

theorem first : First := fun _ _ _ _ _ E R _ _ _ _ _ _ J g σ _ u _ P =>
  (chance_early g.right _ (Inv := fun r : HallR E R σ => Early.Inv r.1) (Off := fun (r : HallR E R σ) ω ω' => Early.Off r.1 ω ω') form_same form_grows
    (form_keeps J.joined.frame J.joined.names) (form_step J.joined.frame J.joined.names) P _ _ (startR u) Early.inv_first).le

end RobustTables.Chain.Onto
