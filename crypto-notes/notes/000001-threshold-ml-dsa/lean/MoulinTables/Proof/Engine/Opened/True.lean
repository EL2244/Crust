import MoulinTables.Proof.Engine.Opened.TrueStart

/-! # The ideal world of the engine as specified is the one program over the first host -/
noncomputable section
namespace MoulinTables.Opened
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog Flat
open Setup.Setting (Serves Gate Look Draw naming)
open scoped ENNReal
namespace Sides
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams) (τ : Y.Book) (γ : All Y P)
  (f : (c : Cell S P) → S.short.Ans c.label)

theorem agrees (c) : Agrees T X I M opens Z F g τ γ f c := by
  rcases c with c | (y | ⟨c, runs⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, n, u, runs⟩)
  · exact agrees_setup T X I M opens Z F g τ γ f c
  · exact agrees_fix T X I M opens Z F g τ γ f y
  · cases c
    case fix => exact agrees_idle T X I M opens Z F g τ γ f _ _ (.inl ⟨_, rfl⟩)
    case draw => exact agrees_idle T X I M opens Z F g τ γ f _ _ (.inr ⟨_, rfl⟩)
    case start => exact agrees_start T X I M opens Z F g τ γ f _ _ _ _
    all_goals exact agrees_plain T X I M opens Z F g τ γ f _ _ rfl
  · exact agrees_draw T X I M opens Z F g τ γ f i z
  · exact agrees_stream T X I M opens Z F g τ γ f i m a x
  · exact agrees_hash T X I M opens Z F g τ γ f z
  · exact agrees_clock T X I M opens Z F g τ γ f i n u runs
theorem fixed_le (A : Caller S P B RB Prop) (z t) : fixed γ (progL T X I M opens Z (merge F f) g τ (A.at (merge F f)) z t) True ≤
    fixed γ (progR T X I M opens Z F g τ f A z t) True := by
  rw [left_fixed, right_fixed, gated, lawWith_served, Caller.at, lawWith_via, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  refine ((Flat.run (o := fun _ => false) (h' := outerR T X I M opens Z F g τ γ f)
    (t := ((⟨none, fun _ => none, fun _ => False⟩, (z, blank P), desk₀ G, none), opening t, none)) (J := fun (l : Gate G P × Left S Z) (r : (Gate G P × Clerk S Z) × G.Func × Keys S P) =>
    l.1 = r.1.1 ∧ Rel T F g τ f l.2 (r.1.2, r.2)) ?_ (Calls.none A 0) ⟨rfl, .inl ?_⟩).mean_fst_le (fun _ _ e => e.1) ind_le_one).trans (by simp)
  · rintro (c | ⟨x, κ, l⟩) ⟨t, l'⟩ ⟨⟨_, s⟩, w⟩ - ⟨rfl, h⟩
    · simp only [Keyed.answering, lawWith_call, outerR, under, counter, lawWith_map, lawWith_serve, PMF.map_comp]
      exact Coupled.map ((Flat.run (o := fun _ => false) (fun c l r _ => agrees T X I M opens Z F g τ γ f c l r) (Calls.none _ 0) h).mono
        (fun a b e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩) le_rfl le_rfl)
    · by_cases e : ∃ rid U, l = .inl (.seed rid U)
      · obtain ⟨rid, U, rfl⟩ := e
        simp only [outerR, under, counter, lawWith_map, ask, lawWith_call, hostR, beside, office, core, trueCode, fixed_pure, PMF.pure_map]
        exact Coupled.pure ⟨rfl, rfl, h⟩
      · have c : counter T X I M opens Z F g (.inr (x, κ, l)) (t, s) = pure (F x κ l, t, s) := by
          rcases l with (_ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd ⟨_, _, rfl⟩ e
        rw [outerR, under, c]
        show Coupled _ 1 0 (PMF.pure _) ((PMF.pure _).map _)
        rw [PMF.pure_map]
        exact Coupled.pure ⟨merge_other F f x κ l fun rid U d => e ⟨rid, U, d⟩, rfl, h⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ e => by simp [desk₀, Sim.nameOf] at e, ?_⟩
    rintro p rid (⟨_, e, -⟩ | ⟨_, _, e⟩) <;> cases e
instance (z : G.Hash ⊕ Own Y P) : Countable (Two (Hash.Ans G) Own.Ans z) := by
  rcases z with z | (z | z) | z
  · cases z <;> exact Finite.to_countable
  all_goals exact Finite.to_countable
omit [G.Chosen] in
/-- A uniform function is a uniform function with uniform values put in on the labels of seeds. -/
theorem mean_merge (φ : (P.Dg → S.short.Fn) → ℝ≥0∞) : mean (unif (P.Dg → S.short.Fn)) φ =
    mean (unif (P.Dg → S.short.Fn)) fun F => mean (unif ((c : Cell S P) → S.short.Ans c.label)) fun f => φ (merge F f) := by
  let j (z : (P.Dg → S.short.Fn) × ((c : Cell S P) → S.short.Ans c.label)) : (P.Dg → S.short.Fn) × ((c : Cell S P) → S.short.Ans c.label) :=
    (merge z.1 z.2, fun c => z.1 c.1 c.2.1 c.label)
  have inv : Involutive j := fun z => Prod.ext (by funext x κ l; rcases l with (_ | _ | _ | _ | _) | _ <;> rfl) rfl
  have := mean_unif_equiv inv.toPerm fun z => φ z.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_const, Involutive.coe_toPerm] using this.symm
end Sides
open Sides

theorem trueForm : TrueForm := by
  intro G _ Y S P T X M I B RB opens Z A
  have e : overF S P (fun F => goal T X I F opens Z {G.plus} M (A.at F)) = (mean (unif (P.Dg → S.short.Fn)) fun F =>
      ideal X I {G.plus} (Classical.arbitrary _) M (beneath T F opens Z (A.at F)) True).toReal := by
    rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_natCast]; rfl
  rw [e]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _) ?_
  have b {β : Type} (l : PMF β) (k : β → PMF Prop) : l.bind k True = mean l fun a => k a True := by
    simp only [← mean_ind_true, mean_bind]
  rw [mean_merge, trueChance, mean_comm]
  refine mean_mono _ fun f _ => ?_
  simp only [Specified.ideal, left_lazy, right_lazy, b]
  rw [mean_comm]
  refine mean_mono _ fun τ _ => mean_mono _ fun F _ => mean_mono _ fun g _ => ?_
  rw [mean_comm]
  exact mean_mono _ fun z _ => mean_mono _ fun t _ => lazy_le ν fun γ => fixed_le T X I M opens Z F g τ γ f A z t

end MoulinTables.Opened
