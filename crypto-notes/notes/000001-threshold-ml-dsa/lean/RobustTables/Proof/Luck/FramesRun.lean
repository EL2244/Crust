import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.Flat

/-! # What code leaves, from what each order leaves -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p}
namespace Frame
theorem later_refl (s : X.State) : Later s s :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h,
    fun _ _ h => h, fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩
theorem later_named {s t : X.State} (h : Later s t) {y} (e : s.1.names y ≠ none) : t.1.names y ≠ none := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 e
  rw [h.names y m hm]; simp
theorem later_trans {s t u : X.State} (h : Later s t) (h' : Later t u) : Later s u where
  key k e := h'.key k (h.key k e)
  made := h.made.trans h'.made
  names y m e := h'.names y m (h.names y m e)
  points a e := (h'.points a (later_named h e)).trans (h.points a e)
  desk y m e := h'.desk y m (h.desk y m e)
  nonces a e := (h'.nonces a (h.made e)).trans (h.nonces a e)
  kits a e := (h'.kits a (h.made e)).trans (h.kits a e)
  coins a e := (h'.coins a (h.made e)).trans (h.coins a e)
  shifts x y e := h'.shifts x y (h.shifts x y e)
  called j := (h.called j).trans (h'.called j)
  seen j n o e := by
    obtain ⟨o', e', a, b⟩ := h.seen j n o e
    obtain ⟨o'', e'', a', b'⟩ := h'.seen j n o' e'
    exact ⟨o'', e'', a'.trans a, b.trans b'⟩
end Frame
open Frame
variable {C : Finset p.Party} {Z : X.Cheats} {D D' : Act → Name → Prop} {σ σ' σ'' : St Z}
theorem Beside.refl (D : Act → Name → Prop) (σ : St Z) : Beside C D σ σ :=
  ⟨later_refl _, .refl _, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => .inl h⟩
theorem Beside.trans (h : Beside C D σ σ') (h' : Beside C D σ' σ'') : Beside C D σ σ'' where
  later := later_trans h.later h'.later
  grown := h.grown.trans h'.grown
  heard z e := h'.heard z (h.heard z e)
  names y e := (h'.names y e).trans (h.names y e)
  chosen b e := (h'.chosen b e).trans (h.chosen b e)
  roots b e := (h'.roots b e).trans (h.roots b e)
  known z m e t := (h'.known z m e t).elim (fun t => (h.known z m e t).imp_right (h'.heard z)) .inr
theorem Beside.mono (h : Beside C D σ σ') (i : ∀ a b, D a b → D' a b) : Beside C D' σ σ' :=
  ⟨h.later, h.grown, h.heard, fun y e => h.names y fun d => e (i _ _ d), fun b e => h.chosen b fun d => e (i _ _ d),
    fun b e => h.roots b fun d => e (i _ _ d), fun z m e => h.known z m fun d => e (i _ _ d)⟩

theorem framesRun_of (h : Frames) : FramesRun := by
  intro p X C C' Q ε key Z g H ν fine α c D σ only fit
  induction c generalizing σ with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨fit, .refl _ _⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b σ (only b) fit r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have ok : ∀ a b, Touches x a b → D a b := by
      have := only.1
      by_contra n
      simp [n] at this
    obtain ⟨f, b, -⟩ := h p X C C' Q ε key Z g H ν fine x σ fit y hy
    have o := only.2 y.1
    rw [Nat.zero_sub] at o
    obtain ⟨f', b'⟩ := ih y.1 y.2 o f r hb
    exact ⟨f', (b.mono ok).trans b'⟩

end RobustTables.Luck
