import MoulinUnaided.Requests.Proof.Top
/-! # The side of a stream is that of its reader -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol' unlist)
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (seat)
variable {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)}

theorem owns_early {i : Option (Fin Z.n)} {x : EngineWire.Plain (Z.setup C R)} (h : i = some x.handle.2.1 ∨ i = some x.handle.2.2) :
    Owns T i (i = some x.handle.2.2) (.inl x) := fun k hk => by
  have e : k.1.2 = x.handle.2 := by
    replace hk : (keys T).root (.inl x.handle) = some k := hk
    generalize x.handle = y at hk
    rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> (cases hk; rfl)
  show i = some (if decide (i = some x.handle.2.2) then k.1.2.2 else k.1.2.1)
  rw [e]
  split_ifs with c
  exacts [of_decide_eq_true c, h.resolve_right fun q => c (decide_eq_true q)]
theorem owns_later {h : T.suite.Handle} {i : ℕ} (hi : i = h.2.1 ∨ i = h.2.2) {k} (hk : (keys T).root (keyFor T h) = some k) :
    seat (Z := Z) (C := C) (R := R) h.1.2 i = some (Crossed.Side.owner (π := plan T) (k.1, second T (some i) h)) := by
  unfold second Crossed.Side.owner
  rcases e₁ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.1 with _ | a
  · exact absurd hk (by simp only [keyFor, e₁]; nofun)
  rcases e₂ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.2 with _ | b
  · exact absurd hk (by simp only [keyFor, e₁, e₂]; nofun)
  obtain ⟨nm, e⟩ : ∃ nm, keyFor T h = .inl (nm, min a b, max a b) := ⟨_, by simp only [keyFor, e₁, e₂]; rfl⟩
  have ek : k.1.2 = (min a b, max a b) := by
    rw [e] at hk
    rcases nm with ⟨_, _⟩ | _ <;> (cases hk; rfl)
  have si : seat (Z := Z) (C := C) (R := R) h.1.2 i = some a ∨ seat (Z := Z) (C := C) (R := R) h.1.2 i = some b := by
    rcases hi with rfl | rfl; exacts [.inl e₁, .inr e₂]
  rw [e]
  simp only [Sum.elim_inl, Option.bind_some, ek]
  rcases si with s | s <;> rw [s] <;> rcases le_total a b with l | l <;> simp [l] <;> split_ifs with q <;> simp_all
attribute [local irreducible] readGame in
theorem sides_fit (hR : Readers) (hF : EngineWire.Forgets) : OwnSide := fun Q Z C R T L n K₀ X κ σ A => by
  refine (Prog.Calls.or (read_fits hF (upward A) fun w => Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0))
    ((hR τ' _ _ _ _ _ _ _ _ _ C _).2 _)).of_le ?_
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
  rintro (((z | y | ⟨i, x⟩) | y) | ⟨i, h, x⟩) m
  · cases m
  · cases m
  · exact Bool.or_eq_true_iff.2 (.inl (decide_eq_true fun c => of_decide_eq_true m (owns_early c.2)))
  · cases m
  · refine Bool.or_eq_true_iff.2 (.inr (decide_eq_true fun ⟨eh, _, c⟩ => of_decide_eq_true m fun k hk => ?_))
    obtain rfl : h = T.suite.handle x.2.1 x.2.2.1 x := eh
    obtain rfl | rfl : i = some x.2.1 ∨ i = some x.2.2.1 := c <;> refine owns_later ?_ hk
    · exact (le_total x.2.1 x.2.2.1).imp (min_eq_left · |>.symm) (max_eq_left · |>.symm)
    · exact (le_total x.2.2.1 x.2.1).imp (min_eq_right · |>.symm) (max_eq_right · |>.symm)
end MoulinUnaided.Requests
