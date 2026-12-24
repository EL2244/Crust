import MoulinHelped.Adaptive.Counted.Proof.DeltaBoth
import MoulinHelped.Adaptive.Static.Proof.AlgPad
/-! # The last three values of the packed check at given kept values

A made-up holder with no streams receives the kept values as its points, so the codes of the packed engine apply. -/
open Common Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Delta
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
open MoulinHelped.Adaptive.Code.Early MoulinHelped.Adaptive.Code.PkDeal MoulinHelped.Adaptive.Code.Engine MoulinHelped.Adaptive.Packed
variable {G : Setup}

/-- The state of party i with no streams and the dithers e that has received u in the kept deal. -/
def holder (i : Party G) (e : ℕ → Pair) (u : Vals) : PartyState G := ⟨0, fun b j => if b ∧ j = i then u else 0, e⟩
/-- The dealt values whose kept part is u and whose plain part is 0. -/
def keptAs (u : Vals) : Dealt := fun b => if b then fun n => (u n).1 else 0
theorem holder_vals {t : Task G} {i : Party G} {e} {u : Vals} (hi : i ∈ t.holders) (h : ∀ n, Packed.place t true 11 ≤ n → (u n).1 = 0) :
    Packed.vals t i (holder i e u) = keptAs u := by
  funext b n
  have z : (outputs t fun j => if j = i then Packed.poly t i (holder i e u) b (G.point i) else nth (((holder i e u).streams j).2 (.point b))) = 0 := by
    funext n; refine sum_eq_zero fun j _ => ?_
    beta_reduce; split_ifs <;> simp [Packed.poly, holder, MoulinMajority.through, nth_zero']
  simp only [Packed.vals, Packed.points, z]
  cases b
  · split_ifs <;> simp [cut, holder, keptAs]
  · rw [if_pos (by simpa [Packed.dealtTo] using hi)]
    simp only [cut, holder, keptAs]; split_ifs with l <;> simp_all [cut]
theorem holder_made : Made 200000 fun g => ∀ (G : Setup) E (t : Task G) i e u u₁ u₂ u₃ u₄, view t u₁ → seatOf t i u₂ → diths e u₃ → vals u u₄ →
    t.slots ≠ 0 → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (⟨t, i, holder i e u⟩ : Ctx G) pk g (2 ^ 42) := by
  apply Exists.intro; refine ⟨fun G E t i e u u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ hk => ?_, ?_⟩
  · let V := pair (pair (pair u₁ u₂) u₃) u₄
    have a₂ : Ev E V i (seatOf t) (.comp .snd (.comp .fst .fst)) 5 := ev_at' _ _ h₂
    have h1 := ev_bySeat (f := fun _ => u) (seek E V [i]) fun z _ => (ev_snd h₄).inRound
    have h2 := ((ev_at' (E := E) (v := V) (.comp .fst (.comp .fst .fst)) 5 h₁).two (a₂.two (((ev_num 0 1).two (((ev_num 0 1).two h1).two
      ((ev_at' (.comp .snd .fst) 3 h₃).two evEnd))).two evEnd))).as (r' := ctx0) (e' := ⟨t, i, holder i e u⟩) (by
      rintro _ ⟨_, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, ⟨_, _, rfl, ⟨rfl, -⟩, _, _, rfl, ⟨_, w, rfl, ⟨rfl, -⟩, p₃⟩, _, _, rfl, p₄, rfl⟩, -⟩
      refine ⟨p₁, p₂, _, _, _, rfl, fun j _ => (get_zero _).symm ▸ Blank.out (r := arcs) (x := 0),
        ⟨⟨fun j _ => (get_zero _).symm ▸ Blank.out (r := vals) (x := 0), show (num 0).size ≤ _ by decide⟩,
        ⟨fun j _ => ?_, p₃.1.trans (by norm_num)⟩, rfl⟩, p₄⟩
      have := p₃.2 j
      by_cases q : j = i <;> simp only [List.mem_singleton, q, holder, and_true, and_false, if_true, if_false] at this ⊢
      exacts [this, this ▸ Blank.out])
    exact ((h2.comp fun w p => pk0_made.spec G E _ w ⟨p⟩ hk).comp fun w p => pk_made.spec G E _ w ⟨p⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-- The challenges and sums of the check. -/
abbrev Told := (Kp × Kq) × Kp × Sums × Kp × Sums × Kp
abbrev told : Cost.Rep Told := Cost.both broad (Cost.both four (Cost.both sums (Cost.both four (Cost.both sums four))))
/-- The course with the relations of the replies γ and the challenges and sums z. -/
def courseOf (t : Task G) (γ : ℕ → Broadcast G) (z : Told) : Packed.Course :=
  ⟨checked t γ, spent t γ, z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2⟩
/-- The two factors and the product of a claim. -/
def ends (c : Pairing) : Kp × Kp × Kp := (c.x 0, c.y 0, c.z)
theorem last_made : Made 250000 fun g => ∀ (G : Setup) E (x : Ctx G) γ z u₁ u₂ u₃ u₄, pk x u₁ → Engine.lives (candidateOf x.t (γ 3)) u₂ →
    Cost.both vals vals ((γ 7).sum, (γ 11).word) u₃ → Has told z u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (ends (c₅' x.t (courseOf x.t γ z) (Packed.vals x.t x.i x.o))) three g (2 ^ 43) := by
  apply Exists.intro; refine ⟨fun G E x γ z u₁ u₂ u₃ u₄ h₁ h₂ h₃ _ => ?_, ?_⟩
  · have F := h₁.ok.facts
    have hk := k2_le F
    have : Has pk x u₁ := ⟨h₁⟩
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have h1 := use4 (seek E V x) (ev_at' (.comp .snd (.comp .fst .fst)) 5 h₂) (ev_at' (.comp .snd .fst) 3 h₃)
      (seekAs E V (z.1.1, z.2.1) (Cost.both four four)) fun _ _ _ _ p₁ p₂ p₃ p₄ => Engine.second_made.spec G E x γ _ _ _ _ _ _ p₁ p₂ p₃ p₄
    have h2 := use6 (seek E V (plan x.t).second) h1 (ev_kept (seek E V x) (seekUp E V 32 _)) (seek E V z.2.2.1) (seek E V z.2.2.2.1) (seekUp E V 90112 _)
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => folded_made.spec E 90112 _ _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ le_rfl (second_stops F.K32 _ _)
    have h3 := use2 h2 (seek E V (elt x.t x.i x.o true (16 * (plan x.t).k1 + 16), elt x.t x.i x.o true (16 * (plan x.t).k1 + 24))) fun _ _ p₁ p₂ =>
      cons_made.spec E _ (_, _) _ _ ⟨p₁⟩ ⟨p₂⟩ fun n l => by rw [folded_xy]; exact if_neg (not_lt.2 (hk.trans l))
    have h4 := use6 (seek E V (plan x.t).fourth) h3 (ev_kept (seek E V x) (seekUp E V (16 * (plan x.t).k1 + 32) _)) (seek E V z.2.2.2.2.1)
      (seek E V z.2.2.2.2.2) (seekUp E V 2049 _) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        folded_made.spec E 2049 _ _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ le_rfl (stops_fourth _ _ hk)
    exact (h4.once (f := ends) fun C => seekAs E C.w (C.a.x 0, C.a.y 0, C.a.z) three).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Delta
