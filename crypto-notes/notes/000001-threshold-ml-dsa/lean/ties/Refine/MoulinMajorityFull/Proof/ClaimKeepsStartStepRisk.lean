import Refine.MoulinMajorityFull.Proof.JoinNoRisk
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {α : Type} (X : Tables)

def NoGot (l : Line) : Prop := ∀ a ∈ l.past, ∀ r, a ≠ .got r
def MadeNoGot (l : Line) : Prop := ∀ a ∈ l.made, ∀ r, a ≠ .got r

theorem onHost_noGot {l : Line} (hl : NoGot l) {is : Answer → Bool} {make : Host → Answer × Host} {y : Option Answer}
    {l' : Line} (e : l.onHost is make = (y, l')) : NoGot l' := by
  unfold Line.onHost at e
  split_ifs at e
  · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl
  · split at e
    · next a rest hp =>
      split_ifs at e
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e
        intro b hb; exact hl b (by rw [hp]; exact List.mem_cons_of_mem _ hb)
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl
    · split at e
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl

theorem onHost_made {l : Line} (hl : MadeNoGot l) {is : Answer → Bool} {make : Host → Answer × Host}
    (hmk : ∀ h r, (make h).1 ≠ .got r) {y : Option Answer} {l' : Line} (e : l.onHost is make = (y, l')) : MadeNoGot l' := by
  unfold Line.onHost at e
  split_ifs at e
  · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl
  · split at e
    · split_ifs at e
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl
    · split at e
      · next h hh =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj e
        intro a ha r
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hl a ha r
        · exact hmk h r
      · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hl

theorem SafeThen.noRisky' {P : α → Prop} {p : Prog Query Query.Ans α} (hp : SafeThen P p) :
    ∀ l : Line, NoGot l → ∀ z ∈ pointsAsked X p l, ¬ Risky z := by
  induction hp with
  | ret _ => intro l _ z hz; simp [pointsAsked] at hz
  | draw _ ih => intro l hl z hz; exact ih _ l hl z hz
  | trade =>
    intro l hl z hz
    simp only [pointsAsked] at hz
    split at hz
    · next r l' e =>
      exfalso
      unfold Line.trade at e
      split_ifs at e
      · simp at e
      · split at e
        · next r' rest hpast => exact hl _ (by rw [hpast]; exact List.mem_cons_self) r' rfl
        · simp at e
        · simp at e
    · simp at hz
  | @ask q k hq _ ih =>
    intro l hl z hz
    cases q with
    | fn f =>
      simp only [pointsAsked, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hq
      · exact ih _ l hl z hz
    | ora o =>
      simp only [pointsAsked, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hq
      · exact ih _ l hl z hz
    | trade m =>
      simp only [pointsAsked] at hz
      split at hz
      · next r l' e =>
        exfalso
        unfold Line.trade at e
        split_ifs at e
        · simp at e
        · split at e
          · next r' rest hpast => exact hl _ (by rw [hpast]; exact List.mem_cons_self) r' rfl
          · simp at e
          · simp at e
      · simp at hz
    | leave m =>
      refine ih () _ ?_ z hz
      show NoGot (l.leave m)
      unfold Line.leave; split_ifs <;> exact hl
    | spent => simp [pointsAsked] at hz
    | fresh pu =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (onHost_noGot hl e) z hz
      · simp at hz
    | lacks a =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (onHost_noGot hl e) z hz
      · simp at hz
    | create a x =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (onHost_noGot hl e) z hz
      · simp at hz
    | filled e =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e' => exact ih _ l' (onHost_noGot hl e') z hz
      · simp at hz
    | dec ct =>
      simp only [pointsAsked] at hz
      split at hz
      · next y l' e => exact ih _ l' (onHost_noGot hl e) z hz
      · simp at hz

theorem next_made (p : Prog Query Query.Ans α) : ∀ l, MadeNoGot l → ∀ m k l', next X p l = .wait m k l' → MadeNoGot l' := by
  induction p with
  | ret a => intro l hl m k l' e; simp [next] at e
  | draw p k ih => intro l hl m k' l' e; exact ih _ l hl m k' l' e
  | ask q k ih =>
    intro l hl m k' l' e
    cases q with
    | trade m0 =>
      simp only [next, Next.wait.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      exact hl
    | fn f => exact ih _ l hl m k' l' e
    | ora z => exact ih _ l hl m k' l' e
    | leave m0 =>
      refine ih () _ ?_ m k' l' e
      show MadeNoGot (l.leave m0)
      unfold Line.leave; split_ifs <;> exact hl
    | spent => simp [next] at e
    | fresh pu =>
      simp only [next] at e
      split at e
      · next y l1 e1 => exact ih _ l1 (onHost_made hl (fun _ _ => by simp) e1) m k' l' e
      · simp at e
    | lacks a =>
      simp only [next] at e
      split at e
      · next y l1 e1 => exact ih _ l1 (onHost_made hl (fun _ _ => by simp) e1) m k' l' e
      · simp at e
    | create a x =>
      simp only [next] at e
      split at e
      · next y l1 e1 => exact ih _ l1 (onHost_made hl (fun _ _ => by simp) e1) m k' l' e
      · simp at e
    | filled ep =>
      simp only [next] at e
      split at e
      · next y l1 e1 => exact ih _ l1 (onHost_made hl (fun _ _ => by simp) e1) m k' l' e
      · simp at e
    | dec ct =>
      simp only [next] at e
      split at e
      · next y l1 e1 => exact ih _ l1 (onHost_made hl (fun _ _ => by simp) e1) m k' l' e
      · simp at e
end Refine.MoulinMajorityFull
