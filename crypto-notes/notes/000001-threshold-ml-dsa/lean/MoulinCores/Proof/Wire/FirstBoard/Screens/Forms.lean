import MoulinCores.Proof.Wire.FirstBoard.Defs
import MoulinCores.Proof.Wire.FirstBoard.Screens.Tools

/-! # Boards that differ in Open and Answer alone -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Screen
open Common Common.KeyOnly SeedEngine Finset Function Classical MoulinCores.Wire.Locks
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) {α : Type}

/-- All cells but blinds, screens and factors. -/
def Plain : Z R → Prop
  | .inr (.screens _) | .inr (.blinds _) | .inl (.inr (.screen _)) | .inl (.inr (.factor _)) | .inl (.inr (.blind₁ _))
  | .inl (.inr (.blind₂ _)) => False
  | _ => True
abbrev Ans (R : Rings p) := (p.Party → R.Λ .mask) × Hid R
abbrev Op (R : Rings p) := Notes R → p.Party → Name → View → Job R → Run R (Twin R)
abbrev Inn (R : Rings p) := Notes R → p.Party → Name → View → Twin R → Job R → (p.Party → Twin R) → Run R (Ans R)
def answerWith (inn : Inn R) (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) : Run R (Ans R × Notes R) := do
  let ξ : p.Party → Twin R ← look (.keys a v e)
  let y ← inn M j a v e J ξ
  pure (← cover J.crew (ξ j) j (.answer a v e) y, noted M j (.answer a v e) y)
def rule (op : Op R) (inn : Inn R) : (x : Post R) → Board R → Run R (x.Reply × Notes R × (Name → p.Party → Tag R))
  | .fix .., B => pure ((), B.2)
  | .hash z, B => (·, B.2) <$> (B.2.1.set z).elim (look (.hash z)) pure
  | .give j y _, B => (fun d => (d j, B.2)) <$> deposit y
  | .test a j v reply, B => (·, B.2) <$> test panel C C' 3 B a j v reply
  | .send j (.top a msg) J, (_, M, kept) => (fun y => (y, noted M j (.top a msg) y, kept)) <$> sample (top panel C C' M j a msg J)
  | .send j (.stage a s v) J, (_, M, kept) => (fun y => ((Label.stage a s v).shown j y, noted M j _ y, keep kept j (.stage a s v) y)) <$>
      stage panel C C' 3 M j a s v J
  | .send j (.open a v) J, (_, M, kept) => (fun y => (y, noted M j (.open a v) y, kept)) <$> op M j a v J
  | .send j (.answer a v e) J, (_, M, kept) => (fun y => (y.1, y.2, kept)) <$> answerWith inn M j a v e J
def gen (op : Op R) (inn : Inn R) : Side R := side panel C (rule panel C C' op inn)
/-- The draw of `u` with the values of forms 0 to 2. -/
def drawn (ϑ : ℕ) : Inn R := fun M j a v e J ξ => sample (unif (Label.answer a v e).Msg) >>= inner panel C C' ϑ M j a v e J ξ
theorem mid_eq {ϑ : ℕ} (h : ϑ ≤ 2) : mid panel C C' 3 ϑ = gen (R := R) panel C C' («open» panel C C' ϑ) (drawn panel C C' ϑ) := by
  unfold mid gen
  congr 1
  funext x B
  obtain ⟨_, M, kept⟩ := B
  rcases x with _ | _ | ⟨j, l, J⟩ | _ | _
  · rfl
  · rfl
  · cases l
    · rfl
    · rfl
    · rfl
    · simp only [rule, answer, answerWith, drawn, if_pos h, bind_assoc]
  · rfl
  · rfl

/-- Neither Open nor Answer. -/
def Other : Bytes ⊕ Post R → Prop | .inr (.send _ (.open ..) _) | .inr (.send _ (.answer ..) _) => False | _ => True
variable {panel C C'}
theorem gen_other {op op' : Op R} {inn inn' : Inn R} {x} (h : Other x) (B : Board R) :
    gen panel C C' op inn x B = gen panel C C' op' inn' x B := by
  obtain ⟨_, M, kept⟩ := B
  rcases x with _ | _ | _ | ⟨j, l, J⟩ | _ | _
  any_goals rfl
  cases l
  any_goals rfl
  all_goals exact h.elim
theorem reads_look {z : Table R} (h : Plain (.inr z)) : Reads Plain (look z : Run R z.Val) := reads_call h
theorem reads_deposit (y : Lot) : Reads Plain (deposit y : Run R _) := (reads_look (z := .hands y) trivial).map _
theorem reads_sums (J : Job R) : Reads Plain (sums panel C C' J) :=
  ((reads_deposit _).map _).bind fun _ => ((reads_deposit _).map _).bind fun _ => ((reads_deposit _).map _).bind fun _ => trivial
theorem asks_sums (J : Job R) : Asks (sums panel C C' J) := fun _ _ _ => trivial
theorem reads_cover (c : p.Crew) (ξ : Twin R) (j : p.Party) (a v e y) : Reads Plain (cover c ξ j (.answer a v e) y : Run R _) :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem reads_other {op : Op R} {inn : Inn R} {x} (h : Other x) (B : Board R) : Reads Plain (gen panel C C' op inn x B) := by
  obtain ⟨_, M, kept⟩ := B
  rcases x with z | x
  · exact (reads_call (P := Plain) (V := V R) (z := Sum.inl (Sum.inl z)) trivial).map _
  refine reads_ite (Reads.map _ ?_) trivial
  rcases x with _ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | _
  · trivial
  · refine Reads.map _ ?_
    rcases M.set z with _ | v
    · exact reads_look (z := .hash z) trivial
    · trivial
  · cases l
    · exact (reads_sample _).map _
    · exact Reads.map _ ((reads_sample _).bind fun _ => Reads.bind (reads_ite (reads_pure _) (reads_pure _)) fun _ => reads_pure _)
    · exact h.elim
    · exact h.elim
  · exact (reads_deposit y).map _
  · trivial
theorem gen_open (op : Op R) (inn : Inn R) (j a v J) (B : Board R) : gen panel C C' op inn (.inr (.send j (.open a v) J)) B =
    if B.1.Allows panel C B.2.1.who (.send j (.open a v) J) then
      (fun y => (y, B.1.note (.send j (.open a v) J) y, noted B.2.1 j (.open a v) y, B.2.2)) <$> op B.2.1 j a v J else pure (0, B) := by
  simp only [gen, side, rule, Functor.map_map]; rfl
theorem gen_answer (op : Op R) (inn : Inn R) (j a v e J) (B : Board R) : gen panel C C' op inn (.inr (.send j (.answer a v e) J)) B =
    if B.1.Allows panel C B.2.1.who (.send j (.answer a v e) J) then
      (fun y => (y.1, B.1.note (.send j (.answer a v e) J) y.1, y.2, B.2.2)) <$> answerWith inn B.2.1 j a v e J else pure (0, B) := by
  simp only [gen, side, rule, Functor.map_map]; rfl
theorem cases_other {E : Bytes ⊕ Post R → Prop} (h : ∀ x, Other x → E x) (h₁ : ∀ j a v J, E (.inr (.send j (.open a v) J)))
    (h₂ : ∀ j a v e J, E (.inr (.send j (.answer a v e) J))) (x) : E x := by
  rcases x with _ | _ | _ | ⟨j, l, J⟩ | _ | _
  case inr.send => cases l; exacts [h _ trivial, h _ trivial, h₁ .., h₂ ..]
  all_goals exact h _ trivial
theorem reads_gen {P : Z R → Prop} (hP : ∀ z, Plain z → P z) {op : Op R} {inn : Inn R} (h₁ : ∀ M j a v J, Reads P (op M j a v J))
    (h₂ : ∀ M j a v e J ξ, Reads P (inn M j a v e J ξ)) (x) (B : Board R) : Reads P (gen panel C C' op inn x B) := by
  refine cases_other (E := fun x => Reads P (gen panel C C' op inn x B)) (fun x h => reads_mono (reads_other h B) hP)
    (fun j a v J => ?_) (fun j a v e J => ?_) x
  · rw [gen_open]; exact reads_ite ((h₁ ..).map _) trivial
  · rw [gen_answer]
    exact reads_ite (Reads.map _ ⟨hP _ trivial, fun ξ => (h₂ ..).bind fun y => (reads_mono (reads_cover ..) hP).bind fun _ => trivial⟩) trivial
theorem blur_gen {op op' : Op R} {inn inn' : Inn R} (h₁ : ∀ M j a v J, Blur (ν R) (op M j a v J) (op' M j a v J))
    (h₂ : ∀ M j a v e J ξ, Blur (ν R) (inn M j a v e J ξ) (inn' M j a v e J ξ)) (x) (B : Board R) :
    Blur (ν R) (gen panel C C' op inn x B) (gen panel C C' op' inn' x B) := by
  refine cases_other (E := fun x => Blur (ν R) (gen panel C C' op inn x B) (gen panel C C' op' inn' x B))
    (fun x h => by rw [gen_other h]; exact .refl _) (fun j a v J => ?_) (fun j a v e J => ?_) x
  · rw [gen_open, gen_open]; split_ifs
    · simp only [← bind_pure_comp]; exact (h₁ _ j a v J).left _
    · exact .refl _
  · rw [gen_answer, gen_answer]; split_ifs
    · simp only [← bind_pure_comp]
      exact Blur.left (Blur.right _ fun ξ => (h₂ _ j a v e J ξ).left _) _
    · exact .refl _
theorem via_gen {k : (z : Z R) → Run R (V R z)} (hk : ∀ z, Plain z → k z = call z) (op : Op R) (inn : Inn R) (x) (B : Board R) :
    (gen panel C C' op inn x B).via k =
      gen panel C C' (fun M j a v J => (op M j a v J).via k) (fun M j a v e J ξ => (inn M j a v e J ξ).via k) x B := by
  refine cases_other (E := fun x => (gen panel C C' op inn x B).via k = gen panel C C' _ _ x B)
    (fun x h => (via_eq (reads_other h B) hk).trans (gen_other h B)) (fun j a v J => ?_) (fun j a v e J => ?_) x
  · rw [gen_open, gen_open]; split_ifs
    · rw [via_map]
    · rfl
  · rw [gen_answer, gen_answer]; split_ifs
    · simp only [via_map, answerWith, via_bind, via_eq (reads_look (z := .keys a v e) trivial) hk, via_eq (reads_cover ..) hk, via_pure]
    · rfl
theorem win_blur {k k' : Side R} (h : ∀ x B, Blur (ν R) (k x B) (k' x B)) : Exact R k k' := fun D => Blur.run h _ _ Prop D ind ind_le_one

end MoulinCores.Wire.First.Mid.Screen
