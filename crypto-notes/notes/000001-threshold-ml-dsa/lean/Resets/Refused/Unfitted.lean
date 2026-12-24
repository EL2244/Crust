import Resets.Refused.Statement
import Common.Threshold.Refused.Proof.Swap
/-! # Headers that fit no command to reshare -/
noncomputable section
namespace Resets.Refused.Proof
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ}
def isMove : Move P.plain → Bool | .step _ _ (.inl (.reshare ..)) => true | _ => false
theorem bind0 {Q β γ : Type} {R : Q → Type} {o : Q → Bool} {K : β → Prop} {f : β → Prog Q R γ} (p : Prog Q R β)
    (h : p.Calls o 0) (l : Leaves K p) (hf : ∀ a, K a → (f a).Calls o 0) : (p.bind f).Calls o 0 := by
  induction p with
  | ret a => exact hf a l
  | draw q k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih => exact ⟨h.1, fun r => by simpa using ih r (by simpa using h.2 r) (l r)⟩
theorem serve0 {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} (I : σ → Prop)
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → (h x s).Calls o 0 ∧ Leaves (fun r => I r.2) (h x s))
    (p : Prog Q R β) : ∀ s, I s → (p.serve h s).Calls o 0 := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun s i b => ih b s i
  | ask x k ih => exact fun s i => bind0 _ (hh x s i).1 (hh x s i).2 fun a ha => ih a.1 a.2 ha
def Ok (i : τ.Id) (d : P.Desk U) : Prop :=
  ∀ p H past X, d.procs p = some ⟨H, past, some X⟩ → ∀ h n a, (X i).2 ≠ .inl (.reshare h n a)
theorem take_ok (no : ∀ H h n a, ¬ U.fits H (.reshare h n a)) {i run} {d : P.Desk U} (ok : Ok i d) (x) :
    Ok i (d.take i run x).1 ∧ ∀ p H past X, (d.take i run x).2.2 = .run p H past X → ∀ h n a, (X i).2 ≠ .inl (.reshare h n a) := by
  have up : ∀ p v, (∀ H past X, v = ⟨H, past, some X⟩ → ∀ h n a, (X i).2 ≠ .inl (.reshare h n a)) →
      Ok i ({ d with procs := update d.procs p (some v) } : P.Desk U) := fun p v hv q H past X e => by
    by_cases c : q = p
    · subst c; simp only [update_self, Option.some.injEq] at e; exact hv _ _ _ e
    · simp only [update_of_ne c] at e; exact ok _ _ _ _ e
  rcases x with t | (⟨p, H⟩ | ⟨p, p'⟩ | ⟨p, X⟩ | p) <;> simp only [Sessions.Desk.take]
  · exact ⟨ok, nofun⟩
  · split
    · exact ⟨up _ _ nofun, nofun⟩
    · exact ⟨ok, nofun⟩
  · split
    · rename_i v e _
      exact ⟨up _ _ fun H past X w => ok p H past X (w ▸ e), nofun⟩
    · exact ⟨ok, nofun⟩
  · split
    · split
      · rename_i t
        refine ⟨up _ _ fun H past Y w h n a e => ?_, nofun⟩
        cases w
        rw [show X i = ((X i).1, .inl (.reshare h n a)) from Prod.ext rfl e] at t
        exact no _ _ _ _ t.2.1
      · exact ⟨ok, nofun⟩
    · exact ⟨ok, nofun⟩
  · split
    · rename_i H past X e
      split
      · exact ⟨up _ _ nofun, fun _ _ _ _ w => by cases w; exact ok _ _ _ _ e⟩
      · exact ⟨ok, nofun⟩
    · exact ⟨ok, nofun⟩
/-- If no header fits a command to reshare, the reduction never passes one on, whatever the protocol reads. -/
theorem never_passed (no : ∀ H h n a, ¬ U.fits H (.reshare h n a)) (C) (A : Adversary (P.guarded U) α) (x) :
    (unguard C A x).Calls isMove 0 := by
  refine Prog.Calls.map (serve0 (fun b => ∀ i, Ok i (b.desk i)) (fun x b I => ?_) _ _ fun _ _ _ _ _ => nofun)
  cases x with
  | oracle => exact ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => I⟩
  | corrupt => exact ⟨trivial, I⟩
  | ideal c x => refine ⟨trivial, ?_⟩; show ∀ i, Ok i ((ite _ _ _ : _ × Books P U).2.desk i); split <;> exact I
  | step i run x =>
    obtain ⟨k1, k2⟩ := take_ok (run := run) no (I i) x
    have I' : ∀ j, Ok j (update b.desk i ((b.desk i).take i run x).1 j) := fun j => by
      by_cases c : j = i
      · subst c; simpa using k1
      · simpa [update_of_ne c] using I j
    simp only [replay]
    split
    · exact ⟨trivial, I⟩
    · split
      · exact ⟨trivial, I'⟩
      · rename_i p H past X e
        split
        · split
          · exact ⟨trivial, I'⟩
          · refine ⟨⟨?_, fun _ => trivial⟩, fun _ => I'⟩
            have := k2 _ _ _ _ e
            generalize (X i).2 = y at this
            rcases y with (_ | _ | _ | _ | _) | _
            all_goals first | exact le_rfl | exact absurd rfl (this _ _ _)
        · exact ⟨trivial, I⟩
      · exact ⟨trivial, I'⟩
theorem lbind {Q β γ : Type} {R : Q → Type} {K : β → Prop} {K' : γ → Prop} {f : β → Prog Q R γ} (p : Prog Q R β)
    (l : Leaves K p) (hf : ∀ a, K a → Leaves K' (f a)) : Leaves K' (p.bind f) := by
  induction p with
  | ret a => exact hf a l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact fun r => ih r (l r)
theorem lall {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem bcongr {Q β γ : Type} {R : Q → Type} {K : β → Prop} {f g : β → Prog Q R γ} (p : Prog Q R β)
    (l : Leaves K p) (h : ∀ a, K a → f a = g a) : p.bind f = p.bind g := by
  induction p with
  | ret a => exact h a l
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (l b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (l r))
theorem sleaves {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} (I : σ → Prop)
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, o x = false → I s → Leaves (fun r => I r.2) (h x s))
    (p : Prog Q R β) : p.Calls o 0 → ∀ s, I s → Leaves (fun r => I r.2) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ _ i => i
  | draw q k ih => exact fun c s i b => ih b (c b) s i
  | ask x k ih =>
    intro c s i
    have hx : o x = false := by have := c.1; cases e : o x <;> simp_all
    exact lbind _ (hh x s hx i) fun a ha => ih a.1 (by simpa using c.2 a.1) a.2 ha
theorem same (f) (E : Env O RO) (C) (win : Goal P.plain α) (B : Adversary P.plain α) (hB : ∀ x, (B x).Calls isMove 0) :
    (Model.static f : Model P.plain).adv E C win.voided B = (Model.static f : Model P.plain).adv E C win B := by
  refine congrArg E.Pr (bcongr (K := fun r => r.2.log.voided = r.2.log) _ (lbind _ (lall _) fun r _ =>
    sleaves (fun g : Config P.plain => g.log.voided = g.log) (fun x g o I => ?_) _ (hB _) _ ?_) fun r e => ?_)
  · cases x with
    | oracle x => exact fun _ => I
    | corrupt i => show (ite _ _ _ : _ × Config P.plain).2.log.voided = (ite _ _ _ : _ × Config P.plain).2.log; rw [if_neg (fun h => h.1)]; exact I
    | ideal c x => exact x.elim
    | step i run x =>
      simp only [Model.answer]
      split
      · refine lbind _ (lall _) fun c _ => lbind _ (lall _) fun y _ => ?_
        have v : voided (S := P.plain) x = x := by rcases x with (_ | _ | _ | _ | _) | _ <;> first | rfl | cases o
        have I2 := congrArg Log.events I
        show Log.voided _ = _
        simp only [Log.voided, Log.add, List.map_cons, v] at I2 ⊢
        rw [I2]
      · exact I
  · simp [Log.voided, Function.comp_def]
  · show win r.1 { r.2 with log := r.2.log.voided } = win r.1 r.2
    rw [e]
theorem unfitted : Unfitted := fun _ _ _ _ _ _ f E C win A no => same f E C win _ (never_passed no C A)
end Resets.Refused.Proof
