import Common.Hops.Proof.BoxTop
/-! # Points read at the end, and the theorem collides -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {I Q α Z β γ : Type} {R : Q → Type} {V : Z → Type}

theorem leaves_reads (watch : Z → Bool) (l : List Z) (h : ∀ z ∈ l, watch z) (L : Seen V) :
    Leaves (fun r => (∀ a ∈ r.1, a ∈ r.2) ∧ ∀ a ∈ L, a ∈ r.2) ((reads l : Prog Z V _).serve (logger watch) L) := by
  induction l generalizing L with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => h⟩
  | cons z l ih =>
    intro y
    show Leaves _ (((⟨z, y⟩ :: ·) <$> reads l).serve (logger watch) (if watch z then ⟨z, y⟩ :: L else L))
    rw [if_pos (h z List.mem_cons_self), Law.map_eq, Law.serve_bind]
    refine leaves_bind (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _) fun r ⟨a, b⟩ => ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact b _ List.mem_cons_self
      · exact a x hx
    · exact b x (List.mem_cons_of_mem _ hx)
theorem raise_read (plays : Plays) (t : Prog (Empty ⊕ Z) (Two Nothing V) β) (l : List Z) (g : β → Seen V → γ) :
    raise (t >>= fun b => g b <$> lower (reads l)) = (raise t).bind fun b => (reads l).bind fun s => .ret (g b s) := by
  refine (via_bind _ _ _).trans (congrArg _ (funext fun b => (via_bind _ _ _).trans ?_))
  exact congrArg (Prog.bind · _) ((plays.1 _ _ _).1 _)
variable (Γ : Game I R α) (o : Q → Bool) (watch : Γ.Z → Bool) (A : I → Prog Q R α) (pts : α → Γ.σ → List Γ.Z)
  {D : Type} (mark : (z : Γ.Z) → Γ.V z → D)
theorem ending_le (plays : Plays) (fixes : Fixes) : (Γ.ending watch pts fun _ l => ¬ Apart mark l).chance A ≤
    ((Γ.ending watch pts fun _ l => ¬ Apart mark l).logged o watch fun _ _ l => ¬ Apart mark l).chance A := by
  refine le_of_eq_of_le ((logged_same (Γ.ending watch pts fun _ l => ¬ Apart mark l) o watch A plays fixes).symm.trans
    (chance_logged (Γ.ending watch pts fun _ l => ¬ Apart mark l) o watch A fixes fun b _ => b)) (le_of_le_of_eq ?_
    (chance_logged (Γ.ending watch pts fun _ l => ¬ Apart mark l) o watch A fixes fun _ l => ¬ Apart mark l).symm)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le _ ?_ _)
  refine leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_true _) fun r _ => ?_
  refine (congrArg (fun t => Leaves (fun b : Bool × Seen Γ.V => @decide (b.1 = true) (propDecidable _) = true →
    @decide (¬ Apart mark b.2) (propDecidable _) = true)
    (Prog.serve (logger watch) t r.2.2)) (raise_read plays (Γ.last r.1 r.2.1) ((pts r.1 r.2.1).filter watch)
      fun _ l => @decide (¬ Apart mark l) (propDecidable _))).mpr ?_
  erw [Law.serve_bind]
  refine leaves_bind (leaves_true _) fun b _ => ?_
  erw [Law.serve_bind]
  refine leaves_bind (leaves_reads watch _ (fun z hz => (List.mem_filter.1 hz).2) _) fun s hs h => ?_
  simp only [decide_eq_true_eq] at h ⊢
  exact fun u => h fun a ha b hb => u a (hs.1 a ha) b (hs.1 b hb)
theorem le_ending (plays : Plays) (splits : Splits) : Γ.chance A ≤ (Γ.ending watch pts fun b l => b ∧ Apart mark l).chance A +
    (Γ.ending watch pts fun _ l => ¬ Apart mark l).chance A := by
  have cut := splits I Q α R Γ A _ (fun a s => Γ.last a s >>= fun b => (b, ·) <$> lower (reads ((pts a s).filter watch)))
    Prod.fst (fun r => decide (r.1 ∧ Apart mark r.2)) (fun r => decide (¬ Apart mark r.2)) fun r h => by
      by_cases u : Apart mark r.2 <;> simp [h, u]
  have as (E : Bool → Seen Γ.V → Prop) [∀ b l, Decidable (E b l)] : ({ Γ with last := fun a s => (fun r => decide (E r.1 r.2)) <$>
      (Γ.last a s >>= fun b => (b, ·) <$> lower (reads ((pts a s).filter watch))) } : Game I R α) = Γ.ending watch pts E := by
    unfold Game.ending; congr 1; funext a s
    refine (Law.bind_assoc ..).trans (congrArg _ (funext fun b => (Law.bind_assoc ..).trans ?_))
    exact congrArg _ (funext fun l => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl))
  rw [← as fun b l => b ∧ Apart mark l, ← as fun _ l => ¬ Apart mark l]
  refine le_of_eq_of_le ?_ cut
  rw [plays.2, plays.2]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (lazy_play Γ.ν _ _ A (fun a s T => ?_) _)
  have e : raise (Prod.fst <$> (Γ.last a s >>= fun b => (b, ·) <$> lower (reads ((pts a s).filter watch)))) =
      raise (Γ.last a s) >>= fun b => reads ((pts a s).filter watch) >>= fun _ => .ret b := by
    refine Eq.trans (congrArg raise ?_) (raise_read plays _ _ fun b _ => b)
    exact (Law.bind_assoc ..).trans (congrArg _ (funext fun b => Law.bind_assoc ..))
  refine Eq.trans ?_ (congrArg (lazy Γ.ν · T) e).symm
  rw [lazy_bind]; simp only [extra, lazy_ret]; exact lazy_eq_map _ _
theorem collides (plays : Plays) (fixes : Fixes) (splits : Splits) : Collides := by
  intro I Q α R Γ o watch A
  refine ⟨logged_same Γ o watch A plays fixes, fun v k n pro bounds => ⟨fun D mark γ pos spread =>
    ⟨fun own => clash pro bounds own fixes mark pos spread, fun pts own => ?_⟩,
    fun rare ε pos few own => seldom pro bounds own fixes rare pos few⟩⟩
  have h := (ending_le Γ o watch A pts mark plays fixes).trans
    (clash (Γ := Γ.ending watch pts fun _ l => ¬ Apart mark l) pro bounds own fixes mark pos spread)
  exact ⟨h, (le_ending Γ watch A pts mark plays splits).trans (add_le_add le_rfl h)⟩
end Common.Hop.Rule
