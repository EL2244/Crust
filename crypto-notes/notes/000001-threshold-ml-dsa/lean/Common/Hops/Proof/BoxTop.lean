import Common.Hops.Proof.BoxJoin
/-! # The proof of Collides -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {I Q Z α β : Type} {R : Q → Type} {V : Z → Type}

variable (Γ : Game I R α) (o : Q → Bool) (watch : Γ.Z → Bool) (A : I → Prog Q R α)
def theLog : Prog Γ.Z Γ.V (Bool × Seen Γ.V) :=
  logRun watch o (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (Γ.last a s)) A
theorem chance_logged (fixes : Fixes) (E : Bool → Seen Γ.V → Prop) : (Γ.logged o watch fun b _ l => E b l).chance A =
    (lazy Γ.ν ((theLog Γ o watch A).bind fun r => .ret (decide (E r.1 r.2))) (fun _ => none) true).toReal :=
  ((fixes _ _ _ _ _ _ _ _ _ _ _ A).2.1).trans (congrArg (fun p => (lazy Γ.ν p (fun _ => none) true).toReal)
    (play_map _ _ _ (fun r : Bool × Seen Γ.V => decide (E r.1 r.2)) A))
theorem logged_same (plays : Plays) (fixes : Fixes) : (Γ.logged o watch fun b _ _ => b).chance A = Γ.chance A := by
  rw [chance_logged Γ o watch A fixes fun b _ => b, plays.2]
  simp only [Bool.decide_eq_true]; exact congrArg (fun p => (lazy Γ.ν p (fun _ => none) true).toReal) (logRun_fst ..)
theorem watched : Leaves (fun r => ∀ a ∈ r.2, watch a.1) (theLog Γ o watch A) := by
  unfold theLog; rw [logRun_eq]; exact leaves_note watch _ [] fun _ h => nomatch h
theorem joined_none : joined watch (fun _ => none) (fun _ => none) = (fun _ => none : Tab Γ.V) := funext fun _ => ite_self _
variable {Γ o watch A} {v : Gains} {k n : ℕ} (pro : Γ.Profile o (fun _ => false) fun _ => k) (bounds : v.Bounds o A)
  (own : Γ.Own o (onSide watch) A n)
include pro bounds own
theorem clash (fixes : Fixes) {D : Type} (mark : (z : Γ.Z) → Γ.V z → D) {γ : ℝ} (pos : 0 ≤ γ) (spread : Spread Γ watch mark γ) :
    (Γ.logged o watch fun _ _ l => ¬ Apart mark l).chance A ≤ v.collide k n γ := by
  obtain ⟨-, s₀⟩ := nonempty_of_run Γ.ν (Γ.first ())
  let f : Unit → (z : Γ.Z) → Γ.V z → D ⊕ Γ.Z := fun _ z y => if watch z then .inl (mark z y) else .inr z
  have rule := ((bounds k n).1 γ pos).2.2.1 Unit Γ.Z _ Γ.V (.pure ()) Γ.ν f
    (fun _ => relayOf (spying Γ o watch probeLook probeAsk) s₀) (fun _ z z' y' ne => by
      by_cases w : watch z <;> by_cases w' : watch z'
      · simpa [f, w, w'] using spread z z' y' w w' ne
      all_goals simp [f, w, w', ne])
    fun _ => fits_spying Γ o watch probeLook probeAsk (fun z => ⟨.ask z, id, rfl, rfl⟩) (fun z => ⟨.look z, id, rfl⟩) pro own s₀
  refine le_of_eq_of_le ?_ rule
  rw [chance_logged Γ o watch A fixes fun _ l => ¬ Apart mark l]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Eq.symm ((PMF.pure_bind _ _).trans ?_))
  have e := (run_relayOf (spying Γ o watch probeLook probeAsk) s₀ A).trans (run_spying Γ o watch _ _ A)
  have key := fun K : Seen Γ.V → Bool => (congrArg (fun t => lazy Γ.ν ((((fun _ => ()) <$> t).serve Collide.answer []).bind
    fun r => .ret (K r.2)) fun _ => none) e).trans (law_collide Γ.ν watch K _ _ _ _)
  refine Eq.trans (congrArg (lazy Γ.ν · fun _ => none) (congrArg (Prog.bind (((fun _ => ()) <$>
    (relayOf (spying Γ o watch probeLook probeAsk) s₀).run (framed A)).serve Collide.answer [])) (funext fun r => congrArg Prog.ret
    (decide_eq_decide.2 Iff.rfl)))) ((key fun l => decide (∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ f () a.1 a.2 = f () b.1 b.2)).trans ?_)
  rw [joined_none, ← logRun_eq]
  refine congrArg (lazy _ · _) (bind_congr_leaves (watched Γ o watch A) fun r w => congrArg _ (decide_eq_decide.2 ?_))
  simp only [Apart, not_forall]
  exact ⟨fun ⟨a, ha, b, hb, ne, e⟩ => ⟨a, ha, b, hb, by simpa [f, w a ha, w b hb] using e, ne⟩,
    fun ⟨a, ha, b, hb, e, ne⟩ => ⟨a, ha, b, hb, ne, by simp [f, w a ha, w b hb, e]⟩⟩
omit pro bounds own in
theorem any_rare (rare : (z : Z) → Set (V z)) (l : Seen V) : (l.anyM fun y => (fun S => decide (y.2 ∈ S)) <$>
    Search.others (V := Nothing) (Y := V) (.ret (rare y.1))) = .ret (decide (∃ a ∈ l, a.2 ∈ rare a.1)) := by
  induction l with
  | nil => exact congrArg Prog.ret (by simp : false = decide (∃ a ∈ ([] : Seen V), a.2 ∈ rare a.1))
  | cons a l ih =>
    by_cases h : a.2 ∈ rare a.1
    · refine Eq.trans ?_ (congrArg Prog.ret (decide_eq_true ⟨a, List.mem_cons_self, h⟩).symm)
      show (match decide (a.2 ∈ rare a.1) with | true => pure true | false => _) = _
      rw [decide_eq_true h]; rfl
    · refine Eq.trans ?_ (ih.trans (congrArg Prog.ret (decide_eq_decide.2 (by simp [h]))))
      show (match decide (a.2 ∈ rare a.1) with | true => pure true | false => _) = _
      rw [decide_eq_false h]
theorem seldom (fixes : Fixes) (rare : (z : Γ.Z) → Set (Γ.V z)) {ε : ℝ} (pos : 0 ≤ ε)
    (few : ∀ z, watch z → (Γ.ν z).toOuterMeasure (rare z) ≤ .ofReal ε) :
    (Γ.logged o watch fun _ _ l => ∃ a ∈ l, a.2 ∈ rare a.1).chance A ≤ max 0 (v.search k n ε) := by
  obtain ⟨-, s₀⟩ := nonempty_of_run Γ.ν (Γ.first ())
  let S : (z : Γ.Z) → Set (Γ.V z) := fun z => if watch z then rare z else ∅
  have rule := ((bounds k n).1 ε pos).2.1 Unit Γ.Z Empty Γ.V Nothing ⟨.pure (), fun e => e.elim, Γ.ν, fun _ z => .ret (S z)⟩
    (fun _ => .ofReal ε) (fun _ => relayOf (spying Γ o watch seekLook seekAsk) s₀) (fun _ z => ⟨trivial, by
      show (Γ.ν z).toOuterMeasure (S z) ≤ _
      by_cases w : watch z
      · simpa [S, w] using few z w
      · simp [S, w]⟩) (by simp)
    fun _ => fits_spying Γ o watch seekLook seekAsk (fun z => ⟨.ask z, id, rfl, rfl⟩) (fun z => ⟨.look z, id, rfl⟩) pro own s₀
  refine ENNReal.toReal_le_of_le_ofReal (le_max_left _ _) (le_of_eq_of_le ?_ (rule.trans (ENNReal.ofReal_le_ofReal
    (le_max_right _ _)))) |> le_of_eq_of_le
    (chance_logged Γ o watch A fixes fun _ l => ∃ a ∈ l, a.2 ∈ rare a.1)
  refine congrArg (fun p : PMF Bool => p true) (Eq.symm ((PMF.pure_bind _ _).trans ?_))
  have e := (run_relayOf (spying Γ o watch seekLook seekAsk) s₀ A).trans (run_spying Γ o watch _ _ A)
  have key := fun K : Seen Γ.V → Bool => (congrArg (fun t => lazy (both Γ.ν) ((((fun _ => ()) <$> t).serve Search.answer []).bind
    fun r => .ret (K r.2)) fun _ => none) e).trans (law_search Γ.ν watch K _ _ _ _)
  refine Eq.trans (congrArg₂ (fun μ t => lazy μ t fun _ => none) ?_ (congrArg (Prog.bind (((fun _ => ()) <$>
    (relayOf (spying Γ o watch seekLook seekAsk) s₀).run (framed A)).serve Search.answer [])) (funext fun r => any_rare S r.2)))
    ((key fun l => decide (∃ a ∈ l, a.2 ∈ S a.1)).trans ?_)
  · funext c; rcases c with e | z
    · exact e.elim
    · rfl
  · rw [joined_none, ← logRun_eq]
    refine congrArg (lazy _ · _) (bind_congr_leaves (watched Γ o watch A) fun r w => congrArg _ (decide_eq_decide.2 ?_))
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, by simpa [S, w a ha] using h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, by simpa [S, w a ha] using h⟩⟩
end Common.Hop.Rule
