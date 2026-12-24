import KeyMoves.Witness.EchoAll
import KeyMoves.Witness.Premises

/-! # Control: no disclosure after the echo of round 6

* `late_breaks`: `Realizes` fails if an old party may disclose after it has sent its echo of round 6. The steps of the model keep the seed and the halves
  at this echo, where the specification erases them, so two of its rules are absent in this play.
* `late_shows`, `late_other`, `late_blank`: on each table the play gives a relation on the key in the real world, for two keys, and another value in the
  ideal one.
* `rule_refuses`, `rule_holds`: the step of the model refuses this disclosure, and on one table the same play then ends with no seed shown.
* `erased_holds`: on one table the play also fails if the late disclosure passes and is written to show nothing, as after this erasure. -/
namespace KeyMoves.Witness.Echo
open Finset Function Common

/-- The four honest roles have taken the task, no key was shown, and the coordinates of the point of line 1 differ by `u`. -/
def Started (st : State T₀) (u : F) : Prop := st.logs.shown = [] ∧ ∀ j ∈ four, let x := st.place (pl j)
  D₂.named (pl j) = false ∧ x.gone = false ∧ x.seat.isSome ∧ ∃ r ∈ x.runs 0, r.invite = plan source ∧ r.me = j ∧ r.task = some task ∧ r.rid = ridOf ∧
    (∀ l ∈ peers j, r.out l = some (leaves j l) ∧ r.got l = some (leaves l j)) ∧ r.step = 2 ∧ r.th = ridOf ∧ (j = old 1 → r.point.2 - r.point.1 = u)
instance (st : State T₀) (u : F) : Decidable (Started st u) := by unfold Started; infer_instance
theorem known : Cast.Known ⟨leaves, ridOf, source, 0⟩ := by unfold Cast.Known; decide +kernel
variable {σ α : Type} {h : Act T₀ → σ → Tab T₀ (Reply T₀ × σ)} {view : σ → State T₀} {t : Pos T₀ → Val T₀}
theorem Started.ends (H : Follows h view t) {s u} (a : Started (view s) u) : Ends h t (play leaves ridOf) s fun x _ => x = u := by
  let point (j : Role) := ((((view s).place (pl j)).runs 0).map (·.point)).getD 0
  refine (play_ends (y := ⟨leaves, ridOf, source, point⟩) H known (fun j hj => ?_) a.1).imp fun x _ e => e.trans ?_
  · obtain ⟨b, c, d, r, e, f₁, f₂, f₃, f₄, f₅, f₆, f₇, -⟩ := a.2 j hj
    obtain ⟨⟨K, i⟩, d⟩ := Option.isSome_iff_exists.1 d
    exact ⟨r, ⟨⟨K, i, b, c, d⟩, e⟩, ⟨f₁, f₂, f₃, f₄, by simp only [point, Option.mem_def.1 e]; rfl, f₅⟩, f₆, f₇⟩
  · obtain ⟨-, -, -, r, e, -, -, -, -, -, -, -, f⟩ := a.2 (old 1) (by decide)
    simp only [point, Option.mem_def.1 e]; exact f rfl
theorem making_then (xs : List (Act T₀)) (A : Environment T₀ α) : making xs A = making xs (pure ()) >>= fun _ => A := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Prog.ask x) (funext fun _ => ih)
theorem opens_real (t) : Ends (world (lateStep T₀ D₂ (picks D₂))) t (making (acts (5, 9)) (pure ())) ({}, 0) fun _ s => Started s.1 4 :=
  all_tables (P := fun t => ∃ r ∈ tabVal t ((making (acts (5, 9)) (pure ())).serve (world (lateStep T₀ D₂ (picks D₂))) ({}, 0)), Started r.2.1 4) (by decide +kernel) t
theorem opens_ideal (t) : Ends (idealIn D₂ (picks D₂) (lateStep T₀ D₂ (picks D₂))) t (making (acts (5, 9)) (pure ())) (({}, {}), 0) fun _ s => Started s.1.1 1 :=
  all_tables (P := fun t => ∃ r ∈ tabVal t ((making (acts (5, 9)) (pure ())).serve (idealIn D₂ (picks D₂) (lateStep T₀ D₂ (picks D₂))) (({}, {}), 0)),
    Started r.2.1.1 1) (by decide +kernel) t
theorem opens_other (t) : Ends (world (lateStep T₀ D₂ (picks D₂))) t (making (acts (5, 13)) (pure ())) ({}, 0) fun _ s => Started s.1 7 :=
  all_tables (P := fun t => ∃ r ∈ tabVal t ((making (acts (5, 13)) (pure ())).serve (world (lateStep T₀ D₂ (picks D₂))) ({}, 0)), Started r.2.1 7)
    (by decide +kernel) t
theorem making_none {o : Act T₀ → Bool} {q} {xs : List (Act T₀)} {A : Environment T₀ α} (a : xs.countP o = 0) (b : Law.Calls o A q) :
    Law.Calls o (making xs A) q := by simpa [a] using making_calls o xs b
theorem play_calls (leaf rid) : let A := (· = 4) <$> play leaf rid
    Law.Calls Act.opensCoin A 4 ∧ Law.Calls Act.weighs A 0 ∧ Law.Calls Act.tests A 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩

theorem breaks_of {xs : List (Act T₀)} (none : xs.countP Act.opensCoin = 0 ∧ xs.countP Act.weighs = 0 ∧ xs.countP Act.tests = 0)
    (yes : ∀ t, Ends (world (lateStep T₀ D₂ (picks D₂))) t (making xs (pure ())) ({}, 0) fun _ s => Started s.1 4)
    (no : ∀ t, Ends (idealIn D₂ (picks D₂) (lateStep T₀ D₂ (picks D₂))) t (making xs (pure ())) (({}, {}), 0) fun _ s => Started s.1.1 1) :
    ¬ RealizesIn lateStep := by
  obtain ⟨c₁, c₂, c₃⟩ := play_calls leaves ridOf
  refine not_realizesIn (q₁ := 4) (q₂ := 0) (q₃ := 0) _ (design_ok _) (picks_ok D₂) (making_none none.1 c₁) (making_none none.2.1 c₂)
    (making_none none.2.2 c₃) (by norm_num) (fun t => ?_) fun t => ?_ <;> rw [making_then]
  · exact Ends.bind (Q := fun x _ => x) (yes t) fun _ _ a => .map (a.ends follows_real)
  · exact Ends.bind (Q := fun x _ => ¬ x) (no t) fun _ _ a => .map ((a.ends follows_ideal).imp fun x _ e => by rw [e]; decide +kernel)

/-- **The play shows a relation on the key.** With the changed step, on each table, the play ends with the value 4. This is `1 + 3/4 (9 - 5)` for the key
`(5, 9)`. After the birth all acts are acts of the network and of the two named places, and no point, piece or stream is read. It shows one relation, and not the
whole key. -/
theorem late_shows (t : Pos T₀ → Val T₀) : ∃ r ∈ tabVal t ((whole (5, 9)).serve (world (lateStep T₀ D₂ (picks D₂))) ({}, 0)), r.1 = 4 := by
  rw [whole, making_then]
  exact Ends.bind (Q := fun x _ => x = 4) (opens_real t) fun _ _ a => a.ends follows_real
/-- **Under the key `(5, 13)` it ends with the value 7,** on each table. So what the adversary sees depends on the key, and no simulator that lacks the key
could give both values. This last step is an argument, and not a theorem here. -/
theorem late_other (t : Pos T₀ → Val T₀) : ∃ r ∈ tabVal t ((whole (5, 13)).serve (world (lateStep T₀ D₂ (picks D₂))) ({}, 0)), r.1 = 7 := by
  rw [whole, making_then]
  exact Ends.bind (Q := fun x _ => x = 7) (opens_other t) fun _ _ a => a.ends follows_real
/-- **In the ideal world it ends with the value 1,** which the key of zeros gives, on each table. -/
theorem late_blank (t : Pos T₀ → Val T₀) : ∃ r ∈ tabVal t ((whole (5, 9)).serve (idealIn D₂ (picks D₂) (lateStep T₀ D₂ (picks D₂))) (({}, {}), 0)), r.1 = 1 := by
  rw [whole, making_then]
  exact Ends.bind (Q := fun x _ => x = 1) (opens_ideal t) fun _ _ a => a.ends follows_ideal
/-- **`Realizes` needs the rule where the seed is kept.** If an old party may disclose its seed and halves after its echo of round 6, one environment with four replies to round 3 tells the worlds apart
with chance 1, and the bound is under 1/100. The simulator is the written one with the same change. The theorem does not speak of other simulators. -/
theorem late_breaks : ¬ RealizesIn lateStep := breaks_of (by decide +kernel) opens_real opens_ideal

/-- **The step of the model refuses.** A run that has sent its echo of round 6 cannot be disclosed, in any design and state. -/
theorem rule_refuses {T : Sorts} (D : Design T) (t : Pos T → Val T) (st : State T) (p n : ℕ) (r : Run T) (e : (st.place p).runs n = some r) (step : 7 ≤ r.step) :
    val t (disclose D st p n) = none := by
  simp [disclose, e, step]
/-- **Under the steps of the model** the same play reaches the echo and the opened share on one table. Line 2 keeps its run and its seed, and the result
is not the relation. This is one table only, and `Realizes` gives the rest. -/
theorem rule_holds : ∃ r ∈ tabVal table ((whole (5, 9)).serve (world (step D₂ (picks D₂))) ({}, 0)), r.1 ≠ 4 ∧ ¬ r.2.1.Knows D₂ (.seed 2 0) ∧
    ((r.2.1.place 1).runs 0).map (·.step) = some 8 ∧ ((r.2.1.place 2).runs 0).map (·.step) = some 7 := by decide +kernel
/-- A late disclosure that ends the run and shows nothing, as at a party that has erased its seed and halves at the echo. The erasure itself is not modelled. -/
def erasedStep (T : Sorts) (D : Design T) (C : Picks T) (k : ℕ → T.V) : Act T → State T → Step T
  | .disclose p n, st => disclose D st p n <|> do let r ← st.run D p n 7; guard (r.me.new = false); pure ([], st.quit p n r [])
  | x, st => step D C k x st
/-- **If it shows nothing,** the same play passes the late disclosure on one table. The run of line 2 ends, no key has shown, and the result is not the relation. -/
theorem erased_holds : ∃ r ∈ tabVal table ((whole (5, 9)).serve (world (erasedStep T₀ D₂ (picks D₂))) ({}, 0)), r.1 ≠ 4 ∧ r.2.1.logs.shown = [] ∧
    ((r.2.1.place 1).runs 0).map (·.step) = some 8 ∧ ((r.2.1.place 2).runs 0).isNone := by decide +kernel

end KeyMoves.Witness.Echo
