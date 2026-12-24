import ExactSeeds.Robust.Proof.Join.RunTwin
/-! # Commits, reveals and tests on equal seats, and on seats that follow them -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Function Common
open RobustTools (Committing)

variable {Γ : Profile} {G : Engine Γ} {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {o : (z : G.Hash) → Prog Q R z.Ans} {o' : (z : G.Hash) → Prog Q' R' z.Ans} {o'' : (z : G.Hash) → Prog Q'' R'' z.Ans}
  {t t' : G.tallies.State} {g : G.Dg} {j : G.H}

/-- The second seat follows the first. -/
def Seat (x x' : G.tallies.Seat) : Prop := x'.frame = x.frame ∧ x'.root = x.root ∧ (x'.listed ↔ x.listed) ∧ ¬ x.gone ∧ ¬ x'.gone ∧
  (x.root ≠ none → x'.m = x.m ∧ x'.salt = x.salt)
theorem seats_get (S : Seats t t') (g j) :
    (t.seat g j = none ∧ t'.seat g j = none) ∨ ∃ x x', t.seat g j = some x ∧ t'.seat g j = some x' ∧ Seat x x' := by
  have := S g j
  rcases e : t.seat g j with _ | x <;> rcases e' : t'.seat g j with _ | x' <;> simp only [e, e'] at this
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨x, x', rfl, rfl, this⟩]
theorem seats_put (S : Seats t t') {x x'} (k : Seat x x') : Seats (t.put g j x) (t'.put g j x') := fun g' j' => by
  by_cases c : g' = g
  · subst c
    by_cases d : j' = j
    · subst d
      simp only [Committing.State.put, update_self]
      exact k
    · simpa only [Committing.State.put, update_self, update_of_ne, d, ne_eq, not_false_eq_true] using S g' j'
  · simpa only [Committing.State.put, update_of_ne c] using S g' j'
theorem seats_reveal (S : Seats t t') (g j root) : t.reveal g j root = (none, t) ∨ ∃ z x' t₂, t.reveal g j root = (some z, t₂) ∧
    t'.seat g j = some x' ∧ Seats t₂ (t'.put g j { x' with m := z.1, salt := z.2, root := some root }) := by
  unfold Committing.State.reveal
  rcases seats_get S g j with ⟨e, -⟩ | ⟨x, x', e, e', k⟩ <;> simp only [e]
  · exact .inl trivial
  split_ifs
  · exact .inr ⟨_, x', _, rfl, e', seats_put S ⟨k.1, rfl, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, fun _ => ⟨rfl, rfl⟩⟩⟩
  · exact .inl rfl

theorem dry_leaves (E : G.H → G.Shown) : ∀ l : List G.H, Dry (Committing.leaves (S := G.tallies) g E l)
  | [] => trivial
  | _ :: l => fun _ => (dry_leaves E l).bind fun _ => trivial
theorem dry_fits (x : G.tallies.Frame) (root : G.Dg) (E : G.H → G.Shown) : Dry (Committing.fits (S := G.tallies) g x root E) :=
  (dry_leaves E _).bind fun _ _ => trivial
/-- The test of a list gives one verdict on both sides, and the seats that follow repeat it. -/
theorem double_test (S : Seats t t') (g j E) (T : Tape G) : Double o o' (fun T r r' => r' = r ∧
      ∃ t₂, Replays o'' T ((t'.test g False j E).via fun z => o'' (.tally z)) (r.1, t₂) ∧ Seats r.2 t₂) T
    ((t.test g False j E).via fun z => o (.tally z)) ((t.test g False j E).via fun z => o' (.tally z)) := by
  unfold Committing.State.test
  rcases seats_get S g j with ⟨e, e'⟩ | ⟨x, x', e, e', k⟩ <;> simp only [e, e']
  · exact .pure ⟨rfl, t', .pure _, S⟩
  rw [k.2.1]
  rcases r : x.root with _ | root
  · exact .pure ⟨rfl, t', .pure _, S⟩
  have c : (¬ x'.listed ∧ ¬ x'.gone) ↔ (¬ x.listed ∧ ¬ x.gone) := by simp only [k.2.2.1, k.2.2.2.1, k.2.2.2.2.1]
  have m := k.2.2.2.2.2 (by rw [r]; nofun)
  by_cases d : ¬ x.listed ∧ ¬ x.gone
  · simp only [if_pos d, if_pos (c.2 d), via_map, k.1, m.1, m.2, IsEmpty.forall_iff, and_true]
    refine (double_dry (o'' := o'') (dry_fits x.frame root _) T).map fun T' ok _ _ z => ⟨by rw [z.1], _, z.2.map _, ?_⟩
    exact seats_put S ⟨rfl, rfl, .rfl, d.2, k.2.2.2.2.1, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [if_neg d, if_neg (mt c.1 d)]
    exact .pure ⟨rfl, t', .pure _, S⟩
/-- A commit draws one salt and gives one commitment. -/
theorem double_commit (t : G.tallies.State) (g j x m) (T : Tape G) :
    Double o o' (fun _ r r' => r' = r ∧ ∃ d salt, r = (some d, t.put g j ⟨x, m, salt, none, False, False, False⟩)) T
      ((t.commitTo g j x m).via fun z => o (.tally z)) ((t.commitTo g j x m).via fun z => o' (.tally z)) :=
  .draw _ fun salt => Double.call (.tally (.commit g j m salt)) fun d _ => .pure ⟨rfl, d, salt, rfl⟩
end ExactSeeds.Robust.Join.Proof.Runs
