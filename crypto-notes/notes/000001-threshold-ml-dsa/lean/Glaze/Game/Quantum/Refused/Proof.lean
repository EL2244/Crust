import Glaze.Game.Quantum.Refused.Statement
import Glaze.Game.Quantum.Whole.Main
import Glaze.Game.Quantum.At228.Main
import Common.Threshold.Refused.Proof.Swapped
/-! # The swap on a quantum adversary with oracles of its own -/
noncomputable section
namespace Glaze.Game.Quantum.Refused.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Refused Function Classical _root_.Quantum Glaze.Game.Quantum.Whole
variable {Γ : Setting} {Z O : Type} {V : Z → Type} {RO : O → Type} {S : Scheme (types Γ) O RO}
theorem filterMap_voided {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {β : Type} (f : Event S → Option β)
    (skip : ∀ i run h new aux o n, f (.step i run (.inl (.reshare h new aux)) o n) = none) (w : Log S) :
    w.voided.events.filterMap f = w.events.filterMap f := by
  rw [Log.voided, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  rcases e with ⟨i, run, (_ | ⟨h, new, aux⟩ | _ | _ | _) | _, o, n⟩ | i
  case step.inl.reshare => exact (skip ..).trans (skip ..).symm
  all_goals rfl
theorem deaf (Qa Qs Qr) : (model₃ Γ Qa Qs Qr).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  simp only [model₃, model₂, plainLog, List.filterMap_map]
  rw [filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w, filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w]
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem deaf228 (Qa Qs Qr) : (At228.model₃ Γ Qa Qs Qr).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  simp only [At228.model₃, model₂, At228.plainLog, List.filterMap_map]
  rw [filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w, filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w]
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
/-- The swap's move, with no state. -/
def pass : (x : Move S) → Prog (Move S) Move.Reply x.Reply
  | .step i run x => call (Move.step i run (voided x))
  | x => call x
theorem swap_via {α : Type} (p : Prog (Move S) Move.Reply α) : Prod.fst <$> p.serve Refused.Proof.swapHost () = p.via pass := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => cases x <;> exact congrArg (Prog.ask _) (funext ih)
theorem plays (𝒜 : Quantal S V) (ν) : (swapped 𝒜).plays ν = S.swap.run (𝒜.plays ν) := funext fun x => by
  refine Eq.trans ?_ (swap_via _).symm
  refine (congrArg (aside ν) (shadow_serve_eq _ (every_true _ stays_unit) _ ()).symm).trans (aside_rename ν (fun x T => ?_) (fun _ => rfl) _)
  cases x <;> rfl
theorem counts {𝒜 : Quantal S V} {q d h M : ℕ} (c : 𝒜.Counts q d h M) : (swapped 𝒜).Counts q d h M := by
  refine ⟨⟨c.1.1, fun x => caps_of_skel (_root_.Quantum.caps_serve _ (c.1.2 _) (fun f s u => (plain_served (k := 1) ?_ u s).mono le_rfl) _) ?_⟩, fun x => ?_⟩
  · rintro ((y | _ | _ | _) | z) s hx
    · exact ⟨.ask (.inl (.oracle y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    any_goals cases hx
    exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · refine (congrArg (Law.Calls _ · h) (skel_served ..)).mpr (calls_served ?_ (c.1.2 _).skel ())
    rintro ((_ | _ | _ | _) | _) _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · refine (congrArg (Law.Calls _ · M) (skel_served ..)).mpr (calls_served ?_ (c.2 _) ())
    rintro ((_ | _ | _ | _) | _) _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
abbrev host : (x : Move S ⊕ Z) → Unit → Prog (Move S ⊕ Z) (Two Move.Reply V) (Two Move.Reply V x × Unit) :=
  let move (x : Move S ⊕ Z) := (·, ()) <$> call (R := Two Move.Reply V) x
  fun
    | .inl (.step i run y), _ => move (.inl (.step i run (voided y)))
    | y, _ => move y
abbrev o : Move S ⊕ Z → Bool := Sum.elim Move.isOracle fun _ : Z => true
theorem routine {β : Type} (f : Prog (Move S ⊕ Z) (Two Move.Reply V) β) : ∀ j, Law.Plain o f j → Prod.fst <$> f.serve host () = f := by
  induction f with
  | ret a => intro _ _; rfl
  | draw l k ih => intro j h; exact h.elim
  | ask x k ih =>
    intro j h
    rcases x with (y | _ | _ | _) | z
    · exact congrArg (Prog.ask _) (funext fun r => ih r _ (h.2.2 r))
    · exact absurd h.1 (by simp [o, Move.isOracle])
    · exact absurd h.1 (by simp [o, Move.isOracle])
    · exact absurd h.1 (by simp [o, Move.isOracle])
    · exact congrArg (Prog.ask _) (funext fun r => ih r _ (h.2.2 r))
theorem caps_any {G : Regs} {α : Type} (ok : Prog (Move S ⊕ Z) (Two Move.Reply V) G.V → Prop) (j : ℕ) (hok : ∀ f, ok f → Law.Plain o f j)
    (t : Tree G (Move S ⊕ Z) (Two Move.Reply V) α) : ∀ q d h, t.Caps o ok q d h → (t.serve host (fun a _ => pure a) ()).Caps o ok q d h := by
  induction t with
  | ret a => intro _ _ _ _; trivial
  | draw p k ih => intro q d h c b hb; exact ih b _ _ _ (c b hb)
  | ask x k ih => intro q d h c; rcases x with (y | _ | _ | _) | z <;> exact ⟨c.1, fun r => ih r _ _ _ (c.2 r)⟩
  | act m op k ih => intro q d h c; exact ⟨c.1, fun i => ih i _ _ _ (c.2 i)⟩
  | layer l f k ih =>
    intro q d h c
    refine ⟨fun x => ?_, c.2.1, c.2.2.1, ih _ _ _ c.2.2.2⟩
    show ok (Prod.fst <$> (f x).serve host ())
    rw [routine (f x) j (hok _ (c.1 x))]; exact c.1 x
theorem meets_any (𝒜 : Quantal S V) ok j (hok : ∀ f, ok f → Law.Plain o f j) q d h (c : 𝒜.Meets o ok q d h) : (swapped 𝒜).Meets o ok q d h :=
  ⟨c.1, fun x => caps_any ok j hok _ q d h (c.2 x)⟩
theorem noloss (Γ : Setting) (Qa Qs Qr : ℕ) (w : Log (scheme₃ Γ)) (h) :
    (model₃ Γ Qa Qs Qr).Protects w.voided false h ↔ w.Born h ∧ (model₃ Γ Qa Qs Qr).Fit w h :=
  ((Common.Threshold.Refused.swap_plain _ _ _ _ (model₃ Γ Qa Qs Qr)).1 w false h).2.2 fun _ _ t => t.1
theorem lost (Γ : Setting) (Qa Qs Qr : ℕ) (pub : (types Γ).Pub) (i : Party Γ.ρ) (hT : 0 < Γ.ρ.T) :
    let w : Log (scheme₃ Γ) := ⟨pub, [.step i 0 (.inl (.reshare (holding pub.1) ⟨0, ∅, 0⟩ ())) (.inner .refused, none) []]⟩
    ¬ (model₃ Γ Qa Qs Qr).Protects w false (holding pub.1) ∧ (model₃ Γ Qa Qs Qr).Protects w.voided false (holding pub.1) := by
  intro w
  refine ⟨fun p => ?_, (noloss ..).2 ⟨.inl rfl, ?_⟩⟩
  · have := p.2 ⟨(holding pub.1).key, ⟨0, ∅, 0⟩⟩ (.next .first ⟨(), by
      simp only [Bool.false_eq_true, if_false]
      exact ⟨i, Finset.mem_univ _, i, rfl, 0, _, _, List.mem_singleton.2 rfl⟩⟩)
    exact absurd this.1 (by simp)
  · have e : (Finset.filter (fun c => ¬ (model₃ Γ Qa Qs Qr).Honest w (holding pub.1) c) (holding pub.1).com.parties) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun c _ => not_not.2 ⟨⟨c, rfl, trivial⟩, fun ⟨j, _, hj, _⟩ => ?_⟩
      simp [w, Log.Corrupt] at hj
    show (model₃ Γ Qa Qs Qr).tolerates _ _
    rw [e]
    exact ⟨hT, Nat.zero_le _⟩
theorem stricter : Stricter := fun Γ n Qr =>
  ⟨fun C A => ((swap_plain _ _ _ _ (model₃ Γ n.Qa n.Qs Qr)).2 (world₃ Γ).env C 0).1 _ (by simp) A,
    fun C A => ((swap_plain _ _ _ _ (At228.model₃ Γ n.Qa n.Qs Qr)).2 (At228.world₃ Γ).env C 0).1 _ (by simp) A,
    noloss Γ _ _ _, fun w h => ((swap_plain _ _ _ _ (At228.model₃ Γ n.Qa n.Qs Qr)).1 w false h).2.2 fun _ _ t => t.1,
    lost Γ _ _ _⟩
theorem meets : Meets := fun Γ => by
  refine ⟨fun _ _ _ => ⟨deaf .., deaf228 ..⟩, ⟨fun i run h new aux c s => ?_, fun i run h new aux c s => ?_⟩,
    fun _ _ _ _ _ 𝒜 => ⟨plays 𝒜, fun _ _ _ _ => counts, meets_any 𝒜⟩⟩
  · simp only [scheme₃]
    split_ifs <;> rfl
  · simp only [At228.scheme₃]
    split_ifs <;> rfl
theorem unforgeable : Unforgeable := fun Γ n Qr C U j Z V _ ν 𝒜 q d h M a b c u => by
  have := Quantum.unforgeable Γ n Qr C U j Z V ν _ q d h M a b c (counts u)
  have e := swap_exact _ _ _ _ _ _ (deaf (Γ := Γ) n.Qa n.Qs Qr) (world₃ Γ).env C ((model₃ Γ n.Qa n.Qs Qr).unapproved 0) (𝒜.plays ν)
  rw [← plays] at e
  exact ⟨e.trans_le this.1, e.trans_le this.2⟩
theorem unforgeable228 : UnforgeableAt228 := fun Γ n Qr C U j Z V _ ν 𝒜 q d h M a b c u => by
  have := At228.unforgeable Γ n Qr C U j Z V ν _ q d h M a b c (counts u)
  have e := swap_exact _ _ _ _ _ _ (deaf228 (Γ := Γ) n.Qa n.Qs Qr) (At228.world₃ Γ).env C
    ((At228.model₃ Γ n.Qa n.Qs Qr).unapproved 0) (𝒜.plays ν)
  rw [← plays] at e
  exact ⟨e.trans_le this.1, e.trans_le this.2⟩
end Glaze.Game.Quantum.Refused.Proof
