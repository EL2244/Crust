import Pingo.Game.Inner.Replies.Pads
import Pingo.Game.Inner.Replies.Reply

/-! # Pingo: replies and padded cells are uniform

The hop from stage 3 to stage 4. Until a state can be opened, `sd` is uniform given all that was shown, so a guess at it is right
with chance `2^-384`. When the state opens, `sd` is the reply less the known term and the covers. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Ledger
open scoped ENNReal
namespace Replies
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {T pick} {x : Inner Γ}
  {s : St Γ} {t : Fips}

theorem moves (g : Good C l) (f : Leafed l s) (h : l.Allows C T pick x) :
    Moves C key part l s t x ((guesses (.inr x)).toNat * (1 / 2 ^ 384)) := by
  have up : Moves C key part l s t x 0 → Moves C key part l s t x ((guesses (.inr x)).toNat * (1 / 2 ^ 384)) :=
    fun m G one => (m G one).trans (by gcongr; exact zero_le)
  by_cases hx : Plain x
  · exact up (moves_plain g h hx)
  cases x <;> simp only [Plain, not_true_eq_false] at hx
  case commit => exact up (moves_commit g h)
  case cells => exact up (moves_cells g f h)
  case gate => exact up (moves_gate g h)
  case reply => exact up (moves_reply g h)
  case opens => exact up (moves_opens g h)
  case trySd => simpa only [guesses, Bool.toNat_true, Nat.cast_one, one_mul] using moves_try g h
/-- In stage 4 an attempt keeps its secrets, and a new leaf has them. -/
theorem stage_att (s : St Γ) : Ends (fun r => ∀ pid b k j, x = .leaf pid b k j ∨ s.att pid b k j ≠ none → r.2.att pid b k j ≠ none)
    (stage C key part 4 l x s) := by
  by_cases hx : Plain x
  · refine (stage_holds hx s).mono fun r e pid b k j m => ?_
    have := e pid b k j
    split_ifs at this with c
    · simpa [nonceOf] using this
    · intro n
      simp only [nonceOf, n, Option.map_none] at this
      exact m.resolve_left c (Option.map_eq_none_iff.1 this.symm)
  cases x <;> simp only [Plain, not_true_eq_false] at hx <;> simp only [stage, Nat.reduceLT, if_true, if_false, reduceCtorEq, false_or]
  case commit => exact .pure fun _ _ _ _ => id
  case trySd => exact .pure fun _ _ _ _ => id
  case gate => exact .map_all _ fun _ _ _ _ _ => id
  case reply => exact .map_all _ fun _ _ _ _ _ => id
  case opens ct j last =>
    simp only [opens, Nat.reduceLT, if_true, pure_bind]
    exact .elim (fun _ => .pure fun _ _ _ _ => id) fun _ _ => .seq _ fun _ => .pure (by cases last <;> exact fun _ _ _ _ => id)
  case cells pid b k j w =>
    refine Ends.bind (P := fun s' : St Γ => ∀ p b' k' j', s.att p b' k' j' ≠ none → s'.att p b' k' j' ≠ none)
      (.elim (fun _ => .pure fun _ _ _ _ => id) fun L _ => .sample fun s' m => ?_) fun s' m => .map_all _ fun _ => m
    simp only [St.commit, Nat.reduceLT, if_true] at m
    rcases e : s.att pid b k j with _ | z <;> simp only [e, Option.elim] at m
    · cases (PMF.mem_support_pure_iff _ _).1 m; exact fun _ _ _ _ => id
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      intro p b' k' j' n
      simp only [Truth.put]; split_ifs
      exacts [nofun, n]

theorem lift_nil (T E H U V) : lift C key [] { tapes := T, fair := E, hid := H } U V = ({ tapes := T, fair := E, hid := H } : St Γ) := by
  have a : ∀ v, sdOf ([] : Ledger Γ) U v = fun _ _ _ => 0 := fun v => by funext pid b j; simp [sdOf, Sent]
  have b : ∀ s, padOf key ([] : Ledger Γ) s = fun _ _ _ => 0 := fun s => by funext pid b j k; simp [padOf]
  have c : coverOf C ([] : Ledger Γ) V = fun _ _ _ => none := by funext ct p j; simp [coverOf]
  simp only [lift, fill, a, b, c]
theorem both_const (c : ℝ≥0∞) : both (Γ := Γ) (fun _ _ => c) = c := by simp only [both, mean_const]

theorem stepAt : StepAt 3 fun _ g => g / 2 ^ 384 := fun Γ C key part D N g _ c => by
  have cost : (g : ℝ≥0∞) * (1 / 2 ^ 384) = .ofReal (g / 2 ^ 384) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      mul_one_div]
  simp only [runAt, ← cost, ← mean_add_const]
  refine mean_mono _ fun T _ => mean_mono _ fun E _ => mean_mono _ fun H _ => ?_
  rw [mean_add_const]
  refine le_trans (le_of_eq ?_) (run_kernel (h := hostAt 3 C key part) (kernel C key) (Inv := fun t => Good C t.1.1 ∧ Leafed t.1.1 t.1.2.2)
    (hostAt_keeps (I := fun l s => Good C l ∧ Leafed l s) fun l s t x i h r hr => ⟨i.1.cons h, fun pid b k j m => ?_⟩)
    (fun x ⟨⟨l, f, s⟩, t⟩ i F one => ?_) (verdict_le 3 key) (fun a t _ => ?_) c.1 ⟨.nil, fun _ _ _ _ m => (has_nil m).elim⟩)
  · simp only [mean_kernel, first, lift_nil, both_const]
  · exact (stage_att s).law t r hr pid b k j ((has_cons.1 m).imp Eq.symm (i.2 pid b k j))
  · simp only [mean_kernel]
    rcases x with y | x
    · refine le_trans (le_of_eq ?_) le_self_add
      rw [mean_hostAt_hash, ← both_comm]
      exact congrArg both (funext fun U => funext fun V => mean_hostAt_hash ..)
    by_cases h : l.Allows C s.tapes s.pick x
    · have h' : ∀ U V, l.Allows C (lift C key l s U V).tapes (lift C key l s U V).pick x := fun _ _ => by
        simpa only [lift, fill] using h
      simp only [mean_hostAt_allowed (h' _ _), mean_hostAt_allowed h]
      exact moves i.1 i.2 h (fun a s t => F (a, (⟨x, a⟩ :: l, f, s), t)) fun _ _ _ => one _
    · have h' : ∀ U V, ¬ l.Allows C (lift C key l s U V).tapes (lift C key l s U V).pick x := fun _ _ => by
        simpa only [lift, fill] using h
      simp only [mean_hostAt_refused (h' _ _), mean_hostAt_refused h]
      exact le_self_add
  · simp only [mean_kernel, verdict, lift, fill, Nat.reduceLeDiff, false_imp_iff, both_const, le_refl]
end Replies

theorem replies : Replies := Step.of_at (fun _ _ => by positivity) Replies.stepAt
end Pingo.Game
