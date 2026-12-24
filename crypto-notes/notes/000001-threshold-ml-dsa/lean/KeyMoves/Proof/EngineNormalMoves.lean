import KeyMoves.Proof.EngineNormalGame
import KeyMoves.Proof.Top
import MoulinCores.Proof.Engine.Runs.ToRuns

/-! # The signer on messages is an environment of the moves -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical Common.Prog
open MoulinTables (KeyTest)
open MoulinCores.Run.Swap (calls_aside)
variable {T : Sorts} {D : Design T} {g : ℕ} (π : Plan D g) (Q : ℕ) {σ α : Type}

/-- The hash, drawn inside the environment. -/
def hashing : (x : Bytes ⊕ Act T) → Common.Tab (fun _ : Bytes => Out) → Environment T (Both T x × Common.Tab fun _ : Bytes => Out)
  | .inl z, t => sample (ro (fun _ => unif Out) z t)
  | .inr x, t => (·, t) <$> call x
def env (A : Public → π.Player (Bytes × Sig)) : Environment T Prop := do
  let key ← sample (KeyOnly.ideal Stock.key)
  let r ← (π.signers Q key (A key.pub)).serve hashing fun _ => none
  let y ← sample (lawWith (ro fun _ => unif Out) (accepts call 55 key.pub.pk r.1.1.1 r.1.1.2) r.2)
  pure (y.1 ∧ KeyTest key.2 ∧ ∀ w, r.1.1.1 ∉ r.1.2 w)
theorem game_env (h : Act T → σ → Tab T (Reply T × σ)) (s : σ) (A) : Pr (gameBy π Q h s A) = chance (play h s (env π Q A)) (·.1) := by
  rw [Common.Pr, law_eq_lazy, ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map, game_law, chance_eq_mean, play, MoulinCores.Blur.lazy_ro, mean_map,
    mean_lawWith_serve, env, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun key => ?_))
  have e := lawWith_abs (fun u : Common.Tab (fun _ : Bytes => Out) × σ × Common.Tab (fun _ : Pos T => Val T) => (u.2.1, u.2.2, u.1))
    (h := under (under (ro fun _ : Pos T => unif (Val T)) h) hashing) (h' := joint h (ro fun _ => unif Out)) (by
      rintro (z | x) ⟨t, s, Tp⟩
      · simp only [under, hashing, lawWith_sample, PMF.map_comp, joint]; rfl
      · simp only [under, hashing, lawWith_map, lawWith_call, PMF.map_comp, joint]; rfl) (π.signers Q key (A key.pub)) (fun _ => none, s, fun _ => none)
  rw [mean_lawWith_seq, mean_lawWith_serve, ← e, mean_map]
  simp only [mean_lawWith_sample_seq, mean_lawWith_pure]

section Counts
variable {o : Act T → Bool} (ho : ∀ x, (x matches .stream .. | .point .. | .piece .. | .link .. | .bear ..) → o x = false)
/-- The mark, on calls beside those of type `X`. -/
abbrev onActs {X : Type} (o : Act T → Bool) : (Bytes ⊕ Act T) ⊕ X → Bool := Sum.elim (Sum.elim (fun _ => false) o) fun _ => false
theorem act_zero {x : Act T} (h : o x = false) (n) : (π.act x).Calls (onActs o) n := Calls.call_zero (o := onActs o) (x := .inl (.inr x)) h n
theorem pass_zero {x : Act T} (h : o x = false) (n) : (π.pass (.inr x)).Calls (onActs o) n :=
  Calls.call_zero (o := onActs o) (x := .inl (.inr x)) h n
theorem calls_all (w j) {x : Finset ℕ → (π.at' w).G.Sets → Act T} (hx : ∀ X U, o (x X U) = false) : (π.all w j x).Calls (onActs o) 0 := by
  unfold Plan.all
  generalize (some fun _ => [] : Option ((π.at' w).G.Sets → List (Val T))) = r
  induction (π.at' w).without j generalizing r with
  | nil => trivial
  | cons U l ih => exact Calls.bind_le (a := 0) (b := 0) (Calls.map (act_zero π (hx ..) 0)) ih le_rfl
include ho
theorem calls_load (s w j) : (π.load s w j).Calls (onActs o) 0 := by
  refine Calls.bind_le (a := 0) (b := 0) (calls_all π w j fun _ _ => ho _ rfl) (fun r => Calls.ite trivial ?_) le_rfl
  split
  exacts [Calls.map (act_zero π (ho _ rfl) 0), (calls_all π w j fun _ _ => ho _ rfl).map]
theorem calls_gates (v pub c s) : (π.gates Q v pub c s).Calls (onActs o) (1 * (onActs o c).toNat) := by
  unfold Plan.gates
  split
  · exact (Calls.call_zero rfl _).map
  · exact Calls.map (act_zero π (ho _ rfl) _)
  · exact Calls.ite trivial (((Calls.call _).mono (one_mul _).ge).map)
  · trivial
  · trivial
  · trivial
  · dsimp only
    split
    · exact (Calls.call_zero rfl _).map
    · exact Calls.ite (Calls.call_zero rfl _).map trivial
    · refine Calls.ite (Calls.bind_le (a := 0) (b := 0) (calls_load π ho ..) (fun r => ?_) (Nat.zero_le _)) trivial
      split
      exacts [trivial, (Calls.call_zero rfl _).map]
theorem calls_fetch (w j m) : (π.fetch w j m).Calls (onActs o) 0 := by
  unfold Plan.fetch
  dsimp only
  split
  · exact Calls.map (pass_zero π (ho _ rfl) 0)
  · split
    exacts [Calls.map (pass_zero π (ho _ rfl) 0), Calls.call_zero rfl 0]
  · exact Calls.call_zero rfl 0
theorem calls_honest (key c s) : (π.honest Q key c s).Calls (onActs o) (1 * (onActs o c).toNat) := by
  rcases c with c | x
  · exact ((Calls.call _).mono (one_mul _).ge).map
  refine Calls.map (Calls.map ((Calls.serve (k := 0) (o := fun _ => false) (m := 0) ?_ (Calls.none _ 0) _).mono (Nat.zero_le _)))
  rintro ((c | z) | z) e
  · refine (Calls.via (k := 0) (o := fun _ => false) (m := 0) ?_ (Calls.none _ 0)).mono (Nat.zero_le _)
    rintro (z | ⟨j, P, u⟩)
    · exact Calls.call_zero rfl _
    · cases u
      case seed => exact Calls.bind_le (a := 0) (b := 0) (calls_fetch π ho ..) (fun _ => Calls.bind_le (a := 0) (b := 0) (calls_fetch π ho ..) (fun _ => trivial) le_rfl) le_rfl
      all_goals
        simp only [Plan.stream]
        exact calls_fetch π ho ..
  · exact (Calls.call_zero rfl _).map
  · cases z
    case pads l =>
      dsimp only
      generalize Option.map _ x.2 = y
      cases y
      exacts [trivial, Calls.map (Calls.each (a := 0) fun _ => calls_fetch π ho _ _ (.pad ..))]
    all_goals exact (Calls.call_zero rfl _).map
theorem calls_env {A : Public → π.Player (Bytes × Sig)} {q : ℕ} (h : ∀ pub, (A pub).Calls (onActs o) q) : Law.Calls o (env π Q A) q := by
  refine Calls.law (Calls.sample_bind fun key => Calls.bind_le (a := 1 * (1 * (1 * q) + 0)) (b := 0)
    (Calls.serve (o := Sum.elim (fun _ => false) o) ?_ (calls_aside _ (Calls.bind (Calls.serve (calls_honest π Q ho key)
      (Calls.serve (calls_gates π Q ho _ _) (h _) _) _) fun _ => Calls.pure _ 0)) _) (fun _ => Calls.sample_bind fun _ => trivial) (by omega))
  rintro (z | x) t
  exacts [Calls.sample _ _, ((Calls.call _).mono (one_mul _).ge).map]
end Counts

theorem toIdealMoves : ToIdealMoves := fun T D C g π Q A e₁ e₂ e₃ q₁ q₂ q₃ hD hC h => by
  have := realizes T D C e₁ e₂ e₃ q₁ q₂ q₃ (env π Q A) hD hC
    (calls_env π Q (fun x => by cases x <;> simp [Act.opensCoin]) fun pub => (h pub).1.of_le (by rintro ((z | x) | x) <;> simp))
    (calls_env π Q (fun x => by cases x <;> simp [Act.weighs]) fun pub => (h pub).2.1.of_le (by rintro ((z | x) | x) <;> simp))
    (calls_env π Q (fun x => by cases x <;> simp [Act.tests]) fun pub => (h pub).2.2.of_le (by rintro ((z | x) | x) <;> simp))
  rw [game_eq, gameIdeal_eq, game_env, game_env]
  linarith [(abs_le.1 this).2]

end KeyMoves.OnEngine
