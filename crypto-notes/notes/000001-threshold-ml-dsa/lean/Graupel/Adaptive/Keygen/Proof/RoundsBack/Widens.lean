import Graupel.Adaptive.Keygen.Proof.RoundsBack.Gathers
import Graupel.Adaptive.Keygen.Proof.NetBack.Readings.Widens
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
/-! # Part (b) on real messages: the first short reading gives the sum that h reads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Widen
open Classical Finset Function Common Common.Hop
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Padded Halves Public lead)
open Net (Seat Base World)
open NetBack (Sane Kernel Firsts)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {J : Rounds.Joint N} {P : Public} {d : Keygen.Whole.Drawn}
  {b : Halves} {o : Padded} {e : Wire.Spare} {y : Tapes} {s : Crs (Base N)} {π : Trapdoor (Base N)}

/-! ## The order of the runs along a program -/
abbrev Code (T : ℕ) {N : ℕ} {E : Evaluator} (F : Primitives E) (J : Rounds.Joint N) := Prog (Calls T F J) (Calls.Ans T F J)
variable (s) in
/-- From the first draws f, the program asks for a sum in a world in order alone, and it leaves a result and first draws that meet S. -/
def Walks {α : Type} (S : α → Firsts N → Prop) : Code T F J α → Firsts N → Prop
  | .ret a, f => S a f
  | .draw μ k, f => ∀ a ∈ μ.support, Walks S (k a) f
  | .ask (.inr (.inr (.inr (w, _)))) k, f => Sane s w f ∧ Walks S (k ()) f
  | .ask (.inr (.inr (.inl (j, x)))) k, f => Walks S (k ()) (update f j (f j ++ [x]))
  | .ask (.inr (.inl _)) k, f | .ask (.inl _) k, f => ∀ a, Walks S (k a) f
section
variable {α β : Type} {S : α → Firsts N → Prop} {S' : β → Firsts N → Prop} {p : Code T F J α} {f : Firsts N}
theorem Walks.bind {k : α → Code T F J β} (u : Walks s S p f) (v : ∀ a f', S a f' → Walks s S' (k a) f') : Walks s S' (p >>= k) f := by
  induction p generalizing f with
  | ret a => exact v a f u
  | draw μ q ih => exact fun a m => ih a (u a m)
  | ask x q ih =>
    rcases x with x | x | ⟨j, x⟩ | ⟨w, x⟩
    exacts [fun a => ih a (u a), fun a => ih a (u a), ih _ u, ⟨u.1, ih _ u.2⟩]
def noted : Calls T F J → Bool | .inr (.inr _) => true | _ => false
theorem plain {k : α → Code T F J β} (u : Law.Calls noted p 0) (v : ∀ a, Walks s S' (k a) f) : Walks s S' (p >>= k) f := by
  induction p with
  | ret a => exact v a
  | draw μ q ih => exact fun a m => ih a (u a m)
  | ask x q ih =>
    rcases x with x | x | x
    exacts [fun a => ih a (u.2 a), fun a => ih a (u.2 a), absurd u.1 (by simp [noted])]
theorem walks_ite {c : Prop} {_ : Decidable c} {q : Code T F J α} (u : Walks s S p f) (v : Walks s S q f) : Walks s S (ite c p q) f := by
  split_ifs <;> assumption
end
theorem walks_moves (C x) {u : Rounds.Front J} {f} (ok : Sane s u.world f) :
    Walks s (fun r f' => Sane s r.2.world f') (Rounds.moves 1 (near T F J s u.world) C x u) f := by
  have toss (x) : Law.Calls noted ((near T F J s u.world).toss x) 0 := ⟨le_rfl, fun _ => trivial⟩
  have tag (x) : Law.Calls noted ((near T F J s u.world).tag x) 0 := ⟨le_rfl, fun _ => trivial⟩
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨a, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin =>
      simp only [Rounds.moves]
      cases u.went i
      exacts [ok, fun _ => ok]
    case seat => exact ok
    all_goals exact fun _ => ok
  · exact walks_ite ok fun r m => (ok.begin j r m).1
  · exact walks_ite ok fun _ _ _ => ok
  · simp only [Rounds.moves]
    rcases q : (u.world.runs j)[i]?.bind _ with _ | ⟨a, e, ns⟩
    · exact ok
    obtain ⟨a', run, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨z, wait, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨ns', -, q⟩ := Option.map_eq_some_iff.1 q
    cases q
    refine walks_ite ok (plain ?_ fun _ => walks_ite ok (plain ?_ fun c => ?_))
    · cases z.1; exacts [trivial, Rounds.tested_free tag ..]
    · cases z.1.filter Net.Opens; exacts [trivial, toss _]
    cases c
    · exact ok
    intro w m
    have next := (ok.settle (fun x first => by
      rw [wait]; exact ((ok j).2 i a x run first).1 z wait ⟨_, held, 0, _, 0, none⟩ rfl) w m).1
    show Walks s _ (Rounds.emit _ u j i _ _ _ w) f
    refine plain ?_ fun _ => plain ?_ fun _ => next
    · cases Option.filter (fun e => decide (Net.Opens e)) _
      exacts [trivial, Law.calls_map.2 (toss _)]
    · cases Option.bind _ _
      exacts [trivial, Rounds.each_free fun _ => calls_ite (tag _) trivial]
  · simp only [Rounds.moves]
    rcases Option.bind _ _ with _ | ⟨a, k⟩
    · exact ok
    exact walks_ite ok (plain (Rounds.tested_free tag ..) fun _ => walks_ite ok ⟨ok, fun _ => ok⟩)
  · exact fun _ => ok
  · exact walks_ite (fun _ => ok) ok
  · exact ok
  · exact walks_ite (fun _ => ok) ok
theorem walks_run {α : Type} (A : Prog (Rounds.Move T J F) (Rounds.Move.Ans T J F) α) {u : Rounds.Front J × Finset Party} {f}
    (ok : Sane s u.1.world f) : Walks s (fun _ _ => True) (A.serve (fun x u => agreeing (near T F J s u.1.world) x u) u) f := by
  induction A generalizing u f with
  | ret a => trivial
  | draw μ k ih => exact fun a _ => ih a ok
  | ask x k ih =>
    have tracked (x) : Walks s (fun r f' => Sane s r.2.1.world f') (Rounds.tracked 1 (near T F J s u.1.world) x u) f :=
      (walks_moves u.2 x ok).bind fun _ _ q => q
    rw [Prog.ask_eq, serve_seq, serve_call]
    refine Walks.bind (S := fun r f' => Sane s r.2.1.world f') ?_ fun r f' q => ih r.1 q
    unfold agreeing
    split
    exacts [walks_ite (tracked _) ok, tracked _]

/-! ## The two runs -/
theorem acting_move {Λ : Keygen.Links.Tools} (x) (u : Stage Λ) :
    Leaves (fun r => r.2.move = u.move) (acting (T := T) (F := F) N loads P d b o e y x u) := by
  have all {α : Type} (p : Lower Λ T N F α) : Leaves (fun _ => True) p := leaves_true p
  rcases x with x | z | x | ⟨i, r⟩ | i | z | _ <;> simp only [acting]
  iterate 3 exact leaves_bind (all _) fun _ _ => rfl
  · split_ifs
    swap
    · rfl
    refine leaves_bind (all _) fun _ _ => leaves_bind (all _) fun z _ => ?_
    dsimp only
    generalize Option.filter _ z.1.2.1 = q
    by_cases a : z.1.1.isSome ∧ ¬ Echoed N { u.desk with vault := z.2 } i r { z.1.2.2 with held := (u.desk.seats i).held }
    · rw [if_pos a]; rfl
    rw [if_neg a]
    cases q
    · cases z.1.1 <;> rfl
    · exact leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => rfl
  · by_cases a : N ≤ i.val
    · rw [if_pos a]; rfl
    rw [if_neg a]
    refine leaves_bind (all _) fun g _ => ?_
    cases g
    exacts [rfl, leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => rfl]
  · split_ifs; exacts [leaves_bind (all _) fun _ _ => rfl, rfl]
  · rfl
variable {τ : Type} {g : Keygen.Links.Hosting (Two (Two (After.Reply After.ideal F T N) Keygen.Whole.Stream.Ans) (Wire.Note.Ans J.late)) τ}
def Lost (v : Deck J) : Prop := v.2.2.2.1 = true ∧ v.2.2.2.2.move.isSome
theorem deck_lost (who x) {v : Deck J} (l : Lost v) : Leaves (fun r => Lost r.2) (deck T loads F J P d b o e y s π who x v) := by
  obtain ⟨t, q, f, a, u⟩ := v
  rcases x with x | (x | z) | (⟨j, x⟩ | ⟨w, z⟩) <;> simp only [deck]
  · exact leaves_bind (acting_move x u) fun r m => ⟨l.1, m ▸ l.2⟩
  · exact fun _ => l
  · cases q z; exacts [fun _ => l, l]
  · exact l
  · rw [if_pos l.2]; exact l
theorem run_lost (who) {α : Type} (p : Code T F J α) {v : Deck J} (l : Lost v) :
    Leaves (fun r => Lost r.2) (p.serve (deck T loads F J P d b o e y s π who) v) := by
  induction p generalizing v with
  | ret a => exact l
  | draw μ k ih => exact fun a => ih a l
  | ask x k ih => rw [Prog.ask_eq, serve_seq, serve_call]; exact leaves_bind (deck_lost who x l) fun r m => ih r.1 m
theorem both_runs (ker : Kernel s) (h : Seat N) {α : Type} (p : Code T F J α) (v : Deck J) (t : τ) (u : Walks s (fun _ _ => True) p v.2.2.1)
    (φ : (α × Deck J) × τ → ℝ≥0∞) (zero : ∀ r, Lost r.1.2 → φ r = 0) :
    mean (lawWith g (p.serve (deck T loads F J P d b o e y s π (· = h)) v) t) φ ≤
      mean (lawWith g (p.serve (deck T loads F J P d b o e y s π fun _ => True) v) t) φ := by
  induction p generalizing v t with
  | ret a => exact le_rfl
  | draw μ k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun a m => ih a v t (u a m)).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    obtain ⟨a, q, f, l, w⟩ := v
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, mean_lawWith_seq, mean_lawWith_seq]
    rcases x with x | (x | z) | (⟨j, x⟩ | ⟨w', z⟩)
    · simp only [deck, mean_lawWith_map]
      exact mean_mono _ fun r _ => ih _ _ _ (u _)
    · simp only [deck, mean_lawWith_map]
      exact mean_mono _ fun r _ => ih _ _ _ (u _)
    · simp only [deck]
      cases q z
      · simp only [Option.elim_none, mean_lawWith_map]
        exact mean_mono _ fun r _ => ih _ _ _ (u _)
      · simp only [Option.elim_some, mean_lawWith_pure]
        exact ih _ _ _ (u _)
    · simp only [deck, mean_lawWith_pure]
      exact ih _ _ _ u
    · simp only [deck, mean_lawWith_pure]
      split_ifs
      · exact ih _ _ _ u.2
      rcases c : NetBack.total s π (· = h) w' f w.desk.fallen z with _ | x
      · exact le_trans (mean_le _ fun r m => (zero r (lawWith_leaves (run_lost _ _ ⟨rfl, rfl⟩) _ r m)).le) zero_le
      · rw [u.1.total ker c]; exact ih _ _ _ u.2
theorem _root_.Graupel.Adaptive.Keygen.RoundsBack.widens : Widens := fun T N J loads E F h A κ U u t s π _ _ _ _ ker => by
  refine (Back.Gather.worth_aside ..).trans_le (le_trans ?_ (Back.Gather.worth_aside ..).ge)
  iterate 4 refine (mean_lawWith_sample_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_sample_seq ..).ge)
  refine (mean_lawWith_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_seq ..).ge)
  iterate 2 refine (mean_lawWith_sample_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_sample_seq ..).ge)
  refine (mean_lawWith_seq ..).trans_le (le_trans ?_ (mean_lawWith_seq ..).ge)
  refine (Gather.mean_tabled ..).trans_le (le_trans ?_ (Gather.mean_tabled ..).ge)
  refine both_runs ker h _ _ _ (walks_run (A s) fun _ => ⟨rfl, fun _ _ _ _ q => by simp at q⟩) _ fun r lost => (mean_lawWith_pure ..).trans ?_
  dsimp only
  rw [if_neg fun q => q.1 lost.1, U.spoilt]
end Graupel.Adaptive.Keygen.RoundsBack.Widen
