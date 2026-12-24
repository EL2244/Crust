import Graupel.Proof.Delivery.SomeRun
import Graupel.Witness.Builds.Run
open Common.Hop Graupel.Proof.Sign.Table
/-! # Graupel: two PRFs that agree before step W3 give one run up to step W2 -/
noncomputable section
namespace Graupel.Builds
open Classical Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Out Graupel.Luck.Some Graupel.Proof.Hops.Tool
open Common (avg avg_pure)
open Graupel.Proof.Text (serve_kept map_twice)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {f f' : Key → (x : PrfInput) → x.Ans} {T N : ℕ} {C : Finset Party} {α β : Type}

/-- On each path, each call meets P. -/
def Moves {Q : Type} {R : Q → Type} (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Moves P (k b)
  | .ask x k => P x ∧ ∀ r, Moves P (k r)
theorem Moves.bind {Q : Type} {R : Q → Type} {P : Q → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Moves P p)
    (h' : ∀ a, Moves P (k a)) : Moves P (p >>= k) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable (F T N) in
/-- The move brings no values to step W3. -/
def Early : Move (scheme F T N) → Prop | .step _ _ (.inr (.values _)) => False | _ => True
theorem early_asks (p : Prog Oracle Oracle.Ans α) : Moves (Early F T N) (asks F T N p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem early_round {run x} (h : ∀ j, Early F T N (.step j run x)) (l) : Moves (Early F T N) (Control.round F T N run x l) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact ⟨h j, fun _ => ih.bind fun _ => trivial⟩
theorem early_first (pk t I msg) : Moves (Early F T N) (firstRounds F T N pk t I msg) := by
  have round {run x l} (h : ∀ j, Early F T N (.step j run x)) := early_round h l
  unfold firstRounds
  refine Moves.bind (Moves.bind ((round fun _ => by exact trivial).bind fun _ => (round fun _ => by exact trivial).bind fun _ =>
    (round fun _ => by exact trivial).bind fun _ => (round fun _ => by exact trivial).bind fun _ => trivial) fun _ =>
    (round fun _ => by exact trivial).bind fun _ => trivial) fun ⟨⟨_, _⟩, _⟩ => ?_
  exact (early_asks _).bind fun _ => (early_asks _).bind fun _ => (early_asks _).bind fun _ =>
    (round fun _ => by exact trivial).bind fun _ => trivial

variable (F f f' T N C) in
/-- The states are the same, and so are the events. -/
def Twin (s : Out.Conf (withPrf F f) T N) (u : Out.Conf (withPrf F f') T N) : Prop :=
  s.state = u.state ∧ (∀ i ∉ C, ¬ s.log.Corrupt i) ∧ Like F f f' T N ∅ s.log u.log
variable (same : ∀ keys (s : State E) r x, (∀ v, x ≠ .values v) →
  (step s r x).via (primitives (withPrf F f) keys) = (step s r x).via (primitives (withPrf F f') keys))
  (g : (z : Oracle) → z.Ans)
include same
theorem step_twin (x : Move (scheme F T N)) (early : Early F T N x) (s u) (φ φ' : _ → ℝ≥0∞) (h : Twin F f f' T N C s u)
    (le : ∀ r s' u', Twin F f f' T N C s' u' → φ (r, s') ≤ φ' (r, u')) :
    avg (fixed g ((carry F f T N C x).serve (model (withPrf F f) T N).answer s)) φ ≤
      avg (fixed g ((carry F f' T N C x).serve (model (withPrf F f') T N).answer u)) φ' := by
  have still {r} : avg (.pure (r, s)) φ ≤ avg (.pure (r, u)) φ' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  have back (G : Primitives E) (x : Move (scheme G T N)) (s) (φ : _ → ℝ≥0∞) : avg (fixed g ((model G T N).answer x s)) φ =
      avg (fixed g (hosting G T N call (direct G) x (s, ()))) fun r => φ (r.1, r.2.1) := by rw [answer_eq, avg_map]; rfl
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact still
  · by_cases hi : i ∈ C
    · erw [show carry F f T N C (.step i n x) = pure none from if_pos hi, show carry F f' T N C (.step i n x) = pure none from if_pos hi]
      exact still
    erw [show carry F f T N C (.step i n x) = call (Move.step (S := scheme (withPrf F f) T N) i n x) from if_neg hi,
      show carry F f' T N C (.step i n x) = call (Move.step (S := scheme (withPrf F f') T N) i n x) from if_neg hi,
      Common.serve_call, Common.serve_call, back, back, hosting_step, hosting_step]
    obtain ⟨states, clean, like⟩ := id h
    have ok := allowed_iff like (clean i hi) (Finset.notMem_empty i) n x
    by_cases al : Allowed (withPrf F f) T N s i n x
    swap; rw [if_neg al, if_neg (mt ok.1 al)]; erw [avg_pure, avg_pure]; exact le _ _ _ h
    have one : (Out.moved (s.state i) n x).via (primitives (withPrf F f) (s.state i : State E).secrets.keys) =
        (Out.moved (s.state i) n x).via (primitives (withPrf F f') (s.state i : State E).secrets.keys) := by
      unfold Out.moved
      cases e : input (s.state i : State E).secrets x with
      | none => rfl
      | some x' =>
        refine same _ _ _ _ fun v n => ?_
        subst n
        rcases x with (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _) <;> first | exact early | cases e | skip
        all_goals (rename_i y; rcases y with ⟨_, _, _, _ | _⟩; · cases e
                   · simp only [input] at e; split_ifs at e; cases e)
    rw [if_pos al, if_pos (ok.2 al), ← show s.state = u.state from states]
    erw [serve_kept (r := primitives (withPrf F f) (s.state i : State E).secrets.keys) fun _ => rfl,
      serve_kept (r := primitives (withPrf F f') (s.state i : State E).secrets.keys) fun _ => rfl, one]
    simp only [map_twice]
    erw [fixed_map, fixed_map, avg_map, avg_map]
    refine avg_le_avg fun y _ => le _ (Out.after (withPrf F f) T N s i n x y) (Out.after (withPrf F f') T N u i n x y)
      ⟨congrArg (fun st : Party → State E => update st i y.2) states, fun j hj m => ?_, like.add ..⟩
    rcases List.mem_cons.1 m with m | m
    · cases m
    · exact clean j hj m
  · exact still
  · exact x.elim
theorem serve_twin (p : Player F T N α) (early : Moves (Early F T N) p) (s u) (φ φ' : _ → ℝ≥0∞) (h : Twin F f f' T N C s u)
    (le : ∀ r s' u', Twin F f f' T N C s' u' → φ (r, s') ≤ φ' (r, u')) :
    avg (fixed g ((p.via (carry F f T N C)).serve (model (withPrf F f) T N).answer s)) φ ≤
      avg (fixed g ((p.via (carry F f' T N C)).serve (model (withPrf F f') T N).answer u)) φ' := by
  rw [Proof.Text.serve_via, Proof.Text.serve_via, avg_serve, avg_serve]
  induction p generalizing s u with
  | ret a => rw [val_ret, val_ret]; exact le _ _ _ h
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b (early b) s u h
  | ask x k ih => rw [val_ask, val_ask]; exact step_twin same g x early.1 s u _ _ h fun r s' u' h' => ih r (early.2 r) s' u' h'
end Graupel.Builds
