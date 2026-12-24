import Graupel.Proof.Delivery.TieRunDefs
import Graupel.Proof.Top.LiveTop
import Graupel.Proof.Top.OutHash
open Common.Hop
/-! # Graupel: the reduction's run with random functions, as a run at fixed answers -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Proof.Hops.Tool
open Common (avg avg_pure)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (serve_kept map_twice map_then then_map then_assoc pure_then lazy_of_fixed)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

instance (c : Calls) : Countable (Calls.Ans c) := by rcases c with c | z <;> dsimp only [Calls.Ans, Two] <;> infer_instance

/-- At fixed answers, the calls of random functions may be answered inside the program. -/
theorem fixed_settle (g : (c : Calls) → c.Ans) (p : Prog Calls Calls.Ans α) :
    fixed g p = fixed (fun z => g (.inr z)) (p.via (settleCalls fun c => g (.inl c))) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask c k ih =>
    rcases c with c | z
    · exact ih _
    · exact ih _

variable (t : Task) (I : Finset Attempt) (msg : Bytes) (a : Attempt)
def oraC (z : Oracle) : Prog Calls Calls.Ans z.Ans := call (Sum.inr z)
/-- The first step of the reduction's layer: the dealer, with the keys it keeps. -/
def firstP : Prog Calls Calls.Ans (Given E × (Conf F T N × Unit) × Keys) := do
  let κ ← keyGen.via oraC
  let co ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state := seated F T N κ co K
  pure ((κ.table, fun i => if i ∈ C then some (state i) else none), (⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, ()), κ)
/-- The host of the reduction's layer. -/
def hostP (x : Move (scheme F T N)) (s : (Conf F T N × Unit) × Keys) :
    Prog Calls Calls.Ans (x.Reply × (Conf F T N × Unit) × Keys) :=
  (fun y => (y.1, y.2, s.2)) <$> hosting F T N oraC (fun p x (u : Unit) => (·, u) <$> Out.route F C oraC (fun c => call (Sum.inl c)) p x) x s.1
/-- The reduction's layer ended by the plain probe, with its random oracles inside. -/
def plainRun : Prog Calls Calls.Ans Bool :=
  play (firstP F T N C) (hostP F T N C) (fun r s => plainProbe F T N s.2 t r s.1.1 a) (coordinator F T N t I msg)
theorem rfPlain_eq : rfPlain F T N C t I msg a = (lazy laws (plainRun F T N C t I msg a) (fun _ => none) true).toReal := by
  rw [rfPlain, prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure,
    Layer.run, Out.lazy_side]
  rfl

/-! ## Keys that name pairs -/
variable {F T N}
/-- The states agree but for stored keys; the honest parties' calls get the same answers; and the second side keeps κ. -/
def KeyedH (F' : Primitives E) (hid : (c : PrfCall) → c.Ans) (κ : Keys) (s : Conf F T N × Unit) (t : (Conf F T N × Unit) × Keys) :
    Prop :=
  t.2 = κ ∧ s.1.log = t.1.1.log ∧ (∀ i ∈ C, s.1.log.Corrupt i) ∧ ∀ i, ∃ (p : Secrets) (k : Party → Key) (run : _) (batch : _),
    t.1.1.state i = (⟨p, run, batch⟩ : State E) ∧ s.1.state i = (⟨{ p with keys := k }, run, batch⟩ : State E) ∧
    (i ∉ C → ∀ x, primitives F' k x = Out.route F C call (fun c => pure (hid c)) p x)
theorem keyedH_step (F' : Primitives E) (hid : (c : PrfCall) → c.Ans) (κ : Keys) (g : (z : Oracle) → z.Ans)
    (x : Move (scheme F T N)) (s t) (G G' : _ → ℝ≥0∞) (h : KeyedH C F' hid κ s t)
    (le : ∀ r s' t', KeyedH C F' hid κ s' t' → G (r, s') ≤ G' (r, t')) :
    avg (fixed g (hosting F T N call (Out.direct F') x s)) G ≤
      avg (fixed g ((fun y => (y.1, y.2, t.2)) <$>
        hosting F T N call (fun p x (u : Unit) => (·, u) <$> Out.route F C call (fun c => pure (hid c)) p x) x t.1)) G' := by
  have same {r} : avg (.pure (r, s)) G ≤ avg (.pure (r, t)) G' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact same
  · obtain ⟨kk, log, bad, states⟩ := id h
    obtain ⟨s, ⟨⟩⟩ := s; obtain ⟨⟨t, ⟨⟩⟩, κ'⟩ := t
    have ok : Out.Allowed F T N s i n x ↔ Out.Allowed F T N t i n x := by simp only [Out.Allowed, show s.log = t.log from log]
    rw [Out.hosting_step, Out.hosting_step]
    by_cases a : Out.Allowed F T N s i n x
    swap
    · rw [if_neg a, if_neg (mt ok.2 a)]; exact same
    obtain ⟨p, k, run, batch, et, es, ans₀⟩ := states i
    have ans := ans₀ fun m => a.1 (bad i m)
    have own : Out.moved ⟨p, run, batch⟩ n x = Out.seat p <$> Out.moved ⟨p, run, batch⟩ n x := Out.moved_keys p.keys p run batch n x
    rw [if_pos a, if_pos (ok.1 a), show s.state i = _ from es, show t.state i = _ from et]
    erw [own, Out.moved_keys k p run batch n x, serve_kept (r := primitives F' k) fun _ => rfl,
      serve_kept (r := Out.route F C call (fun c => pure (hid c)) p) fun _ => rfl, funext ans]
    simp only [_root_.Common.via_map, map_twice]
    erw [fixed_map, fixed_map, avg_map, avg_map]
    erw [fixed_map, avg_map]
    refine avg_le_avg fun y _ => le (some ((Out.seat p y).1, notes (Out.seat p y).1))
      (Out.after F T N s i n x (Out.seat { p with keys := k } y), ()) ((Out.after F T N t i n x (Out.seat p y), ()), κ')
      ⟨kk, by simp only [Out.after, Out.seat, show s.log = t.log from log],
      fun j m => List.mem_cons_of_mem _ (bad j m), fun j => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨p, k, _, _, update_self .., update_self .., ans₀⟩
    · obtain ⟨p, k, run, batch, et, es, ans⟩ := states j
      exact ⟨p, k, run, batch, (update_of_ne e ..).trans et, (update_of_ne e ..).trans es, ans⟩
  · exact same
  · exact x.elim
end Graupel.Luck.Tie
