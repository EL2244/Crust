import Graupel.Turns.Keys.Proof.FormZero.Keyed
import Graupel.Turns.Keys.Strong.Proof.Zero.Plan
/-! # After key generation, the strong forms: Graupel's game with the keys of the PRF's game gives no more than the real game -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (via_twice lazy_of_fixed fixed_sample)
open Graupel.Out (Conf route direct)
open Graupel.Tamper.Release (Opens entries)
open FormZero.Back (Alike alike_move alike_filled)
open scoped ENNReal
namespace Back
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party)
  (win : Plain.Aim F T N α)

/-- The run of Graupel's game with stages, with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Oracle) → Prog Q R z.Ans) (answer : Secrets → (x : Call E) → Prog Q R x.Ans) (B : Plain.Caller F T N o α) :
    Prog Q R Bool := FormZero.Runs.run (graupel F T N C) o C ora () (hosting F T N ora fun p x u => (·, u) <$> answer p x)
  (Plain.noting F T N Opens) (fun a l g => (fun b => decide b) <$> (win l a g.1).via ora) false (fun _ u => u) B
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer B) : (run F T N o C win ora answer B).via f =
    run F T N o C win (fun z => (ora z).via f) (fun p x => (answer p x).via f) B := by
  simp only [run, FormZero.Runs.run_via, Hop.via_map, Out.hosting_via, via_twice]
theorem le_chance (B : Plain.Caller F T N o α) : (lazy Oracle.dist (run F T N o C win call (fun p => primitives F p.keys) B)
    (fun _ => none) true).toReal ≤ Plain.chance F T N o C Opens win B := by
  rw [Plain.chance, FormZero.Runs.chance_eq, run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  rw [FormZero.Runs.fixed_run, FormZero.Runs.fixed_run]
  refine avg_le_avg fun y _ => FormZero.Runs.hosted_le o (Rel := Eq) (fun _ _ _ e => by rw [e]) ?_ (fun _ _ _ e => by rw [e])
    (fun _ _ _ _ e => by rw [e]) (fun _ _ _ _ e => by rw [e, via_self]) rfl _ _ _ rfl
  rintro x ⟨c, _⟩ _ G G' rfl le
  erw [Out.answer_eq, fixed_map]
  exact avg_le_avg fun y _ => le _ _ _ rfl
/-- The record reads no key of a pair. -/
theorem alike_noting {K t s} (h : Alike F T N C K t s) (κ) : Plain.noting F T N Opens κ t.1 = Plain.noting F T N Opens κ s.1 := by
  have same (j) : (t.1.state j : State E).run = (s.1.state j : State E).run := by
    by_cases m : j ∈ C
    · rw [h.2 j m]
    · obtain ⟨p, k, run, batch, et, es, -⟩ := h.1.2.2 j m
      rw [es, et]
  funext x r
  simp only [Plain.noting, Release.Marks.marked, Release.Marks.hashAt, same, Tamper.Release.Top.entries_keys F T N C h.1 h.2]
theorem keys_le (log : ∀ l a (c c' : Conf F T N), c.log = c'.log → win l a c = win l a c') (B : Plain.Caller F T N o α) :
    avg (unif (Party × Party → Key)) (fun K => lazy Oracle.dist
      (run F T N o C win call (route F C call fun c => pure (F.prf (K c.1) c.2)) B) (fun _ => none) true) ≤
    lazy Oracle.dist (run F T N o C win call (fun p => primitives F p.keys) B) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  obtain ⟨X, pre, keys, own, id, deal⟩ := FormZero.Runs.dealer_eq F T N
  have start : (graupel F T N C).deal = _ <$> Tamper.dealer .. := rfl
  simp only [run, fixed_bind _ (sample _), fixed_sample, bind_true, FormZero.Runs.fixed_run]
  simp only [Dealt.opening, start, deal, via_self, fixed_map, fixed_bind _ pre, fixed_sample, avg_map, Hyb.avg_bind', Function.comp_def]
  refine le_of_eq_of_le (Hyb.avg_comm _ _ _) (avg_le_avg fun x _ => ?_)
  refine le_of_le_of_eq ?_ (Out.avg_mix (fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C) _)
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  refine FormZero.Runs.hosted_le o (Rel := Alike F T N C K) (fun _ _ _ h => alike_noting F T N C h _) (alike_move F T N C K g)
    (alike_filled F T N C K) (fun d κ t s h => ⟨Tamper.Top.keyed_change F T N C K d κ s t h.1,
      fun j m => congrArg (d.state F T N C _ j) (h.2 j m)⟩)
    (fun a l s t h => by rw [log l a _ _ h.1.1])
    (congrArg (fun f => B ((graupel F T N C).hide ((keys x).table, f))) (funext fun i => ?_)) _ _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩, fun i h => ?_⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, Graupel.keyed, pair, id, h, false_or]
    split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
theorem toPrf_run (B) : (Plain.toPrf F T N o C win).run B () = aside Oracle.dist
    (run F T N o C win (fun z => call (Sum.inr z)) (route F C (fun z => call (Sum.inr z)) fun c => call (Sum.inl c)) B) := by
  refine (FormZero.Runs.playing_run ..).trans ?_
  unfold run Graupel.toPrf
  dsimp only
  congr 3
theorem goal_log (form l a) (c c' : Conf F T N) (e : c.log = c'.log) : Plain.goal F T N form l a c = Plain.goal F T N form l a c' := by
  obtain ⟨w, _, _⟩ := c; obtain ⟨_, _, _⟩ := c'; cases e; cases form <;> rfl
end Back
theorem keyed_le : Keyed := fun form _ F T N o C B => by
  refine le_trans ?_ (Back.le_chance _ _ _ o C _ B)
  rw [Out.prf_true, Back.toPrf_run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_eq_of_le ?_ (Back.keys_le _ _ _ o C _ (Back.goal_log F T N form) B))
  simp only [Out.fixed_side, Back.run_via, via_call, Out.settle]
  refine congrArg _ (funext fun K => congrArg (fun a => lazy _ (Back.run _ _ _ o C _ call a B) _ true) ?_)
  funext p x; cases x <;> simp only [route, Hop.via_pure, Out.keyed_via, via_call, Out.settle]
end Graupel.Turns.Keys.Strong.Zero
