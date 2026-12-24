import Graupel.Proof.Tamper.Release.Outer
import Graupel.Turns.Crew.Proof.Keyed
import Graupel.Turns.Keys.Proof.FormZero.Runs
/-! # After key generation: Graupel's game with the keys of the PRF's game gives no more than the real game -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (via_twice lazy_of_fixed fixed_sample)
open Graupel.Out (Conf route direct)
open Graupel.Tamper.Release (Opens entries)
open scoped ENNReal
namespace Back
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party)

/-- The run of Graupel's game with stages, with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Oracle) → Prog Q R z.Ans) (answer : Secrets → (x : Call E) → Prog Q R x.Ans) (B : Keys.Forger F T N o) :
    Prog Q R Bool := Runs.run (graupel F T N C) o C ora () (hosting F T N ora fun p x u => (·, u) <$> answer p x) (entries F T N Opens)
  (fun f l g => (fun b => decide b) <$> (Release.goal F T N l f g.1).via ora) false (fun _ u => u) B
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer B) : (run F T N o C ora answer B).via f =
    run F T N o C (fun z => (ora z).via f) (fun p x => (answer p x).via f) B := by
  simp only [run, Runs.run_via, Hop.via_map, Out.hosting_via, via_twice]
theorem le_forge (B : Keys.Forger F T N o) : (lazy Oracle.dist (run F T N o C call (fun p => primitives F p.keys) B)
    (fun _ => none) true).toReal ≤ Keys.forge F T N o C Opens B := by
  rw [Keys.forge, Runs.chance_eq, run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  rw [Runs.fixed_run, Runs.fixed_run]
  refine avg_le_avg fun y _ => Runs.hosted_le o (Rel := Eq) (fun _ _ _ e => by rw [e]) ?_ (fun _ _ _ e => by rw [e])
    (fun _ _ _ _ e => by rw [e]) (fun _ _ _ _ e => by rw [e, via_self]) rfl _ _ _ rfl
  rintro x ⟨c, _⟩ _ G G' rfl le
  erw [Out.answer_eq, fixed_map]
  exact avg_le_avg fun y _ => le _ _ _ rfl
/-- The states agree but for the stored keys of honest parties. -/
def Alike (K : Party × Party → Key) (t s : Conf F T N × Unit) : Prop := Out.Keyed F T N C K s t ∧ ∀ j ∈ C, s.1.state j = t.1.state j
theorem alike_move (K : Party × Party → Key) (g) (x t s) (G G' : _ → ℝ≥0∞) (h : Alike F T N C K t s)
    (le : ∀ r t' s', Alike F T N C K t' s' → G (r, t') ≤ G' (r, s')) : avg (fixed g (hosting F T N call (fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G ≤
      avg (fixed g (hosting F T N call (direct F) x s)) G' := by
  refine Crew.Pass.avg_within (Crew.mem_fixed (Release.Up.hosting_keeps F T N _ _ x t.1 t.2) g)
    (Crew.mem_fixed (Release.Up.hosting_keeps F T N _ _ x s.1 s.2) g) (Crew.keyed_back F T N C K g x t s _ _ h.1 fun r t' s' k => ?_)
  dsimp only
  split_ifs with a b
  exacts [le _ _ _ ⟨k, fun j m => ((b j).2 (h.1.2.1 j m)).trans ((h.2 j m).trans ((a j).2 (h.1.1 ▸ h.1.2.1 j m)).symm)⟩,
    le_top, zero_le, zero_le]
theorem alike_filled (K : Party × Party → Key) (b t s) (h : Alike F T N C K t s) :
    Alike F T N C K ((graupel F T N C).filled b t.1, t.2) ((graupel F T N C).filled b s.1, s.2) := by
  refine ⟨⟨congrArg (fun w : Log (scheme F T N) => { w with pub := IdealKeygen.fill b w.pub }) h.1.1, h.1.2.1, fun i m => ?_⟩,
    fun j m => congrArg (IdealKeygen.fillState b) (h.2 j m)⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := h.1.2.2 i m
  refine ⟨{ p with table := IdealKeygen.fill b p.table }, k, run, batch, congrArg (IdealKeygen.fillState _) et,
    congrArg (IdealKeygen.fillState _) es, fun y => (ans y).trans ?_⟩
  rcases y with _ | _ | _ <;> rfl
theorem keys_le (B : Keys.Forger F T N o) : avg (unif (Party × Party → Key)) (fun K => lazy Oracle.dist
      (run F T N o C call (route F C call fun c => pure (F.prf (K c.1) c.2)) B) (fun _ => none) true) ≤
    lazy Oracle.dist (run F T N o C call (fun p => primitives F p.keys) B) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  obtain ⟨X, pre, keys, own, id, deal⟩ := Runs.dealer_eq F T N
  have start : (graupel F T N C).deal = _ <$> Tamper.dealer .. := rfl
  simp only [run, fixed_bind _ (sample _), fixed_sample, bind_true, Runs.fixed_run]
  simp only [Dealt.opening, start, deal, via_self, fixed_map, fixed_bind _ pre, fixed_sample, avg_map, Hyb.avg_bind', Function.comp_def]
  refine le_of_eq_of_le (Hyb.avg_comm _ _ _) (avg_le_avg fun x _ => ?_)
  refine le_of_le_of_eq ?_ (Out.avg_mix (fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C) _)
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  refine Runs.hosted_le o (Rel := Alike F T N C K)
    (fun _ _ _ h => funext₂ fun _ _ => (Tamper.Release.Top.entries_keys F T N C h.1 h.2 ..).symm) (alike_move F T N C K g)
    (alike_filled F T N C K) (fun d κ t s h => ⟨Tamper.Top.keyed_change F T N C K d κ s t h.1,
      fun j m => congrArg (d.state F T N C _ j) (h.2 j m)⟩)
    (fun a l s t h => by simp only [Release.goal, Model.forged, h.1.1, le_refl])
    (congrArg (fun f => B ((graupel F T N C).hide ((keys x).table, f))) (funext fun i => ?_)) _ _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩, fun i h => ?_⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
theorem toPrf_run (F : Crew.Primitives E) (Z : Crew.Sizes) (o C B) : (toPrf F Z o C).run B () = aside Oracle.dist
    (run F.toPrimitives (Z.f + 1) Z.N o C (fun z => call (Sum.inr z))
      (route F.toPrimitives C (fun z => call (Sum.inr z)) fun c => call (Sum.inl c)) B) := by
  refine (Runs.playing_run ..).trans ?_
  unfold run Graupel.toPrf
  dsimp only
  congr 3
end Back
theorem keyed_le : Keyed := fun _ F Z o C B => by
  refine le_trans ?_ (Back.le_forge _ _ _ o C B)
  rw [Out.prf_true, Back.toPrf_run]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_eq_of_le ?_ (Back.keys_le _ _ _ o C B))
  simp only [Out.fixed_side, Back.run_via, via_call, Out.settle]
  refine congrArg _ (funext fun K => congrArg (fun a => lazy _ (Back.run _ _ _ o C call a B) _ true) ?_)
  funext p x; cases x <;> simp only [route, Hop.via_pure, Out.keyed_via, via_call, Out.settle]
end Graupel.Turns.Keys.FormZero
