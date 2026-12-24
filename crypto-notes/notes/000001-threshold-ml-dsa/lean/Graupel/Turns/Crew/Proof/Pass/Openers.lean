import Graupel.Turns.Crew.Proof.Openers
import Graupel.Turns.Crew.Proof.Pass.Base
/-! # Graupel by turns, the count at a pass: the openers of a session stay hidden until it is open -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold Common.Hop Hidden
open Graupel.Proof.Text (lazy_of_fixed serve_const serve_then map_then)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type} (aim : Aim F Z (α × Noted))

variable (C) in
def holder (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) α) : Sealed.Caller (box F Z C) := fun ω =>
  (A ω.1).serve (keeping (hosting F Z (Hidden.answer F Z C) fun r x s _ => Hidden.act F Z C r x s))
    ((ω.2, ⟨fun _ _ => ∅, [], [], fun _ _ => False⟩), []) >>= fun y => up (judged F Z aim y.1 y.2)
theorem few_holder {A : Adversary F Z α} {qH M} (h : Bounded F Z A qH M) (ω) : Few (holder C aim A ω) (qH + 2 ^ 13 * M) := by
  refine calls_le (m := 0) (calls_serve (k := 1) (k' := 2 ^ 13) (fun x c => Law.calls_map.2 ?_) (h _).1 (h _).2 _) (fun _ => few_up
    (Law.calls_map.2 (calls_via (k := 0) (Hidden.calls_none _) fun _ => calls_call _ le_rfl))) (by omega)
  obtain ⟨⟨g, u⟩, l⟩ := c
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Law.calls_map.2 (few_answer ..)
  · rw [hosting_step]
    refine calls_ite (Law.calls_map.2 ?_) trivial
    cases e : input Z (g.state i : State E).secrets x
    exacts [trivial, few_act _ (fun y w => input_noSign Z (w ▸ e)) ..]
  · trivial
  · exact x.elim
variable {g : (c : Sealed.Cell (box F Z C)) → c.Ans _} {guard : Bool} {ω : (box F Z C).Ω}
  (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) α)
theorem holder_val : fixed g ((holder C aim A ω).serve (fun x (s : (box F Z C).Ω × List Name) =>
      (fun y => (y.1, s.1, y.2)) <$> Sealed.host _ false guard s.1 x s.2) (ω, []) >>= fun r => pure r.1) true =
    val (fun x s => fixed g (keeping (hosting F Z (oraBox guard ω) (actBox guard ω)) x s))
      (fun a c => fixed (pull g) (judged F Z aim a c) true) (A ω.1) ((ω.2, ⟨fun _ _ => ∅, [], [], fun _ _ => False⟩, []), []) := by
  rw [serve_const, map_then, holder, serve_then, Proof.Text.then_assoc]
  generalize A ω.1 = q
  generalize ([] : List Name) = b
  generalize ([] : Noted) = l
  generalize ω.2 = c
  generalize (⟨fun _ _ => ∅, [], [], fun _ _ => False⟩ : Hid) = u
  induction q generalizing c u b l with
  | ret a =>
    rw [val_ret]
    show fixed g ((up _).serve _ b >>= _) true = _
    have e := Hidden.run_via (g := g) (guard := guard) (ω := ω) (b := b) false (verdict F Z aim (a, l) c.log)
    have n : Only NotName (verdict F Z aim (a, l) c.log) := Only.map ((only_true _).via fun y _ => (quiet_ora (.H y)).2)
    rw [only_same n seen_pull] at e
    rw [fixed_bind]
    exact congrArg (fun q : PMF Bool => q true) ((congrArg (PMF.bind · _) e).trans ((PMF.bind_map ..).trans (PMF.bind_pure _)))
  | draw q k ih => rw [val_draw]; exact (bind_true ..).trans (congrArg _ (funext fun y => ih y b l c u))
  | ask x k ih =>
    rw [val_ask]
    show fixed g ((keeping (hosting F Z _ _) x ((c, u), l) >>= _).serve _ b >>= _) true = _
    rw [serve_then, Proof.Text.then_assoc, keeping_serve, map_then, fixed_bind, bind_true]
    exact congrArg _ (funext fun y => ih y.1 y.2.1.2.2 y.2.2 y.2.1.1 y.2.1.2.1)
theorem entries_fill (nm) (s : Party → State E) : entries F Z (fun i => fill nm (s i)) = entries F Z s :=
  entries_congr (fun _ => ⟨_, rfl⟩) fun j r _ _ _ _ => by
    show fillRun _ _ ((s j).run r) = _ ↔ _
    cases (s j).run r <;> simp [fillRun]
theorem late_eq (guard : Bool) : (late F Z C aim guard).chance A = (Sealed.game (box F Z C) false guard).chance (holder C aim A) := by
  rw [late, gameOf, Sealed.game, chance_on, chance_on, Hidden.placed (F := F) (Z := Z) (C := C)]
  refine congrArg ENNReal.toReal (le_antisymm (lazy_of_fixed _ fun g => ?_) (lazy_of_fixed _ fun g => ?_)) <;>
    rw [fixed_placed, Hop.play, Hop.play, fixed_bind, fixed_bind, bind_true, bind_true, fixed_map, fixed_map, fixed_start, avg_map, avg_map] <;>
    refine avg_le_avg fun ω m => ?_ <;> simp only [Function.comp] <;> rw [holder_val, fixed_run _ _ (judged F Z aim)] <;>
    have first := rel_first (g := g) (mem_fixed (leaves_opening F Z C _) _ ω m).1
  · refine val_le_rel (fun c d => (c.1.1.log = d.1.1.log ∧ Rel g c.1.1.log c.1.1.state c.1.2 d.1.1.state d.1.2) ∧ c.2 = d.2)
      (fun a c d h => by rw [judged, judged, h.1.1, h.2]) (keeping_le (fun _ _ h => h.2.2.1 ▸ entries_fill ..)
      (hosting_le F Z _ g (Rel g) (fun _ _ _ _ _ i x h _ => h.same i x) (fun _ _ _ _ _ z h => ?_) (fun _ _ _ _ _ _ _ _ h _ _ => h.refused _)
        fun _ _ _ _ _ _ _ _ _ h ok e => ?_)) _ _ _ ⟨⟨rfl, first⟩, rfl⟩
    · rw [oraBox, fixed_map]; exact (tied_oracle h z).left _ fun _ _ => id
    · rw [actBox, fixed_map]; exact (tied_step h ok e).left _ fun _ _ => id
  · refine val_le_rel (fun d c => (d.1.1.log = c.1.1.log ∧ Rel g d.1.1.log c.1.1.state c.1.2 d.1.1.state d.1.2) ∧ d.2 = c.2)
      (fun a c d h => by rw [judged, judged, h.1.1, h.2]) (keeping_le (fun _ _ h => h.2.2.1 ▸ (entries_fill ..).symm)
      (hosting_le F Z g _ (fun w s' v s u => Rel g w s u s' v) (fun _ _ _ _ _ i x h _ => (h.same i x).symm) (fun _ _ _ _ _ z h => ?_)
        (fun _ _ _ _ _ _ _ _ h _ _ => h.refused _) fun _ _ _ _ _ _ _ _ _ h ok e => ?_)) _ _ _ ⟨⟨rfl, first⟩, rfl⟩
    · rw [oraBox, fixed_map]; exact (tied_oracle h z).right _ fun _ _ k => ⟨k.1.symm, k.2⟩
    · rw [actBox, fixed_map]; exact (tied_step h ok ((h.same ..).trans e)).right _ fun _ _ k => ⟨k.1.symm, k.1 ▸ k.2⟩
theorem openers (near : Sealed.Near) {A : Adversary F Z α} {qH M} (h : Bounded F Z A qH M) :
    (late F Z C aim false).chance A ≤ (late F Z C aim true).chance A + (qH + 2 ^ 13 * M) / 2 ^ 383 := by
  have := (near (box F Z C) (1 / 2 ^ 384) (holder C aim A) _ (by positivity) fits (few_holder aim h)).2
  rw [late_eq aim A, late_eq aim A]
  refine this.trans_eq ?_
  rw [show (2 : ℝ) ^ 384 = 2 ^ 383 * 2 from pow_succ ..]
  generalize (2 : ℝ) ^ 383 = y
  push_cast; ring
end Graupel.Turns.Crew.Pass
