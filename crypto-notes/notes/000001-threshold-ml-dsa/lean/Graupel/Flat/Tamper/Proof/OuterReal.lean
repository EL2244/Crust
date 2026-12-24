import Graupel.Flat.Tamper.Proof.OuterRun
open Common.Hop
/-! # Flat Graupel after a choice and a change: the real game, and the keys of honest pairs -/
noncomputable section
namespace Graupel.Flat.Tamper.Outward
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Flat.Outside (Scene conf host host_step host_via verdict_via keyed_via direct scene answer_eq route Alike alike_step
  deal_eq prf_true)
open Graupel.Proof.Text (serve_kept map_twice map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Out (law_random play_le leaves_fixed settle fixed_side lazy_side avg_mix avg_serve)
open Graupel.Tamper (Change Short)
open Keygen (hide fill Reply)
open scoped ENNReal
attribute [local irreducible] Short
variable {Z σ : Type} {V : Z → Type} (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

def judged (ora : (z : Oracle) → Prog Z V z.Ans) : Forgery types → Stage F T N σ → Prog Z V Bool :=
  ended F T N (fun f g => verdict F T N ora f (conf F T N g)) false
def real (A : Keygen.Adversary G F T N) : Prog Oracle Oracle.Ans Bool :=
  stage G F T N C call (host F T N call (direct F)) () A >>= fun r => judged F T N call r.1 r.2
theorem host_keys (ora : (z : Oracle) → Prog Z V z.Ans) (answer x) (s : Scene F T N σ) :
    Leaves (fun r => r.2.2.1 = s.2.1) (host F T N ora answer x s) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ => rfl
  · rw [host_step]; split_ifs; exacts [leaves_map _ fun _ => rfl, rfl]
  · rfl
  · exact x.elim
def Same (s : Bool × Bool × Config (scheme F T N)) (t : Stage F T N Unit) : Prop :=
  t.2.2 = scene F T N s.2.2 ∧ t.1.isNone = s.1 ∧ t.2.1 = (if s.2.1 then some (decide (Short s.2.2.shared)) else none) ∧ (s.2.1 → s.1)
theorem same_step (g x s t) (X X' : _ → ℝ≥0∞) (e : Same F T N s t) (le : ∀ r s' t', Same F T N s' t' → X (r, s') ≤ X' (r, t')) :
    avg (fixed g (Keygen.answer G F T N C x s)) X ≤ avg (fixed g (both G F T N C call (host F T N call (direct F)) x t)) X' := by
  obtain ⟨a, b, s⟩ := s; obtain ⟨a', b', _⟩ := t; obtain ⟨rfl, ea, eb, ab⟩ := id e
  have stay {r} : avg (fixed g (pure (r, a, b, s))) X ≤ avg (fixed g (pure (r, a', b', scene F T N s))) X' :=
    (avg_pure ..).trans_le ((le _ _ _ e).trans_eq (avg_pure ..).symm)
  dsimp only at ea eb ab
  have eb' : b'.isSome = b := by cases b <;> simp [eb]
  have eb'' : b'.isNone = !b := by cases b <;> simp [eb]
  have ea' : a'.isSome = !a := by cases a' <;> simp [← ea]
  rcases x with (x | d) | c <;> simp only [both, Keygen.answer, Tamper.answer, onBelow, Sum.elim_inl, Sum.elim_inr, ea, ea', eb', eb'']
  · by_cases h : (a ∧ b) ∨ x.isOracle
    · rw [if_pos h, if_pos (h.imp_left (·.1)), if_pos (h.imp_left (·.2)), map_twice, fixed_map, fixed_map, answer_eq,
        avg_map, avg_map, avg_map]
      refine avg_le_avg fun y m => le _ _ _ ⟨rfl, ea, ?_, ab⟩
      have : (y.1, scene F T N y.2) ∈ (fixed g (host F T N call (direct F) x (scene F T N s))).support :=
        answer_eq F T N g x s ▸ (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩
      exact eb.trans (by rw [show y.2.shared = s.shared from leaves_fixed g (host_keys F T N _ _ x _) _ this])
    · rw [if_neg h]
      split_ifs with u v
      · exact (h (v.imp_left fun v => ⟨ab v, v⟩)).elim
      all_goals exact stay
  · cases a <;> cases b <;> try exact stay
    refine (congrArg (avg · X) ((congrArg _ (map_twice ..)).trans (fixed_map ..))).trans_le (le_of_le_of_eq ?_
      (congrArg (avg · X') (fixed_map ..)).symm)
    rw [avg_map, avg_map]
    exact avg_le_avg fun W _ => le _ _ _ ⟨rfl, ea, rfl, fun _ => rfl⟩
  · cases a
    swap; · exact stay
    obtain rfl : b = false := by cases b; exacts [rfl, nomatch ab rfl]
    rw [show (scene F T N s).2.1 = s.shared from rfl, if_neg nofun, if_pos (by rfl)]
    generalize G.draw c s.shared = μ
    rw [fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, rfl, (eb.trans (if_neg nofun)).trans (if_neg nofun).symm, nofun⟩
theorem forge_le (A : Keygen.Adversary G F T N) :
    Keygen.forge G F T N C A ≤ (lazy Oracle.dist (real G F T N C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map, real, ← play_stage]
  let l (f : Forgery types) (s : Bool × Bool × Config (scheme F T N)) : Prog Oracle Oracle.Ans Bool :=
    (fun won => @decide (s.2.1 ∧ Short s.2.2.shared ∧ won) (propDecidable _)) <$> goal F T N f s.2.2
  refine le_of_eq_of_le (b := lazy Oracle.dist (play ((fun y => (hide y.1, false, false, conf F T N y.2)) <$>
    Outside.opening F T N C call ()) (Keygen.answer G F T N C) l A) (fun _ => none) true) (congrArg (lazy _ · _ true) ?_) ?_
  · simp only [play, opening, Outside.opening, via_self, then_map, map_then, map_twice, l]
    rfl
  refine lazy_of_fixed _ fun g => play_le g (Same F T N) (fun X X' le => ?_) (same_step G F T N C g) (fun a s t e => ?_) A
  · rw [begun, fixed_map g _ (Outside.opening ..), fixed_map g _ (Outside.opening ..), avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, rfl, rfl, nofun⟩
  · obtain ⟨a', b, s⟩ := s; obtain ⟨_, _, _⟩ := t; obtain ⟨rfl, -, rfl, -⟩ := e
    cases b
    · simp [l]
    refine le_of_eq (congrArg (fixed g · true) ?_)
    simp only [l, judged, ended, verdict, via_self, if_true, Option.elim, map_twice, true_and]
    exact congrArg (· <$> _) (funext fun _ => by by_cases h : Short s.shared <;> simp [h])

/-! ## The keys -/
/-- The run in which hidden answers the keys of honest pairs. -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Keygen.Adversary G F T N) :
    Prog Z V Bool :=
  stage G F T N C ora (host F T N ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) () A >>=
    fun r => judged F T N ora r.1 r.2
theorem judged_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (ora a) (s : Stage F T N σ) :
    (judged F T N ora a s).via r = judged F T N (fun z => (ora z).via r) a s := by
  simp only [judged, ended_via, verdict_via]
theorem routed_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed G F T N C ora hidden A).via r = routed G F T N C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  have e (p x) : (route F C ora hidden p x).via r = route F C (fun z => (ora z).via r) (fun c => (hidden c).via r) p x := by
    cases x <;> simp only [route, Hop.via_pure, keyed_via]
  simp only [routed, Hop.via_bind, stage_via, host_via, judged_via, Hop.via_map, e]
theorem toPrf_run (A : Keygen.Adversary G F T N) : (toPrf G F T N C).run A () =
    aside Oracle.dist (routed G F T N C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  unfold toPrf
  dsimp only
  rw [replaying_eq]
  refine congrArg (aside _) ((play_stage ..).trans ?_)
  unfold routed
  congr 3
theorem alike_shift (K d W s t) (h : Alike F T N C K s t) : Alike F T N C K (shift F T N C d W s) (shift F T N C d W t) := by
  obtain ⟨log, keys, bad, states⟩ := h
  refine ⟨by simp only [shift, board, log], by simp only [shift, keys], bad, fun i m => ?_⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := states i m
  have id : ∀ j, j ∉ C → ∀ y, F.prf (k j) y = F.prf (K (min p.id j, max p.id j)) y := fun j n y => by
    have := ans (.prf j y)
    simp only [primitives, route, keyed, n, if_false] at this
    exact Prog.ret.inj this
  refine ⟨(state F T N C d (ringElement t.2.1.ok) (changed d t.1.1.pub W) i ⟨p, run, batch⟩).secrets,
    fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else k j, run, batch,
    congrArg (state F T N C d (ringElement t.2.1.ok) (changed d t.1.1.pub W) i) et, ?_, fun y => ?_⟩
  · simp only [shift, board, log, keys, es]; rfl
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, state, m, false_or]
    split_ifs with u
    exacts [rfl, congrArg _ (id j u y)]
theorem real_le (A : Keygen.Adversary G F T N) : (lazy Oracle.dist (real G F T N C A) (fun _ => none) true).toReal ≤
    (prf F true).chance fun _ => (toPrf G F T N C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, κ, own, id, deal⟩ := deal_eq F T N
  simp only [real, routed, stage, begun, Outside.opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t) (h) := (val_le_rel (fin := fun a s => fixed g (judged F T N call a s) true)
    (fin' := fun a s => fixed g (judged F T N call a s) true) (fun s t => s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Alike F T N C K s.2.2 t.2.2)
    (fun a s t h => ended_le F T N g h.2.1 (by simp only [verdict, goalOf, conf, h.2.2.1, h.2.2.2.1, le_refl]))
    (both_step G F T N C g (ora := call) _ (fun _ _ h => ⟨h.1, h.2.1⟩) (alike_step F T N C K g)
      (fun y s t h => ⟨by simp only [renew, h.1], by simp only [renew, h.2.1], h.2.2⟩) (alike_shift F T N C K)) p s t h).trans_eq
    (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (hide (table x, f))) (funext fun i => ?_)) _ _
    ⟨rfl, rfl, rfl, rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
theorem prf_false (A : Keygen.Adversary G F T N) : (prf F false).chance (fun _ => (toPrf G F T N C).run A ()) =
    (lazy Cell.dist (routed G F T N C Outside.cell Outside.tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl
end Graupel.Flat.Tamper.Outward
