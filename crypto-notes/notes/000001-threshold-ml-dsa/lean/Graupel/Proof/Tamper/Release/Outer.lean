import Graupel.Proof.Release.Mus
import Graupel.Proof.Release.Outer
import Graupel.Proof.Tamper.Mus
import Graupel.Proof.Tamper.Release.Plan
open Common.Hop Graupel.Proof.Text
/-! # Graupel after a tampered key generation: the outer hops for the count at a true release -/
noncomputable section
namespace Graupel.Tamper.Release.Top
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_map Nothing Game onSide)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Tamper.Top (Host Late)
open Graupel.Release (Entry recorded)
open Graupel.Release.Up (judge judge_via hosting_keeps serve_note)
open scoped ENNReal
variable {Z Z' σ τ β : Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

/-! ## Runs with the change and the record -/
abbrev Noted (σ : Type) := Option Bool × (Keys × Conf F T N × σ) × List Entry
def hosted (h : Host F T N Z V σ) : (x : Move (scheme F T N) ⊕ Change) → Noted F T N σ →
    Prog Z V (Named (Moves F T N) Change x × Noted F T N σ)
  | .inl x, s => if s.1.isSome ∨ x.isOracle then (fun r => (r.1, s.1, (s.2.1.1, r.2),
      entries F T N Opens s.2.1.1 s.2.1.2.1 x r.1 ++ s.2.2)) <$> h x s.2.1.2 else pure (refusal F T N x, s)
  | .inr d, s => pure ((), if s.1.isSome then s else
      (some (decide (Short (d.moved s.2.1.1))), (s.2.1.1, d.config F T N C s.2.1.1 s.2.1.2.1, s.2.1.2.2), s.2.2))
def ended (l : Forgery types → (Conf F T N × σ) × List Entry → Prog Z V β) (lost : β) (f : Forgery types) (s : Noted F T N σ) :
    Prog Z V β := s.1.elim (pure lost) fun b => (if b then · else lost) <$> l f (s.2.1.2, s.2.2)
def begun (ora : (z : Oracle) → Prog Z V z.Ans) (u : σ) : Prog Z V (Given E × Noted F T N σ) :=
  (fun y => (y.1, none, (y.2.1, y.2.2, u), [])) <$> (opening F T N C).via ora
def kept (ora : (z : Oracle) → Prog Z V z.Ans) (u : σ) (h : Host F T N Z V σ) (A : Adversary F T N) :
    Prog Z V (Forgery types × Noted F T N σ) := begun F T N C ora u >>= fun y => (A y.1).serve (hosted F T N C h) y.2
theorem play_kept (ora) (u : σ) (h : Host F T N Z V σ) (l : Forgery types → Noted F T N σ → Prog Z V β) (A) :
    Hop.play (begun F T N C ora u) (hosted F T N C h) l A = kept F T N C ora u h A >>= fun y => l y.1 y.2 := (then_assoc ..).symm
theorem noting_eq {Q' α' : Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z)) (ora) (u : σ) (lost : α')
    (h : Host F T N (Q' ⊕ Z) (Two R' V) σ) (l₀ : _ → _ → Prog _ _ α') (l) :
    late (recorded (keeping F T N C ν ora u h l₀) [] (fun x s r n => entries F T N Opens s.1 s.2.1 x r.1 ++ n)
      fun f s n => l f (s.2, n)) Move.isOracle (refusal F T N) lost
      (fun (d : Change) s => pure (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, s.1.2.2), s.2)) =
      ⟨Noted F T N σ, Z, V, ν, fun _ => begun F T N C ora u, hosted F T N C h, ended F T N l lost⟩ := by
  unfold recorded keeping late
  congr 1
  · exact funext fun _ => (mm ..).trans (mm ..)
  · funext x s
    rcases x with x | d <;> simp only [hosted] <;> split_ifs <;> first | rfl | exact (mm ..).trans (mm ..)
section
variable (r : (z : Z) → Prog Z' V' (V z))
theorem hosted_via (h : Host F T N Z V σ) (x s) : (hosted F T N C h x s).via r = hosted F T N C (fun x s => (h x s).via r) x s := by
  rcases x with x | d
  · simp only [hosted, via_ite, Hop.via_map, Hop.via_pure]
  · rfl
theorem ended_via (l : Forgery types → (Conf F T N × σ) × List Entry → Prog Z V β) (lost f s) :
    (ended F T N l lost f s).via r = ended F T N (fun f s => (l f s).via r) lost f s := by
  obtain ⟨_ | b, s⟩ := s
  exacts [rfl, Hop.via_map ..]
theorem kept_via (ora) (u : σ) (h : Host F T N Z V σ) (A) : (kept F T N C ora u h A).via r =
    kept F T N C (fun z => (ora z).via r) u (fun x s => (h x s).via r) A := by
  simp only [kept, begun, Hop.via_bind, Hop.via_serve, Hop.via_map, via_twice, hosted_via]
end
theorem ideal_eq (strict) : ideal F T N C strict = Game.on Cell.dist (begun F T N C cell [])
    (hosted F T N C (hosting F T N cell (Graupel.listing F C cell freshly))) (ended F T N (Graupel.Release.Up.last1 F T N strict) false) := by
  refine (noting_eq F T N C _ _ _ _ _ _ (Graupel.Release.ideal F T N C strict).last).trans ?_
  unfold Game.on
  congr 1
  · exact funext fun x => funext fun s => (hosted_via ..).symm
  · exact funext fun f => funext fun s => (ended_via ..).symm
theorem ended_lost (g : (z : Z) → V z) (l : Forgery types → (Conf F T N × σ) × List Entry → Prog Z V Bool) (f s) :
    fixed g (ended F T N l false f (some false, s)) true = 0 :=
  (congrArg (· true) (fixed_map ..)).trans ((map_true ..).trans (avg_const ..))
theorem ended_le (g : (z : Z) → V z) {l : Forgery types → (Conf F T N × σ) × List Entry → Prog Z V Bool}
    {l' : Forgery types → (Conf F T N × τ) × List Entry → _} {f s t} (e : s.1 = t.1)
    (h : fixed g (l f (s.2.1.2, s.2.2)) true ≤ fixed g (l' f (t.2.1.2, t.2.2)) true) :
    fixed g (ended F T N l false f s) true ≤ fixed g (ended F T N l' false f t) true := by
  obtain ⟨b, s⟩ := s; obtain ⟨_, t⟩ := t; cases e
  rcases b with _ | _ | _
  · exact le_rfl
  · exact (ended_lost ..).trans_le zero_le
  · simpa [ended] using h
theorem kept_onto {h : Host F T N Z V σ} {h' : Host F T N Z V τ} (π : σ → τ)
    (e : ∀ x s, (fun r => (r.1, r.2.1, π r.2.2)) <$> h x s = h' x (s.1, π s.2)) (ora u A) :
    (fun r => (r.1, r.2.1, (r.2.2.1.1, r.2.2.1.2.1, π r.2.2.1.2.2), r.2.2.2)) <$> kept F T N C ora u h A =
      kept F T N C ora (π u) h' A := by
  simp only [kept, begun, map_then, then_map]
  refine congrArg _ (funext fun y => serve_onto (fun s : Noted F T N σ => (s.1, (s.2.1.1, s.2.1.2.1, π s.2.1.2.2), s.2.2))
    (fun x s => ?_) _ _)
  rcases x with x | d <;> simp only [hosted] <;> split_ifs <;> try rfl
  rw [← e, map_twice, map_twice]
/-- The run without the record. -/
theorem kept_bare (ora) (u : σ) (h : Host F T N Z V σ) (A) :
    (fun r => (r.1, r.2.1, r.2.2.1)) <$> kept F T N C ora u h A = Tamper.Top.kept F T N C ora u h A := by
  simp only [kept, begun, Tamper.Top.kept, Tamper.Top.begun, map_then, then_map]
  refine congrArg _ (funext fun y => serve_onto (fun s : Noted F T N σ => (s.1, s.2.1)) (fun x s => ?_) _ _)
  rcases x with x | d <;> simp only [hosted, Tamper.Top.hosted] <;> split_ifs <;> first | rfl | exact map_twice ..

/-! ## The real game -/
def real (A : Adversary F T N) : Prog Oracle Oracle.Ans Bool :=
  kept F T N C call () (hosting F T N call (direct F)) A >>= fun y => ended F T N (judge F T N call) false y.1 y.2
theorem entries_ok {κ κ' : Keys} (e : κ.ok = κ'.ok) : entries F T N Opens κ = entries F T N Opens κ' := by
  unfold entries Opens; rw [e]
theorem forge_le (A : Adversary F T N) :
    forge F T N C Opens A ≤ (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map, real, ← play_kept]
  refine le_of_eq_of_le (congrArg (lazy _ · _ true) (show _ = Hop.play ((fun y => (y.1, (false, y.2), [])) <$> opening F T N C)
    (answer F T N C Opens) (fun f s => (fun b : Prop => decide (s.1.1 ∧ Short s.1.2.1 ∧ b)) <$>
      Graupel.Release.goal F T N s.2 f s.1.2.2) A by
      simp only [Hop.play, then_map, map_then, map_twice]
      exact bind_congr fun _ => bind_congr fun _ => congrArg (· <$> _) (funext fun _ => by congr))) ?_
  refine lazy_of_fixed _ fun g => play_le g (fun s t => t.2.1.2 = (s.1.2.2, ()) ∧ t.2.2 = s.2 ∧ t.2.1.1.ok = s.1.2.1.ok ∧
    if s.1.1 then t.1 = some (decide (Short s.1.2.1)) else t.1 = none ∧ t.2.1.1 = s.1.2.1) (fun G G' le => ?_)
    (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · rw [begun, via_self, fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, rfl, rfl, by simp⟩
  · obtain ⟨⟨b, κ, s⟩, n⟩ := s; obtain ⟨b', ⟨κ', _⟩, _⟩ := t; obtain ⟨rfl, en, ok, e⟩ := e
    dsimp only at en ok e; subst en
    have same : b'.isSome = b := by cases b <;> simp_all
    rcases x with x | d <;> simp only [hosted, answer, Tamper.answer, same] <;> split_ifs with u
    · rw [map_twice, fixed_map, fixed_map, answer_eq, avg_map, avg_map, avg_map]
      exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, congrArg (· s x y.1 ++ _) (entries_ok F T N ok), ok, e⟩
    · refine (avg_pure ..).trans_le ((le _ _ _ ⟨rfl, ?_, ok, e⟩).trans_eq (avg_pure ..).symm)
      rcases x with _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | ⟨_, x⟩ <;> first | rfl | exact x.elim
    · exact (avg_pure ..).trans_le ((le _ _ _ ⟨rfl, rfl, ok, e⟩).trans_eq (avg_pure ..).symm)
    · simp only [u] at e
      obtain ⟨-, rfl⟩ : b' = none ∧ κ' = κ := e
      exact (avg_pure ..).trans_le ((le _ _ _ ⟨rfl, rfl, ok, by simp⟩).trans_eq (avg_pure ..).symm)
  · obtain ⟨⟨b, κ, s⟩, n⟩ := s; obtain ⟨b', ⟨κ', _⟩, _⟩ := t; obtain ⟨rfl, en, -, e⟩ := e
    dsimp only at en e; subst en
    by_cases ok : b = true ∧ Short κ
    · obtain ⟨rfl, ok⟩ := ok
      obtain rfl : b' = _ := e
      simp [ended, judge, via_self, ok]
    · refine le_of_eq_of_le ?_ zero_le
      rw [fixed_map, map_true]
      simp only [← and_assoc, ok, false_and, decide_false, indB, Bool.false_eq_true, if_false, avg_const]

/-! ## The keys of honest pairs -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary F T N) : Prog Z V Bool :=
  kept F T N C ora () (hosting F T N ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) A >>=
    fun y => ended F T N (judge F T N ora) false y.1 y.2
theorem routed_via (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C ora hidden A).via r = routed F T N C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, Hop.via_bind, kept_via, ended_via, judge_via, hosting_via, Hop.via_map]
  refine congrArg (fun a => kept F T N C _ () (hosting F T N _ a) A >>= _) ?_
  funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary F T N) : (toPrf F T N C).run A () =
    aside Oracle.dist (routed F T N C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  refine (congrArg (Layer.run · A ()) (noting_eq F T N C _ _ _ _ _ _ (judge F T N fun z => call (Sum.inr z)))).trans
    (congrArg (aside _) ((play_kept ..).trans ?_))
  unfold routed Graupel.toPrf
  dsimp only
  congr 3
/-- The states agree but for the stored keys of honest parties. -/
def Alike (K : Party × Party → Key) (s t : Noted F T N Unit) : Prop := s.1 = t.1 ∧ s.2.1.1 = t.2.1.1 ∧
  Keyed F T N C K s.2.1.2 t.2.1.2 ∧ (∀ j ∈ C, s.2.1.2.1.state j = t.2.1.2.1.state j) ∧ s.2.2 = t.2.2
theorem entries_keys {K} {s t : Conf F T N × Unit} (h : Keyed F T N C K s t) (bad : ∀ j ∈ C, s.1.state j = t.1.state j) (κ x r) :
    entries F T N Opens κ s.1 x r = entries F T N Opens κ t.1 x r := by
  have same (j) : ∃ k, s.1.state j = { (t.1.state j : State E) with secrets := { (t.1.state j : State E).secrets with keys := k } } := by
    by_cases m : j ∈ C
    · exact ⟨_, bad j m⟩
    · obtain ⟨p, k, run, batch, et, es, -⟩ := h.2.2 j m
      exact ⟨k, by rw [es, et]⟩
  choose k e using same
  obtain ⟨⟨w, st, _⟩, _⟩ := s
  obtain rfl : st = _ := funext e
  unfold entries
  split <;> rfl
theorem alike_step (K : Party × Party → Key) (g) (x) (s t) (G G' : _ → ℝ≥0∞) (h : Alike F T N C K s t)
    (le : ∀ r s' t', Alike F T N C K s' t' → G (r, s') ≤ G' (r, t')) :
    avg (fixed g (hosted F T N C (hosting F T N call (direct F)) x s)) G ≤ avg (fixed g (hosted F T N C (hosting F T N call
      fun p x (u : Unit) => (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G' := by
  obtain ⟨b, ⟨κ, s⟩, n⟩ := s; obtain ⟨_, ⟨_, t⟩, _⟩ := t; obtain ⟨rfl, rfl, key, bad, rfl⟩ := h
  rcases x with x | d <;> simp only [hosted] <;> split_ifs
  · rw [fixed_map, fixed_map, avg_map, avg_map]
    refine (avg_le_avg fun y m => (if_pos fun j c => (leaves_fixed g (hosting_keeps F T N _ _ x s.1 s.2) y m j).2
      (key.2.1 j c)).ge).trans ((keyed_step F T N C K g x s t (fun y => if ∀ j ∈ C, y.2.1.state j = s.1.state j then _ else 0)
        (fun y => if ∀ j ∈ C, y.2.1.state j = t.1.state j then _ else ⊤) key fun r s' t' k => ?_).trans (avg_le_avg fun y m =>
          (if_pos fun j c => (leaves_fixed g (hosting_keeps F T N _ _ x t.1 t.2) y m j).2 (key.1 ▸ key.2.1 j c)).le))
    dsimp only
    split_ifs with a c
    exacts [le _ _ _ ⟨rfl, rfl, k, fun j m => (a j m).trans ((bad j m).trans (c j m).symm),
      congrArg (· ++ n) (entries_keys F T N C key bad ..)⟩, le_top, zero_le, zero_le]
  all_goals rw [fixed_pure, fixed_pure, avg_pure, avg_pure]
  exacts [le _ _ _ ⟨rfl, rfl, key, bad, rfl⟩, le _ _ _ ⟨rfl, rfl, key, bad, rfl⟩, le _ _ _ ⟨rfl, rfl,
    Tamper.Top.keyed_change F T N C K d κ s t key, fun j m => congrArg (d.state F T N C _ j) (bad j m), rfl⟩]
theorem alike_le (K : Party × Party → Key) (g p) (s t : Noted F T N Unit) (h : Alike F T N C K s t) :
    val (fun x s => fixed g (hosted F T N C (hosting F T N call (direct F)) x s))
      (fun a s => fixed g (ended F T N (judge F T N call) false a s) true) p s ≤
    val (fun x s => fixed g (hosted F T N C (hosting F T N call fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x s))
      (fun a s => fixed g (ended F T N (judge F T N call) false a s) true) p t := by
  refine val_le_rel (Alike F T N C K) (fun a s t h => ?_) (alike_step F T N C K g) p s t h
  refine ended_le F T N g h.1 (le_of_eq ?_)
  simp only [judge, Graupel.Release.goal, Model.forged, h.2.2.1.1, h.2.2.2.2]
theorem real_le (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrf F T N C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, keys, own, id, deal⟩ := Tamper.Top.opening_eq F T N C
  simp only [real, routed, kept, begun, deal, via_self, map_then, then_map, then_assoc, map_twice, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t h) := (alike_le F T N C K g p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A ((keys x).table, f)) (funext fun i => ?_)) _ _ ⟨rfl, rfl,
    ⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩, fun i h => ?_, rfl⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
theorem prf_false (A : Adversary F T N) : (prf F false).chance (fun _ => (toPrf F T N C).run A ()) =
    (lazy Cell.dist (routed F T N C cell tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Common.Hop.Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
abbrev staged (hidden : (c : PrfCall) → Prog Cell Cell.Ans c.Ans) (A : Adversary F T N) :=
  kept F T N C cell [] (hosting F T N cell (Graupel.listing F C cell hidden)) A
abbrev checked := ended F T N (Graupel.Release.Up.checked F T N) false
theorem routed_staged (hidden A) : routed F T N C cell hidden A =
    staged F T N C hidden A >>= fun y => ended F T N (judge F T N cell) false y.1 y.2 := by
  rw [routed, ← kept_onto F T N C (h := hosting F T N cell (Graupel.listing F C cell hidden)) (fun _ => ()) ?_ cell [] A, map_then]
  · rfl
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · exact map_twice ..
  · rw [hosting_step, hosting_step]
    split_ifs
    · rw [← serve_onto (H := Graupel.listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l, map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
theorem hashes (A : Adversary F T N) : (lazy Cell.dist (routed F T N C cell tabled A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (staged F T N C tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal +
      collision F ((toCollision F T N C).run A ()) := by
  have e : (toCollision F T N C).run A () = aside Cell.dist (lower (staged F T N C tabled A >>= fun r => Tamper.Top.ended F T N
      (fun _ g => pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) none r.1 (r.2.1, r.2.2.1))) := by
    refine (congrArg (Layer.run · A ()) (Tamper.Top.playing_eq ..)).trans (congrArg (aside _) ((Tamper.Top.play_kept ..).trans
      (Eq.symm ((congrArg lower ((map_then ..).symm.trans (congrArg (· >>= fun r => Tamper.Top.ended F T N _ none r.1 r.2)
        (kept_bare ..)))).trans ?_))))
    simp only [lower, Hop.via_bind, Tamper.Top.kept_via, Tamper.Top.ended_via, hosting_via, listing_via]
    rfl
  rw [collision, odds, fixed_map, e, fixed_aside, raise_lower, ← lazy_map, routed_staged,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  rw [then_map]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine Hyb.avg_mono _ fun r => ?_
  obtain ⟨f, _ | _ | _, ⟨κ, c, l⟩, n⟩ := r
  · exact le_self_add
  · exact (ended_lost ..).trans_le zero_le
  by_cases h : Apart F l
  · exact le_add_right (ended_le F T N g rfl (by
      simp only [Graupel.Release.Up.checked, h, decide_true, Bool.and_true]; exact (congrArg (fixed g · true) (id_map _).symm).le))
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem checked_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (ideal F T N C false).chance A := by
  rw [ideal_eq, chance_on, play_kept]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ended_le F T N g rfl (le_of_eq ?_)
  simp only [Graupel.Release.Up.last1, Mu.closing, fixed_bind, bind_true]
  simp only [Graupel.Release.Up.checked, judge, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true, PMF.map_comp]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Apart F r.2.2.1.2.2)) = PMF.pure (decide b && decide (Apart F r.2.2.1.2.2)) true
  cases (decide b && decide (Apart F r.2.2.1.2.2)) <;> simp [indB]
theorem freshen_run (A : Adversary F T N) :
    (staged F T N C tabled A >>= fun r => checked F T N r.1 r.2).via (freshen Cell.dist cellKey) =
      staged F T N C freshly A >>= fun r => checked F T N r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  simp only [Hop.via_bind, kept_via, ended_via, hosting_via, listing_via, Graupel.Release.Up.checked, Hop.via_map, judge_via, e₁, e₂]
  rfl
theorem coins_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (staged F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have last (r : Forgery types × Noted F T N (Seen E)) (l) : (checked F T N r.1 r.2).serve (note cellKey) l =
      (·, l) <$> checked F T N r.1 r.2 := by
    obtain ⟨f, _ | b, s⟩ := r
    · rfl
    simp only [ended, Option.elim, Graupel.Release.Up.checked, judge, Proof.Text.serve_map, note_cell, map_twice]
  have rare := Tamper.Top.repeats F T N C g A
  rw [Tamper.Top.staged, ← kept_bare, Proof.Text.serve_map, fixed_map, avg_map] at rare
  conv_lhs => rw [← serve_note (staged F T N C tabled A), map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left rare) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.Tamper.Release.Top
namespace Graupel.Tamper.Release
open Graupel.Tamper.Release.Top
theorem outer_le : Outer := fun _ F T N C A _ _ _ => by
  have real := (forge_le F T N C A).trans (real_le F T N C A)
  have swap : (prf F true).chance (fun _ => (toPrf F T N C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N C).run A ()) + advantage (prf F) ((toPrf F T N C).run A ()) :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false F T N C A
  have hash := hashes F T N C A
  have coins := coins_le F T N C A
  have last := checked_le F T N C A
  unfold outer
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Tamper.Release
