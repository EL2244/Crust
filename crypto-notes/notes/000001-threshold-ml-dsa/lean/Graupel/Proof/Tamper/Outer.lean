import Graupel.Proof.Tamper.Late
import Graupel.Proof.Tamper.Plan
import Graupel.Proof.Top.OutCoins
open Common.Hop Graupel.Proof.Text
/-! # Graupel after a tampered key generation: the PRF, collisions of the hash, and repeated strings -/
noncomputable section
namespace Graupel.Tamper.Top
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_map Nothing Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open scoped ENNReal
variable {Z Z' σ τ β : Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
  (mo : Moment)
attribute [local irreducible] Short

/-! ## Runs with the change -/
abbrev Host (Z : Type) (V : Z → Type) (σ : Type) :=
  (x : Move (scheme F T N)) → Conf F T N × σ → Prog Z V (x.Reply × Conf F T N × σ)
abbrev Late (σ : Type) := Option Bool × Keys × Conf F T N × σ
/-- The state after the first change. -/
def changed (d : Change) (s : Late F T N σ) : Late F T N σ :=
  (some (decide (Short (d.moved s.2.1))), s.2.1, d.config F T N C s.2.1 s.2.2.1, s.2.2.2)
def hosted (h : Host F T N Z V σ) : (x : Move (scheme F T N) ⊕ Change) → Late F T N σ →
    Prog Z V (Named (Moves F T N) Change x × Late F T N σ)
  | .inl x, s => if s.1.isSome ∨ x.isOracle then (fun r => (r.1, s.1, s.2.1, r.2)) <$> h x s.2.2 else pure (refusal F T N x, s)
  | .inr d, s => pure ((), if s.1.isSome then s else changed F T N C d s)
def ended (l : Forgery types → Conf F T N × σ → Prog Z V β) (lost : β) (f : Forgery types) (s : Late F T N σ) : Prog Z V β :=
  s.1.elim (pure lost) fun b => (if b then · else lost) <$> l f s.2.2
def begun (ora : (z : Oracle) → Prog Z V z.Ans) (u : σ) : Prog Z V (Given E × Late F T N σ) :=
  (fun y => (y.1, none, y.2.1, y.2.2, u)) <$> (opening F T N C).via ora
/-- The run up to the last step. -/
def kept (ora : (z : Oracle) → Prog Z V z.Ans) (u : σ) (h : Host F T N Z V σ) (A : Adversary F T N) :
    Prog Z V (Forgery types × Late F T N σ) := begun F T N C ora u >>= fun y => (A y.1).serve (hosted F T N C h) y.2
theorem play_kept (ora) (u : σ) (h : Host F T N Z V σ) (l : Forgery types → Late F T N σ → Prog Z V β) (A) :
    Hop.play (begun F T N C ora u) (hosted F T N C h) l A = kept F T N C ora u h A >>= fun y => l y.1 y.2 := (then_assoc ..).symm
theorem playing_eq {Q' α' : Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z)) (ora) (u : σ) (lost : α')
    (h : Host F T N (Q' ⊕ Z) (Two R' V) σ) (l) : playing F T N C ν ora u lost h l =
      ⟨Late F T N σ, Z, V, ν, fun _ => begun F T N C ora u, hosted F T N C h, ended F T N l lost⟩ := by
  unfold playing keeping late
  congr 1
  · exact funext fun _ => mm ..
  · funext x s
    rcases x with x | d <;> simp only [hosted] <;> split_ifs <;> first | rfl | exact mm ..
section
variable (r : (z : Z) → Prog Z' V' (V z))
theorem begun_via (ora) (u : σ) : (begun F T N C ora u).via r = begun F T N C (fun z => (ora z).via r) u := by
  simp only [begun, Hop.via_map, via_twice]
theorem hosted_via (h : Host F T N Z V σ) (x s) : (hosted F T N C h x s).via r = hosted F T N C (fun x s => (h x s).via r) x s := by
  rcases x with x | d
  · simp only [hosted, via_ite, Hop.via_map, Hop.via_pure]
  · rfl
theorem ended_via (l : Forgery types → Conf F T N × σ → Prog Z V β) (lost f s) :
    (ended F T N l lost f s).via r = ended F T N (fun f s => (l f s).via r) lost f s := by
  obtain ⟨_ | b, s⟩ := s
  exacts [rfl, Hop.via_map ..]
theorem kept_via (ora) (u : σ) (h : Host F T N Z V σ) (A) : (kept F T N C ora u h A).via r =
    kept F T N C (fun z => (ora z).via r) u (fun x s => (h x s).via r) A := by
  simp only [kept, Hop.via_bind, Hop.via_serve, begun_via, hosted_via]
end
/-- The game with fresh coins, as code on its oracles. -/
theorem ideal_eq (strict) : ideal F T N C mo strict = Game.on Cell.dist (begun F T N C cell [])
    (hosted F T N C (hosting F T N cell (listing F C cell freshly)))
    (ended F T N (fun f s => raise ((Graupel.ideal F T N mo C strict).last f s)) false) := by
  refine (playing_eq ..).trans ?_
  unfold Game.on
  congr 1
  · exact funext fun x => funext fun s => (hosted_via ..).symm
  · refine funext fun f => funext fun s => Eq.symm ((ended_via ..).trans ?_)
    exact congrArg (ended F T N · false f s) (funext fun a => funext fun b => lower_raise ((Graupel.ideal F T N mo C strict).last a b))
/-- A relation that the steps and the change keep is kept by the run with the change. -/
theorem hosted_step (g : (z : Z) → V z) {h : Host F T N Z V σ} {h' : Host F T N Z V τ} (Rel : Conf F T N × σ → Conf F T N × τ → Prop)
    (step : ∀ x s t (G G' : _ → ℝ≥0∞), Rel s t → (∀ r s' t', Rel s' t' → G (r, s') ≤ G' (r, t')) →
      avg (fixed g (h x s)) G ≤ avg (fixed g (h' x t)) G')
    (move : ∀ (d : Change) κ s t, Rel s t → Rel (d.config F T N C κ s.1, s.2) (d.config F T N C κ t.1, t.2)) (x s t) (G G' : _ → ℝ≥0∞)
    (u : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Rel s.2.2 t.2.2)
    (le : ∀ r s' t', s'.1 = t'.1 ∧ s'.2.1 = t'.2.1 ∧ Rel s'.2.2 t'.2.2 → G (r, s') ≤ G' (r, t')) :
    avg (fixed g (hosted F T N C h x s)) G ≤ avg (fixed g (hosted F T N C h' x t)) G' := by
  obtain ⟨b, κ, s⟩ := s; obtain ⟨_, _, t⟩ := t; obtain ⟨rfl, rfl, u⟩ := u
  rcases x with x | d <;> simp only [hosted] <;> split_ifs
  · rw [fixed_map, fixed_map, avg_map, avg_map]; exact step x s t _ _ u fun r s' t' v => le _ _ _ ⟨rfl, rfl, v⟩
  all_goals rw [fixed_pure, fixed_pure, avg_pure, avg_pure]
  exacts [le _ _ _ ⟨rfl, rfl, u⟩, le _ _ _ ⟨rfl, rfl, u⟩, le _ _ _ ⟨rfl, rfl, move d κ s t u⟩]
theorem ended_lost (g : (z : Z) → V z) (l : Forgery types → Conf F T N × σ → Prog Z V Bool) (f s) :
    fixed g (ended F T N l false f (some false, s)) true = 0 :=
  (congrArg (· true) (fixed_map ..)).trans ((map_true ..).trans (avg_const ..))
theorem ended_le (g : (z : Z) → V z) {l : Forgery types → Conf F T N × σ → Prog Z V Bool} {l' : Forgery types → Conf F T N × τ → _}
    {f s t} (e : s.1 = t.1) (h : fixed g (l f s.2.2) true ≤ fixed g (l' f t.2.2) true) :
    fixed g (ended F T N l false f s) true ≤ fixed g (ended F T N l' false f t) true := by
  obtain ⟨b, s⟩ := s; obtain ⟨_, t⟩ := t; cases e
  rcases b with _ | _ | _
  · exact le_rfl
  · exact (ended_lost ..).trans_le zero_le
  · simpa [ended] using h
/-- A host on more state, read through a map of states. -/
theorem kept_onto {h : Host F T N Z V σ} {h' : Host F T N Z V τ} (π : σ → τ)
    (e : ∀ x s, (fun r => (r.1, r.2.1, π r.2.2)) <$> h x s = h' x (s.1, π s.2)) (ora u A) :
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, π r.2.2.2.2)) <$> kept F T N C ora u h A = kept F T N C ora (π u) h' A := by
  simp only [kept, begun, map_then, then_map]
  refine congrArg _ (funext fun y => serve_onto (fun s : Late F T N σ => (s.1, s.2.1, s.2.2.1, π s.2.2.2)) (fun x s => ?_) _ _)
  rcases x with x | d <;> simp only [hosted] <;> split_ifs <;> try rfl
  rw [← e, map_twice, map_twice]

/-! ## The real game -/
def real (A : Adversary F T N) : Prog Oracle Oracle.Ans Bool := kept F T N C call () (hosting F T N call (direct F)) A >>=
  fun y => ended F T N (fun f g => verdict F T N mo call f g.1) false y.1 y.2
theorem forge_le (A : Adversary F T N) :
    forge F T N C mo A ≤ (lazy Oracle.dist (real F T N C mo A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map, real, ← play_kept]
  refine le_of_eq_of_le (congrArg (lazy _ · _ true) (show _ = Hop.play ((fun y => (y.1, false, y.2)) <$> opening F T N C)
    (answer F T N C) (fun f s => (fun b : Prop => decide (s.1 ∧ Short s.2.1 ∧ b)) <$> goal F T N mo f s.2.2) A by
      simp only [Hop.play, then_map, map_then, map_twice]
      exact bind_congr fun _ => bind_congr fun _ => congrArg (· <$> _) (funext fun _ => by congr))) ?_
  refine lazy_of_fixed _ fun g => play_le g (fun s t => t.2.2 = (s.2.2, ()) ∧
    if s.1 then t.1 = some (decide (Short s.2.1)) else t.1 = none ∧ t.2.1 = s.2.1) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [begun, via_self, fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, by simp⟩
  · obtain ⟨b, κ, s⟩ := s; obtain ⟨b', κ', _⟩ := t; obtain ⟨rfl, e⟩ := e
    have same : b'.isSome = b := by cases b <;> simp_all
    rcases x with x | d <;> simp only [hosted, answer, same] <;> split_ifs with u
    · rw [fixed_map, fixed_map, answer_eq, avg_map, avg_map, avg_map]
      exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, e⟩
    all_goals rw [fixed_pure, fixed_pure, avg_pure, avg_pure]
    · exact le _ _ _ ⟨rfl, e⟩
    · exact le _ _ _ ⟨rfl, e⟩
    · simp only [u] at e
      obtain ⟨-, rfl⟩ : b' = none ∧ κ' = κ := e
      exact le _ _ _ ⟨rfl, by simp [changed]⟩
  · obtain ⟨b, κ, s⟩ := s; obtain ⟨b', κ', _⟩ := t; obtain ⟨rfl, e⟩ := e
    by_cases ok : b = true ∧ Short κ
    · obtain ⟨rfl, ok⟩ := ok
      obtain rfl : b' = _ := e
      simp [ended, verdict, via_self, ok]
    · refine le_of_eq_of_le ?_ zero_le
      rw [fixed_map, map_true]
      simp only [← and_assoc, ok, false_and, decide_false, indB, Bool.false_eq_true, if_false, avg_const]

/-! ## The keys of honest pairs -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary F T N) : Prog Z V Bool :=
  kept F T N C ora () (hosting F T N ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) A >>=
    fun y => ended F T N (fun f g => verdict F T N mo ora f g.1) false y.1 y.2
theorem routed_via (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C mo ora hidden A).via r = routed F T N C mo (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, Hop.via_bind, kept_via, ended_via, verdict_via, hosting_via, Hop.via_map]
  refine congrArg (fun a => kept F T N C _ () (hosting F T N _ a) A >>= _) ?_
  funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary F T N) : (toPrf F T N C mo).run A () =
    aside Oracle.dist (routed F T N C mo (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  refine (congrArg (Layer.run · A ()) (playing_eq ..)).trans (congrArg (aside _) ((play_kept ..).trans ?_))
  unfold routed Graupel.toPrf
  dsimp only
  congr 3
theorem keyed_change (K : Party × Party → Key) (d : Change) (κ : Keys) (s t) (h : Keyed F T N C K s t) :
    Keyed F T N C K (d.config F T N C κ s.1, s.2) (d.config F T N C κ t.1, t.2) := by
  refine ⟨congrArg (fun w : Log (scheme F T N) => { w with pub := d.table w.pub }) h.1, h.2.1, fun i m => ?_⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := h.2.2 i m
  let new := d.state F T N C (ringElement κ.ok) i
  refine ⟨(new ⟨p, run, batch⟩).secrets, fun j => if i ∈ C ∨ j ∈ C then d.keys (min i j, max i j) else k j, run, batch,
    congrArg new et, congrArg new es, fun y => ?_⟩
  rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
  have := ans (.prf j y)
  simp only [new, primitives, route, keyed, Change.state, m, false_or] at this ⊢
  split_ifs at this ⊢
  exacts [rfl, this]
/-- The dealer draws the keys of all pairs last. -/
theorem opening_eq : ∃ (X : Type) (pre : Prog Oracle Oracle.Ans X) (keys : X → Keys) (own : X → Party → Secrets),
    (∀ x i, (own x i).id = i) ∧ opening F T N C = pre >>= fun x => (fun K : Party × Party → Key =>
      let st (i : Party) : State E := ⟨{ own x i with keys := fun j => K (min i j, max i j) }, fun _ => .idle, fun _ => none⟩
      (((keys x).table, fun i => if i ∈ C then some (st i) else none), keys x,
        (⟨⟨(keys x).table, C.toList.map .corrupt⟩, st, ()⟩ : Conf F T N))) <$> sample (unif _) :=
  ⟨_, keyGen >>= fun κ => (κ, ·) <$> sample (unif (Fin (T - 1) → RQ)), fun x => x.1,
    fun x i => ⟨i, T, N, x.1.table, F.hash (.sharing x.1.table.toPublished T N),
      ringElement x.1.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x.2 k, 0⟩, fun _ _ => rfl,
    by simp only [opening, dealer, then_assoc, map_then, then_map]; rfl⟩
theorem keyed_le (K : Party × Party → Key) (g p) (s t : Late F T N Unit)
    (h : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Keyed F T N C K s.2.2 t.2.2) :
    val (fun x s => fixed g (hosted F T N C (hosting F T N call (direct F)) x s))
      (fun a s => fixed g (ended F T N (fun f g => verdict F T N mo call f g.1) false a s) true) p s ≤
    val (fun x s => fixed g (hosted F T N C (hosting F T N call fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x s))
      (fun a s => fixed g (ended F T N (fun f g => verdict F T N mo call f g.1) false a s) true) p t := by
  refine val_le_rel (fun s t : Late F T N Unit => s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Keyed F T N C K s.2.2 t.2.2) (fun a s t h => ?_)
    (fun x s t G G' => hosted_step F T N C g (Keyed F T N C K) (keyed_step F T N C K g) (keyed_change F T N C K) x s t G G') p s t h
  refine ended_le F T N g h.1 (le_of_eq ?_)
  rw [verdict_log F T N mo call a h.2.2.1]
theorem real_le (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N C mo A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrf F T N C mo).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, keys, own, id, deal⟩ := opening_eq F T N C
  simp only [real, routed, kept, begun, deal, via_self, map_then, then_map, then_assoc, map_twice, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t h) := (keyed_le F T N C mo K g p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A ((keys x).table, f)) (funext fun i => ?_)) _ _ ⟨rfl, rfl,
    rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
theorem prf_false (A : Adversary F T N) : (prf F false).chance (fun _ => (toPrf F T N C mo).run A ()) =
    (lazy Cell.dist (routed F T N C mo cell tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Common.Hop.Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
abbrev staged (hidden : (c : PrfCall) → Prog Cell Cell.Ans c.Ans) (A : Adversary F T N) :=
  kept F T N C cell [] (hosting F T N cell (listing F C cell hidden)) A
theorem routed_staged (hidden A) : routed F T N C mo cell hidden A =
    staged F T N C hidden A >>= fun y => ended F T N (fun f g => verdict F T N mo cell f g.1) false y.1 y.2 := by
  rw [routed, ← kept_onto F T N C (h := hosting F T N cell (listing F C cell hidden)) (fun _ => ()) ?_ cell [] A, map_then]
  · rfl
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · exact map_twice ..
  · rw [hosting_step, hosting_step]
    split_ifs
    · rw [← serve_onto (H := listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l, map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
theorem hashes (A : Adversary F T N) : (lazy Cell.dist (routed F T N C mo cell tabled A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (staged F T N C tabled A >>= fun r => ended F T N (checked F T N mo) false r.1 r.2) (fun _ => none) true).toReal +
      collision F ((toCollision F T N C).run A ()) := by
  have e : (toCollision F T N C).run A () = aside Cell.dist (lower (staged F T N C tabled A >>= fun r => ended F T N
      (fun _ g => pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) none r.1 r.2)) := by
    refine (congrArg (Layer.run · A ()) (playing_eq ..)).trans (congrArg (aside _) ((play_kept ..).trans (Eq.symm ?_)))
    simp only [lower, Hop.via_bind, kept_via, ended_via, hosting_via, listing_via]
    rfl
  rw [collision, odds, fixed_map, e, fixed_aside, raise_lower, ← lazy_map, routed_staged,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  rw [then_map]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine Hyb.avg_mono _ fun r => ?_
  obtain ⟨f, _ | _ | _, κ, c, l⟩ := r
  · exact le_self_add
  · exact (ended_lost ..).trans_le zero_le
  by_cases h : Apart F l
  · exact le_add_right (ended_le F T N g rfl (by
      simp only [checked, h, decide_true, Bool.and_true]; exact (congrArg (fixed g · true) (id_map _).symm).le))
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem checked_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C freshly A >>= fun r => ended F T N (checked F T N mo) false r.1 r.2) (fun _ => none) true).toReal ≤
      (ideal F T N C mo false).chance A := by
  rw [ideal_eq, chance_on, play_kept]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ended_le F T N g rfl (le_of_eq ?_)
  simp only [Graupel.ideal, Game.on, raise_lower, fixed_bind, bind_true]
  simp only [checked, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true]
  refine congrArg _ (funext fun b => ?_)
  show indB (b && decide (Apart F r.2.2.2.2)) = PMF.pure (b && decide (Apart F r.2.2.2.2)) true
  cases (b && decide (Apart F r.2.2.2.2)) <;> simp [indB]
theorem freshen_run (A : Adversary F T N) :
    (staged F T N C tabled A >>= fun r => ended F T N (checked F T N mo) false r.1 r.2).via (freshen Cell.dist cellKey) =
      staged F T N C freshly A >>= fun r => ended F T N (checked F T N mo) false r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  simp only [Hop.via_bind, kept_via, ended_via, hosting_via, listing_via, checked, Hop.via_map, verdict_via, e₁, e₂]
  rfl
theorem repeats (g) (A : Adversary F T N) : avg (fixed g ((staged F T N C tabled A).serve (note cellKey) []))
    (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  obtain ⟨X, pre, keys, own, -, deal⟩ := opening_eq F T N C
  have idle : Leaves (fun y => Good F T N ∅ y.2.2.2.1 []) (begun F T N C cell ([] : Seen E)) := by
    rw [begun, deal]
    refine leaves_then (leaves_via (leaves_bind (leaves_true _) fun x _ => leaves_map
      (P := fun d : Given E × Keys × Conf F T N => ∀ i, (∀ r, (d.2.2.state i : State E).run r = .idle) ∧
        ∀ b, (d.2.2.state i : State E).batch b = none) _ fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) _) fun d h => ?_
    have none (π t) : ¬ owes F T N d.2.2 π t := by
      rcases π with ⟨i, r | b⟩
      · show ¬ runOwes ((d.2.2.state i : State E).run r) t; rw [(h i).1]; exact id
      · show ¬ batchOwes ((d.2.2.state i : State E).batch b) t; rw [(h i).2]; exact id
    exact ⟨fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
      fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩
  have first : (begun F T N C cell ([] : Seen E)).serve (note cellKey) [] = (·, []) <$> begun F T N C cell [] := by
    rw [begun, Proof.Text.serve_map, note_cell, map_twice, map_twice]
  rw [staged, kept, serve_then, first, map_then, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e := avg_serve g (Law.nest (hosted F T N C (hosting F T N cell (listing F C cell tabled))) (note cellKey))
    (fun r => indB !decide r.2.2.Nodup) (A y.1) (y.2, [])
  rw [Law.serve_serve, fixed_map, avg_map] at e
  refine (le_of_eq e).trans ((val_le_falls (fun s => risk F T N (s.1.2.2, s.2)) (fun a s => ?_) (fun x s => ?_) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · obtain ⟨W, h⟩ := h; simp [h.nodup, indB]
    · exact Hyb.ind_le _
  · rcases x with x | d <;> simp only [Law.nest, hosted] <;> split_ifs
    · refine le_of_eq_of_le ?_ (risk_falls F C T N g x (s.1.2.2, s.2))
      simp only [noting, Law.nest, Proof.Text.serve_map, fixed_map, avg_map, Function.comp_def]
    · exact (avg_pure ..).le
    · exact (avg_pure ..).le
    · refine (avg_pure ..).trans_le (le_of_eq (if_congr (exists_congr fun W => ?_) rfl rfl))
      have same (π) : owes F T N (changed F T N C d s.1).2.2.1 π = owes F T N s.1.2.2.1 π := by rcases π with ⟨_, _ | _⟩ <;> rfl
      exact ⟨fun h => ⟨by simpa only [same] using h.single, by simpa only [same] using h.unread, h.nodup,
        by simpa only [same] using h.strings, h.few⟩, fun h => ⟨by simpa only [same] using h.single,
        by simpa only [same] using h.unread, h.nodup, by simpa only [same] using h.strings, h.few⟩⟩
  · exact (if_pos ⟨∅, leaves_fixed g idle y m⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
theorem coins_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C tabled A >>= fun r => ended F T N (checked F T N mo) false r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (staged F T N C freshly A >>= fun r => ended F T N (checked F T N mo) false r.1 r.2) (fun _ => none) true).toReal +
        1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have plain : Prod.fst <$> (staged F T N C tabled A).serve (note cellKey) [] = staged F T N C tabled A := by
    have := serve_onto (H := note (V := Cell.Ans) cellKey) (h := fun z u => (·, u) <$> call z) (fun _ => ()) (fun _ _ => rfl)
      (staged F T N C tabled A) []
    rw [serve_kept (r := call) (s := ()) fun _ => rfl, via_self] at this
    simpa only [map_twice, id_map'] using congrArg (Prod.fst <$> ·) this
  have last (r : Forgery types × Late F T N (Seen E)) (l) : (ended F T N (checked F T N mo) false r.1 r.2).serve (note cellKey) l =
      (·, l) <$> ended F T N (checked F T N mo) false r.1 r.2 := by
    obtain ⟨f, _ | b, s⟩ := r
    · rfl
    simp only [ended, Option.elim, checked, verdict, Proof.Text.serve_map, note_cell, map_twice]
  conv_lhs => rw [← plain, map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F T N C g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.Tamper.Top
namespace Graupel.Tamper
open Graupel.Tamper.Top
theorem outer_le (mo : Moment) : Outer mo := fun _ F T N C A _ _ _ => by
  have real := (forge_le F T N C mo A).trans (real_le F T N C mo A)
  have swap : (prf F true).chance (fun _ => (toPrf F T N C mo).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N C mo).run A ()) + advantage (prf F) ((toPrf F T N C mo).run A ()) :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false F T N C mo A
  have hash := hashes F T N C mo A
  have coins := coins_le F T N C mo A
  have last := checked_le F T N C mo A
  unfold outer
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Tamper
