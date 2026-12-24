import Graupel.Proof.Top.OutReal
open Common.Hop
/-! # Graupel: the keys of honest pairs are those of the PRF game -/
noncomputable section
namespace Graupel.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (play val)
open Common (Nothing)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open scoped ENNReal
variable {Z σ : Type} {V : Z → Type} {E : Evaluator}

def seat (p : Secrets) (y : Output × State E) : Output × State E := (y.1, { y.2 with secrets := p })
/-- A step neither reads nor changes the stored keys. -/
theorem step_keys (k : Party → Key) (p : Secrets) (run batch r x) :
    step (E := E) ⟨{ p with keys := k }, run, batch⟩ r x = seat { p with keys := k } <$> step ⟨p, run, batch⟩ r x := by
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Code E (Output × State E)}
      (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) := (congrArg _ (funext h)).trans (then_map ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Output × State E}
      (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q := (congrArg (· <$> q) (funext h)).trans (map_twice ..).symm
  have cond {f : Output × State E → Output × State E} {c : Prop} {_ : Decidable c} {a b a' b' : Code E (Output × State E)}
      (h : a' = f <$> a) (h' : b' = f <$> b) : ite c a' b' = f <$> ite c a b := by split_ifs <;> assumption
  have e₀ : coins (E := E) { p with keys := k } = coins p := rfl
  have e₁ : commitW (E := E) { p with keys := k } = commitW p := by
    unfold commitW
    rw [e₀, show pad (E := E) { p with keys := k } = pad p from rfl, show phaseShare { p with keys := k } = phaseShare p from rfl]
  have e₂ : gated (E := E) { p with keys := k } = gated p := rfl
  have e₃ : shareValue (E := E) { p with keys := k } = shareValue p := rfl
  have e₄ : shareResponse (E := E) { p with keys := k } = shareResponse p := rfl
  unfold step
  dsimp only
  rw [e₀, e₁, e₂, e₃, e₄]
  split
  all_goals repeat' first | refine cond ?_ ?_ | refine bind fun _ => ?_ | exact map fun _ => rfl | split | rfl
/-- A step on a command or a message. -/
def moved (s : State E) (r : ℕ) (x : Command types ⊕ Input) : Code E (Output × State E) :=
  (input s.secrets x).elim (pure (.refused, s)) (step s r)
theorem moved_keys (k : Party → Key) (p : Secrets) (run batch r x) :
    moved (E := E) ⟨{ p with keys := k }, run, batch⟩ r x = seat { p with keys := k } <$> moved ⟨p, run, batch⟩ r x := by
  show (input p x).elim _ _ = _ <$> (input p x).elim _ _
  cases input p x; exacts [rfl, step_keys ..]
variable (F : Primitives E) (T N : ℕ) (mo : Moment) (C : Finset Party)
def Allowed (g : Conf F T N) (i : Party) (r : ℕ) (x : Command types ⊕ Input) : Prop :=
  ¬ g.log.Corrupt i ∧ (model F T N).allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t)
def after (g : Conf F T N) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (y : Output × State E) : Conf F T N :=
  ⟨g.log.add (.step i r x y.1 (notes y.1)), update g.state i y.2, ()⟩
theorem hosting_step (ora : (z : Oracle) → Prog Z V z.Ans) (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ))
    (i r x g u) : hosting F T N ora answer (.step i r x) (g, u) = if Allowed F T N g i r x then
      (fun y => (some (y.1.1, notes y.1.1), after F T N g i r x y.1, y.2)) <$>
        (moved (g.state i) r x).serve (answer (g.state i : State E).secrets) u
    else pure (none, g, u) := by
  by_cases h : Allowed F T N g i r x
  · refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
    simp only [moved]
    cases input (g.state i : State E).secrets x <;> rfl
  · exact (if_neg h).trans (if_neg h).symm
theorem verdict_log (ora : (z : Oracle) → Prog Z V z.Ans) (f) {g g' : Conf F T N} (h : g.log = g'.log) :
    verdict F T N mo ora f g = verdict F T N mo ora f g' := by simp only [verdict, goal, Model.forged, h]
/-- The dealer draws the keys of all pairs last. -/
theorem deal_eq : ∃ (X : Type) (pre : Prog Oracle Oracle.Ans X) (table : X → Table) (own : X → Party → Secrets),
    (∀ x i, (own x i).id = i) ∧ deal F T N = pre >>= fun x => (fun K : Party × Party → Key => (table x, fun i =>
      ⟨{ own x i with keys := fun j => K (min i j, max i j) }, fun _ => .idle, fun _ => none⟩)) <$> sample (unif _) :=
  ⟨_, keyGen >>= fun κ => (κ, ·) <$> sample (unif (Fin (T - 1) → RQ)), fun x => x.1.table,
    fun x i => ⟨i, T, N, x.1.table, F.hash (.sharing x.1.table.toPublished T N),
      ringElement x.1.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x.2 k, 0⟩, fun _ _ => rfl,
    by simp only [then_assoc, map_then]; rfl⟩

/-- The answers of the reduction to the PRF. -/
def route (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (p : Secrets) :
    (x : Call E) → Prog Z V x.Ans
  | .oracle z => ora z
  | .hash x => pure (F.hash x)
  | .prf j x => keyed F C hidden p j x
/-- The run in which hidden answers the keys of honest pairs. -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary F T N) :
    Prog Z V Bool :=
  run F T N C ora (fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) () (fun f g => verdict F T N mo ora f g.1) A
theorem routed_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N mo C ora hidden A).via r = routed F T N mo C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, run_via, verdict_via, Hop.via_map]
  congr 1; funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary F T N) : (toPrf F T N mo C).run A () =
    aside Oracle.dist (routed F T N mo C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  unfold Layer.run toPrf routed run play
  dsimp only
  congr 5
theorem prf_true (D : Prog PrfCall PrfCall.Ans Bool) : (prf F true).chance (fun _ => D) =
    (avg (unif (Party × Party → Key)) fun K => fixed (fun c : PrfCall => F.prf (K c.1) c.2) D true).toReal := by
  rw [prf, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun K => congrArg (fun p : PMF Bool => p true) ?_)))
  induction D with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask c k ih => exact ih _
/-- The states agree but for stored keys, and the calls of honest parties get the same answers. -/
def Keyed (K : Party × Party → Key) (s t : Conf F T N × Unit) : Prop :=
  s.1.log = t.1.log ∧ (∀ i ∈ C, s.1.log.Corrupt i) ∧ ∀ i ∉ C, ∃ (p : Secrets) (k : Party → Key) (run batch : _),
    t.1.state i = (⟨p, run, batch⟩ : State E) ∧ s.1.state i = (⟨{ p with keys := k }, run, batch⟩ : State E) ∧
    ∀ x, primitives F k x = route F C call (fun c => pure (F.prf (K c.1) c.2)) p x
theorem keyed_step (K : Party × Party → Key) (g) (x : Move (scheme F T N)) (s t) (G G' : _ → ℝ≥0∞) (h : Keyed F T N C K s t)
    (le : ∀ r s' t', Keyed F T N C K s' t' → G (r, s') ≤ G' (r, t')) : avg (fixed g (hosting F T N call (direct F) x s)) G ≤
      avg (fixed g (hosting F T N call (fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G' := by
  have same {r} : avg (.pure (r, s)) G ≤ avg (.pure (r, t)) G' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact same
  · obtain ⟨log, bad, states⟩ := id h
    obtain ⟨s, _⟩ := s; obtain ⟨t, _⟩ := t
    have ok : Allowed F T N s i n x ↔ Allowed F T N t i n x := by simp only [Allowed, show s.log = t.log from log]
    rw [hosting_step, hosting_step]
    by_cases a : Allowed F T N s i n x
    swap; rw [if_neg a, if_neg (mt ok.2 a)]; exact same
    obtain ⟨p, k, run, batch, et, es, ans⟩ := states i fun m => a.1 (bad i m)
    have own : moved ⟨p, run, batch⟩ n x = seat p <$> moved ⟨p, run, batch⟩ n x := moved_keys p.keys p run batch n x
    rw [if_pos a, if_pos (ok.1 a), show s.state i = _ from es, show t.state i = _ from et]
    erw [own, moved_keys k p run batch n x, serve_kept (r := primitives F k) fun _ => rfl, serve_kept (r := route F C call _ p) fun _ => rfl, funext ans]
    simp only [Hop.via_map, map_twice]
    erw [fixed_map, fixed_map, avg_map, avg_map]
    refine avg_le_avg fun y _ => le _ _ _ ⟨by simp only [after, seat, show s.log = t.log from log],
      fun j m => List.mem_cons_of_mem _ (bad j m), fun j m => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨p, k, _, _, update_self .., update_self .., ans⟩
    · obtain ⟨p, k, run, batch, et, es, ans⟩ := states j m
      exact ⟨p, k, run, batch, (update_of_ne e ..).trans et, (update_of_ne e ..).trans es, ans⟩
  · exact same
  · exact x.elim
theorem real_le (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N mo C A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrf F T N mo C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, own, id, deal⟩ := deal_eq F T N
  simp only [real, routed, run, play, opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t) (h : Keyed F T N C K s t) := (val_le_rel (Keyed F T N C K)
    (fun a s t h => (congrArg (fixed g · true) (verdict_log F T N mo call a h.1)).le) (keyed_step F T N C K g) p s t h).trans_eq
    (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
end Graupel.Out
