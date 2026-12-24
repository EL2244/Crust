import Graupel.Flat.Proof.Outer.Real
open Common.Hop
/-! # Flat Graupel: the keys of honest pairs are those of the PRF game -/
noncomputable section
namespace Graupel.Flat.Outside
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Out (settle fixed_side avg_mix avg_serve)
open scoped ENNReal
variable {Z σ : Type} {V : Z → Type} {E : Evaluator}

def seat (p : Secrets) (y : Output × State E) : Output × State E := (y.1, { y.2 with secrets := p })
/-- A step neither reads nor changes the stored keys, but through its acts. -/
theorem step_keys (X : Acts V E) (k : Party → Key) (p : Secrets) (run batch r x) :
    step X ⟨{ p with keys := k }, run, batch⟩ r x = seat { p with keys := k } <$> step X ⟨p, run, batch⟩ r x := by
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Prog Z V α} {g g' : α → Prog Z V (Output × State E)}
      (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) := (congrArg _ (funext h)).trans (then_map ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Prog Z V α} {g g' : α → Output × State E}
      (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q := (congrArg (· <$> q) (funext h)).trans (map_twice ..).symm
  have cond {f : Output × State E → Output × State E} {c : Prop} {_ : Decidable c} {a b a' b' : Prog Z V (Output × State E)}
      (h : a' = f <$> a) (h' : b' = f <$> b) : ite c a' b' = f <$> ite c a b := by split_ifs <;> assumption
  have e₁ : X.tell { p with keys := k } = X.tell p := rfl
  have e₂ : X.close { p with keys := k } = X.close p := rfl
  unfold step
  dsimp only
  rw [e₁, e₂]
  split
  all_goals repeat' first | refine cond ?_ ?_ | refine bind fun _ => ?_ | exact map fun _ => rfl | split | rfl
theorem own_keys (k : Party → Key) (p : Secrets) : Acts.own (E := E) { p with keys := k } = .own p := rfl
theorem moved_keys (k : Party → Key) (p : Secrets) (run batch r x) :
    moved (E := E) ⟨{ p with keys := k }, run, batch⟩ r x = seat { p with keys := k } <$> moved ⟨p, run, batch⟩ r x := by
  show (input p x).elim _ _ = _ <$> (input p x).elim _ _
  cases input p x; exacts [rfl, step_keys (.own p) ..]
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The dealer draws the keys of all pairs last. -/
theorem deal_eq : ∃ (X : Type) (pre : Prog Oracle Oracle.Ans X) (table : X → Table) (κ : X → Keys) (own : X → Party → Secrets),
    (∀ x i, (own x i).id = i) ∧ deal F T N = pre >>= fun x => (fun K : Party × Party → Key => (table x, fun i =>
      ⟨{ own x i with keys := fun j => K (min i j, max i j) }, fun _ => .idle, fun _ => none⟩, κ x)) <$> sample (unif _) :=
  ⟨_, keyGen (fun z => call (Sum.inl (Sum.inr z))) F.name >>= fun κ => (κ, ·) <$> sample (zeroShares T), fun x => x.1.2,
    fun x => x.1.1, fun x i => ⟨i, T, N, x.1.2, F.hash (.sharing x.1.2.toPublished T N), ringElement x.1.1.ok + x.2 i, 0⟩,
    fun _ _ => rfl, by simp only [then_assoc, map_then]; rfl⟩

/-- The answers of the reduction to the PRF. -/
def route (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (p : Secrets) :
    (x : Call E) → Prog Z V x.Ans
  | .oracle z => ora z
  | .hash x => pure (F.hash x)
  | .prf j x => keyed F C hidden p j x
/-- The run in which hidden answers the keys of honest pairs. -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Player F T N) :
    Prog Z V Bool :=
  run F T N C ora (fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) ()
    (fun f g => verdict F T N ora f (conf F T N g)) A
theorem routed_via {Z' : Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C ora hidden A).via r = routed F T N C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, run_via, verdict_via, Hop.via_map]
  congr 1; funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Player F T N) : (toPrf F T N C).run A () =
    aside Oracle.dist (routed F T N C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  refine (playing_run ..).trans ?_
  unfold routed
  congr 2
theorem prf_true (D : Prog PrfCall PrfCall.Ans Bool) : (prf F true).chance (fun _ => D) =
    (avg (unif (Party × Party → Key)) fun K => fixed (fun c : PrfCall => F.prf (K c.1) c.2) D true).toReal := by
  rw [prf, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun K => congrArg (fun p : PMF Bool => p true) ?_)))
  induction D with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask c k ih => exact ih _
/-- The states agree but for stored keys, and the calls of honest parties get the same answers. -/
def Alike (K : Party × Party → Key) (s t : Scene F T N Unit) : Prop :=
  s.1.1 = t.1.1 ∧ s.2.1 = t.2.1 ∧ (∀ i ∈ C, s.1.1.Corrupt i) ∧ ∀ i ∉ C, ∃ (p : Secrets) (k : Party → Key) (run batch : _),
    t.1.2 i = (⟨p, run, batch⟩ : State E) ∧ s.1.2 i = (⟨{ p with keys := k }, run, batch⟩ : State E) ∧
    ∀ x, primitives F k x = route F C call (fun c => pure (F.prf (K c.1) c.2)) p x
theorem alike_step (K : Party × Party → Key) (g) (x : Move (scheme F T N)) (s t) (G G' : _ → ℝ≥0∞) (h : Alike F T N C K s t)
    (le : ∀ r s' t', Alike F T N C K s' t' → G (r, s') ≤ G' (r, t')) : avg (fixed g (host F T N call (direct F) x s)) G ≤
      avg (fixed g (host F T N call (fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G' := by
  have same {r} : avg (.pure (r, s)) G ≤ avg (.pure (r, t)) G' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact same
  · obtain ⟨log, keys, bad, states⟩ := id h
    rw [host_step, host_step, ← log]
    by_cases a : Allowed F T N s.1.1 i n x
    swap; rw [if_neg a, if_neg a]; exact same
    obtain ⟨p, k, run, batch, et, es, ans⟩ := states i fun m => a.1 (bad i m)
    have own : moved ⟨p, run, batch⟩ n x = seat p <$> moved ⟨p, run, batch⟩ n x := moved_keys p.keys p run batch n x
    rw [if_pos a, if_pos a, es, et]
    erw [own, moved_keys k p run batch n x, serve_kept (r := primitives F k) fun _ => rfl,
      serve_kept (r := route F C call _ p) fun _ => rfl, funext ans]
    simp only [Hop.via_map, map_twice]
    erw [fixed_map, fixed_map, avg_map, avg_map]
    simp only [seat]
    refine avg_le_avg fun y _ => le _ _ _ ⟨by simp only [after, log], keys,
      fun j m => List.mem_cons_of_mem _ (bad j m), fun j m => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨p, k, _, _, update_self .., update_self .., ans⟩
    · obtain ⟨p, k, run, batch, et, es, ans⟩ := states j m
      exact ⟨p, k, run, batch, (update_of_ne e ..).trans et, (update_of_ne e ..).trans es, ans⟩
  · exact same
  · exact x.elim
theorem real_le (A : Player F T N) :
    (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrf F T N C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, κ, own, id, deal⟩ := deal_eq F T N
  simp only [real, routed, run, play, opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have last (a) (s t : Scene F T N Unit) (h : Alike F T N C K s t) :
      fixed g (verdict F T N call a (conf F T N s)) true ≤ fixed g (verdict F T N call a (conf F T N t)) true := by
    simp only [verdict, goalOf, conf, h.1, h.2.1, le_refl]
  have key {p p'} (e : p = p') (s t) (h : Alike F T N C K s t) := (val_le_rel (Alike F T N C K)
    last (alike_step F T N C K g) p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨rfl, rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
end Graupel.Flat.Outside
