import SeedEngine.Specified.Proof.DealerWorld
/-! The answers of both worlds to each call, in closed form. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Deals
open Finset Classical Common
open Function hiding eval
open SeedEngine.Keyed (fetch)
open Setup Setup.Setting Setup.Proof Dealing Promise
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {P : Setup.Setting} (D : Dealing P)

/-- A table of all keys by name. -/
abbrev Names (P : Setup.Setting) := Tab fun _ : P.Dg => Dealt P → P.K
/-- The real world on uniform names and keys. -/
abbrev near := under (drawn (unif (Lot P)) (Hash.law D)) (asking D)
/-- The ideal world. -/
abbrev far := under (ro fun _ : P.Dg => unif (Dealt P → P.K)) (touching D)

/-- The state after a run has been opened. -/
def waited (m : P.Id) (i : P.H) (τ : P.Terms) (s : St P) : St P :=
  if s.2 m = .unused ∧ i ∉ P.corrupt ∧ i ∈ P.holders τ then (s.1, update s.2 m (.waiting i τ)) else s
/-- All honest holders wait for the deal. -/
def Ready (τ : P.Terms) (runs : P.H → P.Id) (s : St P) : Prop := ∀ j ∈ P.holders τ \ P.corrupt, s.2 (runs j) = .waiting j τ
/-- The state after a deal. -/
def after (τ : P.Terms) (runs : P.H → P.Id) (a : Lot P) (s : St P) : St P := (s.1 + 1, fun m =>
  if h : ∃ j ∈ P.holders τ \ P.corrupt, runs j = m then .sent ⟨h.choose, τ, a.1⟩ a.2 else s.2 m)
/-- What a deal shows. -/
def shownOf (τ : P.Terms) (a : Lot P) : Option (P.Dg × (Dealt P → Option P.K)) :=
  some (a.1, fun y => if Shown τ y then some (a.2 y) else none)
/-- The party has taken keys under the name. -/
def Taken (s : St P) (h : P.Head) : Prop := ∃ m' h' keys', s.2 m' = .stored h' keys' ∧ h'.party = h.party ∧ h'.name = h.name
/-- The runs of a list of parties join a name. -/
def joins (runs : P.H → P.Id) (n : P.Dg) (l : List P.H) (f : P.Func) : P.Func := l.foldl (fun f j => next (.inr (.join (runs j) n)) f) f
/-- The values that the simulator names. -/
def values (n : P.Dg) (k : Dealt P → P.K) : (P.S → P.K) × P.Streams :=
  (fun U => k (.inr U), fun j l y => D.F (k (.inl s(j, l))) ((n, s(j, l)), y))

variable {s : St P} {T : Tab (Hash.Ans D)} {f : P.Func} {N : Names P}

section Posts
variable {Q : Type} {R : Q → Type} (make : ℕ → P.Terms → Prog Q R (Lot P)) (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z))
theorem posts_deal {τ runs} (h : Ready τ runs s) :
    posts D make hash (.deal τ runs) s = (fun a => (shownOf τ a, after τ runs a s)) <$> make s.1 τ := if_pos h
theorem posts_idle {τ runs} (h : ¬ Ready τ runs s) : posts D make hash (.deal τ runs) s = pure (none, s) := if_neg h
theorem posts_take {m h k} (e : s.2 m = .sent h k) (n : ¬ Taken s h) :
    posts D make hash (.take m) s = pure (True, s.1, update s.2 m (.stored h k)) := by
  simp only [posts, e]; exact congrArg _ (if_neg n)
theorem posts_refuse {m} (e : ∀ h k, s.2 m = .sent h k → Taken s h) : posts D make hash (.take m) s = pure (False, s) := by
  simp only [posts]
  split
  · rename_i c; exact congrArg _ (if_pos (e _ _ c))
  · rfl
end Posts

theorem near_wait (m i τ) : near D (.inl (.wait m i τ)) (s, T) = .pure ((), waited m i τ s, T) := PMF.pure_map ..
theorem near_deal {τ runs} (h : Ready τ runs s) :
    near D (.inl (.deal τ runs)) (s, T) = (unif (Lot P)).map fun a => (shownOf τ a, after τ runs a s, T) := by
  simp only [under, desk, posts_deal D _ _ h, lawWith_map, lawWith, drawn, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]; rfl
theorem near_idle {τ runs} (h : ¬ Ready τ runs s) : near D (.inl (.deal τ runs)) (s, T) = .pure (none, s, T) := by
  simp only [under, desk, posts_idle D _ _ h]; exact PMF.pure_map ..
theorem near_take {m h k} (e : s.2 m = .sent h k) (n : ¬ Taken s h) :
    near D (.inl (.take m)) (s, T) = .pure (True, (s.1, update s.2 m (.stored h k)), T) := by
  simp only [under, desk, posts_take D _ _ e n]; exact PMF.pure_map ..
theorem near_refuse {m} (e : ∀ h k, s.2 m = .sent h k → Taken s h) : near D (.inl (.take m)) (s, T) = .pure (False, s, T) := by
  simp only [under, desk, posts_refuse D _ _ e]; exact PMF.pure_map ..
theorem near_hash (z) : near D (.inl (.hash z)) (s, T) = (ro (Hash.law D) z T).map fun r => (r.1, s, r.2) := by
  simp only [under, desk, posts, lawWith_map, lawWith, drawn, PMF.map_bind, PMF.pure_map]; rfl
theorem near_look (c) : near D (.inr c) (s, T) = .pure (shows D s.2 c, s, T) := PMF.pure_map ..

theorem far_wait (m i τ) : far D (.inl (.wait m i τ)) (((s, T), f), N) =
    .pure ((), ((waited m i τ s, T), next (.inl (.start m i τ)) f), N) := PMF.pure_map ..
theorem serve_joins (runs : P.H → P.Id) (n : P.Dg) (l : List P.H) (f : P.Func) :
    ((l.forM fun j => call (R := fun _ => Unit) (Adv.join (runs j) n)).via fun a => (.ask (.inr a) .ret : P.Uses Unit)).serve step f =
      pure ((), joins runs n l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih => exact ih _
theorem far_deal {τ runs} (h : Ready τ runs s) : far D (.inl (.deal τ runs)) (((s, T), f), N) =
    (unif (Lot P)).bind fun a => (ro (fun _ => unif (Dealt P → P.K)) a.1 N).map fun r =>
      (shownOf τ a, ((after τ runs a s, T), joins runs a.1 (P.holders τ \ P.corrupt).toList f), r.2) := by
  simp only [under, touching, world, fronting, front, Post.opens, dealtSimulator, posts_deal D _ _ h, serve_map, serve_sample, Functor.map_map,
    bind_map_left, pure_bind, via_bind, via_sample, serve_seq, reports, shownOf, serve_joins, via_pure, serve_pure, _root_.map_bind, map_pure,
    LawfulMonad.bind_assoc, lawWith_sample_seq, PMF.map_bind, shownName, Option.map_some, Option.elim, lawWith, PMF.pure_map]
  exact congr (congrArg _ (by congr 1; exact Subsingleton.elim _ _)) rfl
theorem far_idle {τ runs} (h : ¬ Ready τ runs s) : far D (.inl (.deal τ runs)) (((s, T), f), N) = .pure (none, ((s, T), f), N) := by
  simp only [under, touching, world, fronting, front, Post.opens, dealtSimulator, posts_idle D _ _ h]; exact PMF.pure_map ..
theorem far_take {m h k} (e : s.2 m = .sent h k) (n : ¬ Taken s h) : far D (.inl (.take m)) (((s, T), f), N) =
    .pure (True, (((s.1, update s.2 m (.stored h k)), T), next (.inr (.store m (values D h.name k).1 (values D h.name k).2)) f), N) := by
  simp only [under, touching, world, fronting, front, Post.opens, dealtSimulator, posts_take D _ _ e n, serve_pure, pure_bind, reports,
    update_self, if_true]
  exact PMF.pure_map ..
theorem far_refuse {m} (e : ∀ h k, s.2 m = .sent h k → Taken s h) :
    far D (.inl (.take m)) (((s, T), f), N) = .pure (False, ((s, T), f), N) := by
  simp only [under, touching, world, fronting, front, Post.opens, dealtSimulator, posts_refuse D _ _ e, serve_pure, pure_bind, reports]
  cases c : s.2 m <;> simp only [if_false] <;> exact PMF.pure_map ..
theorem far_hash (z) : far D (.inl (.hash z)) (((s, T), f), N) = (ro (Hash.law D) z T).map fun r => (r.1, ((s, r.2), f), N) := by
  simp only [under, touching, world, fronting, front, Post.opens, dealtSimulator, posts, serve_map, serve_call, fetch]
  cases e : T z with
  | some v => rw [ro_some _ e, PMF.pure_map]; exact PMF.pure_map ..
  | none =>
    rw [ro_none _ e, PMF.map_comp]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
theorem far_none {c a} (e : (step (.inl (.look c)) f) = pure a) : far D (.inr c) (((s, T), f), N) = .pure (a.1, ((s, T), a.2), N) := by
  simp only [under, touching, world, fronting, front, Prog.serve, e]; exact PMF.pure_map ..
theorem far_some {c z t} {g : Draw.Ans P z → Look.Ans c} (e : step (.inl (.look c)) f = .ask z fun v => pure (g v, f))
    (h : N (nameOf z) = some t) : far D (.inr c) (((s, T), f), N) = .pure (g (value D z t), ((s, T), f), N) := by
  simp only [under, touching, world, fronting, front, Prog.serve, e]
  exact (congrArg (PMF.map _) ((congrArg (PMF.bind · _) (ro_some _ h)).trans (PMF.pure_bind ..))).trans (PMF.pure_map ..)

end SeedEngine.Specified.Proof.Deals
