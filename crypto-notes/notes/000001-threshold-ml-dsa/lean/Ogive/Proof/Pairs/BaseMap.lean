import Ogive.Proof.Pairs.BaseRun
/-! # Steps do not read what a list adds -/
noncomputable section
namespace Ogive
open Classical Function Common
variable {f : Form} {Γ : Setting} {X Y Y' Y'' α : Type} (j : Y → Y') (k : Keeper f Γ X Y)
/-- A list under a map on what it adds. -/
abbrev Listed.map (l : Listed Y) : Listed Y' := ⟨l.pid, l.mu, l.places, j l.more⟩
namespace Keeper
@[simp] theorem map_seen : (k.map j).seen = k.seen := rfl
@[simp] theorem map_pools : (k.map j).pools = k.pools := rfl
@[simp] theorem map_blocks : (k.map j).blocks = k.blocks := rfl
@[simp] theorem map_free : (k.map j).free = k.free := rfl
@[simp] theorem map_lists (d : Hash) : (k.map j).lists d = (k.lists d).map (Listed.map j) := rfl
theorem map_empty : (empty : Keeper f Γ X Y).map j = empty := rfl
theorem map_map (j' : Y' → Y'') : (k.map j).map j' = k.map (j' ∘ j) := by
  simp only [map, Option.map_map]; rfl
theorem map_congr {j' : Y → Y'} (h : ∀ d l, k.lists d = some l → j l.more = j' l.more) : k.map j = k.map j' := by
  simp only [map]; congr 1; funext d
  cases e : k.lists d with
  | none => rfl
  | some l => simp only [Option.map_some, h d l e]
theorem map_keep (pid P) : (k.keep pid P).map j = (k.map j).keep pid P := by
  by_cases h : pid ∈ k.seen
  · rw [keep, if_pos h, keep, if_pos (show pid ∈ (k.map j).seen from h)]
  · rw [keep, if_neg h, keep, if_neg (show pid ∉ (k.map j).seen from h)]; simp only [map]
theorem map_drop (pid) : (k.drop pid).map j = (k.map j).drop pid := by
  simp only [drop, map]; congr 1; funext d
  cases k.lists d with
  | none => rfl
  | some l => simp only [Option.filter_some, Option.map_some]; split_ifs <;> rfl
theorem map_setPool (pid P) : (k.setPool pid P).map j = (k.map j).setPool pid P := by simp only [setPool, map]
theorem map_setBlock (x b) : (k.setBlock x b).map j = (k.map j).setBlock x b := by simp only [setBlock, map]
theorem map_release (l) : (k.release l).map j = (k.map j).release l := by simp only [release, map]
theorem map_setList (d l) : (k.setList d l).map j = (k.map j).setList d (l.map (Listed.map j)) := by
  simp only [setList, map, mk.injEq, true_and]; funext e
  by_cases h : e = d
  · subst h; simp only [update_self]
  · simp only [update_of_ne h]
theorem map_shut (d) : (k.setList d none).map j = (k.map j).setList d none := map_setList j k d none
theorem map_listed (r d mu l y) : (k.listed r d mu l y).map j = (k.map j).listed r d mu l (j y) := by
  have := map_setList j k d (some ⟨r.pid, mu, l, y⟩)
  simp only [listed, map, setList, mk.injEq, true_and] at this ⊢; exact this
end Keeper
/-- The map on the keeper in a result. -/
abbrev onKeeper (r : α × Keeper f Γ X Y) : α × Keeper f Γ X Y' := (r.1, r.2.map j)
theorem orElse_map {M : Type → Type 1} [Monad M] [LawfulMonad M] {σ σ' : Type} (m : σ → σ') (s : σ) (x : OptionT M (α × σ)) :
    orElse (m s) ((fun r => (r.1, m r.2)) <$> x) = (fun r => (r.1, m r.2)) <$> orElse s x := by
  simp only [orElse, OptionT.run_map, Functor.map_map]
  congr 1; funext o; cases o <;> rfl
theorem need_some {M : Type → Type 1} [Monad M] [LawfulMonad M] {β : Type} (x : α) (y : α → OptionT M β) : need (some x) >>= y = y x :=
  pure_bind (m := OptionT M) x y
variable (A : Mat) (i : Γ.Party) (pid : Hash) (a K : ℕ)
theorem commit_map : commit A i (k.map j) pid a K = onKeeper j <$> commit A i k pid a K := by
  simp only [commit, Keeper.map_pools]
  cases (k.pools pid).filter _ with
  | none => rfl
  | some P =>
    simp only [Option.elim_some, _root_.map_bind]
    refine bind_congr fun _ => bind_congr fun x => ?_
    cases padsOf K x.2 with
    | none => simp only [Option.elim_none, LawfulApplicative.map_pure, onKeeper, Keeper.map_setPool]
    | some pad =>
      simp only [Option.elim_some, _root_.map_bind, LawfulApplicative.map_pure]
      refine bind_congr fun v => ?_
      cases v <;> simp only [Option.elim_none, Option.elim_some, onKeeper, Keeper.map_setPool, Keeper.map_setBlock, Keeper.map_drop]
theorem open_map (cm sum) : «open» i (k.map j) pid a K cm sum = onKeeper j <$> «open» i k pid a K cm sum := by
  rw [«open», «open», ← orElse_map (Keeper.map j)]
  simp only [_root_.map_bind, LawfulApplicative.map_pure, Keeper.map_setBlock, Keeper.map_pools, Keeper.map_blocks]
theorem takeBlock_map (sd) : takeBlock (k.map j) pid a K sd = onKeeper j <$> takeBlock k pid a K sd := by
  rw [takeBlock, takeBlock, ← orElse_map (Keeper.map j)]
  simp only [_root_.map_bind, Keeper.map_pools, Keeper.map_blocks, Keeper.map_setBlock]
  congr 2; funext P
  split
  · simp only [_root_.map_bind, LawfulApplicative.map_pure, Keeper.map_setBlock, Keeper.map_release]
  · rfl
theorem list_map (pk r ready) (start : Hash → Y) :
    list pk (k.map j) r ready (fun d => j (start d)) = (fun x => (x.1, x.2.1, x.2.2.map j)) <$> list pk k r ready start := by
  simp only [list, _root_.map_bind, LawfulApplicative.map_pure, Keeper.map_pools, Keeper.map_free, Keeper.map_lists, Option.map_eq_none_iff]
  refine bind_congr fun P => bind_congr fun _ => bind_congr fun l => bind_congr fun _ => bind_congr fun mu => bind_congr fun d => bind_congr fun _ => ?_
  exact congrArg (fun k => pure (d, P, k)) (Keeper.map_listed j k r d mu l (start d)).symm
theorem pick_map (t d₁) (l : Listed Y) (coin : Fin f.groups → Key) (n) : pick (Γ := Γ) A t d₁ (l.map j) coin n = pick A t d₁ l coin n := rfl
theorem picks_map (t d₁) (l : Listed Y) (coin : Fin f.groups → Key) (start n) : picks (Γ := Γ) A t d₁ (l.map j) coin start n = picks A t d₁ l coin start n := rfl
/-- Picks read μ and the attempts alone. -/
theorem picks_congr (t d₁) {l : Listed Y} {l' : Listed Y'} (mu : l.mu = l'.mu) (places : l.places = l'.places) (coin : Fin f.groups → Key) (start n) :
    picks (Γ := Γ) A t d₁ l coin start n = picks A t d₁ l' coin start n := by
  unfold picks pick; rw [mu, places]
end Ogive

namespace Ogive.Pairs.Sym
open Classical Function Common
variable {slots : Bool} {Γ : Setting} {α : Type} (A : Mat) (i : Γ.Party) (pid : Hash) (k : Keeper slots Γ) (a K : ℕ)
section
variable (j : After slots Γ → Pairs.After)
theorem commitA_real : Pairs.commit pid A i (k.map j) a K = onKeeper j <$> commitA A i pid k a K := by
  simp only [Pairs.commit, commitA, commit_map, _root_.map_bind, _root_.bind_map_left]
  refine bind_congr fun ⟨r, k'⟩ => ?_
  rcases r with _ | r
  · rfl
  rcases e : k'.pools pid with _ | P <;> simp only [Keeper.map_pools, e]
  · rfl
  simp only [_root_.map_bind, LawfulApplicative.map_pure, onKeeper]
theorem openA_real (cm sum x) :
    Pairs.open pid i (k.map j) a K cm sum x = onKeeper j <$> linked pid k a x (Ogive.open i k pid a K cm sum) := by
  simp only [Pairs.open, linked, Keeper.map_pools, open_map]
  cases (k.pools pid).filter _ with
  | none => simp only [Option.elim_none, LawfulApplicative.map_pure, onKeeper, Keeper.map_setBlock]
  | some P =>
    simp only [Option.elim_some, Functor.map_map]
    congr 1; funext r; split_ifs <;> simp only [onKeeper, Keeper.map_setPool]
end
section
variable (j : After slots Γ → After slots Γ)
theorem commitA_map : commitA A i pid (k.map j) a K = onKeeper j <$> commitA A i pid k a K := by
  simp only [commitA, commit_map, _root_.map_bind, _root_.bind_map_left]
  refine bind_congr fun ⟨r, k'⟩ => ?_
  rcases r with _ | r
  · rfl
  rcases e : k'.pools pid with _ | P <;> simp only [Keeper.map_pools, e]
  · rfl
  simp only [_root_.map_bind, LawfulApplicative.map_pure, onKeeper]
theorem linked_map {M : Type → Type 1} [Monad M] [LawfulMonad M] (x) (step : M (Option α × Keeper slots Γ)) :
    linked pid (k.map j) a x (onKeeper j <$> step) = onKeeper j <$> linked pid k a x step := by
  simp only [linked, Keeper.map_pools]
  cases (k.pools pid).filter _ with
  | none => simp only [Option.elim_none, LawfulApplicative.map_pure, onKeeper, Keeper.map_setBlock]
  | some P =>
    simp only [Option.elim_some, Functor.map_map]
    congr 1; funext r; split_ifs <;> simp only [onKeeper, Keeper.map_setPool]
theorem callA_map (rest d₁ n value) (h : ∀ l, k.lists d₁ = some l → (j l.more).chain.bind (·.kept n) = l.more.chain.bind (·.kept n)) :
    callA A rest (k.map j) d₁ n value = onKeeper j <$> callA A rest k d₁ n value := by
  rw [callA, callA, ← orElse_map (Keeper.map j), Keeper.map_shut, Keeper.map_lists]
  rcases e : k.lists d₁ with _ | l
  · rfl
  refine congrArg _ ?_
  simp only [Option.map_some, need_some, Keeper.map_pools, h l e, _root_.map_bind, LawfulApplicative.map_pure, Keeper.map_release, Keeper.map_shut]
end
theorem run_bind {β : Type} (p : Pairs.Code slots Γ α) (f : α → Pairs.Code slots Γ β) : run (p >>= f) = run p >>= fun a => run (f a) :=
  funext fun t => Law.serve_bind p f t
theorem run_map {β : Type} (f : α → β) (p : Pairs.Code slots Γ α) : run (f <$> p) = f <$> run p := funext fun t => Law.serve_bind p _ t
theorem run_pure (x : α) : run (pure x : Pairs.Code slots Γ α) = pure x := rfl
/-- A step that linked wraps may be real code run on names. -/
theorem linked_run (x) (step : Pairs.Code slots Γ (Option α × Keeper slots Γ)) : linked pid k a x (run step) = run (linked pid k a x step) := by
  simp only [linked]
  cases (k.pools pid).filter _ with
  | none => rfl
  | some P => exact (run_map _ step).symm
/-- With no names, a list reads as it stands. -/
theorem After.read_plain (v : Vals slots Γ) {y : After slots Γ} (node : y.node = none) (sym : ∀ n, y.sym n = none) (gone : ∀ n, y.gone n = none) :
    y.read v = ⟨y.w, y.chain⟩ := by
  simp only [After.read, node, sym, gone, Option.elim_none]
  cases y.chain with
  | none => rfl
  | some c => simp
/-- Call at a party of A, where s gives the piece of A to its group and the list has no names. -/
theorem callA_real (v : Vals slots Γ) (rest) (s : Fin 2 → Pair) (d₁ n value) (hs : ∀ l P, k.lists d₁ = some l → k.pools l.pid = some P → s (groupOf P.p) = rest)
    (h : ∀ l, k.lists d₁ = some l → l.more.read v = ⟨l.more.w, l.more.chain⟩) :
    Pairs.call A s (k.map (After.read v)) d₁ n value = onKeeper (After.read v) <$> callA A rest k d₁ n value := by
  rw [Pairs.call, callA, ← orElse_map (Keeper.map (After.read v)), Keeper.map_shut, Keeper.map_lists]
  rcases e : k.lists d₁ with _ | l
  · rfl
  refine congrArg _ ?_
  simp only [Option.map_some, need_some, Keeper.map_pools]
  rcases e' : k.pools l.pid with _ | P
  · rfl
  simp only [need_some, h l e, _root_.map_bind, LawfulApplicative.map_pure, Keeper.map_release, Keeper.map_shut, tested, hs l P e e']
end Ogive.Pairs.Sym
