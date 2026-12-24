import Rime.BoundSessions.Proof.KeyGeneration.ShellOneRun
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {m : ℕ}
  {b : Box' T} {σ rs V : Dig} {u : Up T} {e : Party G → FirstEntry}
def msOf (u : Up T) (i : Party G) (m : ℕ) (e : Party G → FirstEntry) (j : Party G) : ℕ := if j = i then m else u.firsts.idxOf (j, e j)
def runOf (u : Up T) (ms : Party G → ℕ) (e : Party G → FirstEntry) : Run G :=
  ⟨ms, e, fun j => match u.insts[ms j]? with | some (_, some (.two _ _ _ _ x)) => some x.1 | _ => none,
    none, fun _ => none, fun _ _ => [], none, false, none, fun _ => none, false⟩
def coinsOf (g : (z : Ora T ⊕ Cell G) → Below T z) (i : Party G) (rf : Party G → Dig) (j : Party G) : Key :=
  ((parties G).map fun j => if Honest j ∧ j ≠ i then (at' g (.dealDraw (rf j) .coin) : Key) else 0).getD j 0
theorem coinsOf_eq {rf : Party G → Dig} {j} (a : Honest j) (n : j ≠ i) : coinsOf g i rf j = at' g (.dealDraw (rf j) .coin) := by
  simp only [coinsOf, parties, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (List.length_finRange ▸ j.2 : j.1 < (List.finRange G.n).length),
    List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some, Option.getD_some, if_pos (And.intro a n)]
theorem found_star (o : Open b) (h : On.Has g b m σ rs) (k : b.toss = none) (n : b.mine = some m) (l : ∀ j, Honest j → (j, e j) ∈ u.firsts)
    (c : ∀ j, Honest j → j ≠ i → ∃ a, u.insts[msOf u i m e j]? = some (j, some a) ∧
      match a with | .one .. => True | .two _ _ _ e' _ => e' = e | _ => False)
    (s : b.star = none ∧ b.mine = some (msOf u i m e G.W.h) ∧
      ∀ a, Honest a → msOf u i m e a ∉ b.past ∧ (b.made (msOf u i m e a)).map (·.1) = some a)
    {sf rf : Party G → Dig} (hs : ∀ j, Honest j → j ≠ i → On.Has g b (msOf u i m e j) (sf j) (rf j) ∧ msOf u i m e j ≠ m) :
    run g C' ld (Keygen.found i m u V e).run b = (some (at' g (.dealDraw rs .coin), some (runOf u (msOf u i m e) e)),
      { b with star := msOf u i m e, toss := some (at' g (.dealDraw rs .coin), V, coinsOf g i rf, fun j => (e j).coin) }) := by
  refine wr_run ?_
  have o' : Open { b with star := msOf u i m e } := o
  have x : wr g C' ld ((parties G).mapM fun j => if Honest j ∧ j ≠ i then text j (msOf u i m e j) (H (.dealDraw 0 .coin)) else pure 0)
      { b with star := msOf u i m e } = some (_, _) := wr_mapM (v := fun j => if Honest j ∧ j ≠ i then (at' g (.dealDraw (rf j) .coin) : Key) else 0)
    fun j _ => by
      split_ifs with y
      · exact text_coin o' (hs j y.1 y.2).1 (fun z => (hs j y.1 y.2).2 (Option.some.inj (z.symm.trans n))) 0
      · rfl
  simp only [Keygen.found, if_pos l]
  exact (wr_then (wr_keep c b)).trans ((wr_then (op_star o s)).trans ((wr_then x).trans (wr_then (op_toss o' h k n ..))))
theorem found_watch (o : Open b) (h : On.Has g b m σ rs) (k : b.toss = none) (n : b.mine = some m) (l : ¬ ∀ j, Honest j → (j, e j) ∈ u.firsts) :
    run g C' ld (Keygen.found i m u V e).run b = (some (at' g (.dealDraw rs .coin), none),
      { b with watched := ((parties G).map fun j => (e j).nonce).reverse ++ b.watched, toss := some (at' g (.dealDraw rs .coin), V, 0, 0) }) := by
  refine wr_run ?_
  simp only [Keygen.found, if_neg l]
  exact (wr_then (op_watch o (fun j => (e j).nonce) (parties G))).trans
    (wr_then (op_toss (b := { b with watched := ((parties G).map fun j => (e j).nonce).reverse ++ b.watched }) o h k n ..))
theorem run_else {α : Type} {p q : W T α} {a b'} (h : run g C' ld p.run b = (some a, b')) : run g C' ld (p <|> q).run b = (some a, b') := by
  refine (run_bind g C' ld p.run _ b).trans ?_
  rw [h]; rfl
theorem run_step {p : Description G} {x : FirstEntry} (c : ∀ R ∈ u.run.filter fun R => R.ms i = m, R.e₁ = e) {y b'}
    (h : run g C' ld (replyOne p i m u x e).run b = (y, b'))
    (k : y.isSome ∨ ¬ ((u.run.filter fun R => R.ms i = m).isSome ∨ u.mine = some m)) :
    run g C' ld (Keygen.step C' ld p i m u (.one 0 0 x) (.one e)).run b =
      (y.map fun y => (.two (y.1, y.2.1), some (.two 0 0 y.2.2.1 e (y.1, y.2.1)), y.2.2.2), b') := by
  have go : run g C' ld (do
      keep (∀ R ∈ u.run.filter fun R => R.ms i = m, R.e₁ = e); let x ← replyOne p i m u x e
      pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2) : W T (Message G × Option (BoundSessions.Run G) × Option (Run G))).run b =
      (y.map fun y => (.two (y.1, y.2.1), some (.two 0 0 y.2.2.1 e (y.1, y.2.1)), y.2.2.2), b') := by
    rw [run_then g C' ld (run_keep g C' ld c b)]
    cases y
    · exact run_stop g C' ld h
    · exact run_then g C' ld h
  simp only [Keygen.step]
  split_ifs with z
  · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (k.resolve_right (not_not.2 z))
    exact run_else go
  · exact go
theorem run_wrong {p : Description G} {x : FirstEntry} {y : Reply G} (n : ∀ e, y ≠ .one e)
    (k : ¬ ((u.run.filter fun R => R.ms i = m).isSome ∨ u.mine = some m)) :
    run g C' ld (Keygen.step C' ld p i m u (.one 0 0 x) y).run b = (none, b) := by
  have : (u.run.filter fun R => R.ms i = m) = none := Option.not_isSome_iff_eq_none.1 (not_or.1 k).1
  unfold Keygen.step; dsimp only; rw [if_neg k, this]
  cases y <;> first | exact (n _ rfl).elim | rfl
end Rime.BoundSessions.Keygen.Shell.One
