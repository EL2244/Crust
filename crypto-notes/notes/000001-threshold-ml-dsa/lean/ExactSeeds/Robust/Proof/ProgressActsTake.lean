import ExactSeeds.Robust.Proof.ProgressActsRules
/-! Progress: the act of taking a reply, on one table. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open Setup.Taking
variable {Y : Scene} {m m' : Y.X.Mem} {st st' : Y.X.St} {tl tl' : Y.G.tallies.State} {u v : Y.G.Sight} {e : Y.G.Msg}
  {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ} {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
  {o : List (List Name)}
variable {list : Option (Y.G.H → Y.G.Shown)} {a : Y.G.Answer Y.ρ × Real Y.X}
/-- The act of taking a reply, for the parties over the oracle. -/
abbrev taking (m : Y.X.Mem) (j : Y.G.H) (n : ℕ) (u : Y.G.Sight) (e : Y.G.Msg) (root : Option Y.G.Dg) (x : Y.X.St × Y.G.tallies.State) :=
  takes (fun z => call (R := Hash.Ans) z) (fun y => pure (Y.H y)) Y.X.pk (side Y) m j n u e root x
theorem takes_audit (au : u.au = true) (t : Y.X.Takes u e y) (c : Y.T (.chain (u.round + 1) u.g e) = some y)
    (rt : (Y.X.next u e y).Reveals Y.X.t → root ≠ none) {x} (h : Path Y.T (taking m j n u e root x) a) :
    Path Y.T (speaks Y.X.pk (side Y) m j n (Y.X.next u e y) .done (root.getD y.1) x) a := by
  obtain ⟨l, k⟩ : ∃ l, u.task = .audit l := by
    obtain ⟨l, k⟩ := au_iff.1 au
    unfold Sight.key at k
    split at k <;> cases k
    exact ⟨_, ‹_›⟩
  have ech : Y.X.ch u e = fun _ => ([], 0) := by simp only [ch, Sight.key, k, Sum.elim_inr]
  unfold taking takes at h
  dsimp only at h
  rw [show Sight.keep (image Y.X.a.2 Y.X.s) u e = e from t.2.1] at h
  obtain ⟨y', hy, h⟩ := path_bind.1 h
  obtain rfl : y' = y := Option.some.inj ((path_call.1 hy).symm.trans c)
  rw [if_neg t.2.2] at h
  simp only [k, ← ech] at h
  exact (congrArg (Path Y.T · _) (if_neg fun q => rt q.1 q.2)).mp h
theorem takes_run (key : u.key = .inl r) (t : Y.X.Takes u e y) (c : Y.T (.chain (u.round + 1) u.g e) = some y)
    (rt : (Y.X.next u e y).Reveals Y.X.t → root ≠ none) {last st₁}
    (f : (u.replies Y.X.t e (Y.X.ch u e)).foldlM (fun s z => (side Y).rules (.reply j n z) s.2) (.done, st, tl) = pure (last, st₁, tl))
    (h : Path Y.T (taking m j n u e root (st, tl)) a) :
    let v := Y.X.next u e y
    let m₁ : Y.X.Mem := { m with ended := update m.ended j (((List.range r.attempts.length).filter fun a =>
      u.Ends Y.X.t ∧ r.Refuses (v.hints Y.X.t) u.view (u.said Y.X.t e) a).map
        (fun a => (⟨r, u.view ++ [u.said Y.X.t e], a⟩, v.g, v.seen a)) ++ m.ended j) }
    Path Y.T (if v.step Y.X.t = .stop then pure (.stopped, m₁.put false j n none, st₁, tl) else
      speaks Y.X.pk (side Y) m₁ j n v last (root.getD y.1) (st₁, tl)) a := by
  obtain ⟨l, k⟩ : ∃ l, u.task = .run r l := by
    unfold Sight.key at key
    split at key <;> cases key
    exact ⟨_, ‹_›⟩
  have ech : Y.X.ch u e = chalOf Y.H Y.X.pk r (u.view ++ [u.said Y.X.t e]).head? := by simp only [ch, key, Sum.elim_inl]
  unfold taking takes at h
  dsimp only at h
  rw [show Sight.keep (image Y.X.a.2 Y.X.s) u e = e from t.2.1] at h
  obtain ⟨y', hy, h⟩ := path_bind.1 h
  obtain rfl : y' = y := Option.some.inj ((path_call.1 hy).symm.trans c)
  rw [if_neg t.2.2] at h
  simp only [k, challenges_eq _ (H := Y.H) (fun _ => rfl), pure_bind, ← ech] at h
  replace h := (congrArg (Path Y.T · _) (if_neg fun q => rt q.1 q.2)).mp h
  rw [f, pure_bind] at h
  exact h
/-- A reply on a held view: the test of the list if the round was a reveal, and then the act of taking. -/
theorem reply_path (h : Holding n u list j (ownOf m st tl o j))
    (p : Path Y.T (real Y.X Y.μ (.inr (.reply j u.au n e root list)) (m, st, tl)) a) :
    ∃ tl₁, (∀ g, tl₁.seat g j = none ↔ tl.seat g j = none) ∧ (¬ u.Reveals Y.X.t → tl₁ = tl) ∧
      Path Y.T (if u.Reveals Y.X.t ∧ u.au = true then pure (.plain .done, m.put true j n none, st, tl₁) else taking m j n u e root (st, tl₁)) a := by
  simp only [real, front, show (m.tasks u.au j)[n]? = some (some u) from h.task] at p
  by_cases q : u.Reveals Y.X.t
  · obtain ⟨E, rfl, s, wt, k⟩ := h.pass q
    obtain ⟨⟨ok, st₁, tl₁⟩, hp, p'⟩ := path_bind.1 ((congrArg (Path Y.T · _) (if_pos q)).mp p)
    clear p
    obtain ⟨rfl, b, c⟩ := test_path wt hp
    refine ⟨tl₁, b, fun n => (n q).elim, ?_⟩
    have p := (congrArg (Path Y.T · _) (if_neg (not_not.2 (c.2 k)))).mp p'
    simpa only [q, true_and] using p
  · refine ⟨tl, fun _ => Iff.rfl, fun _ => rfl, ?_⟩
    rw [if_neg fun k => q k.1]
    exact (congrArg (Path Y.T · _) (if_neg q)).mp p
theorem put_length {au x} (au') : ((m.put au j n x).tasks au' j).length = (m.tasks au' j).length := by
  rw [congrFun tasks_put au']
  by_cases q : au' = au
  · subst q; simp
  · simp [q]
theorem closes_path {au} (h : Path Y.T (closes (side Y) m j au n (st, tl)) (z, m', st', tl')) :
    Still (ownOf m st tl o j) (ownOf m' st' tl' o j) := by
  obtain ⟨x, hx, e⟩ := path_map.1 h
  cases e
  split_ifs at hx
  · cases path_pure.1 hx
    exact ⟨put_length, rfl, rfl, fun _ => Iff.rfl, rfl, rfl⟩
  obtain ⟨p, hp, e⟩ := path_map.1 hx
  obtain ⟨p', hp', rfl⟩ := path_map.1 hp
  cases e
  suffices k : _ ∧ _ from ⟨put_length, rfl, rfl, fun _ => Iff.rfl, k.1, k.2⟩
  simp only [memory, host] at hp'
  split at hp'
  · split_ifs at hp' <;> cases path_pure.1 hp'
    · simp [Local.closeRun, Local.close]
    · exact ⟨rfl, rfl⟩
  · cases path_pure.1 hp'
    exact ⟨rfl, rfl⟩
theorem note_reply (L : Trace Y.X) (au) : (L.note (.reply j au n e root list) z).opened = L.opened := by
  cases au
  · cases z <;> rfl
  · cases z
    case plain x => cases x <;> rfl
    all_goals rfl
end ExactSeeds.Robust.Proof.Progress
