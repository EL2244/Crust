import Rime.BoundSessions.Proof.KeyGeneration.ShellCalmUp
import Rime.BoundSessions.Proof.KeyGeneration.ShellOneLeft
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit named)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.Pl
export Rime.Keygen.Shell.Pl (honest_ld)
end Rime.BoundSessions.Keygen.Shell.Pl
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' : Kept T} {t : Right T} {m : ℕ} {i : Party G} {q : Past G} {p : Description G} {e : Party G → FirstEntry}
  {a : Option (BoundSessions.Run G)} {new : List (BoundSessions.Run G × Reply G × Message G × Dig)}
def after (t : Right T) (m : ℕ) (i : Party G) (a : Option (BoundSessions.Run G)) (run : Option (Run G)) (b : Box' T) : Right T :=
  ({ t.1 with insts := t.1.insts.set m (i, a), run := run }, b)
theorem right_step {x y o b'} (hp : t.1.params = some p) (hm : t.1.insts[m]? = some (i, some x))
    (h : run g C' ld (Keygen.step C' ld p i m t.1 x y).run t.2 = (o, b')) :
    Hop.eval g (right C' ld r (.step m y) t) = ((run g C' ld (o.elim (Keygen.spill i m x y).run fun z => pure (some z.1)) b').1,
      after t m i (o.bind (·.2.1)) ((o.map (·.2.2)).getD t.1.run) (run g C' ld (o.elim (Keygen.spill i m x y).run fun z => pure (some z.1)) b').2) := by
  rw [eval_right]; simp only [Keygen.serve, hp, hm, run_map, run_bind, h, after]
theorem corr_off (f : Fit T C' ld w) (hC : Corr g C' ld r S t) (ex : Ext S S') (v : Moved S S' m i q a new) (qi : q.i = i)
    (c : ¬ ((t.1.run.filter fun R => R.ms i = m).isSome ∨ t.1.mine = some m)) (past : m ∉ t.2.past) {k : ℕ → Option Dig}
    (kem : ∀ n, n ≠ m → k n = t.2.kem n) (kem' : ∀ x ∈ a, ∃ σ rs V e y, x = .two σ rs V e y ∧ k m = some V) :
    Corr g C' ld r S' (after t m i (a.map (blank (fun _ => True) fun _ => [])) t.1.run { t.2 with kem := k }) := by
  refine corr_move hC ex v rfl rfl ?_ (fun _ _ _ _ _ => rfl) kem kem' past (List.Subset.refl _) (fun R x y => ⟨R, x, y, rfl⟩) (fun R x => ?_)
    (fun n => ?_) hC.toss
  · cases a with
    | none => rfl
    | some x => obtain ⟨σ, rs, V, e, y, rfl, -⟩ := kem' x rfl; rfl
  · obtain ⟨pid, V, y, s⟩ := hC.run R x
    have ne (j) (hj : Honest j) : R.ms j ≠ m := fun z => by
      have := s.seat j hj; rw [z, v.old] at this
      cases (congrArg Prod.fst (Option.some.inj this)).symm.trans qi
      exact c (.inl (by rw [Option.mem_def.1 x]; simp [z]))
    exact ⟨pid, V, y, star_frame (u' := { t.1 with insts := t.1.insts.set m (i, a.map (blank (fun _ => True) fun _ => [])) })
      (b' := { t.2 with kem := k }) s (honest_ld f) ex (fun j hj => ⟨v.other (ne j hj), v.alive' (ne j hj), kem _ (ne j hj)⟩) rfl rfl R.named
      (by rw [v.state]; exact s.named) f.honest⟩
  · obtain ⟨x, y⟩ := hC.plain n
    refine ⟨⟨x.1, x.2, x.3, x.4, x.5, x.6, x.7, x.8, x.9, x.10, x.11, x.12, x.13, x.14⟩, fun n z => ?_⟩
    have : n ≠ m := fun u => c (.inr (u ▸ z))
    rw [v.nth this, v.alive' this]; exact y n z
theorem corr_on (hC : Corr g C' ld r S t) (ex : Ext S S') {σ rs z y} (hp : S.1.1.description = some p)
    (v : Moved S S' m i q (some (.two σ rs (view₁ (reads g i) p e) e y)) [(z, .one e, .two y, 0)]) (s : q.steps = []) (qi : q.i = i)
    {R} (hR : t.1.run = some R) (mi : R.ms i = m) (he : R.e₁ = e) (past : m ∉ t.2.past) :
    Corr g C' ld r S' (after t m i (some (.two 0 0 (view₁ (reads g i) p e) e y)) (some { R with two := update R.two i (some y.1) })
      { t.2 with kem := update t.2.kem m (some (view₁ (reads g i) p e)) }) := by
  subst he
  obtain ⟨pid, V, x, st⟩ := hC.run R hR
  have hV : V = view₁ (reads g i) p R.e₁ := by
    have k := hC.pid; rw [x, if_neg (by intro n; simpa [n] using v.old), hp] at k; cases k
    have := st.view; rw [eval_view] at this; exact (Option.some.inj this).symm
  subst hV
  have onr : OnRun (after t m i (some (.two 0 0 (view₁ (reads g i) p R.e₁) R.e₁ y)) (some { R with two := update R.two i (some y.1) })
      { t.2 with kem := update t.2.kem m (some (view₁ (reads g i) p R.e₁)) }).1 = OnRun t.1 := by
    funext n; simp [OnRun, after, hR]
  refine corr_move hC ex v rfl rfl rfl (fun _ _ _ _ _ => by rw [onr, hR]; rfl) (fun n k => update_of_ne k ..)
    (fun _ k => by cases k; exact ⟨_, _, _, _, _, rfl, update_self ..⟩) past (List.Subset.refl _)
    (fun R' a b => by cases hR.symm.trans a; exact ⟨_, rfl, b, rfl⟩) (fun R' a => ?_) nofun fun n => by cases hR.symm.trans (hC.toss n).2
  cases a
  exact ⟨pid, _, x, star_move st ex v s qi mi rfl rfl rfl (by rw [v.state])⟩
theorem corr_watch (hC : Corr g C' ld r S t) (ex : Ext S S') {σ rs V z y c}
    (v : Moved S S' m i q (some (.two σ rs V e y)) [(z, .one e, .two y, 0)]) (s : q.steps = []) (hR : t.1.run = none)
    (mine : t.1.mine = some m) (l : ¬ ∀ j, Honest j → (j, e j) ∈ t.1.firsts) (past : m ∉ t.2.past) :
    Corr g C' ld r S' (after t m i (some (.two 0 0 V e y)) none { t.2 with
      kem := update t.2.kem m (some V), watched := ((parties G).map fun j => (e j).nonce).reverse ++ t.2.watched, toss := c }) := by
  obtain ⟨x, -⟩ := hC.plain hR
  refine corr_move hC ex v rfl rfl rfl (fun _ _ _ _ _ => by simp [OnRun, after, hR]) (fun n k => update_of_ne k ..)
    (fun _ k => by cases k; exact ⟨_, _, _, _, _, rfl, update_self ..⟩) past (List.subset_append_right ..)
    (fun R' a => by cases hR.symm.trans a) nofun (fun _ => ⟨⟨x.1, x.2, x.3, x.4, x.5, x.6, x.7, x.8, x.9, x.10, x.11, x.12, x.13, x.14⟩,
      fun n k => ?_⟩) fun n => by cases mine.symm.trans n
  cases mine.symm.trans k
  rw [v.nth', s]
  refine ⟨nofun, fun _ _ _ k => ?_⟩
  cases k
  obtain ⟨j, a, b⟩ : ∃ j, Honest j ∧ (j, e j) ∉ t.1.firsts := by simpa using l
  exact ⟨j, a, b, List.mem_append_left _ (List.mem_reverse.2 (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))⟩
end Rime.BoundSessions.Keygen.Shell.One
