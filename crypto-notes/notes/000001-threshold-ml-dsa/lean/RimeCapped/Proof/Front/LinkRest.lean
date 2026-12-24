import RimeCapped.Proof.Front.LinkOpen
/-! # Commit and the small moves, in the middle game and at the front -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β : Type} {t : St ρ} {f : Front.State D} {c : Core.State ρ}
variable (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) (L : Tied t f c) (T : Table D)
include L

theorem hash_sim (y : Bytes) : Sim a.2 x (Mid.answer D i a x (.hash y) (t, T)) (Front.answer D i a (.hash y)) (world T f c) Moved :=
  fun F Φ hF => by
  simp only [Mid.answer, Front.answer, mean_map']
  rw [Mirrors.hash]; exact mean_mono _ fun r _ => hF _ _ _ ⟨rfl, f, c, rfl, L⟩
theorem ask_sim (z : Cell ρ) : Sim a.2 x (Mid.answer D i a x (.ask z) (t, T)) (Front.answer D i a (.ask z)) (world T f c) Moved :=
  fun F Φ hF => by
  simp only [Mid.answer, Front.answer, mean_map']
  rw [Mirrors.look]; exact mean_mono _ fun r _ => hF _ _ _ ⟨rfl, f, c, rfl, L⟩
theorem deal_sim (rest : Vec 6 Fq) :
    Sim a.2 x (Mid.answer D i a x (.deal rest) (t, T)) (Front.answer D i a (.deal rest)) (world T f c) Moved := fun F Φ hF => by
  simp only [Mid.answer, Front.answer, mean_pure', after_bind, after_modify, after_pure]
  rw [after_core]
  simp only [Core.answer, mean_lawWith_pure, world, L.key', L.key]
  rcases e : t.key with _ | v
  · refine hF _ _ _ ⟨rfl, { f with key := some (image a.2 (whole x) + rest) }, { c with key := some (image a.2 (whole x) + rest) }, rfl, ?_⟩
    exact { L with key := rfl, key' := rfl, keyed := fun _ => rfl }
  · refine hF _ _ _ ⟨rfl, f, c, ?_, L⟩
    simp [world, L.key, e]
theorem name_sim (g : Dig) : Sim a.2 x (Mid.answer D i a x (.name g) (t, T)) (Front.answer D i a (.name g)) (world T f c) Moved :=
  fun F Φ hF => by
  simp only [Mid.answer, Front.answer, mean_pure', after_modify, world, L.key, L.gid]
  split_ifs with q
  · exact hF _ _ _ ⟨rfl, { f with gid := g }, c, by simp [world, L.key], { L with gid := rfl, keyed := fun _ => q.1, named := fun _ => rfl }⟩
  · exact hF _ _ _ ⟨rfl, f, c, by simp [world, L.key, L.gid], L⟩
theorem expire_sim (hn : 1 ≤ ρ.ns) (h : ℕ) :
    Sim a.2 x (Mid.answer D i a x (.expire h) (t, T)) (Front.answer D i a (.expire h)) (world T f c) Moved := fun F Φ hF => by
  simp only [Mid.answer, Front.answer, mean_map', after_discard]
  refine take_sim hn L T h 0 _ _ (fun k sh g _ _ _ _ F Φ hF => ?_) (fun _ _ _ => rfl) _ _ fun v b s m => hF _ _ _ ⟨rfl, m.2⟩
  rw [mean_pure', after_fail]; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)

omit L in
theorem after_samples {n : ℕ} (p : Fin n → PMF α) (s : World D) (Φ : (Fin n → α) → World D → ℝ≥0∞) :
    after a.2 x (each n fun j => Front.draw D (p j)) s Φ = mean (each n p) fun v => Φ v s := by
  induction n with
  | zero => simp only [each_zero, after_pure, mean_pure']
  | succ n ih => simp only [each_succ, after_bind, after_draw, ih, after_pure, mean_bind', mean_pure']
theorem Tied.recs_put (u : Rec ρ) (h k : ℕ) (hk : t.handles[h]? = some k) :
    Match t.books c.attempts (update t.log t.count u k) (f.sessions.getD h none) := by
  rw [update_of_ne (L.below k (List.mem_of_getElem? hk)).ne]; exact L.recs h k hk
omit L in
theorem getD_snoc {l : List (Option α)} {o : Option α} {h : ℕ} : (l ++ [o]).getD h none = if h = l.length then o else l.getD h none := by
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy h l.length with q | q | q
  · simp [List.getElem?_append_left q, q.ne]
  · simp [q]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none q.le, if_neg q.ne']
theorem commit_sim : Sim a.2 x (Mid.answer D i a x .commit (t, T)) (Front.answer D i a .commit) (world T f c) Moved := fun F Φ hF => by
  simp only [Mid.answer, Front.answer, after_obind, after_oget, after_need, after_lift, after_samples, after_fresh, after_test, after_omodify,
    after_opure, Option.elim_some]
  rw [show (world T f c).1.gid = t.gid from L.gid]
  rcases hg : t.gid with _ | g
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false, mean_pure', Option.elim_none]; exact hF _ _ _ ⟨rfl, f, c, rfl, L⟩
  have lost : F (none, { t.put t.count (.gone false false) with count := t.count + 1 }, T) ≤ Φ none (world T f c) :=
    hF _ _ _ ⟨rfl, f, c, rfl, { L with below := fun k m => (L.below k m).trans (Nat.lt_succ_self _), recs := L.recs_put _ }⟩
  simp only [Option.isSome_some, if_true, commit, mean_map', mean_bind', mean_pure', Option.elim_some]
  refine mean_mono _ fun v _ => ?_
  rcases every v with _ | y
  · simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false, mean_const, Option.elim_none]; exact lost
  refine mean_mono _ fun out _ => mean_mono _ fun out' _ => ?_
  simp only [Option.isSome_some, true_and]
  split_ifs with q
  swap; · rw [mean_const]; exact lost
  refine mean_mono _ fun r _ => hF _ _ _ ⟨rfl, { f with sessions := f.sessions ++
    [some ⟨1, r.1, r.2.1, r.2.2, 0, 0, 0, 0, none, none, 0, fun _ => none, fun _ => none, fun _ => false⟩] }, c, by simp [world, L.gid, hg], { L with
      named := fun _ => by simp [St.put, hg], nodup := ?_, below := ?_, length := by simp [L.length], recs := fun h k hk => ?_,
      room := fun h sh m => ?_, apart := fun h h' ne s m s' m' l l' => ?_ }⟩
  · exact L.nodup.append (List.nodup_singleton _) fun k m m' => (L.below k m).ne (List.mem_singleton.1 m')
  · intro k m
    rcases List.mem_append.1 m with m | m
    · exact (L.below k m).trans (Nat.lt_succ_self _)
    · rw [List.mem_singleton.1 m]; exact Nat.lt_succ_self _
  · simp only [getD_snoc, L.length]
    rcases lt_trichotomy h t.handles.length with l | l | l
    · rw [if_neg l.ne]; exact L.recs_put _ h k ((List.getElem?_append_left l).symm.trans hk)
    · subst l
      obtain rfl : t.count = k := by simpa using hk
      simp [St.put, Match]
    · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
  · simp only [getD_snoc] at m
    split_ifs at m
    · cases m; exact fun l => absurd l (by simp)
    · exact L.room h sh m
  · simp only [getD_snoc] at m m'
    split_ifs at m m'
    · cases m; exact absurd l (by simp)
    · cases m; exact absurd l (by simp)
    · cases m'; exact absurd l' (by simp)
    · exact L.apart h h' ne s m s' m' l l'
end RimeCapped.Mid
