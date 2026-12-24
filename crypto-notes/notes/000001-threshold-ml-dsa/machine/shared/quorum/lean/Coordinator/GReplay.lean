import Coordinator.GReplayA
/-! If no message differs from its replay, the tests pass. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}
variable {Y : Place → Rerun} {r : Nat} {s : List Bytes} {rk : List (Place × Bytes)}
attribute [local irreducible] Par.send Spec.fetch Par.test Par.Form Mixed.text E2E.Hon.com E2E.Hon.prv

/-- The replay on the seeds s and the run keys rk after r replies. -/
noncomputable def rerun (o : Ops) (x : Mixed) (i : Place) (s : List Bytes) (rk : List (Place × Bytes)) (r : Nat) : Rerun :=
  ⟨i, s, rk, if r = 0 then zeroOm else omOf (s.zipIdx.map fun c => o.ro (.key c.1 (.dither (x.rs o 2).rid (x.C.salt 0) i c.2))),
    tab r fun u => ⟨kept o x (u + 2), { (x.got o (u + 2) i).1.x.prv with ok := okAt x.c.R u i }⟩⟩
theorem true_text (g : Ctx o x) (hr : r < 17) {P : SP} (k : Sat o x (r + 2) i P (x.text o (r + 2) i)) :
    (rerun o x i P.seeds P.rk r).text o x.c (x.ledger o n) = bareT o x r i := by
  obtain ⟨-, k1, k2, -, k3, k4⟩ := k.more (by omega)
  have z : rerun o x i P.seeds P.rk r = ⟨i, P.seeds, P.rk, P.ω, P.t.tr i⟩ := by
    rw [k1, k2, rerun]
    simp only [Nat.add_eq_right, Nat.add_sub_cancel]
  have s : x.c.R.send (view (alone x.c.R i).C P.ω i ⟨fun _ => true, Spec.fetch o x.c.R i (x.rs o 2).rid P.pk P.rk, P.share⟩) P.share i (P.t.tr i) =
      x.c.R.send (view (alone x.c.R i).C P.ω i ⟨fun _ => true, Spec.fetch o x.c.R i (x.rs o 2).rid (fun _ => zeros 64) P.rk, .nil⟩) .nil i (P.t.tr i) :=
    SR.send_early g.ok g.par.2.1 (fun l u v nl us => by
      have y := fun J => SR.view_alone (R := x.c.R) (i := i) P.ω J l u v us
      have w := lr_fetch (o := o) x.c.R i (x.rs o 2).rid P.pk (fun _ => zeros 64) P.rk nl u v
      exact ⟨(y _).1.trans (w.1.trans (y ⟨_, _, .nil⟩).1.symm), (y _).2.trans (w.2.trans (y ⟨_, _, .nil⟩).2.symm)⟩) (by rfl) _ _ _
  rw [bareT, k3, k4, z, s]
  unfold Rerun.text Rerun.view
  dsimp only [Mixed.ledger]
theorem rerun_next (g : Ctx o x) (a : i ∈ x.c.R.places) (hr : r < 15) (rd : Read o x (r + 2)) (e : x.Test o (r + 2)) :
    (rerun o x i s rk r).step o x.c (x.ledger o n) ((x.run o (r + 2)).2.2.2 i) (kept o x (r + 2)).aux (okAt x.c.R r i) = some (rerun o x i s rk (r + 1)) := by
  have tl : (rerun o x i s rk r).tr.length = r := SF.ltab ..
  have he : Hears x.c.R (r + 2) i := (g.hears _ i).2 ((g.speaks _ i).2 (by rw [if_neg (by omega)]; exact a))
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := run_parts g (by omega) he
  have fm := run_form g (by omega) rd he (kept o x (r + 2)).aux (okAt x.c.R r i)
  have bd := g.bound (n := r + 2) (by omega) he.1 n
  have e : x.c.R.test ((rerun o x i s rk r).tr.map (·.com)) (kept o x (r + 2)) := by
    unfold Mixed.Test at e
    dsimp only at e
    rw [if_neg (by omega), if_neg (by omega), (g.keeps (n := r + 2) (by omega)).2.2.1, show min (r + 2 - 2) 17 = r by omega] at e
    rw [rerun, tab, List.map_map]
    exact e.1
  unfold Rerun.step
  rw [tl, show (rerun o x i s rk r).i = i from rfl, if_neg (by omega),
    g.reply (by omega) (pl := runPlan x.c.R i r x.c.R.places.length) (decide_eq_false fun z => z.2.2 g.par.2.2.1),
    read_wire (small_run g.ok ..) (run_fits g (by omega) rd he), Option.bind_some]
  unfold rerun at e ⊢
  dsimp only at e ⊢
  rw [E2E.Hon.tab_succ, if_neg (Nat.succ_ne_zero r)]
  generalize kept o x (r + 2) = v at *
  generalize x.got o (r + 2) i = y at *
  obtain ⟨_, _, w, _⟩ := v
  obtain ⟨⟨⟨⟨_, _, _, _⟩, _⟩, _⟩, _⟩ := y
  dsimp only at p1 p2 p3 p4 p5
  subst p1 p2 p3
  rcases (show r = 0 ∨ r = 1 ∨ 1 < r by omega) with rfl | rfl | z
  · obtain rfl := p4 (by decide)
    exact if_neg (not_not_intro ⟨bd, fm, e⟩)
  · obtain rfl := p4 (by decide)
    exact if_neg (not_not_intro ⟨bd, fm, e⟩)
  · rw [if_neg (show ¬ r = 1 by omega)] at bd ⊢
    rw [if_neg (show ¬ r = 0 by omega)]
    rcases p5 z with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact if_neg (not_not_intro ⟨bd, fm, e⟩)
theorem replay_eq (g : Ctx o x) (a : i ∈ x.c.R.places) (hn : n ≤ 17) (rd : ∀ m, m + 2 ≤ n → Read o x (m + 2)) (e : ∀ m, 2 ≤ m → m < n → x.Test o m) :
    ∀ r, r + 2 ≤ n → x.replay o n ⟨i, s, rk, zeroOm, []⟩ r = some (rerun o x i s rk r)
  | 0, _ => rfl
  | r + 1, l => by
    rw [Mixed.replay, replay_eq g a hn rd e r (by omega), Option.bind_some, (g.keeps (n := n) (by omega)).2.2.1, PE.Snd.tab_getD _ _ (by omega)]
    exact rerun_next g a (by omega) (rd r (by omega)) (e _ (by omega) (by omega))
/-- An honest place meets its replay. -/
theorem meets (g : Ctx o x) (a : i ∈ x.c.R.places) (hn : n ≤ 17) (rd : ∀ m, m + 2 ≤ n → Read o x (m + 2)) (e : ∀ m, 2 ≤ m → m < n → x.Test o m)
    (k : ∀ m, m + 2 ≤ n → ∃ P, Sat o x (m + 2) i P (x.text o (m + 2) i) ∧ s = P.seeds ∧ rk = P.rk) : ¬ x.Off o n i ⟨i, s, rk, zeroOm, []⟩ := by
  intro ⟨m, Z, t, l, u, v, w⟩
  obtain ⟨P, p, rfl, rfl⟩ := k m l
  cases (replay_eq g a hn rd e m l).symm.trans u
  exact w (sealed_same g a (by omega) (rd m l) ⟨rfl, SF.ltab ..⟩ (true_text g (by omega) p) v)
/-- The coordinator follows the run. -/
def Along (o : Ops) (x : Mixed) (Y : Place → Rerun) (r : Nat) : Prop := (x.rs o (r + 2)).cs = (play o x Y r).cs ∧
  (x.rs o (r + 2)).h = strips (play o x Y r).h ∧ ∀ i ∈ x.c.R.places, (play o x Y r).tr i = (rerun o x i [] [] r).tr
theorem Along.next (g : Ctx o x) (h : Told x Y) (f : ¬ E2E.Hon.FewP x.c.R (om o x Y).1) (hr : r < 16) (rd : Read o x (r + 2)) (c : Along o x Y r)
    (m : ∀ i ∈ x.c.R.places, (twin o x i Y r).text o x.c (x.ledger o n) = bareT o x r i) : x.Test o (r + 2) ∧ Along o x Y (r + 1) := by
  obtain ⟨-, -, k1, k2⟩ := g.keeps (n := r + 2) (by omega)
  obtain ⟨-, -, k3, k4⟩ := g.keeps (n := r + 3) (by omega)
  rw [show min (r + 2 - 2) 17 = r by omega] at k1 k2
  rw [show min (r + 3 - 2) 17 = r + 1 by omega, E2E.Hon.tab_succ] at k3 k4
  rw [← k1, c.1] at k3
  have eh : (x.rs o (r + 3)).h = strips (play o x Y (r + 1)).h := by
    rw [k4, ← k2, c.2.1, show (play o x Y (r + 1)).h = (play o x Y r).h ++ [E2E.Hon.msg _ _ _ _ _ r] from rfl, strips, strips, List.map_append]
    refine congrArg (_ ++ [·]) (funext fun i => ?_)
    by_cases a : i ∈ x.c.R.places
    · rw [(twin_text g h a (by omega) rd).2 (m i a)]
      exact congrArg (fun z => Hon.strip (z i)) (fb_get _ _ _ _ _ (Nat.lt_succ_self r))
    · rw [rd.mute i fun s => a (speaks_places s)]
      dsimp only [E2E.Hon.msg]
      rw [if_neg fun s : E2E.Hon.Sends _ _ _ => a s.1]; rfl
  have he : ∀ i ∈ x.c.R.places, Hears x.c.R (r + 2) i := fun i a => (g.hears _ i).2 ((g.speaks _ i).2 (by rw [if_neg (by omega)]; exact a))
  have rp : ∀ i ∈ x.c.R.places, (play o x Y (r + 1)).cs = (play o x Y r).cs ++ [kept o x (r + 2)] ∧ (play o x Y (r + 1)).tr i = (play o x Y r).tr i ++
      [⟨kept o x (r + 2), { (x.got o (r + 2) i).1.x.prv with ok := okAt x.c.R r i }⟩] := fun i a => by
    obtain ⟨-, -, -, -, -, -, -, p1, p2⟩ := run_parts g (by omega) (he i a)
    rw [p2, p1, c.1, eh, com_strips, prv_strips]
    exact ⟨rfl, rfl⟩
  obtain ⟨i, a⟩ : ∃ i, i ∈ x.c.R.S := List.exists_mem_of_length_pos (by have := g.ok.S_len; omega)
  have ec := k3.trans (rp i (List.mem_append_left _ a)).1.symm
  obtain ⟨t1, t2⟩ := play_tests g f (r := r) (by omega)
  rw [← c.1, ← ec] at t1
  refine ⟨?_, ec, eh, fun i a => by rw [(rp i a).2, c.2.2 i a]; exact (E2E.Hon.tab_succ ..).symm⟩
  unfold Mixed.Test
  dsimp only
  rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨t1, fun z => ?_⟩
  obtain rfl : r = 1 := by omega
  rw [c.1, eh, opened_strips]
  exact t2
theorem differs (g : Ctx o x) (h : Told x Y) (f : ¬ E2E.Hon.FewP x.c.R (om o x Y).1) (hn : 2 ≤ n ∧ n ≤ 17) (rd : ∀ m, m + 2 ≤ n → Read o x (m + 2))
    (e : ∀ m, 2 ≤ m → m < n → x.Test o m) : (∃ i ∈ x.c.R.places, x.Off o n i (Y i)) ∨
    x.Test o n ∧ ∀ i ∈ x.c.R.places, ∀ m, m + 2 ≤ n → ∃ Z, x.replay o n (Y i) m = some Z ∧ Z.text o x.c (x.ledger o n) = bareT o x m i := by
  refine Classical.or_iff_not_imp_left.2 fun no => ?_
  have me : ∀ i ∈ x.c.R.places, Y i = ⟨i, (Y i).seeds, (Y i).rk, zeroOm, []⟩ := fun i a => h.elim fun _ h => by rw [(h i a).2.1]
  have re : ∀ m, m + 2 ≤ n → Along o x Y m → ∀ i ∈ x.c.R.places, x.replay o n (Y i) m = some (twin o x i Y m) := fun m l c i a => by
    rw [twin, c.2.2 i a, me i a]; exact replay_eq g a hn.2 rd e m l
  have same : ∀ m, m + 2 ≤ n → Along o x Y m → ∀ i ∈ x.c.R.places, (twin o x i Y m).text o x.c (x.ledger o n) = bareT o x m i := fun m l c i a =>
    Classical.byContradiction fun d => by
      obtain ⟨t, u⟩ := sealed_iff (Z := twin o x i Y m) g a (by omega) (rd m l) ⟨show (Y i).i = i from congrArg Rerun.i (me i a), E2E.Hon.tr_len ..⟩
        (twin_text g h a (by omega) (rd m l)).1 d
      exact no ⟨i, a, m, _, t, l, re m l c i a, u⟩
  have all : ∀ m, m + 2 ≤ n → Along o x Y m := fun m => by
    induction m with
    | zero =>
      obtain ⟨-, -, k1, k2⟩ := g.keeps (n := 2) (by omega)
      exact fun _ => ⟨k1, k2, fun _ _ => rfl⟩
    | succ m ih => exact fun l => ((ih (by omega)).next g h f (by omega) (rd m (by omega)) (same m (by omega) (ih (by omega)))).2
  refine ⟨?_, fun i a m l => ⟨_, re m l (all m l) i a, same m l (all m l) i a⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ((all m (Nat.le_refl _)).next g h f (by omega) (rd m (Nat.le_refl _)) (same m (Nat.le_refl _) (all m (Nat.le_refl _)))).1
end Threshold.Moulin.Out.G
