import Ogive.Proof.Three.HideLateCalls
/-! # The late vault on the box: equal answers until a stop -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Late
open Classical Finset Common Common.Hop Terms Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type} {G : (box Γ).Table} {s : (box Γ).State} {w : Written Γ} (A : Mat)

variable (G w s) in
/-- The box gives the answer of the late vault, and the written values fit again. -/
def Sim (c : Sec Γ) : Prop := (runs true G (tr c) s).1 = (eval (tbl G) (serveSec .late A c w)).1 ∧
  Shows G (eval (tbl G) (serveSec .late A c w)).2 (runs true G (tr c) s).2
theorem runs_then (l : List (Hd Γ)) (h : Hd Γ) : (runs true G (enter l >>= fun _ => fetch h) s).1 = val true G h ∧
    (runs true G (enter l >>= fun _ => fetch h) s).2.written = s.written := by
  rw [runs_bind, runs_fetch]; exact ⟨rfl, written_enter G l⟩
variable (c : s.Calm true G) (W : Shows G w s)
include c W
theorem sim_pub (z) (n : ¬ (runs true G (tr (.pub z)) s).2.Stop) : Sim G s w A (.pub z) := by
  simp only [Sim, serveSec, eval_map, tr]
  rw [runs_ask G (.ora z)]
  exact ⟨(seenPub_now (c (not_stop_of_runs n)) W z).symm, W.congr rfl⟩
theorem sim_look (z) (n : ¬ (runs true G (tr (.look z)) s).2.Stop) : Sim G s w A (.look z) := by
  have k := c (not_stop_of_runs n)
  simp only [Sim, serveSec, eval_map]
  show (runs true G (lookX z) s).1 = seen .late A (tbl G) w z ∧ Shows G w (runs true G (lookX z) s).2
  unfold lookX; split
  · rw [seen_stream]; split_ifs with m
    · rw [runs_ask]; exact ⟨(W _).symm, W.congr rfl⟩
    · exact ⟨(runs_then _ _).1.trans (val_str G _ m), W.congr (runs_then _ _).2⟩
  · rw [seen_pool]; split_ifs with m
    · rw [runs_ask]; exact ⟨(seenPub_now k W (.inr (.inr _))).symm, W.congr rfl⟩
    · exact ⟨rfl, W⟩
  · exact ⟨(runs_then _ _).1.trans (val_seal G _ _ _), W.congr (runs_then _ _).2⟩
  · rename_i h₁ h₂ _
    rw [runs_ask]
    refine ⟨(seenPub_now k W z).symm.trans ?_, W.congr rfl⟩
    unfold seen seenPub Proof.look; split
    · exact (h₁ _ _ _ _ rfl).elim
    · exact (h₂ _ _ rfl).elim
    · rfl
omit c in
theorem sim_cmt (pid a K i) : Sim G s w A (.cmt pid a K i) := by
  simp only [Sim, serveSec, eval_map, if_neg (show ¬ Mode.late = .plain from nofun)]
  exact ⟨(runs_then _ _).1.trans (val_cmt G _ _ _ _), W.congr (runs_then _ _).2⟩
omit c in
theorem sim_mask (pb S p lb) : Sim G s w A (.mask pb S p lb) := by
  simp only [Sim, serveSec, eval_map, if_neg (show ¬ Mode.late = .plain from nofun)]
  exact ⟨(runs_then _ _).1.trans (val_msk G _ _ _ _), W.congr (runs_then _ _).2⟩
omit c in
theorem sim_blind (S pid lb) : Sim G s w A (.blind S pid lb) := by
  simp only [Sim, serveSec, eval_map, if_neg (show ¬ Mode.late = .plain from nofun)]
  exact ⟨(runs_then _ _).1.trans (val_bld G _ _ _), W.congr (runs_then _ _).2⟩
omit c in
theorem runs_test (l : List (Hd Γ)) (t : Test Γ) (n : ¬ (runs true G (enter l >>= fun _ => put' (.test t)) s).2.Stop) :
    (runs true G (enter l >>= fun _ => put' (.test t)) s).1 = false ∧ Shows G w (runs true G (enter l >>= fun _ => put' (.test t)) s).2 := by
  rw [runs_bind, runs_put G (.test t)] at n ⊢
  exact ⟨decide_eq_false fun h => n (.inl (.inr (.inl h))), (W.enter l).congr rfl⟩
omit c in
theorem sim_coin (pid S p d₁ y) (n : ¬ (runs true G (tr (.coin pid S p d₁ y)) s).2.Stop) : Sim G s w A (.coin pid S p d₁ y) := by
  simp only [Sim, serveSec, eval_map, if_neg (show ¬ Mode.late = .plain from nofun)]
  exact runs_test W _ _ n
omit c in
theorem sim_guess (S p lb y) (n : ¬ (runs true G (tr (.guess S p lb y)) s).2.Stop) : Sim G s w A (.guess S p lb y) := by
  simp only [Sim, serveSec, eval_map, if_neg (show ¬ Mode.late = .plain from nofun)]
  exact runs_test W _ _ n
theorem sim_gated (i P pid a K ct) (n : ¬ (runs true G (tr (.gated i P pid a K ct)) s).2.Stop) : Sim G s w A (.gated i P pid a K ct) := by
  simp only [Sim, serveSec, eval_map, eval_low, tr, runs_bind, runs_pure] at n ⊢
  have k := c.runs (enter _) (not_stop_of_runs (not_stop_of_runs n))
  rw [seen_gated A k (W.enter _) ((mem_made_enter G _ _).2 (.inl (by simp)))]
  have e (t : (box Γ).State) := written_gets (late := true) (G := G) (s := t) (f := fun l => if l = P.p then pure 0 else fetch (.gate i (P.S l) ct))
    (y := fun l => if l = P.p then 0 else val true G (.gate i (P.S l) ct)) fun l u => by
      split_ifs
      · exact ⟨rfl, rfl⟩
      · rw [runs_fetch]; exact ⟨rfl, rfl⟩
  rw [runs_put G (.look _)]
  exact ⟨Prod.ext rfl (e _).1, W.congr ((e _).2.trans (written_enter G _))⟩
theorem sim_reveal (pid S a K) (n : ¬ (runs true G (tr (.reveal pid S a K)) s).2.Stop) : Sim G s w A (.reveal pid S a K) := by
  simp only [Sim, serveSec, eval_map, eval_writes, tr, runs_bind] at n ⊢
  have k := c.runs (enter _) (not_stop_of_runs n)
  have f (l : Fin 3) (m : l ∈ honest S) : Fit G (.cmt pid a K (S l)) ⟨.commit pid a K (S l) (eval (tbl G) (low .late A w (sdOf (S l) pid a K))),
      eval (tbl G) (Proof.cell (.cmt pid a K (S l)))⟩ := by
    rw [eval_low G A, seen_sdOf A k (W.enter _) ((mem_made_enter G _ _).2 (.inl (List.mem_flatMap.2 ⟨l, m, by simp⟩))),
      eval_cell' _ (.cmt pid a K (S l)), ← val_cmt]; rfl
  have o (l : Fin 3) : l ∈ honest S ↔ ¬ S l = Γ.u := by simp [honest]
  refine ⟨trivial, (W.enter _).opens (c.runs _) n (fun y m => ?_) fun h m => ?_⟩
  · obtain ⟨l, r⟩ := (mem_gather _ _ _).1 m
    split_ifs at r with u
    · cases r
    · simp only [eval_bind, eval_pure, List.mem_singleton] at r
      exact ⟨_, List.mem_map.2 ⟨l, (o l).2 u, rfl⟩, r ▸ f l ((o l).2 u)⟩
  · obtain ⟨l, r, rfl⟩ := List.mem_map.1 m
    refine ⟨_, (mem_gather _ _ _).2 ⟨l, ?_⟩, f l r⟩
    simp only [if_neg ((o l).1 r), eval_bind, eval_pure, List.mem_singleton]
theorem sim_opening (pid S d₁ L) (n : ¬ (runs true G (tr (.opening pid S d₁ L)) s).2.Stop) : Sim G s w A (.opening pid S d₁ L) := by
  simp only [Sim, serveSec, eval_map, eval_writes, tr, runs_bind, eval_bind] at n ⊢
  have k := c.runs (enter _) (not_stop_of_runs n)
  have e : eval (tbl G) (low .late A w (each 3 (halves pid S d₁))) = coinAt (val true G) pid S d₁ := by
    rw [eval_low G A, eval_each]
    exact funext (seen_halves A k (W.enter _) fun h m => (mem_made_enter G _ _).2 (.inl (List.mem_append_right _ m)))
  have f (j : ℕ) : Fit G (.shf pid S d₁ j) ⟨.shift (coinAt (val true G) pid S d₁) d₁ j, eval (tbl G) (Proof.cell (.shf pid S d₁ j))⟩ := by
    rw [eval_cell' _ (.shf pid S d₁ j), ← val_shf]; rfl
  rw [e]
  refine ⟨trivial, (W.enter _).opens (c.runs _) n (fun y m => ?_) fun h m => ?_⟩
  · obtain ⟨j, r⟩ := (mem_gather _ _ _).1 m
    simp only [eval_bind, eval_pure, List.mem_singleton] at r
    exact ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩, r ▸ f j⟩
  · obtain ⟨j, r, rfl⟩ := List.mem_map.1 m
    refine ⟨_, (mem_gather _ _ _).2 ⟨⟨j, List.mem_range.1 r⟩, ?_⟩, f j⟩
    simp only [eval_bind, eval_pure, List.mem_singleton]
theorem sim_unmask (S lb l) (n : ¬ (runs true G (tr (.unmask S lb l)) s).2.Stop) : Sim G s w A (.unmask S lb l) := by
  simp only [Sim, serveSec, eval_map, eval_writes, tr, runs_bind, eval_bind, eval_mapM, eval_pure] at n ⊢
  have e₀ : eval (tbl G) (low .late A w (each 3 fun q => sealOf S q lb)) = fun q => sealAt (val true G) S q lb := by
    rw [eval_low G A, eval_each]; exact funext fun q => seen_sealOf G A S q lb
  have e (t : (box Γ).State) := written_gets (late := true) (G := G) (s := t)
    (f := fun q => do pure ((← fetch (.seal (S q) (S (q + 1)) lb)) + (← fetch (.seal (S q) (S (q + 2)) lb)))) (y := fun q => sealAt (val true G) S q lb) fun q u => by
      rw [runs_bind, runs_bind, runs_fetch, runs_fetch]; exact ⟨rfl, rfl⟩
  have f (y : Hash × Fin 3) : Fit G (.msk y.1 S y.2 lb) ⟨.mask y.1 (S y.2) (sealAt (val true G) S y.2 lb), eval (tbl G) (Proof.cell (.msk y.1 S y.2 lb))⟩ := by
    rw [eval_cell' _ (.msk y.1 S y.2 lb), ← val_msk]; rfl
  rw [e₀]
  refine ⟨(e _).1, ((W.enter _).opens (c.runs _) (not_stop_of_runs n) (fun y m => ?_) fun h m => ?_).congr (e _).2⟩
  · obtain ⟨y, r, rfl⟩ := List.mem_map.1 m
    exact ⟨_, List.mem_map.2 ⟨y, r, rfl⟩, f y⟩
  · obtain ⟨y, r, rfl⟩ := List.mem_map.1 m
    exact ⟨_, List.mem_map.2 ⟨y, r, rfl⟩, f y⟩
theorem sim_toss (pid S J) (n : ¬ (runs true G (tr (.toss pid S J)) s).2.Stop) : Sim G s w A (.toss pid S J) := by
  simp only [Sim, serveSec, eval_map, eval_writes, tr, runs_bind, eval_bind] at n ⊢
  rw [runs_fetch G (.toss pid)] at n ⊢
  rw [eval_cell' _ (.toss pid), ← val_toss]
  have f (j : ℕ) (g : Fin 3) : Fit G (.coins pid (S.group g) j) ⟨.stream (eval (tbl G) (Proof.cell (atF (.pool (S.group g) pid)))) pid (S.group g)
      (.nonce (val true G (.toss pid)) j), eval (tbl G) (Proof.cell (.coins₀ pid (S.group g) j))⟩ ∧
      Fit G (.noise pid (S.group g) j) ⟨.stream (eval (tbl G) (Proof.cell (atF (.pool (S.group g) pid)))) pid (S.group g)
      (.noise (val true G (.toss pid)) j), eval (tbl G) (Proof.cell (.noise₀ pid (S.group g) j))⟩ := by
    rw [eval_cell' _ (.coins₀ pid (S.group g) j), eval_cell' _ (.noise₀ pid (S.group g) j), ← val_coins, ← val_noise,
      show eval (tbl G) (Proof.cell (atF (.pool (S.group g) pid))) = _ from (val_key G _ _).symm]
    exact ⟨rfl, rfl⟩
  have o (h : Hd Γ) : h ∈ drawnAt pid S J ↔ ∃ j < J, ∃ g, ¬ Hidden S g ∧ (h = .coins pid (S.group g) j ∨ h = .noise pid (S.group g) j) := by simp [drawnAt]
  refine ⟨rfl, ((W.enter _).opens (c.runs _) (State.not_stop_of_step n) (fun y m => ?_) fun h m => ?_).congr rfl⟩
  · obtain ⟨j, r⟩ := (mem_gather _ _ _).1 m
    obtain ⟨g, r'⟩ := (mem_gather _ _ _).1 r
    split_ifs at r' with u
    · cases r'
    · simp only [eval_bind, eval_pure, List.mem_cons, List.not_mem_nil, or_false] at r'
      rcases r' with rfl | rfl
      exacts [⟨_, (o _).2 ⟨j, j.2, g, u, .inl rfl⟩, (f j g).1⟩, ⟨_, (o _).2 ⟨j, j.2, g, u, .inr rfl⟩, (f j g).2⟩]
  · obtain ⟨j, r, g, u, e⟩ := (o h).1 m
    rcases e with rfl | rfl
    · refine ⟨_, (mem_gather _ _ _).2 ⟨⟨j, r⟩, (mem_gather _ _ _).2 ⟨g, ?_⟩⟩, (f j g).1⟩
      simp only [if_neg u, eval_bind, eval_pure, List.mem_cons, true_or]
    · refine ⟨_, (mem_gather _ _ _).2 ⟨⟨j, r⟩, (mem_gather _ _ _).2 ⟨g, ?_⟩⟩, (f j g).2⟩
      simp only [if_neg u, eval_bind, eval_pure, List.mem_cons, true_or, or_true]
/-- **Each call,** unless the box stops. -/
theorem sim (j : Hd.junk ∉ s.made) (x : Sec Γ) (n : ¬ (runs true G (tr x) s).2.Stop) : Sim G s w A x := by
  cases x with
  | look z => exact sim_look A c W z n
  | pub z => exact sim_pub A c W z n
  | toss => exact sim_toss A c W _ _ _ n
  | cmt => exact sim_cmt A W _ _ _ _
  | gated => exact sim_gated A c W _ _ _ _ _ _ n
  | reveal => exact sim_reveal A c W _ _ _ _ n
  | opening => exact sim_opening A c W _ _ _ _ n
  | coin => exact sim_coin A W _ _ _ _ _ n
  | mask => exact sim_mask A W _ _ _ _
  | unmask => exact sim_unmask A c W _ _ _ n
  | blind => exact sim_blind A W _ _ _
  | guess => exact sim_guess A W _ _ _ _ n
  | note d => exact ⟨rfl, W.congr (congrArg (·.2.written) (runs_put G (.note (.inl d))))⟩
  | cell z => exact (n (by show (runs true G (stop >>= fun _ => ask z) s).2.Stop; rw [runs_bind]; exact stop_runs G _ (stop_stops j))).elim
  | write l => exact (n (stop_stops j)).elim
end Ogive.Three.Proof.Hide.Late
