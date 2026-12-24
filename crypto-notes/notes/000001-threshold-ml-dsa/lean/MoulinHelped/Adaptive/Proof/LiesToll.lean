import MoulinHelped.Adaptive.Proof.LiesTollBase
/-! # The prices of all steps of a game add up to a fixed sum for each run -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
open scoped ENNReal
variable {G : Setup} {g : Oracles} {z : Stand G} {s : State G}

theorem above_next [Bad] (c r p) : above g (nextOf g s c r p).2 ≤ above g s := by
  unfold nextOf
  rcases hc : s.runs[c]? with _ | a
  · exact le_rfl
  dsimp only
  rcases ht : a.take s.tags (fun _ => False) r p with _ | x | P
  · exact le_rfl
  · exact (add_zero _).ge.trans ((above_set (s' := s.put c (a.took r)) (a' := a.took r) (x := 0) (y := 0) hc
      (add_le_add_left (add_le_add_left zero_le _) _) rfl rfl).trans_eq (add_zero _))
  · obtain ⟨k, f, b, hk, -, -, rfl⟩ := take_inr.1 ht
    refine (above_ends (put_get hc _) rfl _).trans ((above_set (s' := s.put c (a.took r)) (a' := a.took r) (y := 0) hc ?_ rfl rfl).trans_eq (add_zero _))
    simp only [stock, OnlineRun.took, hk, Option.elim, zero_add, add_zero]
    exact (add_comm ..).trans_le (add_le_add_left (le_iSup₂ (f := fun r l => hope g (k r l)) r _) _)
theorem above_left {c a pool ts} {b : OnlineRun G} (hc : s.runs[c]? = some a) (e : a.result = some (some pool))
    (h : ∀ τ ∈ ts, pool.image τ ≠ none) (hb : b.wait = none ∧ b.result = none) :
    above g { s with runs := s.runs.set c (a.left pool ts) ++ [b] } + #{τ ∈ range 32 | τ ∈ ts} * rate ≤ above g s := by
  rw [above_add (s := s.put c (a.left pool ts)) (s' := { s with runs := s.runs.set c (a.left pool ts) ++ [b] }) hb rfl rfl]
  exact (above_set (s' := s.put c (a.left pool ts)) hc (left_le e h) rfl rfl).trans_eq (add_zero _)
theorem above_open (c ts msg) : above g (openOf g s c ts msg).2 ≤ above g s := by
  unfold openOf
  rcases hc : s.runs[c]? with _ | a
  · exact le_rfl
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact le_rfl
  · exact le_rfl
  dsimp only
  split_ifs with o
  · refine (above_ends (a := a.wave ts msg) (by simp) rfl _).trans ?_
    rw [hope_none, add_zero]
    exact le_self_add.trans (above_left hc hp o.2.2 ⟨rfl, rfl⟩)
  · exact le_rfl
theorem above_enter (e : Entry G) (u : Vals) : above g (enterOf g e s u).2 ≤ above g s + 32 * rate := by
  let _ : Bad := ⟨fun _ => False⟩
  exact (above_ends (add_get ..) rfl _).trans
    (add_le_add (above_add (s' := s.add (e.run s u)) (a := e.run s u) ⟨rfl, rfl⟩ rfl rfl).le (hope_le _))
theorem above_without (j : Party G) : above g (z.without j).s ≤ above g z.s := by
  refine add_le_add ?_ (sum_filter_le ..)
  show (List.map _ (List.map _ _)).sum ≤ _
  rw [List.map_map]
  refine List.sum_le_sum fun a _ => ?_
  dsimp only [comp]
  split_ifs
  · simp [stock]
  · exact le_rfl
theorem above_three {c ts msg x y} (h : y ∈ (fourOf g z c ts msg x).support) : y.2.w = z.w ∧ above g y.2.s ≤ above g z.s := by
  let _ := Bad.of z.fallen
  have one (h : y ∈ (pure (.quiet, z) : PMF _).support) : y.2.w = z.w ∧ above g y.2.s ≤ above g z.s :=
    (PMF.mem_support_pure_iff ..).1 h ▸ ⟨rfl, le_rfl⟩
  unfold fourOf at h
  rcases ha : z.s.runs[c]? with _ | a <;> simp only [ha] at h
  · exact one h
  rcases hp : a.result with _ | _ | pool <;> simp only [hp] at h
  · exact one h
  · exact one h
  split_ifs at h with o
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨rfl, le_self_add.trans ((above_briefly (shortened_get ..) (brief_briefly hu)).trans
      ((add_le_add_right (debt_short ..) _).trans (above_left ha hp o.2.2.1 ⟨rfl, rfl⟩)))⟩
  · exact one h
theorem above_onward {c r x y} (h : y ∈ (Apart.onwardOf g z c r x).support) :
    y.2.w = z.w ∧ above g y.2.s + weighs g z.s c r ≤ above g z.s := by
  let _ := Bad.of z.fallen
  unfold Apart.onwardOf at h
  unfold weighs upcoming
  rcases ha : z.s.runs[c]? with _ | a
  · rw [ha] at h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨rfl, (add_zero _).le⟩
  rcases hk : z.s.fast.waits.lookup c with _ | k
  · rw [ha, hk] at h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨rfl, (add_zero _).le⟩
  rw [ha, hk] at h
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine ⟨rfl, le_trans (le_of_eq ?_) ((above_briefly (onward_get ha r) (brief_briefly hu)).trans ?_)⟩
  · simp only [Option.bind_some]
    cases (k r 0).head g <;> rfl
  · have e := sum_set_le (f := stock g) (a := a) (a' := a.on r) (x := 0) (y := 0) le_rfl ha
    rw [add_zero, add_zero] at e
    rw [above, above, add_assoc]
    exact add_le_add e ((add_le_add_right (le_iSup (fun r => debt g (k r 0)) r) _).trans
      (sum_drop_le (fun y => ⨆ r, debt g (y.2 r 0)) (b := (c, k)) (by simp) (Apart.mem_of_lookup hk)))

/-- The runs that may still start, and those that may still pass their commit point. -/
def below (w : World G) : ℕ := G.maxRuns - w.runs.length + w.runs.countP (·.wait.isSome)
theorem below_set {w w' : World G} {c : ℕ} {a a' : PrepRun G} (h : w.runs[c]? = some a) (e : w'.runs = w.runs.set c a') :
    below w' + (if a.wait.isSome then 1 else 0) = below w + if a'.wait.isSome then 1 else 0 := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := List.boole_getElem_le_countP (p := fun a : PrepRun G => a.wait.isSome) lt
  rw [below, below, e, List.length_set, List.countP_set lt]
  omega
variable (g) in
def ahead (z : Stand G) : ℝ≥0∞ := below z.w * (32 * rate) + above g z.s
theorem ahead_le {z' : Stand G} (h : below z'.w ≤ below z.w) (h' : above g z'.s ≤ above g z.s) : ahead g z' ≤ ahead g z :=
  add_le_add (mul_le_mul_left (Nat.cast_le.2 h) _) h'
theorem ahead_stop {c a} (h : z.w.runs[c]? = some a) : ahead g (stopped z c a) ≤ ahead g z := by
  have := below_set (w' := (stopped z c a).w) h rfl
  refine ahead_le ?_ le_rfl
  simp only [Option.isSome_none, Bool.false_eq_true, if_false] at this
  omega
theorem ahead_landed {w : World G} {c a b k y} (h : z.w.runs[c]? = some a) (live : a.wait.isSome) (e : w.runs = z.w.runs) (idle : b.wait = none)
    (hy : y ∈ (landed g z w c b k).support) : ahead g y.2 ≤ ahead g z := by
  have set {w' : World G} {b' : PrepRun G} (e' : w'.runs = w.runs.set c b') : below w' + 1 = below z.w + if b'.wait.isSome then 1 else 0 := by
    have := below_set h (e ▸ e')
    rwa [if_pos live] at this
  have most {w' : World G} {b' : PrepRun G} (e' : w'.runs = w.runs.set c b') : below w' ≤ below z.w := by
    have := set e'
    split_ifs at this <;> omega
  cases k with
  | ask x _ => exact x.elim
  | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ahead_le (most rfl) le_rfl
  | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ahead_le (most rfl) le_rfl
  | done κ =>
    unfold landed at hy
    dsimp only at hy
    rcases hI : b.transcript.sid with _ | I <;> rw [hI] at hy
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact ahead_le (most rfl) le_rfl
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      have := set (passed_runs { w with runs := w.runs.set c { b with result := some κ } } I)
      rw [if_neg (by simp [idle]), add_zero] at this
      unfold ahead
      rw [← this, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
      exact add_le_add_right ((above_enter ..).trans_eq (add_comm ..)) _
theorem ahead_plays {x : Act G} {y} (h : y ∈ (plays g z x).support) : ahead g y.2 + toll g x z.s ≤ ahead g z := by
  let _ := Bad.of z.fallen
  have one {β : Type} {y y' : β × Stand G} (h : y ∈ (PMF.pure y').support) (w : ahead g y'.2 ≤ ahead g z) : ahead g y.2 + 0 ≤ ahead g z :=
    (PMF.mem_support_pure_iff ..).1 h ▸ (add_zero _).trans_le w
  match x with
  | .fall j =>
    refine one h ?_
    split_ifs
    swap
    · exact le_rfl
    refine ahead_le (add_le_add (le_of_eq (congrArg _ (List.length_map ..))) ?_) (above_without j)
    show List.countP _ (List.map _ _) ≤ _
    rw [List.countP_map]
    refine List.countP_mono_left fun a _ m => ?_
    dsimp only [comp] at m
    split_ifs at m
    · cases m
    · exact m
  | .move (.start j t) =>
    refine one h ?_
    split_ifs with m
    swap
    · exact le_rfl
    refine ahead_le ?_ le_rfl
    have := m.2.2.1
    simp only [below, World.begun, List.length_append, List.length_singleton, List.countP_append, List.countP_singleton]
    split_ifs <;> omega
  | .move .look => exact one h le_rfl
  | .move (.abort c) =>
    refine one h ?_
    rcases hc : z.w.runs[c]? with _ | a
    exacts [le_rfl, ahead_stop hc]
  | .move (.reply c r p) =>
    unfold plays at h
    dsimp only at h
    split at h
    · rename_i a k ha hk
      obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨a', ha', ht, -⟩ := hears_inr.1 hk
      cases ha'.symm.trans ha
      refine (add_zero _).trans_le (ahead_landed ha (Option.isSome_iff_ne_none.2 (take_waits ht)) ?_ rfl h)
      rcases draw_tables hw with rfl | ⟨_, _, -, -, rfl⟩ <;> rfl
    · rename_i a x ha _
      exact one h (ahead_stop ha)
    · exact one h le_rfl
  | .move (.online (.ora _)) => exact one h le_rfl
  | .move (.online .look) => exact one h le_rfl
  | .move (.online (.next c r p)) => exact one h (ahead_le le_rfl (above_next ..))
  | .move (.online (.sign c ts msg)) => exact one h (ahead_le le_rfl (above_open ..))
  | .move (.online (.fastSign ..)) => exact (add_zero _).trans_le (ahead_le (congrArg below (above_three h).1).le (above_three h).2)
  | .move (.online (.fastNext c r v)) =>
    rw [ahead, ahead, (above_onward h).1, add_assoc]
    exact add_le_add_right (above_onward h).2 _
  | .move (.online (.peek ..)) => exact one h le_rfl

theorem tolls : Tolls := fun G g => by
  refine ⟨ahead g, le_of_eq ?_, fun x z r hr => ?_⟩
  · simp [ahead, below, above, Stand.init, GameState.init, rate]
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ahead_plays (plays_eq x z.1 ▸ hy)
end MoulinHelped.Adaptive.Liar
