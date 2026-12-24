import MoulinMajority.Witness.Controls.RunShowWalkAnswer
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem answer_swap_start (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (p : List (SessionId G3 × (Party G3 → OutputShares))) (hp : p.map (·.1) = w.committed.map (·.1)) (j : Party G3) (t : Task G3)
    (v : Fp) (b : Bool) :
    (answerC mem lock Task.plan (redrawnMode T δ) (.start j t) { w with committed := p }) ((some v, b) : (U1 G3).σ) =
      ((answerC mem lock Task.plan (redrawnMode T δ) (.start j t) w) ((some v, b) : (U1 G3).σ)).map
        (swapOut w.committed.length p) := by
  simp only [answerC]
  simp only [bind, StateT.bind]
  have ht (s : (U1 G3).σ) : (redrawnMode T δ).takes t j s = PMF.pure (true, s) := rfl
  erw [ht, PMF.pure_bind, PMF.pure_bind]
  dsimp only
  split_ifs with h
  · exact settle_swap T δ { w with runs := w.runs ++ _ } p hp _ _ _ v b
  · show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    congr 1
    show _ = ((_, swapPassed _ p _), _)
    rw [swapPassed_of _ _ _ rfl]
theorem apart_swap (w : World G3) (p : List (SessionId G3 × (Party G3 → OutputShares))) (a : PrepRun G3) (j : Party G3) :
    World.KeysDiffer { w with committed := p } a j = World.KeysDiffer w a j := rfl

theorem pure_swap {α : Type} (x : α) (w : World G3) (p : List (SessionId G3 × (Party G3 → OutputShares))) (s : (U1 G3).σ) :
    (PMF.pure ((x, { w with committed := p }), s) : PMF ((α × World G3) × (U1 G3).σ)) =
      (PMF.pure ((x, w), s)).map (swapOut w.committed.length p) := by
  rw [PMF.pure_map]; congr 1; show _ = ((_, swapPassed _ p _), _); rw [swapPassed_of _ _ _ rfl]

theorem bind_swapW {α : Type} (n : ℕ) (p : List (SessionId G3 × (Party G3 → OutputShares))) (X X' : StateT (U1 G3).σ PMF (World G3))
    (K K' : World G3 → StateT (U1 G3).σ PMF (α × World G3)) (s : (U1 G3).σ)
    (hX : X' s = (X s).map (fun z => ({ z.1 with committed := p }, z.2))) (hkeep : ∀ z ∈ (X s).support, z.2 = s)
    (hK : ∀ z ∈ (X s).support, K' { z.1 with committed := p } s = (K z.1 s).map (swapOut n p)) :
    (X' >>= K') s = ((X >>= K) s).map (swapOut n p) := by
  show (X' s).bind (fun z => K' z.1 z.2) = ((X s).bind fun z => K z.1 z.2).map _
  rw [hX, PMF.bind_map, PMF.map_bind]
  refine bind_congr_supp _ _ _ fun z hz => ?_
  have h2 := hkeep z hz
  show K' { z.1 with committed := p } z.2 = _
  rw [h2, hK z hz]

theorem table_swap (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (p : List (SessionId G3 × (Party G3 → OutputShares)))
    (I : SessionId G3) (s : (U1 G3).σ) :
    ((fun T' => ({ w with committed := p, tables := (I, T') :: w.tables } : World G3)) <$>
        (redrawnMode T δ).table { w with committed := p }) s =
      (((fun T' => ({ w with tables := (I, T') :: w.tables } : World G3)) <$> (redrawnMode T δ).table w) s).map
        (fun z => ({ z.1 with committed := p }, z.2)) := by
  show ((redrawnMode T δ).table w s).bind _ = (((redrawnMode T δ).table w s).bind _).map _
  rw [PMF.map_bind]
  congr 1; funext y
  show PMF.pure _ = PMF.map _ (PMF.pure _)
  rw [PMF.pure_map]

theorem map_supp {β γ : Type} (g : β → γ) (X : StateT (U1 G3).σ PMF β) (s : (U1 G3).σ) :
    ∀ z ∈ ((g <$> X) s).support, ∃ y ∈ (X s).support, z = (g y.1, y.2) := by
  intro z hz
  change z ∈ ((X s).bind fun y => PMF.pure (g y.1, y.2)).support at hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  erw [PMF.mem_support_pure_iff] at hz
  exact ⟨y, hy, hz⟩

theorem bind_same {α β : Type} (n : ℕ) (p : List (SessionId G3 × (Party G3 → OutputShares))) (X X' : StateT (U1 G3).σ PMF β)
    (K K' : β → StateT (U1 G3).σ PMF (α × World G3)) (s : (U1 G3).σ) (hX : X' = X)
    (hkeep : ∀ z ∈ (X s).support, z.2 = s) (hK : ∀ u, K' u s = (K u s).map (swapOut n p)) :
    (X' >>= K') s = ((X >>= K) s).map (swapOut n p) := by
  subst hX
  show (X' s).bind (fun z => K' z.1 z.2) = ((X' s).bind fun z => K z.1 z.2).map _
  rw [PMF.map_bind]
  refine bind_congr_supp _ _ _ fun z hz => ?_
  rw [hkeep z hz, hK]

theorem pick_keeps {β : Type} (q : PMF β) (s : (U1 G3).σ) : ∀ z ∈ ((U1 G3).pick q s).support, z.2 = s := by
  intro z hz
  rw [Above.pick, PMF.support_map] at hz
  obtain ⟨y, -, rfl⟩ := hz; rfl

theorem pure_keeps {β : Type} (x : β) (s : (U1 G3).σ) : ∀ z ∈ ((pure x : StateT (U1 G3).σ PMF β) s).support, z.2 = s := by
  intro z hz
  change z ∈ (PMF.pure (x, s)).support at hz
  erw [PMF.mem_support_pure_iff] at hz
  rw [hz]

theorem dith_keeps (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3) (s : (U1 G3).σ) :
    ∀ z ∈ ((redrawnMode T δ).dither w a s).support, z.2 = s := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  all_goals first | exact pure_keeps _ s | exact pick_keeps _ s

theorem table_keeps (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (s : (U1 G3).σ) :
    ∀ z ∈ ((redrawnMode T δ).table w s).support, z.2 = s := by
  simp only [redrawnMode, fixedMode, fixDith, Mode.fixT, mode']
  split_ifs
  all_goals first | exact pure_keeps _ s | exact pick_keeps _ s

theorem map_keeps {β γ : Type} (g : β → γ) (X : StateT (U1 G3).σ PMF β) (s : (U1 G3).σ)
    (h : ∀ z ∈ (X s).support, z.2 = s) : ∀ z ∈ ((g <$> X) s).support, z.2 = s := by
  intro z hz
  change z ∈ ((X s).bind fun y => PMF.pure (g y.1, y.2)).support at hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  erw [PMF.mem_support_pure_iff] at hz
  rw [hz]; exact h y hy

theorem answer_swap_reply (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (p : List (SessionId G3 × (Party G3 → OutputShares))) (hp : p.map (·.1) = w.committed.map (·.1)) (c : ℕ) (r : Broadcast G3)
    (q : Private G3) (v : Fp) (b : Bool) :
    (answerC mem lock Task.plan (redrawnMode T δ) (.reply c r q) { w with committed := p }) ((some v, b) : (U1 G3).σ) =
      ((answerC mem lock Task.plan (redrawnMode T δ) (.reply c r q) w) ((some v, b) : (U1 G3).σ)).map
        (swapOut w.committed.length p) := by
  simp only [answerC]
  rcases hc : w.runs[c]? with _ | a
  · exact pure_swap _ w p _
  · dsimp only
    simp only [apart_swap]
    rcases hk : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r q with _ | y
    · exact pure_swap _ w p _
    · dsimp only
      by_cases hq : a.transcript.past.length = 0 ∧ ¬(r.nonces a.party = Sum.inl c ∧ ∀ (j : Party G3) (i : ℕ),
          r.nonces j = Sum.inl i → i < w.runs.length)
      · simp only [if_pos hq]
        exact pure_swap _ { w with runs := w.runs.set c { a with wait := none } } p _
      · simp only [if_neg hq]
        rcases y with z | k
        · exact pure_swap _ { w with runs := w.runs.set c { a with wait := none } } p _
        · dsimp only
          generalize (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G3).sid = R
          repeat' split
          all_goals try simp only [pure_bind]
          all_goals first
            | exact settle_swap T δ w p hp c _ k v b
            | exact bind_same _ p _ _ _ _ _ rfl (dith_keeps T δ _ _ _) (fun u => settle_swap T δ w p hp c _ k v b)
            | exact bind_same _ p _ _ _ _ _ rfl (pure_keeps _ _) (fun u => settle_swap T δ w p hp c _ k v b)
            | (refine bind_swapW _ p _ _ _ _ _ (table_swap T δ w p _ _) (map_keeps _ _ _ (table_keeps T δ _ _)) fun z hz => ?_
               obtain ⟨y, -, rfl⟩ := map_supp _ _ _ z hz
               dsimp only
               first
                 | exact settle_swap T δ { w with tables := (_, y.1) :: w.tables } p hp c _ k v b
                 | exact bind_same _ p _ _ _ _ _ rfl (dith_keeps T δ _ _ _) (fun u => settle_swap T δ { w with tables := (_, y.1) :: w.tables } p hp c _ k v b)
                 | exact bind_same _ p _ _ _ _ _ rfl (pure_keeps _ _) (fun u => settle_swap T δ { w with tables := (_, y.1) :: w.tables } p hp c _ k v b))

theorem stepC_swap (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (p : List (SessionId G3 × (Party G3 → OutputShares))) (hp : p.map (·.1) = w.committed.map (·.1)) (x : Move G3) (v : Fp) (b : Bool) :
    stepC mem lock Task.plan (redrawnMode T δ) x ({ w with committed := p }, ((some v, b) : (U1 G3).σ)) =
      (stepC mem lock Task.plan (redrawnMode T δ) x (w, ((some v, b) : (U1 G3).σ))).map
        (fun y => (y.1, swapPassed w.committed.length p y.2.1, y.2.2)) := by
  have h : (answerC mem lock Task.plan (redrawnMode T δ) x { w with committed := p }) ((some v, b) : (U1 G3).σ) =
      ((answerC mem lock Task.plan (redrawnMode T δ) x w) ((some v, b) : (U1 G3).σ)).map (swapOut w.committed.length p) := by
    cases x with
    | start j t => exact answer_swap_start mem lock T δ w p hp j t v b
    | reply c r q => exact answer_swap_reply mem lock T δ w p hp c r q v b
    | abort c => exact answer_swap_stop mem lock T δ w p c v b
    | look => exact answer_swap_look mem lock T δ w p v b
    | online y => exact answer_swap_after mem lock T δ w p y v b
  simp only [stepC, StateT.run]
  rw [h, PMF.map_comp, PMF.map_comp]
  rfl
end MoulinMajority.Ablation.Game
