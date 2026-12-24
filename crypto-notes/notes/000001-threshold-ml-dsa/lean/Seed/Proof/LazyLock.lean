import Seed.Proof.LazyTimelock
import Seed.Proof.LazyGame
/-! # The reductions between the lock's games are lazy -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Lz
open Classical Common Function Seed.Keys Seed.Timelock Seed.Setup
variable {D S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)
  [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C]
  [Fintype Lb]

theorem key_row (s : S) (v : V) : Knows (keyCells S V Lb C) 1 fun e => e.1 s v :=
  (((knows_one ((Fin 8224 → Zp) × (Fin 44 → Zp))).row v).row s).fst
theorem key_word : Knows (keyCells S V Lb C) 1 fun e => e.2.1 := (knows_one Word).fst.snd
theorem key_bit : Knows (keyCells S V Lb C) 1 fun e => e.2.2.1 := (knows_one Bool).fst.snd.snd
theorem key_tabled : Tabled (keyCells S V Lb C) fun e => e.2.2.2 := tabled.snd.snd.snd
/-- What a row shows of its key, with the tail τ. -/
def shownOf (a : (Fin 8224 → Zp) × (Fin 44 → Zp)) (τ : Fin 205 → Zp) : Shown :=
  (fun i => a.1 i * a.1 i, ((secret a.1).map (k.keyOf (rho a.2))).map fun y => (a.2, y.1.2, pack y.2 - τ))

theorem knows_answer_of {cells : Cells D} {T : D → Tables Lb C} (hT : Tabled cells T) (a ω t) (enc : Word → Word × C)
    {m : D → Word} {β : D → Bool} (hm : Knows cells 1 m) (hβ : Knows cells 1 β) (h : Held Lb) (u : Timelock.Call Lb C) :
    Knows cells 7 fun d => answer k a ω t (enc (m d)) (β d) (T d) h u :=
  hm.bind (b := 6) (f := fun m d => answer k a ω t (enc m) (β d) (T d) h u) fun m =>
    hβ.bind (b := 5) (f := fun β d => answer k a ω t (enc m) β (T d) h u) fun β => knows_answer k hT a ω t (enc m) β h u

theorem toGame_lazy :
    Local (keyCells S V Lb C) (whole _) (fun _ => 8) 1 (toGame (p := p) (K := K) (Y := Y) (Lb := Lb) k keyed) := by
  refine local_of ⟨_, fun _ => pure (none, 0, none), _, fun e r => pure (r.1 == e.2.2.1), fun _ => True, fun 𝒜 => rfl,
    ⟨(none, 0, none), trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, reads_pure _, fun x st _ => ?_,
    fun r => key_bit.map (r.1 == ·) _ _⟩
  cases x with
  | game y => cases y <;> dsimp only <;> first | exact reads_const (brief_ask _ _) | exact reads_pure _
  | keys s v =>
    dsimp only
    refine reads_ite _ (reads_pure _) (reads_ite _ ?_ ?_)
    · exact ((key_row s v).map fun a => (some (shownOf k a st.2.1), st)).mono (by omega) _ _
    · exact Reads.mono (Reads.mapKnows (reads_call _) fun τ : Option (p.Tail v) =>
        (key_row s v).map fun a => (τ.map fun τ' => shownOf k a (tail205 p τ'), st)) (by omega)
  | name s v => dsimp only; exact reads_const (brief_ite _ (brief_ask _ _) (brief_pure _))
  | «seal» u =>
    obtain ⟨n, τ, h⟩ := st
    rcases n with _ | ⟨s, v⟩
    · cases u with
      | tag y => exact ((key_tabled.tag y).map (·, none, τ, h)).mono (by simp) _ _
      | mask y => exact ((key_tabled.mask y).map (·, none, τ, h)).mono (by simp) _ _
      | reject y => exact ((key_tabled.reject y).map (·, none, τ, h)).mono (by simp) _ _
      | _ => dsimp only; exact reads_pure _
    · let t (a : (Fin 8224 → Zp) × (Fin 44 → Zp)) := (secret a.1).map (k.keyOf (rho a.2))
      have := (key_row s v).bind (f := fun a e => answer k a.1 a.2 (((t a).map (·.1.2)).getD 0)
          (k.encaps (((t a).map (·.1)).getD 0) e.2.1) e.2.2.1 e.2.2.2 h u) fun a =>
        knows_answer_of k key_tabled a.1 a.2 (((t a).map (·.1.2)).getD 0) (k.encaps (((t a).map (·.1)).getD 0))
          key_word key_bit h u
      dsimp only
      exact this.map (·, some (s, v), τ, u.step h) _ _

theorem inside_lockStep {σ : p.LockState K Lb} (h : Inside σ.game) (x : p.LockCall K Lb C) :
    Inside (lockStep keyed x σ).game := by
  cases x with
  | game y => cases y <;> first | exact h.step _ _ | exact h
  | keys s v => simp only [lockStep]; split_ifs; exacts [h, h.step _ _]
  | name s v => simp only [lockStep]; split_ifs; exacts [h.step _ _, h, h]
  | «seal» u => exact h

theorem knows_keys {N : ℕ} (hN : ∀ s, (p.committee s).card ≤ N) {σ : p.LockState K Lb} (h : Inside σ.game) (s v) :
    Knows ((gameCells K Y p).prod ((keyCells S V Lb C).prod (.one (Fin 205 → Zp)))) (1 + (1 * gameReads V N - 3 * 1))
      fun e => lockReply k keyed (e.1, e.2.1.1, 0, false, e.2.1.2.2.2) σ (.keys s v) := by
  have hω := (drawn (p := p) (K := K) (Y := Y)).fst (cells' := (keyCells S V Lb C).prod (.one (Fin 205 → Zp)))
  cases hd : σ.game.deal s with
  | none => exact (knows_const ()).of_fixes fun _ _ _ => by simp only [lockReply, hd, Option.map_none]
  | some E =>
    refine ((key_row (Lb := Lb) (C := C) s v).fst.snd.pair (knows_point hω hN s (h.deal s E hd) v 0)).of_fixes
      fun d d' e => ?_
    rw [Prod.mk.injEq] at e
    simp only [lockReply, hd, Option.map_some, rowKey, e.1, e.2]

theorem toTimelock_lazy {N : ℕ} (hN : ∀ s, (p.committee s).card ≤ N) :
    Local ((gameCells K Y p).prod ((keyCells S V Lb C).prod (.one (Fin 205 → Zp)))) (whole _)
      (cost (fun | .game y => !isHash y | x => x matches .keys ..) (gameReads V N + 2) 1) 0
      (toTimelock (p := p) (K := K) (Y := Y) (Lb := Lb) k keyed) := by
  have hω := (drawn (p := p) (K := K) (Y := Y)).fst (cells' := (keyCells S V Lb C).prod (.one (Fin 205 → Zp)))
  refine local_of ⟨p.LockState K Lb, fun _ => pure {}, _, fun _ r => pure r.1, fun σ => Inside σ.game,
    fun 𝒜 => rfl, ⟨{}, inside_init⟩, fun _ => inside_init, fun e x σ h => ?_, reads_pure _, fun x σ h => ?_, fun r => reads_pure _⟩
  · cases x with
    | game y => exact inside_lockStep keyed h (.game y : p.LockCall K Lb C)
    | name s v => exact inside_lockStep keyed h (.name s v : p.LockCall K Lb C)
    | «seal» u => exact leaves_map _ fun _ => h
    | keys s v =>
      dsimp only
      split_ifs
      exacts [leaves_map _ fun _ => h, inside_lockStep keyed h (.keys s v : p.LockCall K Lb C)]
  · cases x with
    | game y =>
      have := (knows_cost hω hN (inside_lockStep keyed h (.game y : p.LockCall K Lb C)) true y).map
        (·, lockStep keyed (.game y : p.LockCall K Lb C) σ)
      cases y <;> first | exact this.mono (by simp [cost, isHash]) _ _ | (simp only [lockReply]; exact reads_pure _)
    | name s v => simp only [lockReply]; exact reads_pure _
    | «seal» u =>
      dsimp only
      refine reads_const (a := 1) (brief_map (brief_ite _ (brief_call _) ?_) _)
      cases u <;> first | exact brief_call _ | exact brief_pure _
    | keys s v =>
      show Reads _ (gameReads V N + 2) _
      refine reads_ite _ (Reads.mono (Reads.mapKnows (reads_call _)
        fun st : (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec) => (knows_one (Fin 205 → Zp)).snd.snd.map
          fun o => ((σ.game.deal s).map fun _ => (st.1, st.2.map fun y => (y.1, y.2, o)), σ)) (by omega)) ?_
      exact ((knows_keys k keyed hN (σ := { lockStep keyed (.keys s v : p.LockCall K Lb C) σ with held := σ.held })
        (inside_lockStep keyed h (.keys s v : p.LockCall K Lb C)) s v).map
          (·, lockStep keyed (.keys s v : p.LockCall K Lb C) σ)).mono (by omega) _ _

section Batch
variable {R : Type} {L : p.Layout R}
abbrev Touched (p : Setup Zp S U V P) (R : Type) := (s : S) → V → Option (RowState p R s)
/-- The rows that a run has touched, and fresh batches for the others. -/
def rowsOf (e : Batches L) (W : Touched p R) : Rows p R := fun s v => (W s v).getD { w := Batch.world (e s v) }
/-- The row that a call touches. -/
def touched : BatchCall K Lb C L → Option (S × V)
  | .look s v _ => some (s, v) | .keys s v _ => some (s, v) | _ => none
def keepRow (x : BatchCall K Lb C L) (W : Touched p R) (W' : Rows p R) : Touched p R := fun s v =>
  if touched x = some (s, v) then some (W' s v) else W s v
def batchHost (e : Batches L) (x : BatchCall K Lb C L) (st : BatchState K Lb L × Touched p R) :=
  (fun a => (a.1, batchStep keyed st.1 x, keepRow x st.2 a.2)) <$> serveBatch (Y := Y) k keyed st.1 (rowsOf e st.2) x
theorem keep_same (e : Batches L) (x : BatchCall K Lb C L) (W : Touched p R) :
    rowsOf e (keepRow x W (rowsOf e W)) = rowsOf e W := by
  funext s v
  unfold rowsOf keepRow
  split_ifs <;> rfl
theorem keep_set (e : Batches L) {x : BatchCall K Lb C L} (W : Touched p R) {s v} (q) (hx : touched x = some (s, v)) :
    rowsOf e (keepRow x W ((rowsOf e W).set s v q)) = (rowsOf e W).set s v q := by
  funext s' v'
  rw [rowsOf, keepRow, hx]
  split_ifs with c
  · rfl
  · unfold Rows.set
    by_cases e1 : s' = s
    · subst e1
      rw [update_self, update_of_ne fun e2 => c (by rw [e2])]
      rfl
    · rw [update_of_ne e1]
      rfl
theorem keep_congr {x : BatchCall K Lb C L} (T : Touched p R) {W W' : Rows p R} {s v} (hx : touched x = some (s, v))
    (e : W s v = W' s v) : keepRow x T W = keepRow x T W' := by
  funext s' v'
  rw [keepRow, keepRow, hx]
  split_ifs with c
  exacts [by cases c; rw [e], rfl]
theorem keep_none {x : BatchCall K Lb C L} (T : Touched p R) (W : Rows p R) (hx : touched x = none) :
    keepRow x T W = T := by
  funext s v
  rw [keepRow, hx, if_neg (by simp)]
theorem keep_sets {x : BatchCall K Lb C L} (T : Touched p R) (W W' : Rows p R) {s v} (q)
    (hx : touched x = some (s, v)) : keepRow x T (W.set s v q) = keepRow x T (W'.set s v q) :=
  keep_congr T hx (by unfold Rows.set; rw [update_self, update_self, update_self, update_self])
theorem batch_back (e : Batches L) (x : BatchCall K Lb C L) (σ W) :
    Leaves (fun a => rowsOf e (keepRow x W a.2) = a.2) (serveBatch (Y := Y) k keyed σ (rowsOf e W) x) := by
  cases x with
  | look s v j =>
    unfold serveBatch
    dsimp only
    split_ifs
    exacts [leaves_map _ fun _ => keep_set e W _ rfl, keep_same e _ W]
  | keys s v E =>
    unfold serveBatch
    dsimp only
    by_cases c : Opens C keyed σ s v
    · rw [if_pos c]; exact leaves_map _ fun _ => keep_set e W _ rfl
    · rw [if_neg c]; exact keep_same e _ W
  | _ => exact leaves_map _ fun _ => keep_same e _ W
theorem batch_brief (e : Batches L) (x : BatchCall K Lb C L) (st) : Brief 1 (batchHost (Y := Y) k keyed e x st) := by
  refine brief_map ?_ _
  cases x with
  | game y => exact brief_map (brief_call _) _
  | name s v => exact brief_map (brief_call _) _
  | «seal» u =>
    refine brief_map (brief_ite _ (brief_call _) ?_) _
    cases u <;> first | exact brief_call _ | exact brief_pure _
  | look s v h => exact brief_ite _ (brief_map (brief_call _) _) (brief_pure _)
  | keys s v E =>
    exact brief_ite _ (brief_map (brief_ite _ (brief_map (brief_call _) _) (brief_map (brief_call _) _)) _)
      (brief_pure _)
theorem batch_congr {e e' : Batches L} (x : BatchCall K Lb C L) (st : BatchState K Lb L × Touched p R)
    (h : ∀ y ∈ touched x, rowsOf e st.2 y.1 y.2 = rowsOf e' st.2 y.1 y.2) :
    batchHost (Y := Y) k keyed e x st = batchHost k keyed e' x st := by
  unfold batchHost
  generalize rowsOf e st.2 = W at h ⊢
  generalize rowsOf e' st.2 = W' at h ⊢
  cases x with
  | look s v j =>
    have hr : W s v = W' s v := h (s, v) rfl
    unfold serveBatch
    dsimp only
    split_ifs
    · rw [Functor.map_map, Functor.map_map, hr]
      exact congrArg (· <$> _) (funext fun _ => by rw [keep_sets st.2 W W' _ rfl])
    · rw [map_pure, map_pure, keep_congr st.2 rfl hr]
  | keys s v E =>
    have hr : W s v = W' s v := h (s, v) rfl
    unfold serveBatch
    dsimp only
    by_cases c : Opens C keyed st.1 s v
    · rw [if_pos c, if_pos c, Functor.map_map, Functor.map_map, hr]
      exact congrArg (· <$> _) (funext fun _ => by rw [keep_sets st.2 W W' _ rfl])
    · rw [if_neg c, if_neg c, map_pure, map_pure, keep_congr st.2 rfl hr]
  | _ =>
    unfold serveBatch
    dsimp only
    rw [Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun _ => by dsimp only; rw [keep_none _ W rfl, keep_none _ W' rfl])
variable [Fintype R]
theorem batch_eq (𝒜 : BatchAdversary K Y Lb C L) : fromBatch k keyed 𝒜 = whole (Batches L) >>= fun e =>
    pure ({}, fun _ _ => none) >>= fun s => 𝒜.serve (batchHost k keyed e) s >>= fun r => pure r.1 := by
  unfold fromBatch
  refine congrArg _ (funext fun e => ?_)
  have := serve_abs (fun st : BatchState K Lb L × Touched p R => (st.1, rowsOf e st.2)) (h := batchHost k keyed e)
    (h' := fun x st => (fun a => (a.1, batchStep keyed st.1 x, a.2)) <$> serveBatch k keyed st.1 st.2 x)
    (fun x st => by
      rw [batchHost, Functor.map_map, ← bind_pure_comp, ← bind_pure_comp]
      exact bind_congr_leaves (batch_back k keyed e x st.1 st.2) fun a ha => by dsimp only; rw [ha])
    𝒜 ({}, fun _ _ => none)
  rw [pure_bind]
  exact (congrArg (· >>= fun r => pure r.1) this).symm.trans (bind_map_left ..)
end Batch
theorem fromBatch_lazy (R : Type) [Fintype R] (L : p.Layout R) :
    Local (.pi fun s => .table V (.one (Batch.Coins (L.plan s)))) (whole (Batches L)) (fun _ => 2) 0
      (fromBatch (K := K) (Y := Y) (Lb := Lb) (L := L) k keyed) := by
  refine local_of ⟨_, fun _ => pure ({}, fun _ _ => none), batchHost k keyed, fun _ r => pure r.1, fun _ => True,
    batch_eq k keyed, ⟨({}, fun _ _ => none), trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, reads_pure _,
    fun x st _ => ?_, fun r => reads_pure _⟩
  cases hx : touched x with
  | none =>
    exact (knows_const (a := 1) ()).fixes (batch_brief k keyed · x st) fun e e' _ =>
      batch_congr k keyed x st fun y hy => by rw [hx] at hy; cases hy
  | some y =>
    exact ((Knows.at (cs := fun s => .table V (.one (Batch.Coins (L.plan s)))) y.1 ((knows_one _).row y.2)).map
      fun c => (st.2 y.1 y.2).getD { w := Batch.world c }).fixes (batch_brief k keyed · x st) fun e e' h =>
        batch_congr k keyed x st fun y' hy => by rw [hx] at hy; cases hy; exact h

variable [Nonempty (KeyedRow S keyed)]
theorem toLock_lazy :
    Local (.one (KeyedRow S keyed × Bool)) (whole _) (fun _ => 3) 1
      (toLock (p := p) (K := K) (Y := Y) (Lb := Lb) (C := C) keyed) := by
  refine local_of ⟨p.LockState K Lb, fun _ => pure {},
    fun e x σ => (·, lateStep keyed x σ) <$> guessReply keyed e.1.1 σ x,
    fun e r => pure (if r.2.named = some e.1.1 then r.1 else e.2), fun _ => True, fun 𝒜 => rfl, ⟨{}, trivial⟩,
    fun _ => trivial, fun _ _ _ _ => leaves_true _, reads_pure _, fun x σ _ => ?_,
    fun r => (knows_one _).map (fun e : KeyedRow S keyed × Bool => if r.2.named = some e.1.1 then r.1 else e.2) _ _⟩
  refine (knows_one _).use (b := 2) (f := fun (e : KeyedRow S keyed × Bool) _ =>
    (·, lateStep keyed x σ) <$> guessReply keyed e.1.1 σ x) fun e => reads_const (brief_map ?_ _)
  cases x with
  | game y => exact Brief.mono (brief_call _) (by omega)
  | keys s v =>
    exact brief_ite _ (brief_bind (brief_call _) fun _ => brief_call _) (Brief.mono (brief_call _) (by omega))
  | name s v => exact brief_ite _ (brief_ask _ _) (brief_pure _)
  | «seal» u =>
    refine brief_ite _ (Brief.mono (brief_call _) (by omega)) ?_
    cases u <;> first | exact Brief.mono (brief_call _) (by omega) | exact brief_pure _
end Seed.Lz
