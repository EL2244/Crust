import LateApproval.Proof.Three.Defs
import LateApproval.Proof.Opens
import MoulinTables.Proof.Same

/-! # Three rounds: the simulator for any form is that of the statement, while it is kept -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical MoulinTables Opens
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile}

abbrev Flagged (p : Profile) : Form := flagged (three p.seeds)
def plan (π : Name × Chal × Fp × Bool) : Plan := ⟨π.1, π.2.1, π.2.2.1, π.2.2.2⟩
/-- The state of the simulator for any form, as that of the statement's simulator. -/
def back (b : Blind (Flagged p) p) : Sim p :=
  ⟨fun a => (b.covers a).1, fun a => (b.covers a).2, b.faces, b.ahead, fun κ => (b.plans κ).map plan, b.shifts⟩
theorem back_walk (b : Blind (Flagged p) p) (T) (c : Prop) [Decidable c] (κ π) :
    back { b with shifts := T, plans := if c then update b.plans κ (some π) else b.plans } =
      { back b with shifts := T, plans := if c then update (back b).plans κ (some (plan π)) else (back b).plans } := by
  simp only [back]
  congr 1
  split_ifs
  · funext k; by_cases h : k = κ
    · subst h; simp
    · simp [update_of_ne h]
  · rfl
theorem back_nonce (b : Blind (Flagged p) p) (a) (r : Cover p.seeds × Bool) : back { b with covers := update b.covers a r } =
    { back b with covers := update (back b).covers a r.1, may := update (back b).may a r.2 } := by
  simp only [back]
  congr 1 <;> funext k <;> by_cases h : k = a <;> simp [h]

variable (ball : Seed → Out)
theorem law_walk (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) {Q : ℕ} (l : Listing p) (κ : Toss) (xs : List Position) (i live)
    (b : Blind (Flagged p) p) (n W ar) (hn : n + xs.length ≤ Q) :
    lawWith (fresh ⟨Q, 16, bits 500⟩ ball) (walk A l κ xs i live (back b)) (n, W, ar) =
      (spareWalk Prod.snd ball A l κ xs i live b).map fun w => (back w.2.2, n + xs.length, W ++ w.1, ar ++ w.2.1) := by
  induction xs generalizing i live b n W ar with
  | nil => simp only [walk, spareWalk, Fresh.pure_eq, PMF.pure_map, List.append_nil]; rfl
  | cons x xs ih =>
    rw [List.length_cons] at hn
    rw [walk, lawWith_seq, law_opens ball ok hA l x _ (show n < Q by omega), spareWalk]
    simp only [Fresh.seq_eq, Fresh.pure_eq, PMF.bind_bind, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    have tail (o : Fin 16 → Out) (ar' : Armed) : lawWith (fresh ⟨Q, 16, bits 500⟩ ball) (do
        let D ← sample (unif Fp)
        let v ← sample (biased (.ofReal (if (back b).may x.attempt then
          passRate ((back b).covers x.attempt) ((back b).faces x.kit) ((pickOf ball o).getD 0) D / most .three else 0)))
        walk A l κ xs (i + 1) ((live && (pickOf ball o).isSome) && !v) { back b with
          shifts := update (back b).shifts (κ, l, i) (some y)
          plans := if (live && (pickOf ball o).isSome) then update (back b).plans x.kit (some ⟨x.attempt, (pickOf ball o).getD 0, D, v⟩) else (back b).plans })
        (n + 1, W ++ [opened A l x y o], ar ++ ar') =
        (unif Fp).bind fun D => (biased (.ofReal ((Flagged p).rate (b.covers x.attempt) (b.faces x.kit) ((pickOf ball o).getD 0) D))).bind fun v =>
          (spareWalk Prod.snd ball A l κ xs (i + 1) ((live && (pickOf ball o).isSome) && !v) { b with
            shifts := update b.shifts (κ, l, i) (some y)
            plans := if (live && (pickOf ball o).isSome) then update b.plans x.kit (some (x.attempt, (pickOf ball o).getD 0, D, v)) else b.plans }).bind
            fun w => .pure (back w.2.2, n + (xs.length + 1), W ++ opened A l x y o :: w.1, ar ++ (ar' ++ w.2.1)) := by
      simp only [lawWith_sample_seq]
      refine congrArg _ (funext fun D => congrArg _ (funext fun v => ?_))
      refine (congrArg (fun s => lawWith _ (walk A l κ xs _ _ s) _) (back_walk b _ _ x.kit (x.attempt, (pickOf ball o).getD 0, D, v)).symm).trans ?_
      rw [ih _ _ _ _ _ _ (by omega)]
      simp only [PMF.map, comp_def, List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1]
      rfl
    by_cases arm : (live && (b.covers x.attempt).2) = true
    · have arm' : (live && (back b).may x.attempt) = true := arm
      simp only [arm, arm', if_true, Option.elim_some, PMF.pure_map, PMF.pure_bind, Option.isSome_some, PMF.map_bind]
      exact tail _ _
    · have arm' : ¬ (live && (back b).may x.attempt) = true := arm
      simp only [arm, arm', if_false, Option.elim_none, PMF.pure_map, PMF.bind_map, Option.isSome_none, PMF.map_bind, Bool.false_eq_true, comp_def]
      exact congrArg _ (funext fun o => tail o [])

/-- The two states agree, and at most 16 attempts were opened for each call. -/
def Rel (s : Spare (Flagged p) p) (t : Sim p × ℕ × Armed) : Prop := t.1 = back s.sim ∧ t.2.2 = s.armed ∧ t.2.1 ≤ 16 * s.calls
variable (k : Public)
/-- The calls that open no attempt. -/
theorem plain_eq (C : Caps) {x : Ask p} (hx : ∀ l, x ≠ .complete l) (s : Spare (Flagged p) p) (n : ℕ) :
    ∃ u : PMF (x.Reply × Blind (Flagged p) p),
      through (veiled fun x (_ : Option (Spare (Flagged p) p)) => spareAnswer Prod.snd ball k x s) x none =
        u.map (fun r => ((r.1, []), some ⟨r.2, s.calls + 1, s.armed⟩)) ∧
      lawWith (fresh C ball) (simulate k x (back s.sim)) (n, [], s.armed) = u.map fun r => ((r.1, back r.2), n, [], s.armed) := by
  cases x with
  | complete l => exact absurd rfl (hx l)
  | key => exact ⟨.pure (some k, s.sim), by simp only [through, veiled, Ask.use, up, spareAnswer, blind, Fresh.pure_eq, PMF.monad_map_eq_map, PMF.pure_map]; rfl,
      by rw [PMF.pure_map]; rfl⟩
  | coin => exact ⟨.pure ((), s.sim), by simp only [through, veiled, Ask.use, up, spareAnswer, blind, Fresh.pure_eq, PMF.monad_map_eq_map, PMF.pure_map],
      by rw [PMF.pure_map]; rfl⟩
  | verdict a κ c D =>
    refine ⟨.pure ((s.sim.plans κ).bind fun π => if π.2.2.2 then some (s.sim.ahead a).response else none, s.sim), ?_, ?_⟩
    · simp only [through, veiled, Ask.use, up, spareAnswer, blind, Fresh.pure_eq, PMF.monad_map_eq_map, PMF.pure_map]; rfl
    · simp only [simulate, lawWith_pure, PMF.pure_map, back]
      cases s.sim.plans κ <;> rfl
  | nonce a v =>
    refine ⟨(unif (Fin 256 → Short)).bind fun e => (biased (.ofReal (most .three))).map fun b =>
      (e, { s.sim with covers := update s.sim.covers a (⟨v, e⟩, b) }), ?_, ?_⟩
    · simp only [through, veiled, Ask.use, up, spareAnswer, blind, Fresh.pure_eq, Fresh.seq_eq, PMF.monad_map_eq_map, PMF.pure_map, PMF.map_bind,
        PMF.bind_map, PMF.map_comp, comp_def]
      rfl
    · simp only [simulate, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.map_comp, comp_def, back_nonce]
      rfl
  | kit κ v =>
    refine ⟨(unif ((Fin p.seeds → Fp) × Dial)).map fun r => (r, { s.sim with faces := update s.sim.faces κ ⟨fun U => (v U, r.1 U), r.2⟩ }), ?_, ?_⟩
    · simp only [through, veiled, Ask.use, up, spareAnswer, blind, PMF.monad_map_eq_map, PMF.map_comp]; rfl
    · simp only [simulate, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  | plus κ l i =>
    refine ⟨(lookUp s.sim.shifts (κ, l, i)).map fun r => (r.1, { s.sim with shifts := r.2 }), ?_, ?_⟩
    · simp only [through, veiled, Ask.use, up, spareAnswer, blind, PMF.monad_map_eq_map, PMF.map_comp]; rfl
    · simp only [simulate, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  | mask a κ c =>
    refine ⟨(unif Fp).map fun D => ((s.sim.plans κ).elim D fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D, s.sim), ?_, ?_⟩
    · simp only [through, veiled, Ask.use, up, spareAnswer, blind, PMF.monad_map_eq_map, PMF.map_comp]; rfl
    · simp only [simulate, lawWith_map, lawWith_sample, PMF.map_comp]
      refine congrArg (PMF.map · (unif Fp)) (funext fun D => ?_)
      simp only [back, comp]
      cases s.sim.plans κ <;> rfl
  | commit a C' v =>
    refine ⟨(unif (Fin 16 → Out)).bind fun o => (unif (Vec 5 Fq)).bind fun e => (v.response C' a).bind fun z => (unif (Vec 6 Fq)).bind fun Ω =>
      .pure ((e, (if (s.sim.covers a).2 then pickOf ball o else none).elim Ω (fun c => image k.1.2 z - scale c k.2) - k.1.2.app e),
        { s.sim with ahead := update s.sim.ahead a ⟨o, pickOf ball o, modq z.1 - e⟩ }), ?_, ?_⟩
    · simp only [through, veiled, Ask.use, up, spareAnswer, Fresh.pure_eq, Fresh.seq_eq, PMF.monad_map_eq_map, PMF.pure_map, PMF.map_bind,
        Same.response_eq]
      rfl
    · simp only [simulate, lawWith_seq, lawWith_sample, law_picked, PMF.pure_bind, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_map, comp_def]
      rfl

variable {ball k} {N : Counts}
theorem step_le (ok : ∀ A w, Injective (p.rank A w)) (hA : Spread k.1.2) (x : Ask p) (s : Spare (Flagged p) p) (t : Sim p × ℕ × Armed) (i : Rel s t)
    (φ : x.Shown × Option (Spare (Flagged p) p) → ℝ≥0∞) (ψ : x.Shown × Sim p × ℕ × Armed → ℝ≥0∞) (lost : ∀ r, φ (r, none) = 0)
    (kept : ∀ r s' t', Rel s' t' → φ (r, some s') ≤ ψ (r, t')) :
    mean (through (veiled (spare (F := Flagged p) Prod.snd N ball k)) x (some s)) φ ≤ mean (spared N.caps (sparer p N) ball k x t) ψ := by
  obtain ⟨t, n, ar⟩ := t
  obtain ⟨rfl, rfl, hn⟩ : t = back s.sim ∧ ar = s.armed ∧ n ≤ 16 * s.calls := i
  rw [show spared N.caps (sparer p N) ball k x _ = _ from spared_eq (S := ruled p N) (start := ({} : Sim p)) (step := simulate) N.caps ball k x _, mean_map]
  by_cases go : s.calls < N.calls ∧ ∀ l, up x.use = .complete l → l.positions.length ≤ 16
  swap
  · simp only [through, veiled, spare, guarded, if_neg go, Common.mean_map', mean_pure', lost]; exact zero_le
  rcases Fresh.complete_or x with ⟨l, rfl⟩ | hx
  · have len := go.2 l rfl
    have lt := go.1
    simp only [through, veiled, spare, guarded, if_pos go, Common.mean_map']
    simp only [Ask.use, up, spareAnswer, simulate, mean_bind', mean_lawWith_sample_seq, List.take_of_length_le len]
    refine mean_mono _ fun κ _ => ?_
    by_cases g : ∃ i, s.sim.shifts (κ, l, i) ≠ none
    · rw [if_pos g, mean_pure', lost]; exact zero_le
    · rw [if_neg g, if_neg (show ¬ ∃ i, (back s.sim).shifts (κ, l, i) ≠ none from g), mean_lawWith_map, Counts.caps,
        law_walk ball ok hA l κ _ _ _ _ _ _ _ (by omega), mean_map, Common.mean_map']
      exact mean_mono _ fun w _ => kept _ _ _ ⟨rfl, rfl, by show n + _ ≤ 16 * (s.calls + 1); omega⟩
  · obtain ⟨u, a, b⟩ := plain_eq ball k N.caps hx s n
    have e : through (veiled (spare (F := Flagged p) Prod.snd N ball k)) x (some s) =
        through (veiled fun x (_ : Option (Spare (Flagged p) p)) => spareAnswer Prod.snd ball k x s) x none := by
      simp only [through, veiled, spare, guarded, if_pos go]
    rw [e, a, b, mean_map, mean_map]
    exact mean_mono _ fun r _ => kept _ _ _ ⟨rfl, rfl, by show n ≤ 16 * (s.calls + 1); omega⟩

/-- A win at a point that was not written, beside the simulator for any form and beside that of the statement. -/
theorem same (ok : ∀ A w, Injective (p.rank A w)) (hA : Spread k.1.2) (D : Prog (Ask p) Ask.Shown (Prop × Bytes × High)) :
    Run.odds ⟨_, veiled (spare (F := Flagged p) Prod.snd N ball k), some {}, Unwritten⟩ (lifted D) ≤
      Run.odds ⟨_, spared N.caps (sparer p N) ball k, (({} : Sim p), 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩ D := by
  have e : Run.odds ⟨_, veiled (spare (F := Flagged p) Prod.snd N ball k), some {}, Unwritten⟩ (lifted D) =
      Run.odds ⟨_, through (veiled (spare (F := Flagged p) Prod.snd N ball k)), some {}, Unwritten⟩ D := by
    simp only [Run.odds, lawWith_through, lifted]
  rw [e]
  refine odds_le_of_steps Rel (fun x r hr => ?_) (step_le ok hA) (fun a h => ?_) (fun a s t i h => ?_) D ⟨rfl, rfl, le_rfl⟩
  · simp only [through, veiled, spare, guarded, Fresh.pure_eq, PMF.monad_map_eq_map, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
  · obtain ⟨-, t, ht, -⟩ := h; cases ht
  · obtain ⟨w, t', ht, h⟩ := h
    cases ht
    exact ⟨w, i.2.1 ▸ h⟩

end LateApproval.Three
