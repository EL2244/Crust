import Gyre.Party.Many.Proof.SeedShape
/-! # How a move changes the processes, and where its reply reads a session seed -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Member Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {K : ℕ} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder} {wide : Bool}
  {ids : Fin p.N → Seed} {v : Vault K}

def Kept (x : Pr p) : Prop := Fine x ∧ ers x.member.1 = x.member.1
def Later (x y : Pr p) : Prop := (y.record = x.record ∧ y.member.1.me = x.member.1.me) ∧
  (¬ Waits x.member.1 → ¬ Waits y.member.1 ∧ y.member.1.batch = x.member.1.batch) ∧ (Shown x.member.1 → Shown y.member.1)
theorem drawn_step {x : Member} (f : Fit x) (e : ers x = x) (c a) (w : Wallet p) (R me b) :
    let y := x.step (Drawn.oracles κ K ids g v c a w R) H E Ends (some me) b
    ers y.2 = y.2 ∧ Fit y.2 ∧ y.2.me = x.me ∧ (y.1 = pure (6 :: zeros 32) → Shown y.2) ∧ (Shown x → Shown y.2) ∧
      (¬ Waits x → ¬ Waits y.2 ∧ y.2.batch = x.batch) := by
  have := own_step (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (ids := ids) (v := v) f c a w R me b
  rw [e] at this
  obtain ⟨a1, a2, a3, -, -, -, a6, -, a4, a5⟩ := this
  refine ⟨a1.symm, a3, a6, a2.2, a4, fun h => ?_⟩
  split at a5
  · exact absurd ⟨_, ‹_›⟩ h
  · exact absurd ⟨_, ‹_›⟩ h
  · exact ⟨waits_not.2 a5.1, a5.2.1⟩
theorem join_kept {c a R me task j held y} {w : Wallet p} (h : join (Drawn.oracles κ K ids g v c a w R) me task j [] held [] = some y) : ers y.1 = y.1 := by
  unfold join at h; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl := Option.some.inj h; rfl
/-- A move leaves the processes, adds a waiting one, or changes one. -/
theorem apply_procs (x : Move p) {s : Drawn.State p} (C : ∀ (n : ℕ) y, s.procs[n]? = some y → Kept y) (e : Draw p) :
    let s' := (apply κ K g H E Ends dec wide ids v x s e).2
    s'.procs = s.procs ∨ (∃ y, s'.procs = s.procs ++ [y] ∧ Kept y ∧ Waits y.member.1) ∨
      ∃ n y y', s.procs[n]? = some y ∧ s'.procs = s.procs.set n y' ∧ Kept y' ∧ Later y y' ∧
        (Waits y.member.1 → Waits y'.member.1 ∨ ∃ b, x = .deliver n b) := by
  by_cases hx : Still x
  · exact .inl (still_procs hx e)
  cases x <;> first | exact (hx trivial).elim | skip
  case join j c job =>
    simp only [apply]
    cases s.slot j _ with
    | none => exact .inl rfl
    | some a =>
      dsimp only [Option.elim]; split
      swap; exact .inl rfl
      rename_i hi
      cases hy : join _ _ _ _ _ _ _ with
      | none => exact .inl rfl
      | some y => exact .inr (.inl ⟨_, rfl, ⟨(join_fine hi.2.1 hy).1, join_kept hy⟩, (join_fine (w := ⟨0, 0, 0, 0, 0⟩) hi.2.1 hy).2.1⟩)
  case deliver n b =>
    simp only [apply]; split; exact .inl rfl
    cases h : s.procs[n]? with
    | none => exact .inl rfl
    | some y =>
      obtain ⟨k1, k2⟩ := C n y h
      obtain ⟨a1, a2, a3, -, a4, a5⟩ := drawn_step (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (ids := ids) (v := v) k1.fit k2 y.record y.slot
        (if Waits y.member.1 then { y.member.2 with keys := fun l => e (.key l), coins := fun l => e (.coin l), seed := e .session } else y.member.2)
        (fun y => e (.sign y)) (mine κ ids y.party) b
      exact .inr (.inr ⟨n, y, _, h, rfl, ⟨{ k1 with fit := a2.take none, me := a3.le.trans k1.me }, congrArg (fun z : Member => { z with stored := none }) a1⟩,
        ⟨⟨rfl, a3⟩, a5, a4⟩, fun _ => .inr ⟨b, rfl⟩⟩)
  case approve n ctx m =>
    simp only [apply]; split; exact .inl rfl
    cases h : s.procs[n]? with
    | none => exact .inl rfl
    | some y =>
      dsimp only [Option.elim]; split
      swap; exact .inl rfl
      cases s.stored _ _ _ with
      | none => exact .inl rfl
      | some _ =>
        obtain ⟨k1, k2⟩ := C n _ h
        exact .inr (.inr ⟨n, _, _, h, rfl, ⟨{ k1 with fit := k1.fit.approve .. }, congrArg (fun z : Member => z.approve _ ctx m) k2⟩,
          ⟨⟨rfl, rfl⟩, fun h => ⟨h, rfl⟩, id⟩, .inl⟩)
theorem oracles_seed (c a) (w : Wallet p) (σ R) : Drawn.oracles κ K ids g v c a { w with seed := σ } R = Drawn.oracles κ K ids g v c a w R := rfl
theorem apply_deliver {n b} {s : Drawn.State p} {y} (hb : ¬ Shut s b) (hy : s.procs[n]? = some y) (e : Draw p) :
    apply κ K g H E Ends dec wide ids v (.deliver n b) s e =
      let w := wal y.member.2 (Waits y.member.1) (fun l => e (.key l)) fun l => e (.coin l)
      let σ := if Waits y.member.1 then e .session else y.member.2.seed
      let Y := y.member.1.step (Drawn.oracles κ K ids g v y.record y.slot w fun y => e (.sign y)) H E Ends (some (mine κ ids y.party)) b
      let z := Y.2.takeShare ((s.held y.slot).map (·.held))
      let new := (Y.2.takeShare none).1.toList; let kept := z.1.filter fun h => ¬ s.had (·.sharing) y.party h.1.sharing.name
      (kept.elim (patch (List.ofFn σ) Y.1) (pure ·.2), { s with
        procs := s.procs.set n { y with member := (z.2, { w with seed := σ }) }
        disk := s.disk ++ new.map fun h => ⟨y.party, y.slot, h.1, y.record, h.1.sharing.name, Many.Fit κ ids y.record⟩
        gone := if kept.isSome then s.gone else new.map (fun _ => s.disk.length) ++ s.gone }) := by
  have : (if Waits y.member.1 then { y.member.2 with keys := fun l => e (.key l), coins := fun l => e (.coin l), seed := e .session } else y.member.2) =
      { wal y.member.2 (Waits y.member.1) (fun l => e (.key l)) fun l => e (.coin l) with
        seed := if Waits y.member.1 then e .session else y.member.2.seed } := by
    unfold wal; split <;> rfl
  simp only [apply, if_neg hb, hy, Option.elim, this, oracles_seed]
theorem state_eq (x : Move p) (s : Drawn.State p) (e c : Draw p) :
    reseed 0 (apply κ K g H E Ends dec wide ids v x s (mend e c)).2 = reseed 0 (apply κ K g H E Ends dec wide ids v x s e).2 := by
  cases x
  case deliver n b =>
    by_cases hb : Shut s b
    · simp only [apply, if_pos hb]
    cases hy : s.procs[n]? with
    | none => simp only [apply, if_neg hb, hy, Option.elim]
    | some y => simp only [apply_deliver hb hy, mend, reseed, List.mapIdx_set]; rfl
  all_goals simp only [apply, mend]
theorem reply_eq (x : Move p) {s : Drawn.State p} (C : ∀ (n : ℕ) y, s.procs[n]? = some y → Kept y) (e c c' : Draw p) (f f' : ℕ → Seed32)
    (h : ∀ n b y, x = .deliver n b → s.procs[n]? = some y → (∃ y' ∈ (apply κ K g H E Ends dec wide ids v x s e).2.procs[n]?, Shown y'.member.1) →
      if Waits y.member.1 then c .session = c' .session else f n = f' n) :
    (apply κ K g H E Ends dec wide ids v x (reseed f s) (mend e c)).1 = (apply κ K g H E Ends dec wide ids v x (reseed f' s) (mend e c')).1 := by
  by_cases hx : Still x
  · refine (congrArg Prod.fst (apply_still (s := s) hx _ (reseed f s).procs)).trans
      (Eq.trans ?_ (congrArg Prod.fst (apply_still (s := s) hx _ (reseed f' s).procs)).symm)
    cases x <;> first | exact hx.elim | simp only [apply, mend]
  cases x <;> first | exact (hx trivial).elim | skip
  case join j c job =>
    simp only [apply, mend, show ∀ f, (reseed f s).slot = s.slot from fun _ => rfl, show ∀ f, (reseed f s).held = s.held from fun _ => rfl,
      show ∀ f, taskOf wide (reseed f s) = taskOf wide s from fun _ => rfl, show ∀ f, (reseed f s).procs.length = s.procs.length from fun _ => by simp [reseed]]
    cases s.slot j _ with
    | none => rfl
    | some a =>
      simp only [Option.elim_some]; split
      · generalize join _ _ _ _ _ _ _ = o; cases o <;> rfl
      · rfl
  case approve n ctx m =>
    simp only [apply, reseed_get]; split; rfl
    cases s.procs[n]? with
    | none => rfl
    | some y =>
      obtain ⟨j, a, c, job, y, w⟩ := y
      cases job with
      | keygen | reshare => rfl
      | sign name =>
        show ((s.stored _ j name).elim _ _ : _ × _).1 = ((s.stored _ j name).elim _ _ : _ × _).1; cases s.stored _ j name <;> rfl
  case deliver n b =>
    by_cases hb : Shut s b
    · have hb' (f) : Shut (reseed f s) b := hb
      simp only [apply, if_pos (hb' _)]
    have hb' (f) : ¬ Shut (reseed f s) b := hb
    cases hy : s.procs[n]? with
    | none => simp only [apply, if_neg (hb' _), reseed_get, hy, Option.elim, Option.map_none]
    | some y =>
      obtain ⟨k1, k2⟩ := C n y hy
      have lt := (List.getElem?_eq_some_iff.1 hy).1
      have h := h n b y rfl hy
      have r (f : ℕ → Seed32) : (reseed f s).procs[n]? = some (sow (f n) y) := by rw [reseed_get, hy]; rfl
      have d := (drawn_step (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (ids := ids) (v := v) k1.fit k2 y.record y.slot
        (wal y.member.2 (Waits y.member.1) (fun l => e (.key l)) fun l => e (.coin l)) (fun y => e (.sign y)) (mine κ ids y.party) b).2.2.2.1
      simp only [apply_deliver hb hy, List.getElem?_set_self lt, Option.mem_def, Option.some.injEq, exists_eq_left'] at h
      simp only [apply_deliver (hb' _) (r _), mend, wal_seed, show ∀ f, (reseed f s).held = s.held from fun _ => rfl,
        show ∀ f, (reseed f s).had = s.had from fun _ => rfl]
      generalize Member.step _ _ _ _ _ _ _ = Y at h d ⊢
      refine congrArg (Option.elim _ · _) ?_
      unfold patch; split
      · have := h (d ‹_›); split <;> rename_i w <;> simp only [w, if_true, if_false] at this <;> rw [this]
      · rfl
end Gyre.Party.Many.Seeds
