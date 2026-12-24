import Refine.Nunatak.Proof.Check.Side
import Refine.Nunatak.Proof.CheckGf
/-! # The verifiers, and the claim on the check -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
open _root_.Nunatak.Engine.Check (Sent posOf given₁ given₂ posOf_sent)

variable {pr : List ℕ} {C : Coins R} {t l : List B} {k : ℕ} (L : Laws fi R)
include L
theorem first_level {f i₀} (V : nunatak.proof.First F B) (c : nunatak.proof.Coin F) (s : mldsa.keccak.Stream)
    (h : SideAt V.side true pr t l C (given₁ pr.sum (drawn R f i₀)) k) (ag : Agrees R fi C pr.length k c) 
    (p : Plenty R f i₀ (used pr.sum 5))
    (g : Gives s f (place R f i₀ (used pr.sum k))) (u0 : C.u0 = drawn R f i₀ (offset pr.sum 4)) :
    nunatak.proof.First.level fi V c s ⦃ r => match r.1 with
      | .Ok () => k < 5 ∧ ¬ WrongCoin R k c ∧ SideAt r.2.1.side true pr t l C (given₁ pr.sum (drawn R f i₀)) (k + 1) ∧
          Gives r.2.2 f (place R f i₀ (used pr.sum (k + 1)))
      | .Err e => SideAt r.2.1.side true pr t l C (given₁ pr.sum (drawn R f i₀)) 6 ∧
          r.2.2 = s ∧ (5 ≤ k ∧ e = .Order ∨ k < 5 ∧ WrongCoin R k c ∧ e = wrongAbort k c) ⦄ := by
  have wipe := wipe_spec L
  have ended := ended_spec
  have op := open_spec L V.side h c ag
  have one : nunatak.proof.First.step fi V c s ⦃ r V' s' =>
      (∃ e, r = .Err e ∧ V' = V ∧ s' = s ∧ (5 ≤ k ∧ e = .Order ∨ k < 5 ∧ WrongCoin R k c ∧ e = wrongAbort k c)) ∨
      r = .Ok () ∧ k < 5 ∧ ¬ WrongCoin R k c ∧ SideAt V'.side true pr t l C (given₁ pr.sum (drawn R f i₀)) (k + 1) ∧
        Gives s' f (place R f i₀ (used pr.sum (k + 1))) ⦄ := by
    unfold nunatak.proof.First.step
    step with op as ⟨r, S, hr⟩
    rcases hr with ⟨⟨a, rfl⟩ | ⟨a, b, rfl⟩, rfl⟩ | ⟨lt, x, o, n, rfl, hn⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, a]
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, a, b]
    have hd := o.fixed.2.2.2.2.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [used, if_pos (by omega)] at g
    have last : decide (i = nunatak.params.LEVELS) = decide (k = 4) := by
      have := levels_val
      exact decide_eq_decide.2 ⟨fun e => by rw [e] at hi; omega, fun e => UScalar.eq_of_val_eq (by omega)⟩
    have fresh := fresh_spec L _ (decide (k = 4)) s g p fun e => by
      obtain rfl : k = 4 := by simpa using e
      rw [used_five]; omega
    rw [last]
    step with fresh as ⟨z, s₁, wz, ez, g₁⟩
    have drawn' := drawn_spec L _ n s₁ g₁ p (by
      rw [hn]
      by_cases e : k = 4
      · subst e; exact (used_five _).ge
      · simpa [e] using used_le (n := pr.sum) (show k < 4 by omega))
    step with drawn' as ⟨x', s₂, hx, g₂⟩
    have close := close_spec L S o lt x'.deref z (by simpa [hn] using hx) (fun y _ => by simp [given₁]) wz
      (fun e => by subst e; rw [ez rfl, if_pos rfl, u0])
    step with close as ⟨S', hS⟩
    step with wipe
    refine .inr ⟨lt, x, hS, ?_⟩
    rw [hn] at g₂
    by_cases e : k = 4
    · subst e; exact g₂
    · simpa [e, used_step (show k < 4 by omega)] using g₂
  unfold nunatak.proof.First.level
  step with one as ⟨r, V', s', hr⟩
  rcases hr with ⟨e, rfl, rfl, rfl, he⟩ | ⟨rfl, hr⟩
  · step with ended as ⟨i, hi⟩
    exact ⟨h.ended hi, he⟩
  · exact .ret hr
theorem second_level {f j₀} (V : nunatak.proof.Second F B) (msgs : Fin 5 → ℕ → R.E) (c : nunatak.proof.Coin F)
    (x : Slice U8) (s : mldsa.keccak.Stream) (h : SideAt V.side false pr t l C (given₂ pr.sum msgs) k)
    (ag : Agrees R fi C pr.length k c) (p : Plenty R f j₀ 1) (g : Gives s f (place R f j₀ (if k = 5 then 1 else 0)))
    (v0 : C.v0 = drawn R f j₀ 0) : nunatak.proof.Second.level fi V c x s ⦃ r => match r.1 with
      | .Ok () => ∃ h : k < 5, ¬ WrongCoin R k c ∧ Readable (R := R) pr.sum k (bytes x.val) ∧
          SideAt r.2.1.side false pr t l C
            (given₂ pr.sum (Function.update msgs ⟨k, h⟩ (readVals (R := R) (bytes x.val)))) (k + 1) ∧
          Gives r.2.2 f (place R f j₀ (if k + 1 = 5 then 1 else 0))
      | .Err e => SideAt r.2.1.side false pr t l C (given₂ pr.sum msgs) 6 ∧ r.2.2 = s ∧
          (5 ≤ k ∧ e = .Order ∨ k < 5 ∧ ¬ Readable (R := R) pr.sum k (bytes x.val) ∧ e = .Malformed ∨
            k < 5 ∧ Readable (R := R) pr.sum k (bytes x.val) ∧ WrongCoin R k c ∧ e = wrongAbort k c) ⦄ := by
  have wipe := wipe_spec L
  have ended := ended_spec
  have h' := h
  obtain ⟨-, hn, -, -, hd, cap, -⟩ := h'
  have one : nunatak.proof.Second.step fi V c x s ⦃ r V' s' =>
      (∃ e, r = .Err e ∧ V' = V ∧ s' = s ∧ (5 ≤ k ∧ e = .Order ∨ k < 5 ∧ ¬ Readable (R := R) pr.sum k (bytes x.val) ∧ e = .Malformed ∨
        k < 5 ∧ Readable (R := R) pr.sum k (bytes x.val) ∧ WrongCoin R k c ∧ e = wrongAbort k c)) ∨
      r = .Ok () ∧ ∃ h : k < 5, ¬ WrongCoin R k c ∧ Readable (R := R) pr.sum k (bytes x.val) ∧ SideAt V'.side false pr t l C
        (given₂ pr.sum (Function.update msgs ⟨k, h⟩ (readVals (R := R) (bytes x.val)))) (k + 1) ∧
        Gives s' f (place R f j₀ (if k + 1 = 5 then 1 else 0)) ⦄ := by
    unfold nunatak.proof.Second.step
    split
    · rename_i d
      exact .ret (.inl ⟨_, rfl, rfl, rfl, .inl ⟨hd ▸ levels_val ▸ d, rfl⟩⟩)
    rename_i d
    have lt : k < 5 := by have : ¬ 5 ≤ V.side.done.val := levels_val ▸ d; omega
    have sent := sent_spec V.side.slots (hn ▸ cap.1)
    rw [hn] at sent
    step with sent as ⟨v, hv⟩
    have at' := sent_at v hv V.side.done (by omega)
    step with at' as ⟨n, e⟩
    rw [hd] at e
    have read := read_spec L x n (by have := count_le cap.1 lt; omega)
    step with read as ⟨r, hr⟩
    have good : Readable (R := R) pr.sum k (bytes x.val) ↔ x.val.length = R.size * n.val ∧
        ∀ p < n.val, R.dec (((bytes x.val).drop (R.size * p)).take R.size) ≠ none := by simp [Readable, e]
    cases r with
    | Err a =>
      obtain ⟨bad, rfl⟩ := hr
      have := good.not.2 bad
      simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, lt, this]
    | Ok y =>
      obtain ⟨ok₁, ok₂, hy⟩ := hr
      have ok' := good.2 ⟨ok₁, ok₂⟩
      have h₂ : SideAt V.side false pr t l C
          (given₂ pr.sum (Function.update msgs ⟨k, lt⟩ (readVals (R := R) (bytes x.val)))) k :=
        h.congr (.refl _ _) fun j hj => funext fun z => by
          simp only [given₂, dif_pos (show j < 5 by omega)]
          rw [Function.update_of_ne (by simp; omega)]
      have op := open_spec L V.side h₂ c ag
      have take : nunatak.proof.Second.take fi V c y.deref s ⦃ r V' s' =>
          WrongCoin R k c ∧ r = .Err (wrongAbort k c) ∧ V' = V ∧ s' = s ∨ r = .Ok () ∧ ¬ WrongCoin R k c ∧ SideAt V'.side false pr t l C
            (given₂ pr.sum (Function.update msgs ⟨k, lt⟩ (readVals (R := R) (bytes x.val)))) (k + 1) ∧
            Gives s' f (place R f j₀ (if k + 1 = 5 then 1 else 0)) ⦄ := by
        unfold nunatak.proof.Second.take
        step with op as ⟨r, S, hr⟩
        rcases hr with ⟨⟨a, -⟩ | ⟨-, b, rfl⟩, rfl⟩ | ⟨-, w, o, m, rfl, -⟩
        · omega
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, b]
        have hd := o.fixed.2.2.2.2.1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        step as ⟨i, hi⟩
        rw [if_neg (by omega)] at g
        have last : decide (i = nunatak.params.LEVELS) = decide (k = 4) := by
          have := levels_val
          exact decide_eq_decide.2 ⟨fun e => by rw [e] at hi; omega, fun e => UScalar.eq_of_val_eq (by omega)⟩
        have fresh := fresh_spec L 0 (decide (k = 4)) s g p fun _ => Nat.one_pos
        rw [last]
        step with fresh as ⟨z, s₁, wz, ez, g₁⟩
        have close := close_spec L S o lt y.deref z (by simpa [e] using hy) (fun y _ => by simp [given₂, lt]) wz
          (fun e => by subst e; rw [ez rfl, v0]; rfl)
        step with close as ⟨S', hS⟩
        exact .inr ⟨w, hS, by simpa using g₁⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with take as ⟨r, V', s', hr⟩
      step with wipe
      rcases hr with ⟨a, rfl, rfl, rfl⟩ | ⟨rfl, a, b, d⟩
      exacts [.inl ⟨_, rfl, rfl, rfl, .inr (.inr ⟨lt, ok', a, rfl⟩)⟩, .inr ⟨rfl, lt, a, ok', b, d⟩]
  unfold nunatak.proof.Second.level
  step with one as ⟨r, V', s', hr⟩
  rcases hr with ⟨e, rfl, rfl, rfl, he⟩ | ⟨rfl, hr⟩
  · step with ended as ⟨i, hi⟩
    exact ⟨h.ended hi, he⟩
  · exact .ret hr
omit L in
theorem past {d : Usize} : d ≥ nunatak.params.LEVELS ↔ 5 ≤ d.val := levels_val ▸ Iff.rfl
omit L in
theorem ended_eq : nunatak.proof.ENDED = ok 6#usize := by
  obtain ⟨i, e, h⟩ := spec_imp_exists ended_spec
  rw [e, UScalar.eq_of_val_eq (show i.val = (6#usize).val from h)]
omit L in
theorem checked_eq {ρ : F} (h : fi.is_node ρ = ok true) : nunatak.proof.checked fi ρ = ok (.Err .Malformed) := by
  simp [nunatak.proof.checked, h, ct.open]
omit L in
theorem open_eq {S : nunatak.proof.Side F B} {ρ : F} (h : fi.is_node ρ = ok true) (a : 1 ≤ S.done.val) (b : S.done.val < 5) :
    nunatak.proof.Side.open fi S (.Point ρ) = ok (.Err .Malformed, S) := by
  have := levels_val
  unfold nunatak.proof.Side.open
  rw [if_neg (past.not.2 (by show ¬ 5 ≤ S.done.val; omega)), if_neg fun e => by rw [e] at a; exact absurd a (by decide)]
  simp [nunatak.proof.point_of, checked_eq h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem second_refuses {first g} (S : nunatak.proof.Side F B) (h : SideAt S first pr t l C g k) {ρ : F} (n : fi.is_node ρ = ok true)
    (a : 1 ≤ k) (b : k < 5) (x : Slice U8) (s) :
    nunatak.proof.Second.step fi ⟨S⟩ (.Point ρ) x s ⦃ r => r = (.Err .Malformed, ⟨S⟩, s) ⦄ := by
  obtain ⟨-, hn, -, -, hd, cap, -⟩ := h
  have wipe := wipe_spec L
  have := levels_val
  unfold nunatak.proof.Second.step
  rw [if_neg (past.not.2 (by show ¬ 5 ≤ S.done.val; omega))]
  have sent := sent_spec S.slots (hn ▸ cap.1)
  rw [hn] at sent
  step with sent as ⟨v, hv⟩
  have at' := sent_at v hv S.done (by omega)
  step with at' as ⟨m, e⟩
  rw [hd] at e
  have read := read_spec L x m (by have := count_le cap.1 b; omega)
  step with read as ⟨r, hr⟩
  cases r with
  | Err e =>
    obtain ⟨-, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok y =>
    have take : nunatak.proof.Second.take fi ⟨S⟩ (.Point ρ) y.deref s = ok (.Err .Malformed, ⟨S⟩, s) := by
      simp [nunatak.proof.Second.take, open_eq n (hd ▸ a) (hd ▸ b), core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, take, Std.uncurry_apply_pair]
    step with wipe
omit L in
/-- **The check.** -/
theorem checks : Checks := fun fi R L =>
  { plan := plan_spec, sent := sent_spec, fits := fun _ => fits, accept := accept_spec L
    prover_new := prover_new L
    prover_level := fun P _ _ _ _ _ c s₁ s₂ _ _ _ _ => prover_level L P c s₁ s₂
    first_new := fun shape u l C g cap wu wl => by
      have new := side_new L shape u l true C g cap wu wl
      unfold nunatak.proof.First.new
      step with new as ⟨r, hr⟩
      cases r <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
    first_level := fun V _ _ _ _ _ c s _ _ => first_level L V c s
    first_finish := fun V _ _ _ _ _ _ _ ρ h w e u0 => spec_mono (finish_spec L V.side h ρ w e) fun r hr => by
      cases r
      · rw [if_pos rfl, if_pos rfl, u0] at hr; exact hr
      · exact hr
    second_new := fun shape u l C g cap wu wl => by
      have new := side_new L shape u l false C g cap wu wl
      unfold nunatak.proof.Second.new
      step with new as ⟨r, hr⟩
      cases r <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
    second_level := fun V _ _ _ _ msgs _ c x s _ _ => second_level L V msgs c x s
    second_finish := fun V _ _ _ _ _ _ ρ h w e => spec_mono (finish_spec L V.side h ρ w e) fun r hr => by
      cases r <;> exact hr
    prover_ended := fun P _ _ _ _ _ c s₁ s₂ h a => by
      have := levels_val
      have := h.2.2.1
      unfold nunatak.proof.Prover.level
      rw [if_pos (past.2 (by omega))]
    side_ended := fun S _ _ _ _ _ _ _ c x s h a => by
      have := levels_val
      have := h.2.2.2.2.1
      have d : S.done >= nunatak.params.LEVELS := past.2 (by omega)
      simp [nunatak.proof.First.level, nunatak.proof.First.step, nunatak.proof.Side.open, nunatak.proof.Second.level,
        nunatak.proof.Second.step, d, ended_eq, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    prover_refuses := fun P _ _ _ _ _ ρ s₁ s₂ h a b n => by
      have := levels_val
      have hd := h.2.2.1
      have m : nunatak.proof.Prover.message fi P (.Point ρ) s₁ s₂ = ok (.Err .Malformed, P, s₁, s₂) := by
        unfold nunatak.proof.Prover.message
        rw [if_neg fun e => by rw [← hd, e] at a; exact absurd a (by decide)]
        simp [nunatak.proof.point_of, checked_eq n, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      unfold nunatak.proof.Prover.level
      rw [if_neg (past.not.2 (by omega))]
      simp [m, ended_eq]
    side_refuses := fun S _ _ _ _ _ _ k ρ x s h n => by
      have hd := h.2.2.2.2.1
      refine ⟨fun a b => ⟨?_, ?_⟩, fun e => ?_⟩
      · simp [nunatak.proof.First.level, nunatak.proof.First.step, open_eq n (hd ▸ a) (hd ▸ b), ended_eq,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · obtain ⟨r, e, rfl⟩ := spec_imp_exists (second_refuses L S h n a b x s)
        simp [nunatak.proof.Second.level, e, ended_eq]
      · have d : S.done = nunatak.params.LEVELS := UScalar.eq_of_val_eq (by rw [hd, e, levels_val])
        simp [nunatak.proof.First.finish, nunatak.proof.Second.finish, nunatak.proof.Side.finish, d, checked_eq n,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    finish_early := fun S _ _ _ _ _ _ k ρ h n => by
      have d : S.done ≠ nunatak.params.LEVELS := fun e => n (by rw [← h.2.2.2.2.1, e, levels_val])
      simp [nunatak.proof.First.finish, nunatak.proof.Second.finish, nunatak.proof.Side.finish, d] }

end Refine.Nunatak.Check
