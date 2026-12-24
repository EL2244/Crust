import MoulinHelped.Adaptive.Proof.PlainView
import MoulinHelped.Adaptive.Proof.SolveSpeech
import MoulinHelped.Adaptive.Static.Proof.Redraw.Delta
/-! # A move of the kept values that moves the outputs gives a solution -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {D : Finset (Party G)} {j : Party G} {X : Scene G}

theorem solves_around (hc : ChecksKept) (h : Due D j X) (hk : X.d.task.slots = 0) (u : Vals) (total : OutputShares)
    (audited : ∀ c ∈ (X.d.reply 3).audited, ∀ g < 2816, u (2816 * c + g) = 0)
    (modP : ∀ U : Dealt, (∀ n < X.P.kept, U true n = (u n).1) → ∀ x k, ((X.P.course X.d).out.shared x k).linear U = (total x k).1)
    (modQ : ∀ x k, (total x k).2 = match x with
      | .tieMask => if X.d.task.attempts = 0 ∧ k < 1301 then (u k).2 else 0
      | .nonce τ => if (X.κ.revealed τ).isSome ∧ k < 2816 then (u (2816 * candidateOf X.d.task (X.d.reply 3) τ + k)).2 else 0
      | .macKeys => let n := if X.d.task.attempts = 0 then (1301, 1328) else (5632 * X.d.task.attempts, X.d.task.macCount.2)
        if k < n.2 then (u (n.1 + k)).2 else 0
      | .tagTest => if X.d.task.attempts = 0 ∧ k < 112 then (u (2629 + k)).2 else 0
      | _ => 0) :
    Solves D j X.crew X.d X.κ total (around X.P (X.P.course X.d) u) := by
  letI := Bad.of D
  have E := h.plain hk; have hn := h.plan.2; have F := E.fits
  obtain ⟨y₀, R⟩ := shapes G X h.okD E hn
  obtain ⟨⟨γ, tr⟩, far, lists⟩ := Scene.course_spec h.okD E hn
  generalize X.P.course X.d = y at tr far lists modP
  obtain ⟨γ₀, tr₀⟩ := R.trace
  obtain ⟨eo, es, -⟩ : y₀.out = y.out ∧ y₀.seen = y.seen ∧ γ₀ = γ := by simpa using tr₀.symm.trans tr
  have cnt := Scene.count_eq E hn
  have p := F.parts
  intro i hi T e
  have hD := (mem_sdiff.1 hi).2
  have kept : i ∈ X.d.task.dealtTo true := by simpa [Task.dealtTo, hn] using (mem_sdiff.1 hi).1
  generalize hδ : around X.P y u = δ
  have δt : δ true = blinded (X.P.kept, X.P.keptModQ) y.r₀ u := by rw [← hδ]; rfl
  have δf : δ false = blinded (X.P.signs + X.P.masks + 8 * X.P.quads, 0) y.r₀ (ofP (plainMove X.P y fun n => (u n).1)) := by rw [← hδ]; rfl
  have say (T n) : speech D X.crew X.d T e i n = X.says i n (holds D X.crew X.d T e i) := by rw [speech, Scene.says, h.plan.1]
  have pts (b) (hb : i ∈ X.d.task.dealtTo b) : X.P.points X.d.task i (holds D X.crew X.d (T + shift D j X.d δ) e i) b =
      X.P.points X.d.task i (holds D X.crew X.d T e i) b +
        (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • δ b := by
    have c : cut (X.P.count X.d.task b) (δ b) = δ b := by
      cases b
      · rw [cnt.2, δf]; exact cut_blinded (_, 0) _ _
      · rw [cnt.1, δt]; exact cut_blinded (_, _) _ _
    rw [← c]; exact (shift_moves h hk T δ b hD).2 hb
  simp only [say]
  generalize holds D X.crew X.d (T + shift D j X.d δ) e i = o' at pts ⊢
  generalize holds D X.crew X.d T e i = o at pts ⊢
  generalize zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i = B at pts ⊢
  have low {n} (lt : n < 5632 * X.d.task.attempts) : δ true n = u n :=
    Prod.ext (by rw [δt]; exact blinded_fst _ _ _ (by dsimp only; omega)) (by rw [δt]; exact blinded_snd _ _ _ (by dsimp only; omega))
  refine ⟨fun n => lists i n _ _ ?_, ?_, fun _ => ?_⟩
  · obtain ⟨coins, ends⟩ := hc X.P y (fun n => (u n).1) (fun b n => (δ b n).1) F.sized far (es ▸ R.below)
      (fun n lt => by rw [δt]; exact blinded_fst _ _ _ lt) fun n lt => by rw [δf]; exact blinded_fst _ _ _ lt
    have whole (hd : i ∈ X.d.task.dealers) : X.P.vals X.d.task i o' = X.P.vals X.d.task i o + B.1 • ((fun b n => (δ b n).1) - 0) :=
      funext fun b => funext fun n => by simp [Plan.vals, pts b ((dealer_mem_seats E.ok hd b).2 (.inr hn))]
    have fit (b n) (hb : i ∈ X.d.task.dealtTo b) (z : fitSum n y.r₀ (δ b) = 0) :
        fitSum n y.r₀ (X.P.points X.d.task i o' b) = fitSum n y.r₀ (X.P.points X.d.task i o b) := by
      rw [pts b hb, ← fitSumL_apply, ← fitSumL_apply, map_add, map_smul, fitSumL_apply _ _ (δ b), z, smul_zero, add_zero]
    refine ⟨?_, fit true _ kept (by rw [δt, fit_blinded]), fun hd => ⟨?_, fit false _ hd (by rw [δf, cnt.2]; exact fit_blinded _ _ _)⟩⟩
    · by_cases hd : i ∈ X.d.task.dealers
      · refine ⟨fun n lt => ?_, ?_⟩
        · rw [whole hd, (X.P.coin_affine n).move, coins n lt, sub_self, smul_zero, add_zero]
        · have z (n) : (δ false n).2 = 0 := by rw [δf, blinded_plain]
          rw [pts false hd, wide_add, wide_smul, Prod.snd_add]
          simp [wide, z, Pi.zero_def.symm]
      · have zero (o : PartyState G) : X.P.points X.d.task i o false = 0 := if_neg hd
        exact ⟨fun n _ => by simp [Plan.coin, Plan.quad, read, cell, Plan.vals, zero], by rw [zero, zero]⟩
    · simp only [lastThree] at ends ⊢
      rw [whole hd, (X.P.ends_affine ..).move, ends, sub_self, smul_zero, add_zero]
  · obtain ⟨len, m, y', ψ, A, -, -, -, form⟩ := Scene.forms h.okD E hn 4
    simp only [form, show (4 : ℕ) ≠ 3 by omega, if_false]
    split_ifs
    swap
    · rfl
    simp only [Plan.audit, Plan.cx_plain hk, Task.audits_plain hk]
    refine congrArg (cut _) (funext fun g => sum_congr rfl fun n hn' => ?_)
    have lt : n / 2816 < ((X.d.reply 3).audited.sort (· ≤ ·)).length := by
      have := mem_range.1 (mem_filter.1 hn').1
      rw [length_sort, R.audited.1]; omega
    have mem : ((X.d.reply 3).audited.sort (· ≤ ·)).getD (n / 2816) 0 ∈ (X.d.reply 3).audited := by
      rw [List.getD_eq_getElem _ _ lt]; exact (mem_sort _).1 (List.getElem_mem lt)
    have := mem_range.1 (R.audited.2 mem)
    have r := Nat.mod_lt n (show 0 < 2816 by omega)
    rw [pts true kept, Pi.add_apply, Pi.smul_apply, low (by omega), audited _ mem _ r, smul_zero, add_zero]
  · funext x k
    let U : Dealt := fun b n => if i ∈ X.d.task.dealtTo b then (δ b n).1 else 0
    have whole : X.P.vals X.d.task i o' = B.1 • U +ᵥ X.P.vals X.d.task i o := funext fun b => funext fun n => by
      by_cases hb : i ∈ X.d.task.dealtTo b
      · simp [Plan.vals, pts b hb, U, hb, add_comm]
      · simp [Plan.vals, Plan.points, U, hb]
    have lin := modP U (fun n lt => by simp only [U, if_pos kept, δt]; exact blinded_fst _ _ _ lt) x k
    simp only [Pi.add_apply, Pi.smul_apply, R.out, eo]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, smul_eq_mul, Prod.fst_mul]
      rw [whole, AffineMap.map_vadd, map_smul, lin, vadd_eq_add, smul_eq_mul, add_comm]
    · simp only [Prod.snd_add, smul_eq_mul, Prod.snd_mul, modQ, R.told, eo, pts true kept, Pi.add_apply, Pi.smul_apply]
      cases x with
      | tieMask =>
        dsimp only
        split_ifs with a
        · rw [δt, blinded_snd _ _ _ (by have := p.2.2.2.1 a.1; dsimp only; omega)]
        · simp
      | nonce τ =>
        dsimp only
        split_ifs with a
        · have lt := (R.nx τ (eo ▸ a.1)).1
          have len := lives_length (Scene.audited_plain E R)
          have m : candidateOf X.d.task (X.d.reply 3) τ ∈ lives X.d.task (X.d.reply 3) := by
            rw [live_eq, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have := (mem_lives.1 m).1
          rw [Task.cands_plain hk] at this
          rw [low (by omega)]
        · simp
      | macKeys =>
        dsimp only
        split_ifs with a b b
        · rw [δt, blinded_snd _ _ _ (by have := p.2.2.2.1 a; dsimp only at b ⊢; omega)]
        · simp
        · rw [δt, blinded_snd _ _ _ (by have := p.2.2.2.2 a; dsimp only at b ⊢; omega)]
        · simp
      | tagTest =>
        dsimp only
        split_ifs with a
        · rw [δt, blinded_snd _ _ _ (by have := p.2.2.2.1 a.1; have := a.2; dsimp only; omega)]
        · simp
      | _ => simp
end MoulinHelped.Adaptive.Patch
