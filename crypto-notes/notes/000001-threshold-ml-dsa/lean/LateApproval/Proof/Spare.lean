import LateApproval.Proof.Spare.Holds

/-! # The response first, for flagged attempts -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Function Classical MoulinTables MoulinTables.Swap
open MoulinCores (Chal bits smoothFactor Good redraw one_le_smoothFactor)
open scoped ENNReal
namespace Flagged
variable {F : Form} {p : Profile} {flag : F.Cover → Bool} {N : Counts} {ball : Seed → Out} {k : Public} {u : Early F p} {μ : PMF (Name → Vec 5 Fq)}

theorem step_le (good : Good k.1.2) (zero : ∀ r φ c D, flag r = false → F.rate r φ c D ≤ 0) (x : Use F p) (n : Name → Vec 5 Fq) (arm : Armed)
    (h : Holds flag ball k u μ) (f : x.Shown × Option (Early F p) → ℝ≥0∞) (g : x.Shown × Option (Spare F p) → ℝ≥0∞) (f0 : ∀ r, f (r, none) = 0)
    (hf : ∀ r u' μ' j, Holds flag ball k u' μ' → f (r, some u') ≤ Swap.weight N u' * mean μ' fun m => g (r, some (shadow flag ball u' j m))) :
    mean (ahead flag N ball k (coinTest F) x (some u)) f ≤
      Swap.weight N u * mean μ fun m => mean (spare flag N ball k x (some (shadow flag ball u (n, arm) m))) g := by
  simp only [ahead, guarded]
  split_ifs with ok
  swap
  · simp only [pure, mean_pure, f0, zero_le]
  have runs (m) : spare flag N ball k x (some (shadow flag ball u (n, arm) m)) =
      spareAnswer flag ball k x ⟨pr ball u (resp flag u.seen n m), u.seen.calls, arm⟩ := if_pos ⟨ok.2, by rintro l rfl; exact ok.1.2.2.1⟩
  simp only [runs]
  clear runs
  have plain (d : PMF x.Reply) (s : x.Reply → Seen F p) (t : x.Reply → (Name → Vec 5 Fq) → Blind F p)
      (e : ∀ r, (s r).lists = u.seen.lists ∧ (s r).home = u.seen.home ∧ (s r).commits = u.seen.commits ∧ (s r).tries = u.seen.tries ∧
        (s r).calls = u.seen.calls + 1) (c : ∀ r a, u.seen.commits a ≠ none → (s r).covers a = u.seen.covers a)
      (e' : ∀ r ∈ d.support, ∀ m, pr ball { u with seen := s r } m = t r m) :
      mean d (fun r => f ((r, []), some { u with seen := s r })) ≤
        Swap.weight N u * mean μ fun m => mean d fun r => g ((r, []), some ⟨t r (resp flag u.seen n m), u.seen.calls + 1, arm⟩) := by
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨h', q⟩ := h.same (e r).1 (e r).2.1 (e r).2.2.1 (c r)
    refine (hf _ _ μ (n, arm) h').trans_eq ?_
    simp only [shadow, e' r hr, q, Swap.weight, (e r).2.2.2.1, (e r).2.2.2.2]
  cases x with
  | key =>
    simpa only [aheadAnswer, spareAnswer, earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, pure, mean_pure, Option.map_some] using
      plain (.pure (some k)) (u.seen.note .key ·) (fun _ m => pr ball u m) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ => rfl) fun _ _ _ => rfl
  | coin a =>
    simpa only [aheadAnswer, spareAnswer, earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, pure, mean_pure, Option.map_some] using
      plain (.pure ()) (u.seen.note (.coin a) ·) (fun _ m => pr ball u m) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ => rfl) fun _ _ _ => rfl
  | nonce a v =>
    simpa only [aheadAnswer, spareAnswer, earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, Option.map_some] using
      plain (F.coverLaw v) (u.seen.note (.nonce a v) ·) (fun r m => { pr ball u m with covers := update (pr ball u m).covers a r })
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun r b hb => update_of_ne (fun z : b = a => h.covered b hb (by rw [z]; exact ok.1)) ..) fun r _ m => by
          have : (u.seen.note (.nonce a v) r).cover = update u.seen.cover a r := funext fun b => by
            by_cases z : b = a <;> simp [Seen.cover, Seen.note, Seen.after, z]
          simp only [pr, mk, this]; rfl
  | kit a v =>
    simpa only [aheadAnswer, spareAnswer, earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, Option.map_some] using
      plain (F.faceLaw v) (u.seen.note (.kit a v) ·) (fun r m => { pr ball u m with faces := update (pr ball u m).faces a r })
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ => rfl) fun r _ m => by
          have : (u.seen.note (.kit a v) r).face = update u.seen.face a r := funext fun b => by
            by_cases z : b = a <;> simp [Seen.face, Seen.note, Seen.after, z]
          simp only [pr, mk, this]; rfl
  | plus κ l i =>
    have e : lookUp u.seen.shifts (κ, l, i) = (u.seen.plus κ l i).map fun y => (y, update u.seen.shifts (κ, l, i) (some y)) := by
      rw [lookUp, Seen.plus]
      cases z : u.seen.shifts (κ, l, i) with
      | none => simp only [Option.elim, PMF.monad_map_eq_map]; congr!
      | some y => simp only [Option.elim, pure, PMF.pure_map, ← z, update_eq_self]
    have := plain (u.seen.plus κ l i) (u.seen.note (.plus κ l i) ·) (fun r m => { pr ball u m with shifts := update u.seen.shifts (κ, l, i) (some r) })
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ => rfl) fun r _ m => rfl
    simp only [aheadAnswer, spareAnswer, earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, Option.map_some]
    dsimp only [pr, mk] at this ⊢
    simpa only [e, mean_map] using this
  | mask a κ c =>
    let d (D : F.M) := (u.plans κ).elim D fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D
    have := plain ((unif F.M).map d) (u.seen.note (.mask a κ c) ·) (fun _ m => pr ball u m) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ => rfl)
      fun _ _ _ => rfl
    have e (D m) : ((pr ball u m).plans κ).elim D (fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D) = d D := by
      simp only [pr, mk, forget, d]; cases u.plans κ <;> rfl
    simpa only [aheadAnswer, spareAnswer, earlyAnswer, blind, PMF.monad_map_eq_map, mean_map, e] using this
  | commit a v =>
    have lt : N.tries - u.seen.tries = N.tries - (u.seen.tries + 1) + 1 := by have := ok.1.2.2.1; omega
    let u' (o e Ω) : Early F p := { u with seen := u.seen.note (.commit a v) (e, Ω - k.1.2.app e), values := update u.values a o }
    let t (m o y) : Spare F p := ⟨{ pr ball u (resp flag u.seen n m) with
      ahead := update (pr ball u (resp flag u.seen n m)).ahead a ⟨o, pickOf ball o, y⟩ }, u.seen.calls + 1, arm⟩
    have prs (o e Ω m y) {i : DecidableEq Name} :
        pr ball (u' o e Ω) (@update _ _ i m a y) = { pr ball u m with ahead := update (pr ball u m).ahead a ⟨o, pickOf ball o, y⟩ } := by
      simp only [pr, mk, u', Blind.mk.injEq]
      refine ⟨rfl, rfl, funext fun b => ?_, trivial, rfl⟩
      by_cases z : b = a <;> simp [chal, Seen.note, Seen.after, z]
    have key (o e Ω P r y') : mean (redraw a P μ) (fun m => g (r, some (shadow flag ball (u' o e Ω) (update n a y', arm) m))) =
        mean μ fun m => mean P fun y => g (r, some (t m o (if flag (u.seen.cover a) then y else y'))) := by
      rw [mean_redraw]
      refine congrArg _ (funext fun m => congrArg _ (funext fun y => ?_))
      rw [shadow, resp_commit]
      exact congrArg (fun s => g (r, some ⟨s, u.seen.calls + 1, arm⟩)) (by convert prs o e Ω _ _ (i := inferInstance))
    have w (o e Ω) : Swap.weight N (u' o e Ω) = .ofReal smoothFactor ^ (N.tries - (u.seen.tries + 1)) := rfl
    have right (m) : spareAnswer flag ball k (.commit a v) ⟨pr ball u (resp flag u.seen n m), u.seen.calls, arm⟩ = (unif _).bind fun o =>
        (unif _).bind fun e => (v.response F.row).bind fun z => (unif _).bind fun Ω => .pure (((e, (if flag (u.seen.cover a) then pickOf ball o else none).elim Ω
          (fun c => image k.1.2 z - scale c k.2) - k.1.2.app e), []), some (t m o (modq z.1 - e))) := rfl
    simp only [aheadAnswer, right, earlyAnswer, lateAnswer, bind, pure, mean_bind, PMF.monad_map_eq_map, mean_map, mean_pure, Option.map_some]
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun o _ => ?_
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun e _ => ?_
    rw [Swap.weight, lt, pow_succ, mul_assoc]
    cases c : (if flag (u.seen.cover a) then pickOf ball o else none) with
    | none =>
      have one (z : Pair) (Ω) : f (((e, Ω - k.1.2.app e), []), some (u' o e Ω)) ≤ .ofReal smoothFactor ^ (N.tries - (u.seen.tries + 1)) *
          mean μ fun m => g (((e, Ω - k.1.2.app e), []), some (t m o (modq z.1 - e))) := by
        refine (hf _ (u' o e Ω) _ (update n a (modq z.1 - e), arm) (h.commit ok.1 o _
          ((pickOf ball o).elim (.pure (modq z.1 - e)) (mix k (u' o e Ω).seen a)) fun c' z => by rw [z, Option.elim_some])).trans_eq ?_
        rw [w, key]
        cases fl : flag (u.seen.cover a)
        · simp only [Bool.false_eq_true, if_false, mean_const]
        · simp only [fl, if_true] at c
          simp only [c, Option.elim, mean_pure, if_true]
      refine (mean_const (v.response F.row) _).ge.trans ((mean_mono _ fun z _ => mean_mono _ fun Ω _ => one z Ω).trans ?_)
      simp only [mean_mul, Option.elim]
      refine mul_le_mul_right (le_trans ?_ (le_mul_of_one_le_left' one_le_factor)) _
      rw [mean_comm μ]
      exact mean_mono _ fun z _ => (mean_comm _ _ _).le
    | some c' =>
      have fl : flag (u.seen.cover a) = true := by by_contra z; simp [z] at c
      rw [if_pos fl] at c
      refine (mean_mono _ fun Ω _ => hf _ (u' o e Ω) _ (update n a 0, arm) (h.commit ok.1 o _ (mix k (u' o e Ω).seen a c') fun c'' z => by
        rw [Option.some.inj (z.symm.trans c)])).trans ?_
      simp only [w, mean_mul, key, fl, if_true, Option.elim, mean_const]
      refine mul_le_mul_right ?_ _
      rw [mean_comm, ← mean_mul]
      refine mean_mono _ fun m _ => ?_
      have := first ok.1.2.2.2.2 good (scale c' k.2) fun Ω Z => g (((e, Ω - k.1.2.app e), []), some (t m o (modq Z.1 - e)))
      have cm (Ω) : (u' o e Ω).seen.commit a = (v, e, Ω - k.1.2.app e) := by
        simp only [u', Seen.commit, Seen.note, Seen.after, update_self, Option.getD_some]
      simp only [mix, cell, cm, sub_add_cancel, mean_bind, PMF.monad_map_eq_map, mean_map]
      exact this
  | complete l =>
    have right (m) : spareAnswer flag ball k (.complete l) ⟨pr ball u (resp flag u.seen n m), u.seen.calls, arm⟩ = (unif _).bind fun κ =>
        if u.seen.Guessed κ l then .pure ((κ, []), none) else
          (spareWalk flag ball k.1.2 l κ l.positions 0 true (mk ball u (resp flag u.seen n m) u.seen.shifts (forget u.plans))).map fun w =>
            ((κ, w.1), some ⟨w.2.2, u.seen.calls + 1, arm ++ w.2.1⟩) := by
      simp only [spareAnswer]; congr!
    simp only [aheadAnswer, right, bind, mean_bind]
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun κ _ => ?_
    split_ifs with gs
    · simp only [pure, mean_pure, f0, zero_le]
    obtain ⟨na, nk⟩ := nodup_items ok.1.2.2.2.1
    simp only [PMF.monad_map_eq_map, mean_map]
    refine walk_le zero u l κ _ (resp flag u.seen n) l.positions 0 true u.plans u.seen.shifts μ na nk h.marked (fun x hx =>
      ⟨(ok.1.2.2.2.2 x hx).1, by_contra fun z => ?_, fun c hc => h.rel.fresh _ c hc fun κ' π e => (h.rel.unplanned ok.1 hx e).1⟩) _
      (fun w => g ((κ, w.1), some ⟨w.2.2, u.seen.calls + 1, arm ++ w.2.1⟩)) fun w μ' a lw mk' =>
        (hf _ _ μ' (n, arm ++ a) ⟨h.rel.complete ok.1 κ lw, h.covered, mk'⟩).trans_eq ?_
    · obtain ⟨π, e⟩ := Option.ne_none_iff_exists'.1 z
      exact (h.rel.unplanned ok.1 hx e).2 rfl
    · have : fill κ l u.seen.shifts 0 w.2.1 = (u.seen.note (.complete l) κ w.2.1).shifts := funext fun z => by
        simp [fill_eq, Seen.note, Seen.after]
      rw [this]; rfl
  | verdict a κ c D =>
    simp only [aheadAnswer, spareAnswer, earlyAnswer, blind, pure, PMF.monad_map_eq_map, mean_map, mean_pure]
    cases z : (u.plans κ).bind (·.2.2.2) with
    | none =>
      have e (m) : ((pr ball u m).plans κ).bind (fun π => if π.2.2.2 then some ((pr ball u m).ahead a).response else none) = none := by
        simp only [pr, mk, forget]
        cases y : u.plans κ with
        | none => rfl
        | some π => simp [show π.2.2.2 = none by simpa [y] using z]
      simp only [Seen.finish, pure, mean_pure, e]
      exact hf _ _ μ (n, arm) ⟨h.rel.verdict ok.1 none (.inl ⟨rfl, rfl⟩), h.covered, h.marked⟩
    | some y =>
      obtain ⟨π, hπ, hy⟩ := Option.bind_eq_some_iff.1 z
      obtain ⟨-, e, at₀, ps, pk⟩ := id ok.1
      obtain ⟨cm, t, i, at₁, pk', -⟩ := h.rel.planned κ π hπ
      obtain ⟨rfl, rfl, rfl⟩ := At.unique at₁ at₀
      obtain rfl : π.2.1 = c := Option.some.inj (Option.some.inj (pk'.symm.trans pk))
      have inv := h.rel.waits κ π y hπ hy fun t' i' a' => (At.unique at₀ a').1 ▸ ps
      have e (m) : ((pr ball u (resp flag u.seen n m)).plans κ).bind
          (fun π' => if π'.2.2.2 then some ((pr ball u (resp flag u.seen n m)).ahead π.1).response else none) = some (m π.1) := by
        simp [pr, mk, forget, hπ, hy, resp, cm, h.marked κ π hπ (by simp [hy])]
      have fin : u.seen.finish k π.1 π.2.1 (some y) = (cell k u.seen π.1 π.2.1 y).map some := by
        simp only [Seen.finish, cell, PMF.monad_map_eq_map, PMF.map_comp]; rfl
      simp only [e, fin, mean_map]
      rw [← inv, mean_redraw, mean_comm μ, ← mean_mul]
      refine mean_mono _ fun r _ => (hf _ _ _ (n, arm) ⟨h.rel.verdict ok.1 (some r) (.inr ⟨nofun, by simp [outcome, z], .pure r, rfl⟩),
        h.covered, h.marked⟩).trans_eq ?_
      simp only [mean_redraw, mean_pure, update_self]
      rfl
end Flagged
open Flagged

theorem stepSpare : StepSpare := by
  intro F p flag N ball k good zero D
  have h := sim_kept (L := ahead (p := p) flag N ball k (coinTest F)) (E := spare flag N ball k) (shadow flag ball) (Holds flag ball k) (Swap.weight N)
    (fun _ => one_le_pow₀ one_le_factor) (fun x r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr])
    (fun x u μ j h => step_le good zero x j.1 j.2 h) D {} (.pure 0) (0, []) ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, fun _ h => (h rfl).elim, nofun⟩
  have s := one_le_smoothFactor
  have e : shadow flag ball ({} : Early F p) (0, []) 0 = {} := by
    rw [shadow, show resp flag ({} : Early F p).seen 0 0 = 0 from funext fun _ => ite_self _]; rfl
  rw [mean_pure, e] at h
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (mean_ind_ne_top _ _)) h
  unfold Swap.weight at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), mean_ind, mean_ind] at h
  exact h

end LateApproval
