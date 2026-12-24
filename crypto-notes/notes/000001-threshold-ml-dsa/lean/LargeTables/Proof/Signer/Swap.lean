import LargeTables.Proof.Signer.Swap.Keeps

/-! # The response first (hop 7) -/
noncomputable section
namespace LargeTables.Signer.Swap
open MoulinTables MoulinTables.Swap
open Common Common.KeyOnly Function Classical
open MoulinCores (Chal bits smoothFactor Good redraw redraw_redraw redraw_comm one_le_smoothFactor)
open scoped ENNReal
variable {F : Form} {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public} {u : Early F p} {μ : PMF (Name → Vec 5 Fq)}

theorem Rel.commit (h : Rel ball k u μ) {Q a v} (hc : u.seen.Rules Q (.commit a v)) (o) (r : Vec 5 Fq × Vec 6 Fq) (P : PMF (Vec 5 Fq))
    (hP : ∀ c, pickOf ball o = some c → P = mix k (u.seen.note (.commit a v) r) a c) :
    Rel ball k { u with seen := u.seen.note (.commit a v) r, values := update u.values a o } (redraw a P μ) := by
  have ne {κ π} (e : u.plans κ = some π) : π.1 ≠ a := fun z => (h.planned κ π e).1 (z ▸ hc.2.1)
  have cm {b} (hb : b ≠ a) : (u.seen.note (.commit a v) r).commit b = u.seen.commit b := by
    simp only [Seen.commit, Seen.note, Seen.after, update_of_ne hb]
  refine ⟨h.passed, fun κ π e => ⟨?_, (h.planned κ π e).2⟩, h.once, fun b c hb no => ?_, fun κ π z e y pend => ?_⟩
  · simpa only [Seen.note, Seen.after, update_of_ne (ne e)] using (h.planned κ π e).1
  · by_cases z : b = a
    · subst z
      rw [← hP c (by simpa [chal, Seen.note, Seen.after] using hb), redraw_redraw]
    · have : mix k (u.seen.note (.commit a v) r) b c = mix k u.seen b c := by unfold mix cell; rw [cm z]
      rw [this, redraw_comm z, h.fresh b c (by simpa only [chal, Seen.note, Seen.after, update_of_ne z] using hb) no]
  · have : cell k (u.seen.note (.commit a v) r) π.1 = cell k u.seen π.1 := by unfold cell; rw [cm (ne e)]
    rw [this, redraw_comm (ne e), h.waits κ π z e y pend]

theorem one_le_factor : 1 ≤ ENNReal.ofReal smoothFactor := ENNReal.one_le_ofReal.2 one_le_smoothFactor
theorem step (good : Good k.1.2) (x : Use F p) (h : Rel ball k u μ) (f : x.Shown × Option (Early F p) → ℝ≥0∞) (g : x.Shown × Blind F p → ℝ≥0∞)
    (f0 : ∀ r, f (r, none) = 0) (hf : ∀ r u' μ', Rel ball k u' μ' → f (r, some u') ≤ weight N u' * mean μ' fun m => g (r, pr ball u' m)) :
    mean (early N ball k (coinTest F) True x (some u)) f ≤ weight N u * mean μ fun m => mean (blind ball k x (pr ball u m)) g := by
  simp only [early, guarded]
  split_ifs with ok
  swap
  · simp only [pure, mean_pure, f0, zero_le]
  have plain (d : PMF x.Reply) (s : x.Reply → Seen F p) (t : x.Reply → (Name → Vec 5 Fq) → Blind F p)
      (e : ∀ r, (s r).lists = u.seen.lists ∧ (s r).home = u.seen.home ∧ (s r).commits = u.seen.commits ∧ (s r).tries = u.seen.tries)
      (e' : ∀ r ∈ d.support, ∀ m, pr ball { u with seen := s r } m = t r m) :
      mean d (fun r => f ((r, []), some { u with seen := s r })) ≤ weight N u * mean μ fun m => mean d fun r => g ((r, []), t r m) := by
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun r hr => (hf _ _ μ (h.same (e r).1 (e r).2.1 (e r).2.2.1)).trans_eq ?_
    simp only [e' r hr, weight, (e r).2.2.2]
  cases x with
  | key =>
    simpa only [earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, pure, mean_pure, Option.map_some] using
      plain (.pure (some k)) (u.seen.note .key ·) (fun _ m => pr ball u m) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ _ => rfl
  | coin n =>
    simpa only [earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, pure, mean_pure, Option.map_some] using
      plain (.pure ()) (u.seen.note (.coin n) ·) (fun _ m => pr ball u m) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ _ => rfl
  | nonce a v =>
    simpa only [earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, Option.map_some] using
      plain (F.coverLaw v) (u.seen.note (.nonce a v) ·) (fun r m => { pr ball u m with covers := update (pr ball u m).covers a r })
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun r _ m => by
          have : (u.seen.note (.nonce a v) r).cover = update u.seen.cover a r := funext fun b => by
            by_cases z : b = a <;> simp [Seen.cover, Seen.note, Seen.after, z]
          simp only [pr, mk, this]; rfl
  | kit a v =>
    simpa only [earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, Option.map_some] using
      plain (F.faceLaw v) (u.seen.note (.kit a v) ·) (fun r m => { pr ball u m with faces := update (pr ball u m).faces a r })
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun r _ m => by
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
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun r _ m => rfl
    simp only [earlyAnswer, lateAnswer, blind, PMF.monad_map_eq_map, mean_map, Option.map_some]
    dsimp only [pr, mk] at this ⊢
    simpa only [e, mean_map] using this
  | mask a κ c =>
    let d (D : F.M) := (u.plans κ).elim D fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D
    have := plain ((unif F.M).map d) (u.seen.note (.mask a κ c) ·) (fun _ m => pr ball u m) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ _ => rfl
    have e (D m) : ((pr ball u m).plans κ).elim D (fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D) = d D := by
      simp only [pr, mk, forget, d]; cases u.plans κ <;> rfl
    simpa only [earlyAnswer, blind, PMF.monad_map_eq_map, mean_map, e] using this
  | commit a v =>
    have lt : N.tries - u.seen.tries = N.tries - (u.seen.tries + 1) + 1 := by have := ok.1.2.2.1; omega
    let u' (o e Ω) : Early F p := { u with seen := u.seen.note (.commit a v) (e, Ω - k.1.2.app e), values := update u.values a o }
    have prs (o e Ω m y) {i : DecidableEq Name} : pr ball (u' o e Ω) (@update _ _ i m a y) = { pr ball u m with ahead := update (pr ball u m).ahead a ⟨o, pickOf ball o, y⟩ } := by
      simp only [pr, mk, u', Blind.mk.injEq]
      refine ⟨rfl, rfl, funext fun b => ?_, trivial, rfl⟩
      by_cases z : b = a <;> simp [chal, Seen.note, Seen.after, z]
    have key (o e Ω P r) : mean (redraw a P μ) (fun m => g (r, pr ball (u' o e Ω) m)) = mean μ fun m => mean P fun y =>
        g (r, { pr ball u m with ahead := update (pr ball u m).ahead a ⟨o, pickOf ball o, y⟩ }) := by
      rw [mean_redraw]; exact congrArg _ (funext fun m => congrArg _ (funext fun y => congrArg (fun t => g (r, t)) (by convert prs o e Ω m y (i := inferInstance))))
    have w (o e Ω) : weight N (u' o e Ω) = .ofReal smoothFactor ^ (N.tries - (u.seen.tries + 1)) := rfl
    simp only [earlyAnswer, lateAnswer, blind, bind, pure, mean_bind, PMF.monad_map_eq_map, mean_map, mean_pure, Option.map_some]
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun o _ => ?_
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun e _ => ?_
    rw [weight, lt, pow_succ, mul_assoc]
    cases c : pickOf ball o with
    | none =>
      refine (mean_mono _ fun Ω _ => hf _ (u' o e Ω) _ (h.commit ok.1 o _ ((v.response F.row).map fun z => modq z.1 - e) (by simp [c]))).trans ?_
      simp only [w, mean_mul, key, mean_map, c, Option.elim]
      refine mul_le_mul_right (le_trans ?_ (le_mul_of_one_le_left' one_le_factor)) _
      rw [mean_comm]
      exact mean_mono _ fun m _ => (mean_comm _ _ _).le
    | some c' =>
      refine (mean_mono _ fun Ω _ => hf _ (u' o e Ω) _ (h.commit ok.1 o _ (mix k (u' o e Ω).seen a c') fun c'' z => by
        rw [Option.some.inj (z.symm.trans c)])).trans ?_
      simp only [w, mean_mul, key, c, Option.elim, mean_const]
      refine mul_le_mul_right ?_ _
      rw [mean_comm, ← mean_mul]
      refine mean_mono _ fun m _ => ?_
      have := first ok.1.2.2.2.2 good (scale c' k.2) fun Ω Z =>
        g (((e, Ω - k.1.2.app e), []), { pr ball u m with ahead := update (pr ball u m).ahead a ⟨o, some c', modq Z.1 - e⟩ })
      have cm (Ω) : (u' o e Ω).seen.commit a = (v, e, Ω - k.1.2.app e) := by simp only [u', Seen.commit, Seen.note, Seen.after, update_self, Option.getD_some]
      simp only [mix, cell, cm, sub_add_cancel, mean_bind, PMF.monad_map_eq_map, mean_map]
      exact this
  | complete l =>
    simp only [earlyAnswer, blind, bind, mean_bind, PMF.monad_map_eq_map, mean_map, List.take_of_length_le ok.1.2.2.1]
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun κ _ => ?_
    split_ifs with gs
    · simp only [pure, mean_pure, f0, zero_le]
    obtain ⟨na, nk⟩ := nodup_items ok.1.2.2.2.1
    rw [mean_map]
    refine walk_le u l κ _ l.positions 0 true u.plans u.seen.shifts μ (fun j _ => by_contra fun z => gs ⟨j, z⟩) na nk (fun x hx =>
      ⟨(ok.1.2.2.2.2 x hx).1, by_contra fun z => ?_, fun c hc => h.fresh _ c hc fun κ' π e => (h.unplanned ok.1 hx e).1⟩) _
      (fun w => g ((κ, w.1), w.2)) (f0 _) fun w μ' lw => (hf _ _ μ' (h.complete ok.1 κ lw)).trans_eq ?_
    · obtain ⟨π, e⟩ := Option.ne_none_iff_exists'.1 z
      exact (h.unplanned ok.1 hx e).2 rfl
    · have : fill κ l u.seen.shifts 0 w.2.1 = (u.seen.note (.complete l) κ w.2.1).shifts := funext fun z => by
        simp [fill_eq, Seen.note, Seen.after]
      rw [this]; rfl
  | verdict a κ c D =>
    simp only [earlyAnswer, blind, pure, PMF.monad_map_eq_map, mean_map, mean_pure]
    cases z : (u.plans κ).bind (·.2.2.2) with
    | none =>
      have e (m) : ((pr ball u m).plans κ).bind (fun π => if π.2.2.2 then some ((pr ball u m).ahead a).response else none) = none := by
        simp only [pr, mk, forget]
        cases y : u.plans κ with
        | none => rfl
        | some π => simp [show π.2.2.2 = none by simpa [y] using z]
      simp only [Seen.finish, pure, mean_pure, e]
      exact hf _ _ μ (h.verdict ok.1 none (.inl ⟨rfl, rfl⟩))
    | some y =>
      obtain ⟨π, hπ, hy⟩ := Option.bind_eq_some_iff.1 z
      obtain ⟨-, e, at₀, ps, pk⟩ := id ok.1
      obtain ⟨-, t, i, at₁, pk', -⟩ := h.planned κ π hπ
      obtain ⟨rfl, rfl, rfl⟩ := At.unique at₁ at₀
      obtain rfl : π.2.1 = c := Option.some.inj (Option.some.inj (pk'.symm.trans pk))
      have inv := h.waits κ π y hπ hy fun t' i' a' => (At.unique at₀ a').1 ▸ ps
      have e (m) : ((pr ball u m).plans κ).bind (fun π' => if π'.2.2.2 then some ((pr ball u m).ahead π.1).response else none) = some (m π.1) := by
        simp [pr, mk, forget, hπ, hy]
      have fin : u.seen.finish k π.1 π.2.1 (some y) = (cell k u.seen π.1 π.2.1 y).map some := by
        simp only [Seen.finish, cell, PMF.monad_map_eq_map, PMF.map_comp]; rfl
      simp only [e, fin, mean_map]
      rw [← inv, mean_redraw, mean_comm μ, ← mean_mul]
      refine mean_mono _ fun r _ => (hf _ _ _ (h.verdict ok.1 (some r) (.inr ⟨nofun, by simp [outcome, z], .pure r, rfl⟩))).trans_eq ?_
      simp only [mean_redraw, mean_pure, update_self]
      rfl

end LargeTables.Signer.Swap
namespace LargeTables.Signer
open Common LargeTables.Signer.Swap MoulinCores
open MoulinTables.Swap (sim_le)

theorem stepSwap : StepSwap := by
  intro F p N ball k good D
  have h := sim_le (L := early (p := p) N ball k (MoulinTables.coinTest F) True) (E := blind ball k) (pr ball) (Rel ball k) (weight N)
    (fun _ => one_le_pow₀ one_le_factor) (fun x r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]) (fun x u μ h => step good x h) D {} (.pure 0)
    ⟨nofun, nofun, nofun, nofun, nofun⟩
  have s := one_le_smoothFactor
  have e : pr ball ({} : Early F p) 0 = {} := rfl
  rw [mean_pure, e] at h
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (mean_ind_ne_top _ _)) h
  unfold Swap.weight at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), mean_ind, mean_ind] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s (by omega)) ENNReal.toReal_nonneg)

end LargeTables.Signer
