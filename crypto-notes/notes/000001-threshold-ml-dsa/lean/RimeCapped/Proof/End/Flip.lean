import RimeCapped.Proof.End.Keeps
import RimeCapped.Proof.Basics
/-! # The flip of one coin

Wins at an input that the attempt j wrote and never flagged are bounded by wins at an input that it aimed at and did not write. -/
noncomputable section
namespace RimeCapped.End
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} {a : Rho × Mat} {img : Vec 6 Fq → Vec 6 Fq} {j : ℕ}

def Heads (j : ℕ) (u : Joint S) (_ y : Bytes) : Prop := y ∉ u.s.flagged ∧ (u.s.written y).isSome ∧ u.owner y = some j
def Tails (j : ℕ) (u : Joint S) (_ y : Bytes) : Prop := u.s.written y = none ∧ u.owner y = some j
theorem mem_finish {f : Forgery} {s : Sim.State ρ} {T : Table} {r} (h : r ∈ (lawWith hro (finish a f s) T).support) (v : r.1.2.2) :
    ¬ s.lost ∧ ∃ w, r.1.2.1 = r.1.1 ++ w1Encode w := by
  unfold finish at h
  cases e : s.key <;> rw [e] at h
  · rw [mem_lawWith_pure.1 h] at v; exact v.elim
  · simp only [Option.elim_some, mem_lawWith_seq, mem_lawWith_pure] at h
    obtain ⟨x, -, y, -, rfl⟩ := h
    exact ⟨v.1, _, rfl⟩
theorem val_none {E : Joint S → Bytes → Bytes → Prop} {x : Joint S × Table} (h : ¬ x.1.s.lost → ∀ mu y, ¬ E x.1 mu y) (f : Forgery) :
    val a img E (.ret f) x = 0 := by
  rw [val_ret, mean_ind_eq_zero]
  exact fun r hr v => h (mem_finish hr v.1).1 _ _ v.2

variable (hp : ∀ c, ρ.passes c → Peak ρ.P c)
include hp
theorem Sound.step {x : Joint S × Table} (h : Sound x) {c r} (hr : r ∈ (step a img c x).support) : Sound r.2 :=
  h.move (move_of_mem hp h.loaded hr)
theorem val_void (p : Core.Player ρ) {x : Joint S × Table} (hs : Sound x) (h : Void j x.1) : val a img (Heads j) p x = 0 := by
  rw [val_eq]
  refine le_antisymm (mean_le _ fun r hr => le_of_eq ?_) bot_le
  have k := lawWith_inv (Inv := fun x => Sound x ∧ Void j x.1)
    (fun c x h r hr => ⟨h.1.step hp hr, h.2.move h.1 (move_of_mem hp h.1.loaded hr)⟩) p ⟨hs, h⟩ r hr
  refine val_none (fun l mu y e => ?_) _
  obtain f | f := (k.2.resolve_left l).2.2 y e.2.2
  · exact e.1 f
  · have := e.2.1; rw [f] at this; cases this

theorem after {y o} (hy : y.length ≠ 48) (p : Core.Player ρ) : ∀ (u : Joint S) T, Sound (u, T) → After j y o u →
    val a img (Heads j) p (u, T) ≤ val a img (Tails j) p (unwrite y o (arms j none none u, T)) := by
  induction p with
  | ret f =>
    intro u T _ h
    rw [val_ret, val_ret]
    refine le_trans ?_ (finish_unwrite a (u := arms j none none u) h.written f T
      fun d => ind (d.2.2 ∧ Tails j (blank y (arms j none none u)) d.1 d.2.1)).ge
    refine mean_mono _ fun r _ => ind_mono fun v => ⟨v.1, ?_, v.2.2.2⟩
    rw [h.owner _ v.2.2.2]; exact update_self _ _ _
  | draw l k ih => intro u T hs h; rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b u T hs h
  | ask c k ih =>
    intro u T hs h
    rw [val_ask, val_ask]
    have void (v : ∀ r ∈ (step a img c (u, T)).support, Void j r.2.1) {z} :
        (mean (step a img c (u, T)) fun r => val a img (Heads j) (k r.1) r.2) ≤ z :=
      mean_le _ fun r hr => (val_void hp _ (hs.step hp hr) (v r hr)).trans_le bot_le
    by_cases hc : ∀ i aim, c = .reveal i aim → aimedAt a.2 i aim u.s ≠ some y
    swap
    · push Not at hc
      obtain ⟨i, aim, rfl, e⟩ := hc
      obtain ⟨v, I, mu, r, -, -, -, e, -⟩ := step_aim a img e T
      refine void fun r hr => ?_
      rw [e] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
      exact .inl (by simp [Joint.aimed, h.met])
    by_cases hf : c = .flag j → ∀ v ∈ u.s.attempts j, ∀ I y', v.stage = .aimed I y' → ¬ ∃ z ∈ v.coin, ρ.admits I z.2
    swap
    · simp only [Classical.not_imp, not_forall, not_not] at hf
      obtain ⟨rfl, v, ev, I, y', es, f⟩ := hf
      refine void fun r hr => ?_
      rw [step_flag, show u.s.attempts j = some v from ev] at hr
      simp only [Option.elim_some, es, if_pos f] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      refine .inr ⟨h.drawn, forall_update (fun v hv => .inr (h.stage v hv).1) fun _ => .inr id, fun z hz => .inl ?_⟩
      rw [h.owner z hz, ← (h.stage v ev).2.2 I y' es]; exact List.mem_cons_self
    have b : Blind j none a.2 c u := ⟨h.drawn, fun aim _ => Option.eq_none_iff_forall_ne_some.2 fun y' e => by
        obtain ⟨v, -, -, -, ev, f, -⟩ := step_aim a img e T
        exact (h.stage v ev).1 f,
      fun e v ev I y' es => ⟨hf e v ev I y' es, by simp⟩, fun _ v ev => (h.stage v ev).2.1⟩
    rw [step_unwrite a img hp hs.loaded (u := arms j none none u) h.written hy (by simpa only [aimedAt_arms] using hc),
      step_arms none a img hp hs.loaded b, mean_map, mean_map]
    exact mean_mono _ fun r hr => ih r.1 r.2.1 r.2.2 (hs.step hp hr) (h.move (move_of_mem hp hs.loaded hr) hc hf)

theorem before (ch : Out → Challenge) (arm : Out → Option (Challenge × Vec 6 Fq)) (p : Core.Player ρ) : ∀ (u : Joint S) T, Sound (u, T) →
    Before True j u → (mean (unif Out) fun o => val a img (Heads j) p (arms j (some (o, ch o)) (arm o) u, T)) ≤
      val a img (Tails j) p (arms j none none u, T) := by
  induction p with
  | ret f =>
    intro u T _ h
    exact mean_le _ fun o _ => (val_none (fun _ _ y e => h.owner y e.2.2) f).trans_le bot_le
  | draw l k ih =>
    intro u T hs h
    simp only [val_draw]; rw [mean_comm]; exact mean_mono _ fun b _ => ih b u T hs h
  | ask c k ih =>
    intro u T hs h
    simp only [val_ask]
    by_cases hc : ∀ aim, c = .reveal j aim → aimedAt a.2 j aim u.s = none
    · have b (x) : Blind j x a.2 c u := ⟨h.drawn, hc, fun _ v ev I y es => (show Fresh (.aimed I y) from es ▸ (h.stage v ev).2 trivial).elim,
        fun _ v ev es => (show Fresh (.flagged : Sim.Stage ρ) from es ▸ (h.stage v ev).2 trivial).elim⟩
      simp only [step_arms _ a img hp hs.loaded (b _), mean_map]
      rw [mean_comm]
      refine mean_mono _ fun r hr => ?_
      obtain h' | h' := h.move (move_of_mem hp hs.loaded hr) hc
      · exact ih r.1 r.2.1 r.2.2 (hs.step hp hr) h'
      · exact mean_le _ fun o _ => (val_void hp _ ((hs.step hp hr).arms ..) (h'.void ..)).trans_le bot_le
    · simp only [not_forall] at hc
      obtain ⟨aim, rfl, e⟩ := hc
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨v, I, mu, r, ev, -, hy, -, e⟩ := step_aim a img e T
      have sound (x m) : Sound ((arms j x m u).aimed j (recoin j x j v) I mu y, T) :=
        (hs.arms j x m).step hp (r := (r, _, T)) (by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
      simp only [e, mean_pure]
      by_cases hm : y ∈ u.s.met
      · exact mean_le _ fun o _ => (val_void hp _ (sound ..) (.inl (by simp [Joint.aimed, arms, hm]))).trans_le bot_le
      have hw : u.s.written y = none := Option.not_isSome_iff_eq_none.1 fun w => hm (hs.written y w).1
      rw [val_early a img _ _ _ (Option.not_isSome_iff_eq_none.1 fun w => hm (hs.table y hy w))]
      refine mean_mono _ fun o _ => (after hp (o := o) hy _ _ T (sound ..) ⟨h.drawn, ?_, List.mem_cons_self, fun v' hv => ?_,
        fun y' e => ?_⟩).trans_eq ?_
      · simp only [Joint.aimed, recoin, if_true, Option.elim_some, update_self]
      · cases (update_self _ _ _).symm.trans hv
        exact ⟨id, nofun, fun _ _ e => by cases e; rfl⟩
      · by_contra ne
        exact h.owner y' ((update_of_ne ne _ _).symm.trans e)
      · congr 1
        simp only [unwrite, blank, arms, Joint.aimed, Sim.State.stage, map_update, recoin, if_true, Option.elim_some, Option.elim_none,
          update_idem, Option.map_map]
        have e1 := congrArg (·.s.attempts) (arms_arms j none none (some (o, ch o)) (arm o) u)
        have e2 := congrArg (·.b) (arms_arms j none none (some (o, ch o)) (arm o) u)
        simp only [arms, Option.map_map] at e1 e2
        rw [e1, e2, show update u.s.written y none = u.s.written from update_eq_self_iff.2 hw.symm]; rfl

theorem undrawn (hM : 1 < ρ.M) (p : Core.Player ρ) : ∀ (u : Joint S) T, Sound (u, T) → Undrawn j u →
    val a img (Heads j) p (u, T) ≤ .ofReal (1 / (ρ.M - 1)) * val a img (Tails j) p (u, T) := by
  induction p with
  | ret f => intro u T _ h; exact (val_none (fun _ _ y e => h.owner y e.2.2) f).trans_le bot_le
  | draw l k ih => intro u T hs h; rw [val_draw, val_draw, ← mean_mul]; exact mean_mono _ fun b _ => ih b u T hs h
  | ask c k ih =>
    intro u T hs h
    rw [val_ask, val_ask]
    by_cases hc : ∀ ℓ base, c = .draw ℓ base → u.b.books.att ≠ j
    · rw [← mean_mul]
      exact mean_mono _ fun r hr => ih r.1 r.2.1 r.2.2 (hs.step hp hr) (h.move (move_of_mem hp hs.loaded hr) hc)
    simp only [not_forall, not_not] at hc
    obtain ⟨ℓ, base, rfl, rfl⟩ := hc
    have sound := @Sound.step _ _ a img hp _ hs (.draw ℓ base)
    rw [step_draw a img u T hp hs.loaded] at sound ⊢
    rcases ek : u.s.key with _ | key <;> simp only [ek, Option.elim_none, Option.elim_some] at sound ⊢
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h
    split_ifs at sound ⊢
    swap
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h
    simp only [mean_bind, mean_map]
    rw [← mean_mul]
    refine mean_mono _ fun keys _ => ?_
    have s0 (k' : ρ.Index) : Sound (u.drawn ℓ base keys k' none none, T) := hs.move (A := a.2) (.draw ℓ base keys k' none none rfl)
    have zero : (mean (unif ρ.Index) fun k' => val a img (Heads u.b.books.att) (k (some (Row.low k', keys)))
        (u.drawn ℓ base keys k' none (armOf ρ key.1 none), T)) = 0 := by
      refine le_antisymm (mean_le _ fun k' _ => (val_void hp _ (s0 k') (.inr ⟨Nat.lt_succ_self _, fun v hv => ?_, fun y e => ?_⟩)).le) bot_le
      · cases (update_self _ _ _).symm.trans hv; exact .inl rfl
      · exact (h.owner y e).elim
    have r0 : 0 ≤ 1 / ρ.M := by positivity
    have r1 : 1 / ρ.M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM.le
    simp only [toss, mean_bind, mean_coin r0 r1, Bool.false_eq_true, and_false, if_false, mean_pure, zero, mul_zero, add_zero]
    split_ifs
    swap
    · rw [mean_pure, zero, mul_zero]; exact bot_le
    rw [mean_map, mean_comm, mul_add]
    refine le_add_left ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := sub_pos.2 hM; positivity),
      show 1 / (ρ.M - 1) * (1 - 1 / ρ.M) = 1 / ρ.M by have := sub_pos.2 hM; field_simp]
    refine mul_le_mul_right (mean_mono _ fun k' _ => ?_) _
    have := before (a := a) (img := img) (j := u.b.books.att) hp (ball T) (fun o => armOf ρ key.1 (some (o, ball T o)))
      (k (some (Row.low k', keys))) _ T (s0 k') ⟨Nat.lt_succ_self _, fun v hv => by cases (update_self _ _ _).symm.trans hv; exact Iff.rfl, h.owner⟩
    simp only [arms_drawn_self] at this
    exact this
end RimeCapped.End
