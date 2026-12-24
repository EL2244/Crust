import Common.Threshold.Statement.Rounds.Controls
import Common.Threshold.Proof.Rounds.General
import Common.Threshold.Proof.Rounds.Obey
import Common.Hops.Proof.Eval
import Common.Threshold.Proof.Schnorr
/-! # Tools for the controls on sessions -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}

theorem leaves_serve_result {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r.1 (h r.1) r.2)
/-- No step of the log notes a key. -/
def NoKey (w : Log S) : Prop := ∀ i run k, ¬ w.Noted i run (.key k)
theorem NoKey.add {w : Log S} (h : NoKey w) {i run x o n} (hn : ∀ k, Note.key k ∉ n) : NoKey (w.add (.step i run x o n)) := by
  rintro j r k ⟨x', o', n', e, m⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact hn k m
  · exact h j r k ⟨x', o', n', e, m⟩
theorem NoKey.corrupt {w : Log S} (h : NoKey w) (i) : NoKey (w.add (.corrupt i)) := by
  rintro j r k ⟨x', o', n', e, m⟩
  rcases List.mem_cons.1 e with e | e
  · cases e
  · exact h j r k ⟨x', o', n', e, m⟩
theorem noKey_play (h : Keyless S) (M : Model S) (C : Finset τ.Id) (A : Adversary S α) : Leaves (fun y => NoKey y.2.log) (M.play C A) := by
  refine leaves_bind _ _ (leaves_all _ fun r => leaves_serve _ (fun c : Config S => NoKey c.log) (fun x c hc => ?_) _ _ ?_)
  · cases x with
    | oracle x => exact fun _ => hc
    | step i run x =>
      simp only [Model.answer]; split_ifs
      · rw [sample_bind]
        exact fun k => leaves_bind _ _ (leaves_mono _ (leaves_serve_result (h i run x k _) _ _) fun y hy => hc.add hy)
      · exact hc
    | corrupt i => simp only [Model.answer]; split_ifs; exacts [hc.corrupt i, hc]
    | ideal who x => simp only [Model.answer]; split_ifs; exacts [leaves_map _ _ (leaves_all _ fun _ => hc), hc]
  · rintro i run k ⟨x, o, n, e, -⟩; simp at e
theorem pr_zero (E : Env O RO) (p : Prog O RO Prop) (h : Leaves Not p) : E.Pr p = 0 := by
  have := pr_one E (Not <$> p) (leaves_map _ _ h)
  rw [Env.pr_not] at this; linarith

variable {g : (x : O) → RO x} {K : Coordinator S} {M : Model S} {t : Task τ} {l : List (Record S)} {B : Cheaters S}
/-- Code that only calls the oracles runs at fixed oracles as it does alone. -/
theorem runs_oracles_via (p : Prog O RO α) (b) (z : Place S) {Q : α → B.σ → Place S → Prop} (h : ∀ a ∈ (fixed g p).support, Q a b z) :
    Runs g K M t l B (p.via fun x => call (Act.oracle x)) b z Q := by
  induction p with
  | ret a => exact h a (by simp)
  | draw p k ih => exact fun a ha => ih a fun y hy => h y ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, hy⟩)
  | ask x k ih => exact ih (g x) h
/-- The public output at the end of a run is that of the set-up. -/
theorem pub_stays (M : Model S) (p : Prog (Move S) Move.Reply α) (c : Config S) :
    Leaves (fun y => y.2.log.pub = c.log.pub) (p.serve M.answer c) := by
  refine leaves_serve _ (fun e : Config S => e.log.pub = c.log.pub) (fun x e he => ?_) _ _ rfl
  cases x with
  | oracle x => exact fun _ => he
  | step i run x =>
    simp only [Model.answer]; split_ifs
    · rw [sample_bind]; exact fun k => leaves_bind _ _ (leaves_all _ fun y => he)
    · exact he
  | corrupt i => simp only [Model.answer]; split_ifs; exacts [he, he]
  | ideal who x => simp only [Model.answer]; split_ifs; exacts [leaves_map _ _ (leaves_all _ fun _ => he), he]
/-- If each run from a set-up that meets `F` wins one of two goals, their chances add up to the chance of `F`. -/
theorem setup_chance_le (M : Model S) (C : Finset τ.Id) (A : Adversary S α) (F : τ.Pub → Prop) (W₁ W₂ : Goal S α)
    (h : ∀ g, ∀ y ∈ (fixed g (M.play C A)).support, F y.2.log.pub → Sure g (W₁ y.1 y.2) ∨ Sure g (W₂ y.1 y.2)) :
    FixedAndRandom fun E => E.Pr ((F ·.1) <$> S.setup) ≤ M.adv E C W₁ A + M.adv E C W₂ A := by
  have := fixedAndRandom_le_sum (univ : Finset Bool) ((F ·.1) <$> S.setup) (fun b => M.game C (if b then W₁ else W₂) A) fun g => by
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Env.Pr_fixed, Model.game, Model.play, Pg.bind_assoc,
      Witness.fixed_bind]
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    simp only [← mean_ind_true, mean_bind, ← mean_add, fixed_map, mean_map]
    refine mean_mono _ fun r hr => ?_
    by_cases f : F r.1
    · rw [ind_pos f]
      refine le_mean _ fun y hy => ?_
      simp only [mean_ind_true]
      have e := leaves_support g _ (pub_stays M _ _) y hy
      rcases h g y ((mem_support_fixed_bind g).2 ⟨r, hr, hy⟩) (e ▸ f) with s | s <;> rw [fixed_true_of_support g s]
      exacts [le_self_add, le_add_self]
    · rw [ind_neg f]; exact zero_le
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
  exact this
theorem setup_chance_le' (M : Model S) (C : Finset τ.Id) (A : Adversary S α) (F : τ.Pub → Prop) (W : Goal S α)
    (h : ∀ g, ∀ y ∈ (fixed g (M.play C A)).support, F y.2.log.pub → Sure g (W y.1 y.2)) :
    FixedAndRandom fun E => E.Pr ((F ·.1) <$> S.setup) ≤ M.adv E C W A :=
  (setup_chance_le M C A F W (fun _ _ => pure False) fun g y hy f => .inl (h g y hy f)).imp fun E q => by
    rwa [show M.adv E C (fun _ _ => pure False) A = 0 from pr_zero E _ (leaves_bind _ _ (leaves_all _ fun _ => id)), add_zero] at q
/-- A goal that has chance 1 holds in each run. -/
theorem sure_of_one {C : Finset τ.Id} {A : Adversary S α} {P : α → Config S → Prop}
    (h : M.adv (.fixed g) C (fun a c => pure (P a c)) A = 1) : ∀ y ∈ (fixed g (M.play C A)).support, P y.1 y.2 := by
  intro y hy
  rw [Model.adv, Env.Pr_fixed, ENNReal.toReal_eq_one_iff, PMF.apply_eq_one_iff] at h
  have m : P y.1 y.2 ∈ (fixed g (M.game C (fun a c => pure (P a c)) A)).support := (mem_support_fixed_bind g).2 ⟨y, hy, by simp⟩
  rw [h] at m; exact of_eq_true m
end Common.Threshold.Rounds
