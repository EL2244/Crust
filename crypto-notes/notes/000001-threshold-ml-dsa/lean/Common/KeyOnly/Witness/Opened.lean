import Common.KeyOnly.Witness.Echo
import Common.KeyOnly.Proof.Strict
/-! # The game can be won after an attempt, and an attempt excuses its own message

The forger of `Witness/Echo` wins with no attempt opened, so a game that counts no win after an attempt would pass it. -/
noncomputable section
namespace Common.KeyOnly.Witness
open Classical Function
/-- A signer that opens an attempt on the empty message, and shows its secret if the game answers. Its simulator calls the
hash twice and writes three attempts. -/
@[reducible] def opens : Signer where
  Call := Unit
  State := Unit
  Side := Unit
  Sim := Unit
  Reply _ := Option Key
  key := ideal Stock.key
  start := ()
  step k _ s := .ask (.attempt [] one) fun r => .ret (r.map fun _ => k, s)
  valid _ := True
  simStart := ()
  sim _ _ s := .ask 0 fun _ => .ask 0 fun o => .ret ((none, if o = 0 then [([], []), ([], []), ([], [])] else []), s)
/-- The adversary that signs a message drawn from μ with the secret. -/
def late (L : ℕ) (μ : PMF Bytes) : Forger opens := .ask (.inr ()) fun k => k.elim (.ret ([1], ⟨[], 0, fun _ => false⟩)) fun k =>
  Prog.via (fun x => call (R := Two (fun _ => Out) opens.Reply) (.inl x))
    (do let m ← sample μ; pure (m, (← Stock.sign call 55 L k.1 k.2 m).getD ⟨[], 0, fun _ => false⟩) : P (Bytes × Sig))
/-- On another message it wins, but for the stock signer's failures, and on the message of the attempt it never wins. -/
def Wins (game : Forger opens → P Prop) : Prop := ∀ L,
  1 ≤ Pr (game (late L (LowBits.message []))) + LowBits.fail .rom [] Stock.key L ∧ Pr (game (late L (.pure []))) = 0
/-- **The games** count a win after an attempt, and excuse the message of the attempt. So do the games counted at the release,
if the signer excuses this message. -/
def AfterAttempt : Prop := ∀ C : Caps, (C.Allow 0 one → Wins (game opens C) ∧ Wins (strict opens C fun _ m _ => m = [])) ∧
  (0 < C.Q → Wins (gameAll opens C) ∧ Wins (strictAll opens C fun _ m _ => m = []))
/-- **An excuse reads one commitment.** A win with no excuse is a win under an excuse or under its opposite. -/
def ExcusesPart : Prop := ∀ (F : Signer) (C : Caps) (A : Forger F) (e : F.State → Bytes → High → Prop),
  Pr (strict F C (fun _ _ _ => False) A) ≤ Pr (strict F C e A) + Pr (strict F C (¬ e · · ·) A) ∧
  Pr (strictAll F C (fun _ _ _ => False) A) ≤ Pr (strictAll F C e A) + Pr (strictAll F C (¬ e · · ·) A)
/-- **The caps are met and not met below.** An attempt on one uniform candidate is allowed exactly under the count, from
one candidate on and from its mass on. The signer is light from three on, and `Only` asks for no call outside the set. -/
def CapsExact : Prop := (∀ (C : Caps) n, C.Allow n one ↔ n < C.Q ∧ 1 ≤ C.m ∧ (Fintype.card High : ℝ)⁻¹ ≤ C.ε) ∧
  (∀ w, Light opens w ↔ 3 ≤ w) ∧ (∀ w, Light { opens with sim := fun _ _ s => .ask 0 fun _ => .ask 0 fun _ => .ret ((none, []), s) } w ↔ 2 ≤ w) ∧
  (∀ C w, Light (echo C) w ↔ 1 ≤ w) ∧
  ∀ (Q α : Type) (R : Q → Type) (P : Q → Prop) (p : Prog Q R α), Only P p ↔ Law.Calls (¬ P ·) p 0

theorem leaves_after {α β : Type} {G : β → Prop} (p : P α) {f : α → P β} (h : ∀ a, Leaves G (f a)) : Leaves G (p.bind f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_le {Q α : Type} {R : Q → Type} {p : Prog Q R α} {f : α → ℕ} {a b : ℕ} (h : Leaves (f · ≤ a) p) (l : a ≤ b) :
    Leaves (f · ≤ b) p := by
  induction p with
  | ret x => exact le_trans h l
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact fun x => ih x (h x)
theorem fixed_sure {α β : Type} (g) {p : P α} {a : α} (h : Leaves (· = a) p) (f : α → P β) :
    fixed g (p.bind f) = fixed g (f a) := by
  induction p with
  | ret b => cases h; rfl
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b))).trans (PMF.bind_const ..)
  | ask x k ih => exact ih _ (h _)
theorem wins (h : Key → (x : Bytes ⊕ Unit) → Unit × List Bytes → P (Two (fun _ => Out) opens.Reply x × Unit × List Bytes))
    (hl : ∀ k x s, h k (.inl x) s = (·, s) <$> call x) (hr : ∀ k, Leaves (· = (some k, (), [[]])) (h k (.inr ()) ((), [])))
    (fin : Key → (Bytes × Sig) × Unit × List Bytes → P Prop)
    (hf : ∀ g k m s, fixed g (fin k ((m, s), (), [[]])) = .pure (acc g k.pub.pk m s ∧ m ≠ [])) :
    Wins fun A => sample (ideal Stock.key) >>= fun k => A.serve (h k) ((), []) >>= fin k := fun L => by
  have pass {α} (k : Key) (p : P α) (s) :
      (p.via fun x => call (R := Two (fun _ => Out) opens.Reply) (.inl x)).serve (h k) s = (·, s) <$> p := by
    induction p with
    | ret a => rfl
    | draw p f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact (congrArg (Prog.bind · _) (hl k x s)).trans (congrArg _ (funext ih))
  have run (g μ) (k : Key) : fixed g ((late L μ).serve (h k) ((), [])) = fixed g (do
      let m ← sample μ
      pure ((m, (← Stock.sign call 55 L k.1 k.2 m).getD ⟨[], 0, fun _ => false⟩), (), [[]])) := by
    refine (fixed_sure g (hr k) _).trans (congrArg _ ((pass k _ _).trans ?_))
    exact (Law.bind_assoc ..).trans (congrArg _ (funext fun m => Law.bind_assoc ..))
  constructor
  · have := Whole.lift (fun _ : Bytes => unif Out) (pure True)
      (sample (ideal Stock.key) >>= fun k => (late L (LowBits.message [])).serve (h k) ((), []) >>= fin k)
      (do let a ← sample (unif _); let s ← sample Stock.key; let m ← sample (LowBits.message [])
          (← Stock.sign call 55 L a s m).elim (pure True) fun σ => do pure (sampleInBall (← call σ.ct) = 0)) (pure False) 1 0 fun g => by
      rw [fixed_false, one_mul, add_zero, add_zero, fixed_pure, pure_true, ind_pos trivial]
      simp only [ideal, run, fixed_bind, fixed_sample, fixed_pure, bind_true, PMF.pure_bind, mean_bind]
      show 1 ≤ mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _ + _
      simp only [mean_bind, mean_pure, hf, pure_true, ← mean_add]
      refine le_mean _ fun a _ => le_mean _ fun s hs => le_mean _ fun m hm => ?_
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
      rw [mean_add]
      refine (signs (fixed_call g) L a (Stock.key_short hs) (Stock.key_short hs) rfl ([] ++ List.ofFn d) ⟨[], 0, fun _ => false⟩).trans ?_
      refine add_le_add (mean_mono _ fun r _ => ind_mono fun h => ⟨h, fun e => ?_⟩) (mean_mono _ fun r _ => ?_)
      · simpa using congrArg List.length e
      cases r with
      | none => exact (ind_le_one _).trans (le_of_eq ((pure_true True).trans (ind_pos trivial)).symm)
      | some σ => rw [ind_neg (Option.some_ne_none σ)]; exact zero_le
    rw [one_mul, add_zero, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero,
      show lazy _ (pure True) _ True = 1 from (pure_true True).trans (ind_pos trivial)] at this
    simp only [← Ladder.law_eq_lazy] at this
    have := toReal_le_add (law_top _) (law_top _) this
    exact this.trans (le_of_eq (congrArg _ (Ladder.rom_pr _).symm))
  · have := Whole.lift (fun _ : Bytes => unif Out)
      (sample (ideal Stock.key) >>= fun k => (late L (.pure [])).serve (h k) ((), []) >>= fin k) (pure False) (pure False) (pure False) 0 0 fun g => by
      simp only [run, fixed_bind, fixed_sample, fixed_pure, bind_true, PMF.pure_bind, mean_bind, mean_pure, hf, pure_true,
        zero_mul, add_zero, ne_eq, not_true, and_false, ind_neg not_false, mean_const, le_refl]
    simp only [← Ladder.law_eq_lazy, zero_mul, add_zero, nonpos_iff_eq_zero] at this
    exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_zero
theorem afterAttempt : AfterAttempt := fun C => by
  have one (a : C.Allow 0 one) (k) : Leaves (· = (some k, (), [[]])) (host opens C k (.inr ()) ((), [])) := by
    show Leaves _ (Prog.bind (Prog.bind (answer C _ (.attempt [] one) []) _) _)
    rw [answer, List.length_nil, if_pos a]; simp only [bind_eq, Law.bind_assoc]
    exact leaves_after _ fun _ => leaves_after _ fun _ => leaves_after _ fun _ => rfl
  have all (a : 0 < C.Q) (k) : Leaves (· = (some k, (), [[]])) (hostAll opens C k (.inr ()) ((), [])) := by
    show Leaves _ (Prog.bind (Prog.bind (answerAll C _ (.attempt [] Witness.one) []) _) _)
    rw [answerAll, List.length_nil, if_pos a]; simp only [bind_eq, Law.bind_assoc]
    exact leaves_after _ fun _ => leaves_after _ fun _ => leaves_after _ fun _ => rfl
  refine ⟨fun a => ⟨wins _ (fun _ _ _ => rfl) (one a) _ fun g k m s => ?_, wins _ (fun _ _ _ => rfl) (one a) _ fun g k m s => ?_⟩,
    fun a => ⟨wins _ (fun _ _ _ => rfl) (all a) _ fun g k m s => ?_, wins _ (fun _ _ _ => rfl) (all a) _ fun g k m s => ?_⟩⟩ <;>
  simp only [fixed_bind, fixed_accepts (fixed_call g), fixed_recompute (fixed_call g), PMF.pure_bind, fixed_pure,
    List.mem_singleton, true_and, ne_eq]
theorem excusesPart : ExcusesPart := fun F C A e => by
  have key (p p₁ p₂ : P Prop) (h : ∀ g, fixed g p True ≤ fixed g p₁ True + fixed g p₂ True) : Pr p ≤ Pr p₁ + Pr p₂ := by
    have := Whole.lift (fun _ : Bytes => unif Out) p p₁ p₂ (pure False) 1 0 fun g => by
      rw [fixed_false, one_mul, add_zero, add_zero]; exact h g
    rw [one_mul, add_zero, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero] at this
    simp only [← Ladder.law_eq_lazy] at this
    exact toReal_le_add (law_top _) (law_top _) this
  constructor <;> refine key _ _ _ fun g => ?_ <;>
  · simp only [strict, strictAll, fixed_bind, fixed_sample, fixed_accepts (fixed_call g), fixed_recompute (fixed_call g),
      PMF.pure_bind, fixed_pure, bind_true, pure_true, ← mean_add]
    refine mean_mono _ fun k _ => mean_mono _ fun r _ => (ind_mono ?_).trans (ind_or_le _ _)
    tauto
theorem capsExact : CapsExact := by
  refine ⟨fun C n => ⟨fun h => ⟨h.1, ?_, ?_⟩, fun h => (premises_met C).2.2.2 n h.1 h.2.1 h.2.2⟩, fun w => ⟨fun h => ?_, fun h => ?_⟩,
    fun w => ⟨fun h => ?_, fun h => ?_⟩, fun C w => ⟨fun h => (h.step ((0, 0), 0) (some []) ()).1, fun h => ?_⟩, fun _ _ _ P p => ?_⟩
  · exact (h.2.1 ([0], ()) ((PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩)).2
  · have := h.2.2 0
    rw [one, PMF.map_comp, ← mean_ind_true, KeyOnly.mean_map',
      (mean_congr _ fun a _ => ind_congr (by simp [eq_comm]) :
        mean (unif High) (fun b => ind (((fun z => 0 ∈ z.1) ∘ fun w => ([w], ())) b)) = mean (unif High) fun a => ind (a = 0)), mean_ind_eq, unif_apply,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)] at this
    exact (ENNReal.ofReal_le_ofReal_iff'.1 this).resolve_right (not_le.2 (by positivity))
  · simpa [Leaves] using (h.sim ((0, 0), 0) () ()).2 0 0
  · refine ⟨fun _ _ _ => ⟨show 1 ≤ w by omega, fun _ => trivial⟩, fun _ _ _ => ⟨by simp [Prog.Calls]; omega, fun _ o => ?_⟩⟩
    show List.length (if o = 0 then _ else _) ≤ w
    split_ifs <;> simp [h]
  · have := (h.sim ((0, 0), 0) () ()).1; simp [Prog.Calls] at this; omega
  · exact ⟨fun _ _ _ => ⟨show 1 ≤ w by omega, fun _ => trivial⟩, fun _ _ _ => ⟨by simp [Prog.Calls]; omega, fun _ _ => Nat.zero_le _⟩⟩
  · have l := (premises_met C).2.1
    exact ⟨fun k x s => (l.step k x s).mono h, fun k x s => ⟨(l.sim k x s).1.mono h, leaves_le (l.sim k x s).2 h⟩⟩
  · induction p <;> simp [Only, Law.Calls, *]
end Common.KeyOnly.Witness
