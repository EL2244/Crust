import Common.Channels.Quantum.Proof.Plan
/-! # The host of one-way to hiding is sound, and hides the openings that are not released

In world false a cell that holds an opening is read only at its release, or once it is released. So at the end the
opening of a context and party that is not released is still undrawn, and a guess hits it with chance `1/|Rnd|`. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ}


section Tab
variable {Z β γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The program asks no cell that `bad` marks. -/
def Avoids (bad : Z → Prop) : Prog Z V β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids bad (k b)
  | .ask z k => ¬ bad z ∧ ∀ v, Avoids bad (k v)
theorem avoids_ask {bad : Z → Prop} {z : Z} {k : V z → Prog Z V β} (h : ¬ bad z) (h' : ∀ v, Avoids bad (k v)) :
    Avoids bad (.ask z k) := ⟨h, h'⟩
theorem keeps_of_avoids {bad : Z → Prop} {q : Prog Z V β} (h : Avoids bad q) (T : Tab V) :
    ∀ r ∈ (lawWith (Env.random ν).answer q T).support, ∀ z, bad z → r.2 z = T z := by
  induction q generalizing T with
  | ret a =>
    intro r hr z _
    simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
  | draw p k ih =>
    intro r hr z hz
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    exact ih b (h b) T r hb z hz
  | ask x k ih =>
    intro r hr z hz
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    rw [ih u.1 (h.2 u.1) u.2 r hr z hz]
    have ne : z ≠ x := fun e => h.1 (e ▸ hz)
    simp only [Env.random] at hu
    cases e : T x with
    | some v => rw [e] at hu; simp only [PMF.support_pure, Set.mem_singleton_iff] at hu; rw [hu]
    | none =>
      rw [e] at hu
      simp only [PMF.support_map, Set.mem_image, PMF.mem_support_iff] at hu
      obtain ⟨v, -, rfl⟩ := hu
      exact update_of_ne ne _ _
theorem lazy_bind_le (p : Prog Z V β) (f : β → Prog Z V γ) (T : Tab V) (a : γ) (c : ℝ≥0∞)
    (h : ∀ r ∈ (lawWith (Env.random ν).answer p T).support, lazy ν (f r.1) r.2 a ≤ c) : lazy ν (p >>= f) T a ≤ c := by
  rw [lazy_eq_lawWith]
  erw [lawWith_seq]
  rw [PMF.map_bind, PMF.bind_apply]
  calc ∑' r, (lawWith (Env.random ν).answer p T) r * ((lawWith (Env.random ν).answer (f r.1) r.2).map Prod.fst) a
      ≤ ∑' r, (lawWith (Env.random ν).answer p T) r * c := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ (lawWith (Env.random ν).answer p T).support
        · have e := h r hr
          erw [lazy_eq_lawWith] at e
          exact mul_le_mul' le_rfl e
        · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr]; simp
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem lazy_draw_le {δ : Type} (p : PMF δ) (k : δ → Prog Z V γ) (T : Tab V) (a : γ) (c : ℝ≥0∞)
    (h : ∀ b, lazy ν (k b) T a ≤ c) : lazy ν (.draw p k) T a ≤ c := by
  show (p.bind fun b => lazy ν (k b) T) a ≤ c
  rw [PMF.bind_apply]
  calc ∑' b, p b * lazy ν (k b) T a ≤ ∑' b, p b * c := ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (h b)
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Tab

theorem host_ok : (hideHost (Γ := Γ)).Ok := by
  refine ⟨fun b s p => ?_, fun s p => ?_, fun g s p hf => ?_⟩
  · simp only [hideHost, hcell]
    split_ifs
    · intro r
      show NoDraw (if r = p.2.2 then _ else _)
      split_ifs <;> exact fun _ => trivial
    · exact fun _ => trivial
  · simp only [hideHost, hcell]
    split_ifs
    · trivial
    · exact fun _ => trivial
  · by_cases w : s (stem p)
    · simp only [hideHost, w, or_true, ↓reduceIte]
    · have ne : g (.name p.1 p.2.1) ≠ p.2.2 := by
        intro e
        have h1 : fixed g ((hideHost (Γ := Γ)).hit s p) = PMF.pure (decide (g (.name p.1 p.2.1) = p.2.2)) := by
          simp only [hideHost, w, not_false_eq_true, ↓reduceIte]; rfl
        rw [h1, e] at hf
        simpa using congrArg (fun q : PMF Bool => q true) hf
      have h2 : fixed g ((hideHost (Γ := Γ)).read true s p) = fixed g (hcell (.base p)) := by
        simp only [hideHost, true_or, ↓reduceIte]
        show fixed g (if g (.name p.1 p.2.1) = p.2.2 then _ else _) = _
        rw [if_neg ne]
      have h3 : fixed g ((hideHost (Γ := Γ)).read false s p) = fixed g (hcell (.base p)) := by
        simp only [hideHost, Bool.false_eq_true, w, or_self, ↓reduceIte]
      rw [h2, h3]

/-- No opening that is not released has been read. -/
def Unread (s : ρ.Cx × τ.Id → Prop) (T : Tab (HCell.Ans (Γ := Γ))) : Prop := ∀ c i, ¬ s (c, i) → T (.name c i) = none
/-- The host's state after a call, which the call alone fixes. -/
def post : Hide.Call (HMsg Γ) (Pt Γ) → (ρ.Cx × τ.Id → Prop) → (ρ.Cx × τ.Id → Prop)
  | .send (.release c i), s => fun h => s h ∨ h = (c, i)
  | _, s => s
theorem shown_post (x : Hide.Call (HMsg Γ) (Pt Γ)) (s : ρ.Cx × τ.Id → Prop) (h : ρ.Cx × τ.Id) (e : s h) : post x s h := by
  rcases x with (⟨c, i⟩ | ⟨c, i⟩) | p | p <;> simp [post, e]
/-- The cells that world false must not read in a call: the openings that stay unreleased after it. -/
def Closed (s : ρ.Cx × τ.Id → Prop) (z : HCell Γ) : Prop := ∃ c i, z = .name c i ∧ ¬ s (c, i)
theorem answer_form (x : Hide.Call (HMsg Γ) (Pt Γ)) (s : ρ.Cx × τ.Id → Prop) : ∃ q : Prog (HCell Γ) HCell.Ans
    (Hide.Call.Reply (HMsg.Ans (Γ := Γ)) (fun _ => Γ.Com) x), (hideHost (Γ := Γ)).answer false x s = (·, post x s) <$> q ∧
    Avoids (Closed (post x s)) q := by
  rcases x with (⟨c, i⟩ | ⟨c, i⟩) | p | p
  · exact ⟨hcell (.own c i), rfl, avoids_ask (fun ⟨_, _, e, _⟩ => by cases e) fun _ => trivial⟩
  · refine ⟨hcell (.own c i) >>= fun _ => hcell (.name c i), rfl,
      avoids_ask (fun ⟨_, _, e, _⟩ => by cases e) fun _ => avoids_ask (fun ⟨c', i', e, n⟩ => ?_) fun _ => trivial⟩
    cases e; exact n (Or.inr rfl)
  all_goals
    refine ⟨(hideHost (Γ := Γ)).read false s p, rfl, ?_⟩
    simp only [hideHost, hcell, Bool.false_eq_true, false_or]
    split_ifs with w
    · refine avoids_ask (fun ⟨c', i', e, n⟩ => ?_) fun r => ?_
      · cases e; exact n w
      · show Avoids _ (if r = p.2.2 then _ else _)
        split_ifs
        · exact avoids_ask (fun ⟨_, _, e, _⟩ => by cases e) fun _ => trivial
        · exact avoids_ask (fun ⟨_, _, e, _⟩ => by cases e) fun _ => trivial
    · exact avoids_ask (fun ⟨_, _, e, _⟩ => by cases e) fun _ => trivial
theorem unread_step (x : Hide.Call (HMsg Γ) (Pt Γ)) (s : ρ.Cx × τ.Id → Prop) (T : Tab (HCell.Ans (Γ := Γ))) (hu : Unread s T) :
    ∀ r ∈ (lawWith (Env.random HCell.law).answer ((hideHost (Γ := Γ)).answer false x s) T).support,
      r.1.2 = post x s ∧ Unread (post x s) r.2 := by
  obtain ⟨q, e, av⟩ := answer_form x s
  intro r hr
  erw [e, lawWith_map] at hr
  simp only [PMF.support_map, Set.mem_image] at hr
  obtain ⟨u, hu', rfl⟩ := hr
  refine ⟨rfl, fun c i n => ?_⟩
  rw [keeps_of_avoids HCell.law av T u hu' _ ⟨c, i, rfl, n⟩]
  exact hu c i fun m => n (shown_post x s _ m)
/-- The final guess, as `names` reads it. -/
def guess (r : Option (Pt Γ) × (ρ.Cx × τ.Id → Prop)) : Prog (HCell Γ) HCell.Ans Bool :=
  r.1.elim (pure false) ((hideHost (Γ := Γ)).hit r.2)
theorem guess_le (o : Option (Pt Γ)) (s : ρ.Cx × τ.Id → Prop) (T : Tab (HCell.Ans (Γ := Γ))) (hu : Unread s T) :
    lazy HCell.law (guess (o, s)) T true ≤ (Fintype.card Γ.Rnd : ℝ≥0∞)⁻¹ := by
  rcases o with _ | p
  · show (PMF.pure false : PMF Bool) true ≤ _
    simp
  · by_cases w : s (stem p)
    · have e : guess (some p, s) = pure false := by simp only [guess, Option.elim, hideHost, w, not_true_eq_false, ↓reduceIte]
      rw [e]
      show (PMF.pure false : PMF Bool) true ≤ _
      simp
    · have e : guess (some p, s) = .ask (.name p.1 p.2.1) fun r => .ret (decide (r = p.2.2)) := by
        simp only [guess, Option.elim, hideHost, w, not_false_eq_true, ↓reduceIte]; rfl
      rw [e]
      simp only [lazy, hu _ _ w]
      show ((unif Γ.Rnd).bind fun v => PMF.pure (decide (v = p.2.2))) true ≤ _
      rw [PMF.bind_apply, tsum_eq_single p.2.2 fun v n => by simp [n]]
      simp
theorem hidden_run (P : Hide.Player (HMsg.Ans (Γ := Γ)) (fun _ : Pt Γ => Γ.Com) (Option (Pt Γ))) (s : ρ.Cx × τ.Id → Prop)
    (T : Tab (HCell.Ans (Γ := Γ))) (hu : Unread s T) :
    lazy HCell.law (P.serve ((hideHost (Γ := Γ)).answer false) s >>= guess) T true ≤ (Fintype.card Γ.Rnd : ℝ≥0∞)⁻¹ := by
  induction P generalizing s T with
  | ret o => exact guess_le o s T hu
  | draw p k ih => exact lazy_draw_le HCell.law p _ T true _ fun b => ih b s T hu
  | ask x k ih =>
    show lazy HCell.law ((((hideHost (Γ := Γ)).answer false x s).bind fun r => (k r.1).serve _ r.2) >>= guess) T true ≤ _
    rw [show (((hideHost (Γ := Γ)).answer false x s).bind fun r => (k r.1).serve ((hideHost (Γ := Γ)).answer false) r.2) >>= guess
      = ((hideHost (Γ := Γ)).answer false x s) >>= fun r => (k r.1).serve ((hideHost (Γ := Γ)).answer false) r.2 >>= guess
      from LawfulMonad.bind_assoc _ _ _]
    refine lazy_bind_le HCell.law _ _ T true _ fun r hr => ?_
    obtain ⟨e, hu'⟩ := unread_step x s T hu r hr
    exact ih r.1.1 r.1.2 r.2 (e ▸ hu')
theorem hidden : Hide.Hidden (hideHost (Γ := Γ)) (1 / Fintype.card Γ.Rnd) := by
  intro P
  have h := hidden_run P (fun _ => False) (fun _ => none) fun _ _ _ => rfl
  unfold Hide.names Hide.chance
  rw [one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (by simp) h
theorem host_ok_hidden : HostOk ρ := fun _ => ⟨host_ok, hidden⟩
end Common.Channels.Quantum
