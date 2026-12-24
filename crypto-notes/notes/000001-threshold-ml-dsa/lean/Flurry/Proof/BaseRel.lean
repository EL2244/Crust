import Flurry.Proof.Base
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Prog
import Common.Laws
/-! # A relational logic for acts at fixed oracles, with bad states on the left -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- At the fixed oracles g and g', from states that meet Pre, the mean of F under p is at most the mean of F' under p',
if F is at most F' on equal results whose states meet Post, and F vanishes on the results that Bad marks. -/
def ALe (g : (z : Z) → V z) (g' : (z : Z') → V' z) (Pre : σ → τ → Prop) (p : Act σ V α) (p' : Act τ V' α)
    (Post : Option α → σ → τ → Prop) (Bad : Option α → σ → Prop := fun _ _ => False) : Prop :=
  ∀ s t, Pre s t → ∀ (F : Option α × σ → ℝ≥0∞) (F' : Option α × τ → ℝ≥0∞), (∀ a s', Bad a s' → F (a, s') = 0) →
    (∀ a s' t', Post a s' t' → F (a, s') ≤ F' (a, t')) → mean (Common.fixed g (p.run s)) F ≤ mean (Common.fixed g' (p'.run t)) F'
/-- From a state that meets Pre, each result in the support at g meets Post. -/
def AReach (g : (z : Z) → V z) (Pre : σ → Prop) (p : Act σ V α) (Post : Option α → σ → Prop) : Prop :=
  ∀ s, Pre s → ∀ r ∈ (Common.fixed g (p.run s)).support, Post r.1 r.2
variable {g : (z : Z) → V z} {g' : (z : Z') → V' z} {Pre Pre' : σ → τ → Prop}
theorem ALeaves.reach {Pre : σ → Prop} {Post : Option α → σ → Prop} {p : Act σ V α} (h : ALeaves Pre p Post) :
    AReach g Pre p Post := h.fixed g
theorem mean_zero {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = 0) : mean p F = 0 :=
  le_antisymm (mean_le p fun a ha => (h a ha).le) zero_le
section
variable {Post Post' : Option α → σ → τ → Prop} {Bad Bad' : Option α → σ → Prop} {p : Act σ V α} {p' : Act τ V' α}
theorem ALe.conseq (h : ALe g g' Pre p p' Post Bad) (hpre : ∀ s t, Pre' s t → Pre s t)
    (hpost : ∀ a s t, Post a s t → Post' a s t ∨ Bad' a s) (hbad : ∀ a s, Bad a s → Bad' a s) :
    ALe g g' Pre' p p' Post' Bad' := fun s t hst F F' hB hF =>
  h s t (hpre s t hst) F F' (fun a s' b => hB a s' (hbad a s' b)) fun a s' t' hp =>
    (hpost a s' t' hp).elim (hF a s' t') fun b => (hB a s' b).trans_le zero_le
theorem ALe.post (h : ALe g g' Pre p p' Post Bad) (hpost : ∀ a s t, Post a s t → Post' a s t) : ALe g g' Pre p p' Post' Bad :=
  h.conseq (fun _ _ h => h) (fun a s t h => .inl (hpost a s t h)) fun _ _ h => h
/-- The claim may be proved for one pair of states at a time. -/
theorem ALe.each_state (h : ∀ s t, Pre s t → ALe g g' (fun a b => a = s ∧ b = t) p p' Post Bad) : ALe g g' Pre p p' Post Bad :=
  fun s t hst => h s t hst s t ⟨rfl, rfl⟩
/-- If every result on the left is bad, nothing is asked of the right. -/
theorem ALe.of_bad (h : ∀ s t, Pre s t → ∀ r ∈ (Common.fixed g (p.run s)).support, Bad r.1 r.2) : ALe g g' Pre p p' Post Bad :=
  fun s t hst _ _ hB _ => (mean_zero fun r hr => hB r.1 r.2 (h s t hst r hr)).trans_le zero_le
theorem ALe.cases (c : σ → τ → Prop) (h : ALe g g' (fun s t => Pre s t ∧ c s t) p p' Post Bad)
    (h' : ALe g g' (fun s t => Pre s t ∧ ¬ c s t) p p' Post Bad) : ALe g g' Pre p p' Post Bad := fun s t hst =>
  if hc : c s t then h s t ⟨hst, hc⟩ else h' s t ⟨hst, hc⟩
/-- A fact on the left side's results joins Post. -/
theorem ALe.and_left {P : σ → Prop} {E : Option α → σ → Prop} (h : ALe g g' Pre p p' Post Bad) (r : AReach g P p E) :
    ALe g g' (fun s t => Pre s t ∧ P s) p p' (fun a s t => Post a s t ∧ E a s) Bad := fun s t hst F F' hB hF => by
  rw [mean_congr _ (g' := fun x => if E x.1 x.2 then F x else 0) fun x hx => (if_pos (r s hst.2 x hx)).symm]
  refine h s t hst.1 _ F' (fun a s' b => ?_) fun a s' t' hp => ?_
  · simp [hB a s' b]
  · split_ifs with e; exacts [hF a s' t' ⟨hp, e⟩, zero_le]
theorem ALe.pure (a : α) (h : ∀ s t, Pre s t → Post (some a) s t) : ALe g g' Pre (pure a) (pure a) Post Bad :=
  fun s t hst F F' _ hF => by simpa using hF _ _ _ (h s t hst)
theorem ALe.need (o : Option α) (h : ∀ s t, Pre s t → Post o s t) : ALe g g' Pre (Flurry.need o) (Flurry.need o) Post Bad :=
  fun s t hst F F' _ hF => by simpa using hF _ _ _ (h s t hst)
/-- Two programs with equal distributions at the fixed oracles, which change no state. -/
theorem ALe.up {p : Prog Z V α} {p' : Prog Z' V' α} (e : Common.fixed g p = Common.fixed g' p')
    (h : ∀ a ∈ (Common.fixed g p).support, ∀ s t, Pre s t → Post (some a) s t) : ALe g g' Pre (up p) (up p') Post Bad :=
  fun s t hst F F' _ hF => by
    simp only [up_run, fx_map, mean_map, ← e]
    exact mean_mono _ fun a ha => hF _ _ _ (h a ha s t hst)
theorem ALe.sample (l : PMF α) (h : ∀ a ∈ l.support, ∀ s t, Pre s t → Post (some a) s t) :
    ALe g g' Pre (Flurry.up (sample l)) (Flurry.up (sample l)) Post Bad := .up (by simp) (by simpa using h)
theorem ALe.ite (c : Prop) [Decidable c] {q : Act σ V α} {q' : Act τ V' α} (hp : c → ALe g g' Pre p p' Post Bad)
    (hq : ¬ c → ALe g g' Pre q q' Post Bad) : ALe g g' Pre (if c then p else q) (if c then p' else q') Post Bad := by
  split_ifs with hc; exacts [hp hc, hq hc]
end
section
variable {Mid : Option α → σ → τ → Prop} {Post : Option β → σ → τ → Prop} {Bad : Option β → σ → Prop}
  {p : Act σ V α} {p' : Act τ V' α} {f : α → Act σ V β} {f' : α → Act τ V' β}
/-- A bind whose first part may turn bad, if the second part then stays bad. -/
theorem ALe.bind_bad {B : Option α → σ → Prop} (hp : ALe g g' Pre p p' Mid B)
    (hf : ∀ a, ALe g g' (Mid (some a)) (f a) (f' a) Post Bad) (hn : ∀ s t, Mid none s t → Post none s t)
    (hb : ∀ a, AReach g (B (some a)) (f a) Bad) (hbn : ∀ s, B none s → Bad none s) :
    ALe g g' Pre (p >>= f) (p' >>= f') Post Bad := by
  intro s t hst F F' hB hF
  rw [act_run_bind, act_run_bind, fx_bind, fx_bind, mean_bind, mean_bind]
  refine hp s t hst _ _ ?_ ?_
  · rintro (_ | a) s' b
    · simpa using hB _ _ (hbn s' b)
    · exact mean_zero fun r hr => hB r.1 r.2 (hb a s' b r hr)
  · rintro (_ | a) s' t' hm
    · simpa using hF _ _ _ (hn s' t' hm)
    · exact hf a s' t' hm F F' hB hF
theorem ALe.bind (hp : ALe g g' Pre p p' Mid) (hf : ∀ a, ALe g g' (Mid (some a)) (f a) (f' a) Post Bad)
    (hn : ∀ s t, Mid none s t → Post none s t) : ALe g g' Pre (p >>= f) (p' >>= f') Post Bad :=
  hp.bind_bad hf hn (fun _ _ h => h.elim) fun _ h => h.elim
theorem ALe.map {B : Option α → σ → Prop} (e : α → β) (hp : ALe g g' Pre p p' (fun a => Post (a.map e)) B)
    (hb : ∀ a s, B a s → Bad (a.map e) s) : ALe g g' Pre (e <$> p) (e <$> p') Post Bad := fun s t hst F F' hB hF => by
  simp only [act_run_map, fx_map, mean_map]
  exact hp s t hst _ _ (fun a s' b => hB _ _ (hb a s' b)) fun a s' t' h => hF _ _ _ h
/-- need or test in front: the rest is asked only when it passes. -/
theorem ALe.need_bind (o : Option α) (hf : ∀ a, o = some a → ALe g g' Pre (f a) (f' a) Post Bad)
    (hn : o = none → ∀ s t, Pre s t → Post none s t) : ALe g g' Pre (Flurry.need o >>= f) (Flurry.need o >>= f') Post Bad := by
  cases o with
  | none => exact fun s t hst F F' _ hF => by simpa [act_run_bind] using hF _ _ _ (hn rfl s t hst)
  | some a => exact fun s t hst F F' hB hF => by simpa [act_run_bind] using hf a rfl s t hst F F' hB hF
theorem ALe.test_bind (c : Prop) {f : Unit → Act σ V β} {f' : Unit → Act τ V' β}
    (hf : c → ALe g g' Pre (f ()) (f' ()) Post Bad) (hn : ¬ c → ∀ s t, Pre s t → Post none s t) :
    ALe g g' Pre (test c >>= f) (test c >>= f') Post Bad :=
  .need_bind _ (fun _ h => hf (by by_contra n; simp [n] at h)) fun h => hn (by intro n; simp [n] at h)
/-- get in front, on both sides, on the left alone or on the right alone. -/
theorem ALe.get_bind {f : σ → Act σ V β} {f' : τ → Act τ V' β}
    (h : ∀ s t, Pre s t → ALe g g' (fun a b => a = s ∧ b = t) (f s) (f' t) Post Bad) :
    ALe g g' Pre (get >>= f) (get >>= f') Post Bad := fun s t hst F F' hB hF => by
  simpa [act_run_bind] using h s t hst s t ⟨rfl, rfl⟩ F F' hB hF
theorem ALe.modify_bind (e : σ → σ) (e' : τ → τ) {f : PUnit → Act σ V β} {f' : PUnit → Act τ V' β}
    (h : ALe g g' Pre' (f ⟨⟩) (f' ⟨⟩) Post Bad) (i : ∀ s t, Pre s t → Pre' (e s) (e' t)) :
    ALe g g' Pre (modify e >>= f) (modify e' >>= f') Post Bad := fun s t hst F F' hB hF => by
  simpa [act_run_bind] using h _ _ (i s t hst) F F' hB hF
/-- A program in front on one side alone, whose value is fixed at the oracle. -/
theorem ALe.left_known {u : Prog Z V α} {a : α} (e : Common.fixed g u = .pure a) {q' : Act τ V' β}
    (h : ALe g g' Pre (f a) q' Post Bad) : ALe g g' Pre (Flurry.up u >>= f) q' Post Bad := fun s t hst F F' hB hF => by
  simpa [act_run_bind, e, PMF.pure_map] using h s t hst F F' hB hF
theorem ALe.right_known {u : Prog Z' V' α} {a : α} (e : Common.fixed g' u = .pure a) {q : Act σ V β}
    (h : ALe g g' Pre q (f' a) Post Bad) : ALe g g' Pre q (Flurry.up u >>= f') Post Bad := fun s t hst F F' hB hF => by
  simpa [act_run_bind, e, PMF.pure_map] using h s t hst F F' hB hF
end
theorem ALe.each {n : ℕ} {I : σ → τ → Prop} {f : Fin n → Act σ V α} {f' : Fin n → Act τ V' α}
    (h : ∀ i, ALe g g' I (f i) (f' i) fun _ => I) : ALe g g' I (each n f) (each n f') fun _ => I := by
  induction n with
  | zero => exact .pure _ fun _ _ h => h
  | succ n ih =>
    exact (h 0).bind (fun a => (ih fun i => h i.succ).bind (fun v => .pure _ fun _ _ h => h) fun _ _ h => h) fun _ _ h => h
/-- Parts that change no state and have fixed values give the row of these values. -/
theorem each_known {n : ℕ} {f : Fin n → Act σ V α} {v : Fin n → α} (s : σ)
    (h : ∀ i, Common.fixed g ((f i).run s) = .pure (some (v i), s)) : Common.fixed g ((each n f).run s) = .pure (some v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ_run, act_run_bind, fx_bind, h 0, PMF.pure_bind]
    show Common.fixed g ((each n (fun i => f i.succ) >>= _).run s) = _
    rw [act_run_bind, fx_bind, ih (v := fun i => v i.succ) fun i => h i.succ, PMF.pure_bind]
    exact congrArg (fun w => PMF.pure (some w, s)) (Fin.cons_self_tail v)

/-! ## Runs with bad states -/
/-- A relation that each call keeps but for bad states, which stay bad and are worth nothing. -/
theorem worth_le_bad {h : Kernel R σ} {h' : Kernel R τ} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop)
    (Bad : σ → Prop) (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (zero : ∀ a s, Bad s → fin a s = 0)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r s', Bad s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → mean (h x s) F ≤ mean (h' x t) F')
    (p : Prog Q R α) : (∀ s, Bad s → worth h fin p s = 0) ∧ ∀ s t, Rel s t → worth h fin p s ≤ worth h' fin' p t := by
  induction p with
  | ret a => exact ⟨fun s b => by simpa using zero a s b, fun s t r => by simpa using last a s t r⟩
  | draw q k ih =>
    exact ⟨fun s b => by simpa using mean_zero fun a _ => (ih a).1 s b,
      fun s t r => by simpa using mean_mono q fun a _ => (ih a).2 s t r⟩
  | ask x k ih =>
    exact ⟨fun s b => by simpa using mean_zero fun r hr => (ih r.1).1 r.2 (stay x s b r hr),
      fun s t r => by simpa using step x s t _ _ r (fun y s' b => (ih y).1 s' b) fun y s' t' r' => (ih y).2 s' t' r'⟩
end Flurry
