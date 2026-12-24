import Sylvanite.Spec.Cost.Layer
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Cost.Time
import Sylvanite.Proof.Math.Cost.Erase
import Sylvanite.Proof.Math.Final.Judge
/-! Comparing a layer with the wrapper that it implements, under a fixed hash function. -/
open ENNReal Aeneas Aeneas.Std
namespace Sylvanite.Cost
open Final Model _root_.Sylvanite.Comp Privacy
variable {G G' α β γ δ σ σ' : Type} {RG : G → Type} {RG' : G' → Type}

/-- The adversary with the hash function `H` and without ticks. -/
def fix (H : Bytes → Block) (A : timed.Adv G RG α) : Comp G RG α :=
  A.subst fun
    | .inl q => .pure (untick H q)
    | .inr g => Comp.ask g

variable {H : Bytes → Block}

@[simp] theorem fix_pure (a : α) : fix H (Pure.pure a : timed.Adv G RG α) = Pure.pure a := rfl
@[simp] theorem fix_bind (c : timed.Adv G RG α) (f : α → timed.Adv G RG β) :
    fix H (c >>= f) = fix H c >>= fun a => fix H (f a) := subst_bind ..
@[simp] theorem fix_map (c : timed.Adv G RG α) (f : α → β) : fix H (f <$> c) = f <$> fix H c :=
  subst_map ..
@[simp] theorem fix_call (g : G) : fix H (call g : timed.Adv G RG _) = Comp.ask g := rfl
@[simp] theorem fix_coin (p : PMF α) : fix H (coin p : timed.Adv G RG _) = coin p := rfl
@[simp] theorem fix_own (q) : fix H (own q : timed.Adv G RG _) = Pure.pure (untick H q) := rfl

theorem run_fix_alone {τ} (h : ∀ g, τ → PMF (RG g × τ)) (c : timed.Prog α) (t : τ) :
    (fix H (alone c : timed.Adv G RG α)).run h t = (c.eval (untick H)).map (·, t) := by
  induction c with
  | pure a => exact (PMF.pure_map (·, t) a).symm
  | query q k ih => exact ih _
  | sample p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm

theorem eval_hon (c : Comp Bytes (fun _ => Block) α) :
    (hon c : timed.Prog α).eval (untick H) = c.eval H := by
  induction c with
  | pure a => rfl
  | query q k ih => exact ih _
  | sample p k ih => exact congrArg p.bind (funext ih)

/-- Against every oracle whose answers are `good`, the results are related except with probability
`ε`, and the oracle ends in the same state. -/
def Sim (good : ∀ g, RG g → Prop) (Ψ : α → β → Prop) (ε : ℝ≥0∞) (c : Comp G RG α)
    (c' : Comp G RG β) : Prop :=
  ∀ (τ : Type) (h : ∀ g, τ → PMF (RG g × τ)) (I : τ → Prop),
    (∀ g t, I t → ∀ o ∈ (h g t).support, good g o.1 ∧ I o.2) → ∀ t, I t →
    Lift (fun o o' => Ψ o.1 o'.1 ∧ o.2 = o'.2 ∧ I o.2) ε (c.run h t) (c'.run h t)

namespace Sim
variable {good : ∀ g, RG g → Prop} {Ψ : α → β → Prop} {Χ : γ → δ → Prop} {ε ε' : ℝ≥0∞}
  {c : Comp G RG α} {c' : Comp G RG β}

theorem mono {Ψ' : α → β → Prop} (s : Sim good Ψ ε c c') (hΨ : ∀ a b, Ψ a b → Ψ' a b) (e : ε ≤ ε') :
    Sim good Ψ' ε' c c' :=
  fun τ h I hI t ht => (s τ h I hI t ht).mono (fun _ _ x => ⟨hΨ _ _ x.1, x.2⟩) e

theorem pure {a : α} {b : β} (h : Ψ a b) (ε : ℝ≥0∞ := 0) :
    Sim good Ψ ε (Pure.pure a) (Pure.pure b) := fun _ _ _ _ _ ht => Lift.pure ⟨h, rfl, ht⟩ ε

theorem bind {k : α → Comp G RG γ} {k' : β → Comp G RG δ} (s : Sim good Ψ ε c c')
    (hk : ∀ a b, Ψ a b → Sim good Χ ε' (k a) (k' b)) : Sim good Χ (ε + ε') (c >>= k) (c' >>= k') :=
  fun τ h I hI t ht => by
    rw [run_bind, run_bind]
    refine (s τ h I hI t ht).bind ?_
    rintro ⟨a, t₁⟩ - ⟨b, _⟩ - ⟨x, rfl, y⟩
    exact hk a b x τ h I hI _ y

theorem bind0 {k : α → Comp G RG γ} {k' : β → Comp G RG δ} (s : Sim good Ψ 0 c c')
    (hk : ∀ a b, Ψ a b → Sim good Χ ε (k a) (k' b)) : Sim good Χ ε (c >>= k) (c' >>= k') :=
  (s.bind hk).mono (fun _ _ h => h) (by simp)

theorem map {f : α → γ} {f' : β → δ} (s : Sim good (fun a b => Χ (f a) (f' b)) ε c c') :
    Sim good Χ ε (f <$> c) (f' <$> c') :=
  (s.bind (ε' := 0) fun _ _ h => pure h).mono (fun _ _ h => h) (by simp)

theorem map_left {f : α → γ} {Χ : γ → β → Prop} (s : Sim good (fun a b => Χ (f a) b) ε c c') :
    Sim good Χ ε (f <$> c) c' := by simpa using map (Χ := Χ) (f' := id) s

theorem map_right {f : β → δ} {Χ : α → δ → Prop} (s : Sim good (fun a b => Χ a (f b)) ε c c') :
    Sim good Χ ε c (f <$> c') := by simpa using map (Χ := Χ) (f := id) s

theorem ask (g : G) : Sim good (fun a b => a = b ∧ good g a) 0 (Comp.ask g) (Comp.ask g) :=
  fun τ h I hI t ht => by
    rw [run_ask]; exact Lift.refl _ fun o ho => ⟨⟨rfl, (hI g t ht o ho).1⟩, rfl, (hI g t ht o ho).2⟩

/-- Programs that call no oracle, with laws `p` and `p'`. -/
theorem quiet {p : PMF α} {p' : PMF β}
    (e : ∀ τ (h : ∀ g, τ → PMF (RG g × τ)) t, c.run h t = p.map (·, t))
    (e' : ∀ τ (h : ∀ g, τ → PMF (RG g × τ)) t, c'.run h t = p'.map (·, t)) (l : Lift Ψ ε p p') :
    Sim good Ψ ε c c' := fun τ h I _ t ht => by
  rw [e, e']; exact Lift.map_iff (l.mono (fun _ _ x => ⟨x, rfl, ht⟩) le_rfl)

/-- A first part on the left that calls no oracle. -/
theorem left {Χ : γ → β → Prop} {p : PMF α} {k : α → Comp G RG γ}
    (e : ∀ τ (h : ∀ g, τ → PMF (RG g × τ)) t, c.run h t = p.map (·, t))
    (hk : ∀ a ∈ p.support, Sim good Χ ε (k a) c') : Sim good Χ ε (c >>= k) c' :=
  fun τ h I hI t ht => by
    rw [run_bind, e, PMF.bind_map]; exact Lift.bind_left fun a ha => hk a ha τ h I hI t ht

theorem right {Χ : α → δ → Prop} {p : PMF β} {k : β → Comp G RG δ}
    (e : ∀ τ (h : ∀ g, τ → PMF (RG g × τ)) t, c'.run h t = p.map (·, t))
    (hk : ∀ b ∈ p.support, Sim good Χ ε c (k b)) : Sim good Χ ε c (c' >>= k) :=
  fun τ h I hI t ht => by
    rw [run_bind, e, PMF.bind_map]; exact Lift.bind_right fun a ha => hk a ha τ h I hI t ht

/-- Two handlers for the same adversary. `w` counts the calls that cost `ε`, `v` is a budget that
the relation may use, and calls with `u q ≠ 0` are never made. -/
theorem sim {Q : Type} {R : Q → Type} {k : ∀ q, σ → Comp G RG (R q × σ)}
    {k' : ∀ q, σ' → Comp G RG (R q × σ')} {w v u : Q → ℕ} (Φ : ℕ → σ → σ' → Prop)
    (hΦ : ∀ m m' s s', m ≤ m' → Φ m' s s' → Φ m s s')
    (step : ∀ q m s s', u q = 0 → Φ (v q + m) s s' →
      Sim good (fun o o' => o.1 = o'.1 ∧ Φ m o.2 o'.2) (w q * ε) (k q s) (k' q s'))
    {A : Comp Q R α} {n m : ℕ} (hw : A.Cost w n) (hv : A.Cost v m) (hu : A.Cost u 0) {s s'}
    (hs : Φ m s s') :
    Sim good (fun o o' => o.1 = o'.1 ∧ Φ 0 o.2 o'.2) (n * ε) (A.sim k s) (A.sim k' s') := by
  induction A generalizing n m s s' with
  | pure a => exact pure ⟨rfl, hΦ _ _ _ _ (Nat.zero_le _) hs⟩ _
  | query q f ih =>
    obtain ⟨w1, w2⟩ := hw.of_query
    obtain ⟨v1, v2⟩ := hv.of_query
    obtain ⟨u1, u2⟩ := hu.of_query
    refine ((step q (m - v q) s s' (by omega) (by rwa [Nat.add_sub_cancel' v1])).bind
      (ε' := (n - w q : ℕ) * ε) ?_).mono (fun _ _ h => h) ?_
    · rintro ⟨r, t⟩ ⟨_, t'⟩ ⟨rfl, x⟩
      exact ih r (w2 r) (v2 r) (by simpa using u2 r) x
    · rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' w1]
  | sample p f ih =>
    intro τ h I hI t ht
    exact Lift.bind_same p fun b _ =>
      ih b (hw.of_sample b) (hv.of_sample b) (hu.of_sample b) hs τ h I hI t ht

end Sim

theorem fix_sim {Q : Type} {R : Q → Type} (k : ∀ q, σ → timed.Adv G RG (R q × σ)) (A : Comp Q R α)
    (s : σ) : fix H (A.sim k s) = A.sim (fun q s => fix H (k q s)) s := subst_sim ..

theorem fix_wrap (k : ∀ q, σ → timed.Adv G' RG' (RG q × σ)) (A : timed.Adv G RG α) (s : σ) :
    fix H (wrap k A s) = (fix H A).sim (fun q s => fix H (k q s)) s := by
  rw [wrap_eq, fix_sim, fix, sim_subst]
  congr 1; funext q s
  rcases q with q | q
  · rfl
  · exact (sim_ask (fun q s => fix H (k q s)) q s).symm

/-- A common context `k`, whose answers are good if those that it gets are. -/
theorem Sim.under {good : ∀ g, RG g → Prop} {good' : ∀ g, RG' g → Prop} {Ψ : α → β → Prop} {ε}
    {c : Comp G RG α} {c' : Comp G RG β} (x : Sim good Ψ ε c c')
    (k : ∀ q, σ → Comp G' RG' (RG q × σ)) (J : σ → Prop)
    (hk : ∀ q s, J s → ∀ τ (h : ∀ g, τ → PMF (RG' g × τ)) (I : τ → Prop),
      (∀ g t, I t → ∀ o ∈ (h g t).support, good' g o.1 ∧ I o.2) → ∀ t, I t →
      ∀ o ∈ ((k q s).run h t).support, good q o.1.1 ∧ J o.1.2 ∧ I o.2) {s} (hs : J s) :
    Sim good' (fun o o' => Ψ o.1 o'.1 ∧ o.2 = o'.2) ε (c.sim k s) (c'.sim k s) :=
  fun τ h I hI t ht => by
    rw [run_sim, run_sim]
    refine Lift.map_iff ((x _ (compose k h) (fun u => J u.1 ∧ I u.2) ?_ (s, t) ⟨hs, ht⟩).mono ?_ le_rfl)
    · rintro q u ⟨h1, h2⟩ o ho
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact hk q _ h1 τ h I hI _ h2 x hx
    · rintro ⟨a, s, t⟩ ⟨b, _⟩ ⟨y, rfl, z⟩
      exact ⟨⟨y, rfl⟩, rfl, z.2⟩

/-- Under `H`, a game is the fixed adversary against the evaluated handlers. -/
theorem eval_serve (h : ∀ q, σ → Comp Bytes (fun _ => Block) (RG q × σ)) (A : timed.Adv G RG α)
    (s : σ) : (eraseP (serve h A s)).eval H = (fix H A).run (fun q s => (h q s).eval H) s := by
  induction A generalizing s with
  | pure a => rfl
  | query q k ih =>
    rcases q with (n | b) | q
    · exact ih _ s
    · exact ih _ s
    · change (eraseP (hon (h q s) >>= fun o : RG q × σ => serve h (k o.1) o.2)).eval H = _
      refine (congrArg (eval H) (subst_bind ..)).trans ((eval_bind ..).trans ?_)
      exact congr (congrArg _ (congrArg (eval H) (eraseP_hon _))) (funext fun o => ih o.1 o.2)
  | sample p k ih => exact congrArg p.bind (funext fun b => ih b s)

/-- **From simulation to games**, with judges that read the output and the handlers' state. -/
theorem game_le (h : ∀ q, σ → Comp Bytes (fun _ => Block) (RG q × σ)) (s : σ)
    {A : timed.Adv G RG α} {A' : timed.Adv G RG β} {good : (Bytes → Block) → ∀ g, RG g → Prop}
    {Ψ : α → β → Prop} {ε : ℝ≥0∞} (I : (Bytes → Block) → σ → Prop) (hs : ∀ H, I H s)
    (hI : ∀ H g t, I H t → ∀ o ∈ ((h g t).eval H).support, good H g o.1 ∧ I H o.2)
    (hA : ∀ H, Sim (good H) Ψ ε (fix H A) (fix H A'))
    {j : α × σ → Comp Bytes (fun _ => Block) Bool} {j' : β × σ → Comp Bytes (fun _ => Block) Bool}
    (hj : ∀ H a b t, Ψ a b → I H t → (j (a, t)).eval H true ≤ (j' (b, t)).eval H true) :
    timed.run (serve h A s >>= fun o => hon (j o)) true ≤
      timed.run (serve h A' s >>= fun o => hon (j' o)) true + ε := by
  have e : ∀ {γ} (B : timed.Adv G RG γ) (j : γ × σ → Comp Bytes (fun _ => Block) Bool) F,
      (eraseP (serve h B s >>= fun o => hon (j o))).eval F =
        ((fix F B).run (fun q s => (h q s).eval F) s).bind fun o => (j o).eval F := fun B j F =>
    (congrArg (eval F) (subst_bind ..)).trans ((eval_bind ..).trans (congr (congrArg _
      (eval_serve h B s)) (funext fun o => congrArg (eval F) (eraseP_hon _))))
  rw [timed_run, timed_run, ← pr_true_eq, ← pr_true_eq]
  have := out_le_add (unif fun _ : Bytes => Block) (c := eraseP (serve h A s >>= fun o => hon (j o)))
    (c' := eraseP (serve h A' s >>= fun o => hon (j' o))) (c'' := (.pure () : Comp Bytes _ Unit))
    (E := (· = true)) (E' := (· = true)) (E'' := fun _ => False) (L := []) (ε := ε) fun F _ => by
      rw [Log.overlay_nil, e, e, Pr_false, add_zero, pr_true_eq, pr_true_eq, PMF.bind_apply,
        PMF.bind_apply]
      refine hA F _ _ _ (hI F) s (hs F) (fun o => (j o).eval F true) (fun o => (j' o).eval F true)
        (fun _ => PMF.coe_le_one _ _) ?_
      rintro ⟨a, t⟩ ⟨b, _⟩ ⟨x, rfl, y⟩
      exact hj F a b t x y
  simpa [Pr_false] using this

/-- One-more unforgeability. `I` is an invariant of the servers under which they answer well. -/
theorem omuAdv_le {Leak} (S : Scheme Bytes (fun _ => Block) Leak)
    {A A' : timed.Adv Srv (Srv.Ans Leak) Scheme.Forgery} {good : (Bytes → Block) → ∀ g : Srv, g.Ans Leak → Prop}
    {ε : ℝ≥0∞} (I : (Bytes → Block) → S.Servers → Prop) (hs : ∀ H, I H {})
    (hI : ∀ H g t, I H t → ∀ o ∈ ((S.servers g t).eval H).support, good H g o.1 ∧ I H o.2)
    (hA : ∀ H, Sim (good H) Eq ε (fix H A) (fix H A')) : S.omuAdv A ≤ S.omuAdv A' + ε := by
  simp only [Scheme.omuAdv, Scheme.real, Scheme.real_omu, Scheme.serve_withBook, bind_map_left]
  refine game_le _ _ (fun H s => I H s.2) hs (fun H g t ht o ho => ?_) hA ?_
  · rw [Scheme.withBook, eval_map] at ho
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact hI H g _ ht x hx
  · rintro H a _ t rfl -; exact le_rfl

end Sylvanite.Cost
