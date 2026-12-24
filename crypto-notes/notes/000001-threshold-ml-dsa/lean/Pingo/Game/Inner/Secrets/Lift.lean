import Pingo.Game.Inner.Ledger.Host
import Pingo.Game.Inner.Kernel
import Pingo.Game.Inner.Resample

/-! # Pingo: hops that hide a table of uniform values

A map `put l v` writes a table `v` of uniform values into the state, in the cells that the ledger `l` has not shown. Either the later
stage does not hold these values (`runAt_le_lazy`), or both stages hold them (`runAt_le_unread`). -/
noncomputable section
namespace Pingo.Game.Secrets
open Classical Finset Function
open Common
open scoped ENNReal

section Any
variable {Q α σ : Type} {R : Q → Type}
/-- Two hosts on one state, where `K` draws afresh what no call has read. -/
theorem run_unread {h h' : (x : Q) → σ → PMF (R x × σ)} (K : σ → PMF σ) {Inv : σ → Prop} {o : Q → Bool} {δ : ℝ≥0∞}
    (keep : ∀ x t, Inv t → ∀ s ∈ (K t).support, ∀ r ∈ (h' x s).support, Inv r.2)
    (near : ∀ x t, Inv t → ∀ F : R x × σ → ℝ≥0∞, (∀ r, F r ≤ 1) →
      mean (K t) (fun s => mean (h x s) F) ≤ mean (K t) (fun s => mean (h' x s) F) + (o x).toNat * δ)
    (same : ∀ x t, Inv t → ∀ F : R x × σ → ℝ≥0∞, mean (K t) (fun s => mean (h' x s) F) =
      mean (K t) fun s => mean (h' x s) fun r => mean (K r.2) fun s => F (r.1, s))
    {φ φ' : α × σ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1) (last : ∀ r, φ r ≤ φ' r) {p : Prog Q R α} {m : ℕ} (hp : Law.Calls o p m)
    {t : σ} (ht : Inv t) : mean (K t) (fun s => mean (lawWith h p s) φ) ≤ mean (K t) (fun s => mean (lawWith h' p s) φ') + m * δ := by
  induction p generalizing t m with
  | ret a => simp only [lawWith, mean_pure]; exact (mean_mono _ fun _ _ => last _).trans le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm, mean_comm (K t), ← mean_add_const]
    exact mean_mono _ fun b hb => ih b (hp b hb) ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (near x t ht (fun r => mean (lawWith h (k r.1) r.2) φ) fun r => mean_le_one _ one).trans ?_
    rw [same x t ht, same x t ht fun r => mean (lawWith h' (k r.1) r.2) φ']
    calc _ ≤ mean (K t) (fun s => mean (h' x s) fun r => mean (K r.2) (fun s => mean (lawWith h' (k r.1) s) φ') +
            (m - (o x).toNat : ℕ) * δ) + (o x).toNat * δ := by
          gcongr; exact mean_mono _ fun s hs => mean_mono _ fun r hr => ih r.1 (hp.2 _) (keep x t ht s hs r hr)
      _ = _ := by simp only [mean_add_const]; rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]

variable {E V : Type}
/-- The shown values of `o`, and those of `v` in the other cells. -/
def fill (o : E → Option V) (v : E → V) : E → V := fun e => (o e).getD (v e)
theorem fill_none : fill (fun _ : E => (none : Option V)) = id := rfl
variable [Fintype (E → V)] [Fintype V] [Nonempty V] [DecidableEq E] {o : E → Option V} {e : E}
theorem fill_read (h : o e = none) (G : V → (E → V) → ℝ≥0∞) : mean (unif (E → V)) (fun v => G (fill o v e) (fill o v)) =
    mean (unif V) fun u => mean (unif (E → V)) fun v => G u (fill (update o e (some u)) v) := by
  have := mean_unif_cell (V := fun _ : E => V) e fun u v => G u (fill o v)
  simp only [fill, h, Option.getD_none] at this ⊢
  refine this.trans (congrArg _ (funext fun u => congrArg _ (funext fun v => congrArg _ (funext fun i => ?_))))
  by_cases c : i = e
  · subst c; simp [fill, h]
  · simp [fill, update_of_ne c]
theorem fill_fresh (o : E → Option V) (e : E) (G : (E → V) → ℝ≥0∞) :
    mean (unif (E → V)) (fun v => mean (unif V) fun u => G (update (fill o v) e u)) =
      mean (unif (E → V)) fun v => G (fill (update o e none) v) := by
  have := mean_unif_cell (V := fun _ : E => V) e fun u v => G (update (fill o v) e u)
  rw [mean_comm]
  refine Eq.trans ?_ (this.symm.trans ?_)
  · refine congrArg _ (funext fun u => congrArg _ (funext fun v => congrArg _ (funext fun i => ?_)))
    by_cases c : i = e
    · subst c; simp
    · simp [fill, update_of_ne c]
  · refine congrArg _ (funext fun v => congrArg _ (funext fun i => ?_))
    by_cases c : i = e
    · subst c; simp [fill]
    · simp [fill, update_of_ne c]
theorem fill_guess (h : o e = none) (x : V) : mean (unif (E → V)) (fun v => ind (fill o v e = x)) = (Fintype.card V : ℝ≥0∞)⁻¹ := by
  rw [fill_read h fun u _ => ind (u = x)]; simp only [mean_const, mean_ind_eq, unif_apply]
end Any

theorem card_salt : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
variable {Γ : Family} {A : Type} [Fintype A] [Nonempty A]
/-- A way to write hidden values into the state, with a property of ledgers that allowed calls keep. -/
structure Writes (C : Finset (Party Γ)) (put : Ledger Γ → A → St Γ → St Γ) (Inv : Ledger Γ → Prop) : Prop where
  tapes : ∀ l v s, (put l v s).tapes = s.tapes
  pick : ∀ l v s, (put l v s).pick = s.pick
  msgs : ∀ l v s, (put l v s).msgs = s.msgs
  bad : ∀ l v s, (put l v s).bad = s.bad
  lost : ∀ l v s, (put l v s).lost = s.lost
  nil : Inv []
  cons : ∀ l T p x a, Inv l → l.Allows C T p x → Inv (⟨x, a⟩ :: l)
  start : ∀ T E (G : St Γ → ℝ≥0∞), mean (unif (Hid Γ)) (fun H => mean (unif A) fun v => G (put [] v { tapes := T, fair := E, hid := H })) =
    mean (unif (Hid Γ)) fun H => G { tapes := T, fair := E, hid := H }
/-- The kernel on whole states. -/
def lift (put : Ledger Γ → A → St Γ → St Γ) (t : Whole Γ) : PMF (Whole Γ) :=
  (unif A).map fun v => ((t.1.1, t.1.2.1, put t.1.1 v t.1.2.2), t.2)
theorem mean_lift (put : Ledger Γ → A → St Γ → St Γ) (t : Whole Γ) (G) :
    mean (lift put t) G = mean (unif A) fun v => G ((t.1.1, t.1.2.1, put t.1.1 v t.1.2.2), t.2) := mean_map _ _ _
variable {C : Finset (Party Γ)} {put : Ledger Γ → A → St Γ → St Γ} {Inv : Ledger Γ → Prop} {n : ℕ} {key : KeyOnly.Public}
  {part : Parts Γ} {δ : ℝ≥0∞}
theorem Writes.keep (w : Writes C put Inv) (n : ℕ) (z : Bytes ⊕ Inner Γ) (t : Whole Γ) (ht : Inv t.1.1) :
    ∀ r ∈ (hostAt n C key part z t).support, Inv r.2.1.1 :=
  hostAt_keeps (I := fun l _ => Inv l) (fun l _ _ x i a _ _ => w.cons l _ _ x _ i a) z t ht
theorem Writes.allows (w : Writes C put Inv) {l l' : Ledger Γ} {v s x} :
    l.Allows C (put l' v s).tapes (put l' v s).pick x ↔ l.Allows C s.tapes s.pick x := by rw [w.tapes, w.pick]
theorem Writes.first (w : Writes C put Inv) (n : ℕ) (D : Outer Γ (Bytes × Sig)) :
    runAt n C key part D = mean (unif (Tapes Γ)) fun T => mean (unif (Fair Γ)) fun E => mean (unif (Hid Γ)) fun H =>
      mean (lift put (first T E H)) fun s => mean (lawWith (hostAt n C key part) D s) (verdict n key) := by
  simp only [mean_lift, runAt]
  exact congrArg _ (funext fun T => congrArg _ (funext fun E => (w.start T E fun s =>
    mean (lawWith (hostAt n C key part) D (([], False, s), fun _ => none)) (verdict n key)).symm))
theorem verdict_succ (hn : n < 5) : verdict (Γ := Γ) n key = verdict (n + 1) key := by
  funext r; simp only [verdict, show ¬ 6 ≤ n by omega, show ¬ 6 ≤ n + 1 by omega]

/-- The later stage does not hold the hidden values. -/
theorem runAt_le_lazy (w : Writes C put Inv) (hn : n < 5)
    (step : ∀ l s t x, Inv l → l.Allows C s.tapes s.pick x → ∀ F : (x.Ans × St Γ) × Fips → ℝ≥0∞, (∀ r, F r ≤ 1) →
      mean (unif A) (fun v => mean (lawWith fipsRo (stage C key part n l x (put l v s)) t) F) ≤
        mean (lawWith fipsRo (stage C key part (n + 1) l x s) t) (fun r => mean (unif A) fun v =>
          F ((r.1.1, put (⟨x, r.1.1⟩ :: l) v r.1.2), r.2)) + (guesses (.inr x)).toNat * δ)
    {D : Outer Γ (Bytes × Sig)} {g : ℕ} (hD : Law.Calls guesses D g) :
    runAt n C key part D ≤ runAt (n + 1) C key part D + g * δ := by
  rw [w.first n, runAt]
  simp only [← mean_add_const]
  refine mean_mono _ fun T _ => mean_mono _ fun E _ => mean_mono _ fun H _ => ?_
  simp only [mean_add_const]
  refine run_kernel (lift put) (Inv := fun t => Inv t.1.1) (w.keep _) ?_ (verdict_le n key) ?_ hD (t := first T E H) w.nil
  · rintro (y | x) ⟨⟨l, f, s⟩, t⟩ i F one
    · simp only [mean_lift, hostAt_hash, mean_map]; rw [mean_comm]; exact le_self_add
    by_cases a : l.Allows C s.tapes s.pick x
    · simp only [mean_lift, hostAt_allowed a, mean_map, mean_map, hostAt_allowed (w.allows.2 a)]
      exact step l s t x i a _ fun _ => one _
    · simp only [mean_lift, hostAt_refused a, mean_pure, mean_pure, hostAt_refused (w.allows.not.2 a)]; exact le_self_add
  · intro a t _
    rw [mean_lift, ← verdict_succ hn]
    simp only [verdict, w.msgs, w.bad, w.lost, mean_const, le_refl]

/-- Both stages hold the hidden values. -/
theorem runAt_le_unread (w : Writes C put Inv) (hn : n < 5)
    (near : ∀ l s t x, Inv l → l.Allows C s.tapes s.pick x → ∀ F : (x.Ans × St Γ) × Fips → ℝ≥0∞, (∀ r, F r ≤ 1) →
      mean (unif A) (fun v => mean (lawWith fipsRo (stage C key part n l x (put l v s)) t) F) ≤
        mean (unif A) (fun v => mean (lawWith fipsRo (stage C key part (n + 1) l x (put l v s)) t) F) + (guesses (.inr x)).toNat * δ)
    (again : ∀ l s, Inv l → ∀ G : St Γ → ℝ≥0∞, mean (unif A) (fun v => G (put l v s)) =
      mean (unif A) fun v => mean (unif A) fun v' => G (put l v' (put l v s)))
    (same : ∀ l s t x, Inv l → l.Allows C s.tapes s.pick x → ∀ F : (x.Ans × St Γ) × Fips → ℝ≥0∞,
      mean (unif A) (fun v => mean (lawWith fipsRo (stage C key part (n + 1) l x (put l v s)) t) F) =
        mean (unif A) fun v => mean (lawWith fipsRo (stage C key part (n + 1) l x (put l v s)) t) fun r => mean (unif A) fun v' =>
          F ((r.1.1, put (⟨x, r.1.1⟩ :: l) v' r.1.2), r.2))
    {D : Outer Γ (Bytes × Sig)} {g : ℕ} (hD : Law.Calls guesses D g) :
    runAt n C key part D ≤ runAt (n + 1) C key part D + g * δ := by
  rw [w.first n, w.first (n + 1)]
  simp only [← mean_add_const]
  refine mean_mono _ fun T _ => mean_mono _ fun E _ => mean_mono _ fun H _ => ?_
  simp only [mean_add_const]
  refine run_unread (lift put) (Inv := fun t => Inv t.1.1) ?_ ?_ ?_ (verdict_le n key) (fun r => (verdict_succ hn ▸ le_rfl)) hD w.nil
  · intro z t i s hs
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
    exact w.keep _ z _ i
  · rintro (y | x) ⟨⟨l, f, s⟩, t⟩ i F one
    · simp only [mean_lift, hostAt_hash, mean_map]; exact le_self_add
    by_cases a : l.Allows C s.tapes s.pick x
    · simp only [mean_lift, mean_map, hostAt_allowed (w.allows.2 a)]
      exact near l s t x i a _ fun _ => one _
    · simp only [mean_lift, mean_pure, hostAt_refused (w.allows.not.2 a)]; exact le_self_add
  · rintro (y | x) ⟨⟨l, f, s⟩, t⟩ i F
    · simp only [mean_lift, hostAt_hash, mean_map]
      rw [mean_comm, mean_comm (unif A)]
      exact congrArg _ (funext fun r => again l s i fun s => F (r.1, (l, f, s), r.2))
    by_cases a : l.Allows C s.tapes s.pick x
    · simp only [mean_lift, mean_map, hostAt_allowed (w.allows.2 a)]
      exact same l s t x i a fun r => F (r.1.1, (⟨x, r.1.1⟩ :: l, f, r.1.2), r.2)
    · simp only [mean_lift, mean_pure, hostAt_refused (w.allows.not.2 a)]
      exact again l s i fun s => F (_, (l, True, s), t)
end Pingo.Game.Secrets
