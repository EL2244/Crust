import Pingo.Masks.Proof.Bits
import Pingo.Masks.Proof.Total
import Common.Tools.Subgaussian
/-! # Pieces in streams that are drawn ahead -/
noncomputable section
namespace Pingo.Masks.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {Q X G α σ : Type} {R : Q → Type} {L : ℕ} [Fintype G]

theorem unif_pi (β : Type) [Fintype β] [Nonempty β] : unif (G → β) = Subgaussian.pi fun _ : G => unif β := by
  ext y
  simp only [Subgaussian.pi_apply, unif_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

theorem streams_eq (G : Type) [Fintype G] (L : ℕ) : streams G L = Subgaussian.pi fun _ : G => fair L := by
  rw [streams, unif_pi]
  exact (Subgaussian.pi_map (fun _ : G => unif (Fin L → Bool)) fun _ => fill).symm

theorem mean_streams_prod (F : G → Stream → ℝ≥0∞) :
    mean (streams G L) (fun st => ∏ g, F g (st g)) = ∏ g, mean (fair L) (F g) := by
  rw [streams_eq]; exact Subgaussian.mean_pi_prod (fun _ => fair L) F

theorem mean_streams_one (g : G) (F : Stream → ℝ≥0∞) : mean (streams G L) (fun st => F (st g)) = mean (fair L) F := by
  have := mean_streams_prod (L := L) fun g' s => if g' = g then F s else 1
  rw [prod_eq_single g (fun g' _ h => by simp [h]) (by simp)] at this
  simpa using this

theorem mean_fair_read {k o : ℕ} (h : o + width k ≤ L) (F : ℤ → ℝ≥0∞) :
    mean (fair L) (fun s => F (read k s o)) = mean (piece k) F := by
  obtain ⟨r, rfl⟩ : ∃ r, L = o + (width k + r) := ⟨L - o - width k, by omega⟩
  have e (s t u : Stream) : read k (join o s (join (width k) t u)) o = read k t 0 := read_congr fun i hi => by
    rw [join, if_neg (by omega), join, if_pos (by omega), Nat.add_sub_cancel_left, zero_add]
  simp only [mean_fair_add o, mean_fair_add (width k), e, mean_const, piece, mean_map']

theorem anywhere : Anywhere := fun _ _ _ h => ext_mean fun F => (mean_map' ..).trans (mean_fair_read h F)

/-- The bits of `a` at the places in `S`, and those of `b` elsewhere. -/
def mix (S : G → ℕ → Prop) (a b : G → Stream) : G → Stream := fun g i => if S g i then a g i else b g i

theorem mean_mix (S : G → ℕ → Prop) (F : (G → Stream) → ℝ≥0∞) :
    mean (streams G L) F = mean (streams G L) fun a => mean (streams G L) fun b => F (mix S a b) := by
  let m (a b : G → Fin L → Bool) : G → Fin L → Bool := fun g i => if S g i then a g i else b g i
  let e : Equiv.Perm ((G → Fin L → Bool) × (G → Fin L → Bool)) :=
    Involutive.toPerm (fun p => (m p.1 p.2, m p.2 p.1)) fun p => by
      ext g i <;> simp only [m] <;> split_ifs <;> rfl
  have f (a b : G → Fin L → Bool) : mix S (fun g => fill (a g)) (fun g => fill (b g)) = fun g => fill (m a b g) := by
    funext g i
    simp only [mix, fill, m]
    split_ifs <;> rfl
  have := mean_unif_equiv e fun p => F fun g => fill (p.1 g)
  simp only [mean_unif_prod, mean_const] at this
  simp only [streams, mean_map', f]
  exact this.symm

variable (P : Layout G X L)

theorem mean_kept (x : X) (F : ℤ → ℝ≥0∞) :
    mean (streams G L) (fun st => F (P.piece st x)) = mean (piece (P.size x + 43)) F :=
  (mean_streams_one (P.stream x) fun s => F (read (P.size x + 43) s (P.pos x))).trans (mean_fair_read (P.inside x) F)

theorem resample (x : X) (F : ℤ → (G → Stream) → ℝ≥0∞)
    (hF : ∀ v st st', (∀ y, y ≠ x → P.piece st y = P.piece st' y) → F v st = F v st') :
    mean (streams G L) (fun st => F (P.piece st x) st) =
      mean (piece (P.size x + 43)) fun v => mean (streams G L) (F v) := by
  let S : G → ℕ → Prop := fun g i => g = P.stream x ∧ P.pos x ≤ i ∧ i < P.pos x + width (P.size x + 43)
  rw [mean_mix S, ← mean_kept]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [show P.piece (mix S a b) x = P.piece a x from read_congr fun i hi => if_pos ⟨rfl, by omega, by omega⟩]
  refine hF _ _ _ fun y hy => read_congr fun i hi => if_neg fun ⟨h1, h2, h3⟩ => ?_
  have := P.apart y x hy h1
  omega

variable {P} {h : (x : Q) → σ → PMF (R x × σ)}

omit [Fintype G] in
theorem run_congr {st st' : G → Stream} (φ : α × σ → ℝ≥0∞) (p : Reading Q R X α) : ∀ s used, P.Once h p s used →
    (∀ y, y ∉ used → P.piece st y = P.piece st' y) →
    mean (lawWith (host (host h fun x => pure (P.piece st x)) fun c => pure (P.answer st c)) p s) φ =
      mean (lawWith (host (host h fun x => pure (P.piece st' x)) fun c => pure (P.answer st' c)) p s) φ := by
  induction p with
  | ret a => intros; simp only [lawWith_ret]
  | draw d k ih =>
    intro s used o e
    simp only [lawWith_draw, mean_bind]
    exact mean_congr _ fun b hb => ih b s used (o b hb) e
  | ask x k ih =>
    intro s used o e
    rcases x with (x | x) | ⟨x, y, D⟩
    · simp only [lawWith_ask, mean_bind, host]
      exact mean_congr _ fun r hr => ih r.1 r.2 used (o r hr) e
    · simp only [lawWith_ask, mean_bind, host, mean_map', mean_pure', e x o.1]
      exact ih _ s _ (o.2 _) fun z hz => e z fun hu => hz (.inr hu)
    · obtain ⟨o1, o2, o3⟩ := o
      have : P.answer st ⟨x, y, D⟩ = P.answer st' ⟨x, y, D⟩ := by
        rcases y with _ | y
        · simp [Layout.answer, e x o1]
        · simp [Layout.answer, e x o1, e y (o2 y rfl).1]
      simp only [lawWith_ask, mean_bind, host, mean_map', mean_pure', this]
      exact ih _ s _ (o3 _) fun z hz => e z fun hu => hz (.inl hu)

theorem run_fresh (φ : α × σ → ℝ≥0∞) (p : Reading Q R X α) : ∀ s used, P.Once h p s used →
    mean (streams G L) (fun st =>
      mean (lawWith (host (host h fun x => pure (P.piece st x)) fun c => pure (P.answer st c)) p s) φ) =
      mean (lawWith (host (host h fun x => piece (P.size x + 43)) fun c => (P.entry c).real) p s) φ := by
  let run (st : G → Stream) (p : Reading Q R X α) (s : σ) :=
    mean (lawWith (host (host h fun x => pure (P.piece st x)) fun c => pure (P.answer st c)) p s) φ
  induction p with
  | ret a => intros; simp only [lawWith_ret, mean_const]
  | draw d k ih =>
    intro s used o
    simp only [lawWith_draw, mean_bind]
    rw [mean_comm]
    exact mean_congr _ fun b hb => ih b s used (o b hb)
  | ask x k ih =>
    intro s used o
    rcases x with (x | x) | ⟨x, y, D⟩
    · simp only [lawWith_ask, mean_bind, host]
      rw [mean_comm]
      exact mean_congr _ fun r hr => ih r.1 r.2 used (o r hr)
    · simp only [lawWith_ask, mean_bind, host, mean_map', mean_pure']
      exact (resample P x (fun v st => run st (k v) s) fun v st st' e => run_congr φ _ s _ (o.2 _) fun z hz =>
        e z fun hu => hz (.inl hu)).trans (congrArg _ (funext fun v => ih _ s _ (o.2 _)))
    · obtain ⟨o1, o2, o3⟩ := o
      simp only [lawWith_ask, mean_bind, host, mean_map', mean_pure']
      rcases y with _ | y
      · simp only [show ∀ st, P.answer st ⟨x, none, D⟩ = D + P.piece st x from fun _ => congrArg _ (add_zero _),
          show (P.entry ⟨x, none, D⟩).real = shift D (piece (P.size x + 43)) from rfl, shift, mean_map']
        exact (resample P x (fun v st => run st (k (D + v)) s) fun v st st' e => run_congr φ _ s _ (o3 _) fun z hz =>
          e z fun hu => hz (.inr (.inl hu))).trans (congrArg _ (funext fun v => ih _ s _ (o3 _)))
      · obtain ⟨-, y1, y2⟩ := o2 y rfl
        simp only [show ∀ st, P.answer st ⟨x, some y, D⟩ = D + (P.piece st x + P.piece st y) from fun _ => rfl,
          show (P.entry ⟨x, some y, D⟩).real = shift D (conv (piece (P.size x + 43)) (piece (P.size x + 43))) from rfl,
          shift, mean_map', conv, mean_bind', mean_pure']
        refine (resample P x (fun v st => run st (k (D + (v + P.piece st y))) s) fun v st st' e => ?_).trans
          (congrArg _ (funext fun v => ?_))
        · rw [e y y1]; exact run_congr φ _ s _ (o3 _) fun z hz => e z fun hu => hz (.inr (.inl hu))
        · refine (resample P y (fun v' st => run st (k (D + (v + v'))) s) fun v st st' e =>
            run_congr φ _ s _ (o3 _) fun z hz => e z fun hu => hz (.inr (.inr (hu ▸ rfl)))).trans ?_
          rw [y2]
          exact congrArg _ (funext fun v => ih _ s _ (o3 _))

theorem ahead : Ahead := by
  intro Q R G X α _ L P E p o
  refine ext_mean fun φ => ?_
  let S : G → ℕ → Prop := fun g i => ∃ x, P.stream x = g ∧ P.pos x ≤ i ∧ i < P.pos x + width (P.size x + 43)
  have e1 (a b : G → Stream) : P.blank (mix S a b) = P.blank b := by
    funext g i
    simp only [Layout.blank, mix, S]
    split_ifs <;> rfl
  have e2 (a b : G → Stream) : P.piece (mix S a b) = P.piece a :=
    funext fun x => read_congr fun i hi => if_pos ⟨x, rfl, by omega, by omega⟩
  have e3 (a b : G → Stream) : P.answer (mix S a b) = P.answer a := by
    funext c
    rw [Layout.answer, e2, Layout.answer]
  simp only [Layout.real, Layout.fresh, mean_bind]
  rw [mean_mix S, mean_comm]
  refine congrArg _ (funext fun b => ?_)
  simp only [e1, e2, e3, Env.law, mean_bind, mean_map, masked, Layout.plain]
  rw [mean_comm]
  exact mean_congr _ fun s hs => run_fresh _ _ s _ (o _ s hs)

theorem fromStreams_of (g : Game5) : FromStreams := by
  intro Q R G X _ L P E p N Qs Qp block pool a a2 a12 hN m
  rw [ahead Q R G X _ L P E p fun st s hs => (m st s hs).1]
  exact printed_of_renyi a2 hN (renyi_bind_right (by linarith) _ fun st _ =>
    renyi_masked g P.entry (P.plain E) _ a2 a12 fun s hs => (m _ s hs).2)

end Pingo.Masks.Proof
