import Refine.Freshet.Statement.Prepare.Broken
import Refine.Freshet.Proof.Carry.Hidden.Odds
/-! # Runs side by side, and draws made early -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono leaves_serve_inv)
open scoped ENNReal
variable {Q X α β γ δ σ τ ε : Type} {R : Q → Type} {V : X → Type}

/-- Under every host, the results of both programs are related and the host ends alike. -/
def Sim (S : α → β → Prop) (p : Prog Q R α) (q : Prog Q R β) : Prop := ∀ (ε : Type) (g : (z : Q) → ε → PMF (R z × ε)) e,
  Coupled (fun r r' => S r.1 r'.1 ∧ r.2 = r'.2) 1 0 (lawWith g p e) (lawWith g q e)
namespace Sim
variable {S : α → β → Prop} {S' : γ → δ → Prop} {p : Prog Q R α} {q : Prog Q R β}
theorem pure {a b} (h : S a b) : Sim (R := R) S (pure a) (pure b) := fun _ _ _ => Coupled.pure ⟨h, rfl⟩
theorem bind {f : α → Prog Q R γ} {f' : β → Prog Q R δ} (h : Sim S p q) (h' : ∀ a b, S a b → Sim S' (f a) (f' b)) : Sim S' (p >>= f) (q >>= f') := fun ε g e => by
  rw [lawWith_seq, lawWith_seq]
  exact ((h ε g e).bind fun r r' c => by rw [c.2]; exact h' _ _ c.1 ε g _).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
theorem map {f : α → γ} {f' : β → δ} (h : Sim S p q) (h' : ∀ a b, S a b → S' (f a) (f' b)) : Sim S' (f <$> p) (f' <$> q) := h.bind fun a b c => pure (h' a b c)
theorem refl (p : Prog Q R α) : Sim Eq p p := fun _ _ _ => (Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl⟩) le_rfl le_rfl
theorem both (p : Prog Q R ε) {f : ε → α} {f' : ε → β} (h : ∀ x, S (f x) (f' x)) : Sim S (f <$> p) (f' <$> p) := (refl p).map fun a _ e => e ▸ h a
theorem mono {S₂ : α → β → Prop} (h : Sim S p q) (i : ∀ a b, S a b → S₂ a b) : Sim S₂ p q := fun ε g e => (h ε g e).mono (fun _ _ c => ⟨i _ _ c.1, c.2⟩) le_rfl le_rfl
/-- A draw whose law is that of two draws. -/
theorem split {l : PMF ε} {μ : PMF γ} {φ : γ → ε → ε} (law : ∀ F, mean l F = mean μ fun y => mean l fun x => F (φ y x)) {f : ε → α} {f' : γ → ε → β}
    (h : ∀ y x, S (f (φ y x)) (f' y x)) : Sim (R := R) S (f <$> sample l) (sample μ >>= fun y => f' y <$> sample l) := fun _ g e F F' _ hF => by
  simp only [one_mul, add_zero, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_sample_seq]
  rw [law]
  exact mean_mono _ fun y _ => mean_mono _ fun x _ => hF _ _ ⟨h y x, rfl⟩
end Sim
theorem Top.coupled_self (p : PMF α) : Coupled (fun x y => x = y ∧ x ∈ p.support) 1 0 p p := fun F F' _ h => by
  rw [one_mul, add_zero]; exact mean_mono _ fun x hx => h x x ⟨rfl, hx⟩
theorem chain' {S : α → β → Prop} {S' : β → γ → Prop} {p : PMF α} {q : PMF β} {r : PMF γ} (c : Coupled S 1 0 p q) (c' : Coupled S' 1 0 q r) :
    Coupled (fun x z => ∃ y, S x y ∧ S' y z) 1 0 p r := fun F K h1 h => by
  have e := c F (fun y => min 1 (⨅ z : {z // S' y z}, K z)) h1 fun x y s => le_min (h1 x) (le_iInf fun z => h x z ⟨y, s, z.2⟩)
  have e' := c' _ K (fun y => min_le_left 1 (⨅ z : {z // S' y z}, K z)) fun y z s => (min_le_right ..).trans (iInf_le (fun z : {z // S' y z} => K z) ⟨z, s⟩)
  rw [one_mul, add_zero] at e e' ⊢
  exact e.trans e'
theorem lf {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := leaves_bind h fun _ c => c
theorem mem_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (z : Q) → ε → PMF (R z × ε)) (e) : ∀ r ∈ (lawWith g p e).support, P r.1 := by
  induction p generalizing e with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) e r hb
  | ask x k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (h b.1) b.2 r hb
variable (g : (z : Q) → ε → PMF (R z × ε))
/-- The chance that the host ends in A. -/
def ends (p : Prog X V α) (h : (x : X) → σ → Prog Q R (V x × σ)) (s : σ) (e : ε) (A : σ → Prop) : ℝ≥0∞ := mean (lawWith g (p.serve h s) e) fun r => ind (A r.1.2)
theorem ends_le_one (p : Prog X V α) (h : (x : X) → σ → Prog Q R (V x × σ)) (s e A) : ends g p h s e A ≤ 1 := mean_ind_le_one ..
theorem ends_call (x : X) (f : V x → Prog X V α) (h : (x : X) → σ → Prog Q R (V x × σ)) (s e A) :
    ends g (call x >>= f) h s e A = mean (lawWith g (h x s) e) fun r => ends g (f r.1.1) h r.1.2 r.2 A := by
  simp only [ends, serve_seq, serve_call, mean_lawWith_seq]
theorem ends_sample (l : PMF β) (f : β → Prog X V α) (h : (x : X) → σ → Prog Q R (V x × σ)) (s e A) :
    ends g (sample l >>= f) h s e A = mean l fun b => ends g (f b) h s e A := by
  simp only [ends, serve_seq, serve_sample, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample]
variable {g} {h : (x : X) → σ → Prog Q R (V x × σ)} {A : σ → Prop}
theorem ends_run {h' : (x : X) → τ → Prog Q R (V x × τ)} {I : σ → τ → Prop} {Won A' : τ → Prop} (won : ∀ x t, Won t → Leaves (Won ·.2) (h' x t)) (wins : ∀ t, Won t → A' t)
    (step : ∀ x s t, I s t → Sim (fun r r' => Won r'.2 ∨ r.1 = r'.1 ∧ I r.2 r'.2) (h x s) (h' x t)) (last : ∀ s t, I s t → A s → A' t)
    (p : Prog X V α) {s t} (c : I s t) (e) : ends g p h s e A ≤ ends g p h' t e A' := by
  induction p using Prog.induction_do generalizing s t e with
  | hp a => exact (mean_pure ..).le.trans ((ind_mono (last s t c)).trans (Eq.ge (mean_pure ..)))
  | hs β l f ih => rw [ends_sample, ends_sample]; exact mean_mono _ fun b _ => ih b c e
  | hc x f ih =>
    rw [ends_call, ends_call]
    simpa using step x s t c ε g e _ (fun r => ends g (f r.1.1) h' r.1.2 r.2 A') (fun _ => ends_le_one ..) fun r r' ⟨d, e'⟩ => d.elim (fun d => (ends_le_one ..).trans
      (le_mean _ fun u hu => (ind_pos (wins _ (mem_leaves (leaves_serve_inv won _ d) g _ u hu))).ge)) fun d => by rw [← d.1, ← e']; exact ih _ d.2 _
/-- **A draw that one call makes can be made ahead.** Pre holds until that call, and Post from then on. -/
theorem ends_early {μ : PMF β} {h' : β → (x : X) → τ → Prog Q R (V x × τ)} {Pre : σ → τ → Prop} {Post : β → σ → τ → Prop} {Won A' : β → τ → Prop}
    (won : ∀ y x t, Won y t → Leaves (Won y ·.2) (h' y x t)) (wins : ∀ y t, Won y t → A' y t)
    (post : ∀ y x s t, Post y s t → Sim (fun r r' => Won y r'.2 ∨ r.1 = r'.1 ∧ Post y r.2 r'.2) (h x s) (h' y x t)) (last : ∀ y s t, Post y s t → A s → A' y t)
    (pre : ∀ x s t, Pre s t → (∃ q, (∀ y, h' y x t = q) ∧ Sim (fun r r' => r.1 = r'.1 ∧ Pre r.2 r'.2) (h x s) q) ∨
      Sim (fun r (w : β × V x × τ) => Won w.1 w.2.2 ∨ r.1 = w.2.1 ∧ Post w.1 r.2 w.2.2) (h x s) (sample μ >>= fun y => (y, ·) <$> h' y x t))
    (first : ∀ s t, Pre s t → A s → ∀ y, A' y t) (p : Prog X V α) {s t} (c : Pre s t) (e) :
    ends g p h s e A ≤ mean μ fun y => ends g p (h' y) t e (A' y) := by
  induction p using Prog.induction_do generalizing s t e with
  | hp a => exact (mean_pure ..).le.trans (le_mean _ fun y _ => (ind_mono fun d => first s t c d y).trans (Eq.ge (mean_pure ..)))
  | hs β l f ih => simp only [ends_sample]; rw [mean_comm]; exact mean_mono _ fun b _ => ih b c e
  | hc x f ih =>
    simp only [ends_call]
    rcases pre x s t c with ⟨q, e', d⟩ | d
    · simp only [e']
      rw [mean_comm]
      simpa using d ε g e _ (fun r => mean μ fun y => ends g (f r.1.1) (h' y) r.1.2 r.2 (A' y)) (fun _ => ends_le_one ..) fun r r' ⟨d, e'⟩ => by
        rw [← d.1, ← e']; exact ih _ d.2 _
    · simpa only [one_mul, add_zero, mean_lawWith_sample_seq, mean_lawWith_map] using d ε g e _
        (fun w => ends g (f w.1.2.1) (h' w.1.1) w.1.2.2 w.2 (A' w.1.1)) (fun _ => ends_le_one ..) fun r w ⟨d, e'⟩ => d.elim (fun d => (ends_le_one ..).trans
          (le_mean _ fun u hu => (ind_pos (wins _ _ (mem_leaves (leaves_serve_inv (won _) _ d) g _ u hu))).ge)) fun d => by
            rw [← d.1, ← e']; exact ends_run (won _) (wins _) (post _) (last _) _ d.2 _
theorem pr_ends (E : Env Q R) (p : Prog X V α) (h : (x : X) → σ → Prog Q R (V x × σ)) (s A) :
    ENNReal.ofReal (E.Pr ((fun r => A r.2) <$> p.serve h s)) = mean E.start fun e => ends E.answer p h s e A := by
  simp only [Env.ofReal_pr, Env.law_true, mean_lawWith_map, ends]

variable [Lock] {Y : Setting} {Q' : Type} {R' : Q' → Type}
/-- The host h, beside the oracles. -/
def onto (h : (x : Call Y) → σ → Prog Q R (x.Reply × σ)) : (x : Q ⊕ Call Y) → σ → Prog Q R (Two R Call.Reply x × σ)
  | .inl z, s => (·, s) <$> call z
  | .inr x, s => h x s
theorem vault_serve (k : (z : Q') → τ → Prog Q R (R' z × τ)) (x : Call Y) (v t) : (vault x v).serve k t = (·, t) <$> vault x v := by
  cases x <;> simp only [vault] <;> first | rfl | (split <;> rfl)
/-- The call is no draw. -/
def Call.Rests : Call Y → Prop | .life _ | .keys .. => False | _ => True
theorem drawn_plain {x : Call Y} (h : x.Rests) (get : ℕ → Bytes → Prog Q R (Val Y)) (u : Drawing Y) : drawn get x u = (fun r => (r.1, r.2, u.2)) <$> vault x u.1 := by
  cases x <;> first | exact h.elim | rfl
theorem Call.kinds (x : Call Y) : x.Rests ∨ (∃ r, x = .life r) ∨ ∃ κ l r, x = .keys κ l r := by
  cases x <;> first | exact .inl trivial | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, _, _, rfl⟩)
theorem ideal_serve (k : (z : Q') → τ → Prog Q R (R' z × τ)) (x : Call Y) (u t) : (drawn ideal x u).serve k t = (·, t) <$> drawn ideal x u := by
  obtain ⟨v, L⟩ := u
  cases x <;> first | rfl | (simp only [drawn]; split <;> rfl) | (simp only [drawn, vault]; split <;> rfl)

end Refine.Freshet.Whole.Links
