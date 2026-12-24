import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.Sound
import Rime.Counted.Proof.Library.Comp
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val Quantum Function
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β I' Q' α' Z σ σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {δ : ℝ≥0∞} {E : Library} {ρ : ℕ}

def Fair (good : Q → Prop) (fine : α → Prop) : Prog Q R α → Prop
  | .ret a => fine a | .draw l k => ∀ b ∈ l.support, Fair good fine (k b) | .ask x k => good x ∧ ∀ r, Fair good fine (k r)
theorem Fair.of_calls {bad : Q → Bool} {good : Q → Prop} {fine : α → Prop} (hf : ∀ x, ¬ bad x → good x) :
    ∀ {p : Prog Q R α}, Law.Calls bad p 0 → Law.Spends (fun _ => false) p 0 (fun a _ => fine a) → Fair good fine p
  | .ret _, _, h => h
  | .draw _ _, h, h' => fun c hc => of_calls hf (h c hc) (h' c hc)
  | .ask x k, ⟨h3, h4⟩, ⟨_, h5⟩ => by
    have hb : bad x = false := by cases hx : bad x <;> simp_all
    simp only [hb, Bool.toNat_false, Nat.sub_zero] at h4 h5
    exact ⟨hf x (by simp [hb]), fun r => of_calls hf (h4 r) (h5 r)⟩
theorem kept_still {ν : (z : Z) → PMF (V z)} {h : (x : Q') → σ → PMF (R' x × σ)} {bad : Z → Bool} (F : β × Tab V × σ → ℝ≥0∞) :
    ∀ (p : Prog (Q' ⊕ Z) (Two R' V) β) (T : Tab V) (s : σ), Law.Calls (Sum.elim (fun _ => false) bad) p 0 → (∀ z, bad z → T z = none) →
    avg (lawWith (kept ν h) p (T, s)) F ≤ avg (lawWith (kept ν h) p (T, s)) fun r => if ∀ z, bad z → r.2.1 z = none then F r else 0
  | .ret a, T, s, _, hT => by simp only [lawWith, avg_pure, if_pos hT, le_refl]
  | .draw l k, T, s, H, hT => by
    rw [lawWith, avg_bind', avg_bind']
    exact avg_mono _ fun b hb => kept_still F (k b) T s (H b hb) hT
  | .ask (.inl x) k, T, s, H, hT => by
    rw [lawWith, avg_bind', avg_bind', avg_below, avg_below]
    exact avg_mono _ fun r _ => kept_still F (k r.1) T r.2 (H.2 r.1) hT
  | .ask (.inr z) k, T, s, H, hT => by
    have hz : ¬ bad z := fun e => by have := H.1; simp [e] at this
    have next (a : V z) := H.2 a
    simp only [Sum.elim_inr, hz, Bool.toNat_false, Nat.sub_zero] at next
    rw [lawWith, avg_bind', avg_bind', avg_own, avg_own]
    cases T z with
    | some a => exact kept_still F (k a) T s (next a) hT
    | none => exact avg_mono _ fun a _ => kept_still F (k a) _ s (next a) fun y hy =>
        (update_of_ne (by rintro rfl; exact hz hy) _ _).trans (hT y hy)
variable [Data Q'] [∀ x, Data (R' x)] [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
  [Data I'] [Data α'] [Nonempty α'] [Inj Q']
structure Tops (U : Port Q R) (rα : Rep α) (good : Q → Prop) (fine : α → Prop) (b : ℕ) : Prop where
  (call : ∀ x, good x → U.call x (.inl (code x))) (reply : ∀ x r w, U.reply x r w → sized b r w) (out : ∀ a, fine a → rα a (code a))
variable {M : Reduction} {o : Q → Bool} {good : Q → Prop} {fine : α → Prop} {L : Layer I R α I' R' α'} {U : Port Q R}
  {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ} {rI : Rep I} {rα : Rep α} {rI' : Rep I'} {st b b' out : ℕ} {ok : Val → Prop}
theorem Cert.quick (C : Cert E δ M o L U J S rI rα rI' (sized b') st (fun _ => out) fun _ => 0) (H : Tops U rα good fine b)
    (G : Grounded E R' ρ J) {τ : Q → ℕ} (hτ : ∀ x, o x → good x ∧ U.fee x + (code x).size ≤ τ x) {k s t} (hS : S k s t) :
    M.Quick R R' E o ρ b τ t := fun y hy =>
  Ends.mono (fun z _ ⟨a, _, ⟨e, _, h⟩, _⟩ => have e' := H.reply _ _ _ e; have := (hτ y hy).2; ⟨by omega, ⟨a.1, e'.1.symm⟩, e'.2⟩)
    ((C.ans y _ s t k hy (H.call y (hτ y hy).1) hS).ends G _)
theorem Cert.owns (C : Cert E δ M o L U J S rI rα rI' (sized b') st (fun _ => out) fun _ => 0) (H : Tops U rα good fine b)
    (G : Grounded E R' ρ J) (hok : ∀ k s t, S k s t → ok t) (a : Prog Q R α) : ∀ s t k N n, S k s t → Fair good fine a →
    Charged o (fun x => U.fee x + (code x).size) (fun a => out + (code a).size + b') a N → N + k ≤ n → M.Own α' R' E o ρ b ok a t n := by
  induction a with
  | ret a =>
    refine fun s t k N n hS hf hc hn => ⟨hok _ _ _ hS, ?_⟩
    exact Ends.mono (fun z _ ⟨b, _, ⟨e, h⟩, _⟩ => by
      change out + (code a).size + b' ≤ N at hc; have := e.2; exact ⟨by omega, ⟨b, e.1.symm⟩, by omega⟩)
      ((C.last a _ s t k (H.out a hf) hS).ends G _)
  | draw l f ih => exact fun s t k N n hS hf hc hn => ⟨hok _ _ _ hS, fun b hb => ih b s t k N n hS (hf b hb) (hc b hb) hn⟩
  | ask x f ih =>
    refine fun s t k N n hS hf hc hn => ⟨hok _ _ _ hS, ?_⟩
    change ite _ _ _ at hc ⊢
    split_ifs at hc ⊢ with hx
    · exact fun r => ih r s t k N n hS (hf.2 r) (hc r) hn
    · refine Ends.mono ?_ ((C.host x _ s t k hx (H.call x hf.1) hS).ends G _)
      rintro z m ⟨y, g, ⟨e, k', h1, h2⟩, h3⟩
      have e' := H.reply _ _ _ e
      have := hc.1
      beta_reduce at this hc
      exact ⟨by omega, ⟨⟨y.1, e'.1.symm⟩, e'.2⟩, ih _ y.2 _ k' _ _ h1 (hf.2 _) (hc.2 _) (by omega)⟩
theorem Cert.served {g : (x : Q' ⊕ L.Z) → σ₁ → PMF (Two R' L.V x × σ₁)}
    {g' : (x : Q' ⊕ ℕ × Val) → σ₂ → PMF (Two R' (fun _ => Val) x × σ₂)} {Rel : σ₁ → σ₂ → Prop}
    (C : Cert E δ M o L U J S rI rα rI' (sized b') st (fun _ => out) fun _ => 0) (H₀ : Tops U rα good fine b)
    (hc : Couples J g (fun u t => lawWith g' (down R' u) t) Rel) [∀ x, Inj (R x)] [Inj α'] {F : α' × σ₁ → ℝ≥0∞}
    {G : α' × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (H : ∀ a s t, Rel s t → F (a, s) ≤ G (a, t)) (a : Prog Q R α) :
    ∀ s t k N u v, S k s t → Fair good fine a →
    Charged o (fun x => U.fee x + (code x).size) (fun a => out + (code a).size + b') a N → Rel u v →
    avg (lawWith g ((a.serve L.host s).bind fun r => L.last r.1 r.2) u) F ≤
      avg (lawWith g' ((a.serve (answer E M o) t).bind (finish E M)) v) G + δ * (N + k : ℕ) := by
  induction a with
  | ret a =>
    intro s t k N u v hS hf hN hr
    refine step hc (C.last a _ s t k (H₀.out a hf) hS) _ hF hr ?_
    rintro b y j s' t' ⟨h1, h2⟩ hr'
    rw [h1.1, decode_code]
    change out + (code a).size + b' ≤ N at hN
    gcongr
    · exact H _ _ _ hr'
    · omega
  | draw l f ih =>
    intro s t k N u v hS hf hN hr
    change avg (l.bind _) _ ≤ avg (l.bind _) _ + _
    rw [avg_bind', avg_bind', ← avg_add]
    exact avg_mono _ fun b hb => ih b s t k N u v hS (hf b hb) (hN b hb) hr
  | ask x f ih =>
    intro s t k N u v hS hf hN hr
    rw [Prog.serve, Prog.serve, avg_two, avg_two, answer]
    change ite _ _ _ at hN
    by_cases hx : o x
    · rw [if_pos hx] at hN ⊢
      rw [← avg_add]
      refine (step (n := 0) hc (C.ans x _ s t k hx (H₀.call x hf.1) hS) _ (fun _ => avg_le_one _ hF) hr ?_).trans
        (by rw [zero_mul, add_zero])
      rintro y z j s' t' ⟨h1, h2, -⟩ hr'
      rw [(H₀.reply _ _ _ h1).1, decode_code, zero_mul, zero_mul, add_zero, add_zero]
      exact ih y.1 y.2 t k N s' t' (h2 ▸ hS) (hf.2 _) (hN _) hr'
    · rw [if_neg hx] at hN ⊢
      refine step hc (C.host x _ s t k hx (H₀.call x hf.1) hS) _ (fun _ => avg_le_one _ hF) hr ?_
      rintro y z j s' t' ⟨h1, k', h2, h3⟩ hr'
      rw [(H₀.reply _ _ _ h1).1, decode_code]
      refine (add_le_add_left (ih y.1 y.2 _ k' _ s' t' h2 (hf.2 _) (hN.2 _) hr') _).trans ?_
      rw [add_assoc, ← mul_add, ← Nat.cast_add]
      exact add_le_add_right (mul_le_mul_right (Nat.cast_le.2 (by have := hN.1; beta_reduce at *; omega)) _) _
structure Turns {Θ : Type} (E : Library) (ν : (z : Z) → PMF (V z)) (e : Θ → Z → ℕ × Val) (m : (z : Z) → Val → V z) (θ₀ : Θ)
    (bad : Z → Bool) : Prop where
  (inj : ∀ θ, Injective (e θ)) (law : ∀ θ z, (E.law (e θ z).1 (e θ z).2).map (m z) = ν z)
  (fix : ∀ θ z, ¬ bad z → e θ z = e θ₀ z) (turn : ∀ θ z, bad z → ∃ z', bad z' ∧ e θ z = e θ₀ z')
def Picks {Θ : Type} (E : Library) (δ : ℝ≥0∞) (c : Code) (J : Port Q R) (p : I' → Prog Q R (I × σ)) (rI : Rep I) (rI' : Rep I')
    (S : Θ → ℕ → Rep σ) (start : ℕ) : Prop := ∀ i w, rI' i w →
  Sim δ J (fun y (z : Val × ℕ) g => rI y.1 z.1.fst ∧ ∃ θ k, S θ k y.2 z.1.snd ∧ z.2 + g + k ≤ start) (p i) (run E c w)
theorem family {Θ : Type} [Inj I] [∀ x, Inj (R x)] [Inj α'] {e : Θ → L.Z → ℕ × Val} {m : (z : L.Z) → Val → L.V z} {θ₀ : Θ}
    {bad : L.Z → Bool} {S : Θ → ℕ → Rep L.σ} {ι start N T : ℕ} (W : Turns E L.ν e m θ₀ bad) (H : Tops U rα good fine b)
    (C : ∀ θ, Cert E δ M o L U (Port.low E R' ρ (e θ) m) (S θ) rI rα rI' (sized b') st (fun _ => out) fun _ => 0)
    (first : Picks E δ M.first (Port.low E R' ρ (e θ₀) m) L.first (sized b) (sized ι) S start)
    (still : ∀ i, Law.Calls (Sum.elim (fun _ => false) bad) (L.first i) 0)
    {A : I → Prog Q R α} (hf : ∀ i, Fair good fine (A i))
    (hA : ∀ i, Charged o (fun x => U.fee x + (code x).size) (fun a => out + (code a).size + b') (A i) N) (hT : start + ι + N ≤ T) :
    ((∀ θ k s t, S θ k s t → ok t) → M.Costs I' α' R' E o ρ b A ι T ok) ∧
    ∀ i : I', (code i).size ≤ ι → Close ρ (δ * T) (L.run A i) ((M.layer E o).run A i) := by
  refine ⟨fun hok i hi => ?_, fun i hi σ h s hρ φ hφ => ?_⟩
  · refine Ends.mono ?_ ((first i _ ⟨rfl, hi⟩).ends low_grounded _)
    rintro z m ⟨y, g, ⟨e, θ, k, h1, h2⟩, h3⟩
    exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, (C θ).owns H low_grounded (hok θ) _ y.2 _ k N _ h1 (hf _) (hA _) (by omega)⟩
  rw [Layer.run, Layer.run, avg_aside, avg_aside]
  change avg (lawWith _ (Prog.bind _ _) _) _ ≤ avg (lawWith _ (Prog.bind _ _) _) _ + _
  rw [lawWith_bind, lawWith_bind, avg_bind', avg_bind']
  refine (kept_still (bad := bad) _ _ _ _ (still i) fun _ _ => rfl).trans ?_
  refine step (low_couples (W.inj θ₀) (W.law θ₀) hρ) (first i _ ⟨rfl, hi⟩) _ (fun _ => ?_) ⟨rfl, fun z => ⟨rfl, fun w hw => by cases hw⟩⟩ ?_
  · split_ifs
    exacts [avg_le_one _ fun _ => hφ _, zero_le_one]
  rintro y z j s' t' ⟨⟨h1, -⟩, θ, k, h2, h3⟩ hr'
  have le (n : ℕ) (l : n ≤ T) : δ * n ≤ δ * T := mul_le_mul_right (Nat.cast_le.2 l) _
  split_ifs with clean
  swap
  · rw [zero_add]; exact (le j (by omega)).trans le_add_self
  have agree : Agree E (e θ) m s' t' := ⟨hr'.1, fun z => by
    by_cases hz : bad z
    · obtain ⟨z', hz', eq⟩ := W.turn θ z hz
      have := Option.map_eq_none_iff.1 ((hr'.2 z').1.symm.trans (clean z' hz'))
      rw [eq, this]
      exact ⟨clean z hz, nofun⟩
    · rw [W.fix θ z hz]; exact hr'.2 z⟩
  rw [h1, decode_code]
  have key := (C θ).served H (low_couples (W.inj θ) (W.law θ) hρ) (F := fun r => φ (r.1, r.2.2)) (G := fun r => φ (r.1, r.2.2))
    (fun _ => hφ _) (fun a s t hr => by rw [hr.1]) _ y.2 _ k N s' t' h2 (hf y.1) (hA _) agree
  refine (add_le_add_left key _).trans ?_
  rw [add_assoc, ← mul_add, ← Nat.cast_add]
  exact add_le_add_right (le _ (by omega)) _
end Cost
