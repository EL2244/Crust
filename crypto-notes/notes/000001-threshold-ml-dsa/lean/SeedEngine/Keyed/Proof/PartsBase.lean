import SeedEngine.Keyed.Statement.Parts
import Common.Tools.Same
/-! Several streams under one label: the general claims. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal

section Start
variable {O L α σ : Type} {RO : O → Type} {Y : L → Type} [Fintype L] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]

theorem mean_fill (c : L) (g : ((l : L) → Y l) → ℝ≥0∞) :
    mean (unif ((l : L) → Y l)) g = mean (unif (Y c)) fun v => mean (unif ((l : L) → Y l)) fun u => g (update u c v) := by
  let e : Equiv.Perm (Y c × ((l : L) → Y l)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

theorem kept_start (h : (c : O) → σ → PMF (RO c × σ)) (D : Prog (O ⊕ L) (Two RO Y) α) (φ : α × σ → ℝ≥0∞)
    (T : (l : L) → Option (Y l)) (s : σ) :
    mean (lawWith h (D.serve (keeps fun l => unif (Y l)) T) s) (fun r => φ (r.1.1, r.2)) =
      mean (unif ((l : L) → Y l)) fun g => mean (lawWith h (D.via (answering fun l => (T l).getD (g l))) s) φ := by
  induction D using Prog.induction_do generalizing T s with
  | hp a => simp only [serve_pure, via_pure, mean_lawWith_pure, mean_const]
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, mean_lawWith_sample_seq, ih]
    exact mean_comm _ _ _
  | hc x f ih =>
    rcases x with y | c
    · simp only [serve_seq, serve_call, keeps, bind_map_left, via_bind, via_call, answering, mean_lawWith_call_seq, ih]
      exact mean_comm _ _ _
    · simp only [serve_seq, serve_call, keeps, via_bind, via_call, answering, pure_bind]
      cases hT : T c with
      | some v => simp only [pure_bind, ih, Option.getD_some]
      | none =>
        simp only [bind_map_left, mean_lawWith_sample_seq, ih, Option.getD_none]
        rw [mean_fill c]
        refine mean_congr _ fun v _ => mean_congr _ fun g _ => ?_
        have : (fun x => (update T c (some v) x).getD (g x)) = fun x => (T x).getD (update g c v x) := by
          funext x; by_cases hx : x = c
          · subst hx; simp [hT]
          · simp [hx]
        simp only [this, update_self]

/-- A random function on finitely many labels may be drawn at the start. -/
theorem pr_aside (E : Env O RO) (D : Prog (O ⊕ L) (Two RO Y) Prop) :
    E.law (aside (fun l => unif (Y l)) D) True = mean (unif ((l : L) → Y l)) fun g => E.law (D.via (answering g)) True := by
  simp only [Env.law_true, aside, mean_lawWith_map]
  rw [mean_comm]
  exact mean_congr _ fun s _ => kept_start E.answer D (fun r => ind r.1) (fun _ => none) s
end Start

section Parts
variable {O L Key α : Type} {RO : O → Type} {Y : L → Type} (π : Parts L Y)

theorem via_every {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (n : ℕ) {β : Fin n → Type}
    (f : (i : Fin n) → Prog Q R (β i)) : (every n f).via h = every n fun i => (f i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [every, via_bind, via_pure, ih]

theorem every_pure {Q : Type} {R : Q → Type} (n : ℕ) {β : Fin n → Type} (v : (i : Fin n) → β i) :
    every n (fun i => (pure (v i) : Prog Q R (β i))) = pure v := by
  induction n with
  | zero => exact congrArg pure (funext finZeroElim)
  | succ n ih => simp only [every, pure_bind, ih]; exact congrArg pure (Fin.cons_self_tail v)

theorem asking_via (g : (b : π.B) → π.Z b) (D : Prog (O ⊕ L) (Two RO Y) α) :
    (D.via π.asking).via (answering g) = D.via (answering fun l => π.join l fun i => g (π.part l i)) := by
  rw [via_via]
  congr 1
  funext c
  rcases c with y | l
  · simp only [Parts.asking, via_call, answering]
  · simp only [Parts.asking, via_map, via_every, via_call, answering, every_pure, map_pure]

/-- Uniform streams at base labels give uniform streams at labels. -/
theorem mean_joined [Fintype L] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] (φ : ((l : L) → Y l) → ℝ≥0∞) :
    mean (unif ((b : π.B) → π.Z b)) (fun g => φ fun l => π.join l fun i => g (π.part l i)) = mean (unif ((l : L) → Y l)) φ := by
  let put (t : (l : L) → Y l) (g : (b : π.B) → π.Z b) : (b : π.B) → π.Z b := fun b =>
    if h : ∃ x : Σ l, Fin (π.count l), π.part x.1 x.2 = b then h.choose_spec ▸ (π.join h.choose.1).symm (t h.choose.1) h.choose.2
    else g b
  let get (g : (b : π.B) → π.Z b) : (l : L) → Y l := fun l => π.join l fun i => g (π.part l i)
  have at' (t g l i) : put t g (π.part l i) = (π.join l).symm (t l) i := by
    have h : ∃ x : Σ l, Fin (π.count l), π.part x.1 x.2 = π.part l i := ⟨⟨l, i⟩, rfl⟩
    have e : h.choose = ⟨l, i⟩ := π.apart h.choose_spec
    simp only [put, dif_pos h]
    have k : ∀ (x : Σ l, Fin (π.count l)) (hx : π.part x.1 x.2 = π.part l i), x = ⟨l, i⟩ →
        hx ▸ (π.join x.1).symm (t x.1) x.2 = (π.join l).symm (t l) i := by rintro _ _ rfl; rfl
    exact k _ _ e
  have gp (t g) : get (put t g) = t := funext fun l => by simp only [get, at', Equiv.apply_symm_apply]
  have pg (t g) : put (get g) (put t g) = g := funext fun b => by
    by_cases h : ∃ x : Σ l, Fin (π.count l), π.part x.1 x.2 = b
    · obtain ⟨⟨l, i⟩, rfl⟩ := h
      simp only [at', get, Equiv.symm_apply_apply]
    · simp only [put, dif_neg h]
  let e : Equiv.Perm (((l : L) → Y l) × ((b : π.B) → π.Z b)) :=
    ⟨fun z => (get z.2, put z.1 z.2), fun z => (get z.2, put z.1 z.2), fun z => by simp only [gp, pg], fun z => by simp only [gp, pg]⟩
  have h := mean_unif_equiv e fun z => φ z.1
  simp only [mean_unif_prod, mean_const] at h
  exact (mean_const (unif ((l : L) → Y l)) _).symm.trans h

theorem inParts : InParts := by
  intro O L Key RO Y _ _ _ _ _ π E F₀ D
  unfold prf
  congr 1
  · simp only [asking_via]; rfl
  · rw [Env.Pr, Env.Pr, pr_aside, pr_aside, ← mean_joined π]
    simp only [asking_via]

theorem calls_every {Q : Type} {R : Q → Type} {o : Q → Bool} (n : ℕ) {β : Fin n → Type} {f : (i : Fin n) → Prog Q R (β i)} {a : ℕ}
    (hf : ∀ i, (f i).Calls o a) : (every n f).Calls o (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [show (n + 1) * a = a + (n * a + 0) by ring]
    exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => trivial

theorem distinct_anti {long : L → Prop} {n : ℕ} {D : Prog (O ⊕ L) (Two RO Y) α} {s s' : Finset L} (e : s ⊆ s')
    (h : Distinct long n D s') : Distinct long n D s := by
  induction D generalizing s s' with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b e (h b)
  | ask x k ih =>
    rcases x with y | l
    · exact fun r => ih r e (h r)
    · have e' : (if long l then insert l s else s) ⊆ if long l then insert l s' else s' := by
        split_ifs; exacts [insert_subset_insert _ e, e]
      exact ⟨(card_le_card e').trans h.1, fun r => ih r e' (h.2 r)⟩

/-- Calls for labels within a small set, before a program. -/
theorem distinct_every {B : Type} {Z : B → Type} {long : B → Prop} {m : ℕ} {t : Finset B} (ht : #t ≤ m) (n : ℕ) (b : Fin n → B)
    (hb : ∀ i, long (b i) → b i ∈ t) {k : ((i : Fin n) → Z (b i)) → Prog (O ⊕ B) (Two RO Z) α} (hk : ∀ v, Distinct long m (k v) t) :
    Distinct long m ((every n fun i => call (R := Two RO Z) (.inr (b i))) >>= k) t := by
  induction n with
  | zero => exact hk _
  | succ n ih =>
    have e : (if long (b 0) then insert (b 0) t else t) = t := by
      split_ifs with h; exacts [insert_eq_of_mem (hb 0 h), rfl]
    simp only [every, bind_assoc, pure_bind]
    refine ⟨e.symm ▸ ht, fun r => ?_⟩
    rw [e]
    exact ih (fun i => b i.succ) (fun i => hb i.succ) fun v => hk _

theorem distinct_asking {long : L → Prop} {long' : π.B → Prop} {c n : ℕ} (h₁ : ∀ l i, long' (π.part l i) → long l)
    (h₂ : ∀ l, long l → π.count l ≤ c) {D : Prog (O ⊕ L) (Two RO Y) α} {s : Finset L} (hs : ∀ l ∈ s, long l) (hn : #s ≤ n)
    (h : Distinct long n D s) : Distinct long' (c * n) (D.via π.asking) (s.biUnion fun l => univ.image (π.part l)) := by
  induction D generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b hs hn (h b)
  | ask x k ih =>
    rcases x with y | l
    · exact fun r => ih r hs hn (h r)
    · have hs' : ∀ l' ∈ (if long l then insert l s else s), long l' := by
        split_ifs with e
        · intro l' hl'; rcases mem_insert.1 hl' with rfl | hl'; exacts [e, hs _ hl']
        · exact hs
      have sub : s ⊆ if long l then insert l s else s := by split_ifs; exacts [subset_insert _ _, Subset.rfl]
      refine distinct_anti (biUnion_subset_biUnion_of_subset_left _ sub) ?_
      show Distinct long' (c * n) ((π.join l <$> every _ _) >>= fun r => (k r).via π.asking) _
      rw [bind_map_left]
      refine distinct_every ?_ _ _ (fun i hi => ?_) fun v => ih _ hs' h.1 (h.2 _)
      · refine (card_biUnion_le_card_mul _ _ c fun l' hl' => card_image_le.trans ?_).trans ?_
        · simpa using h₂ l' (hs' l' hl')
        · rw [mul_comm]; exact Nat.mul_le_mul_left _ h.1
      · rw [if_pos (h₁ l i hi)]
        exact mem_biUnion.2 ⟨l, mem_insert_self _ _, mem_image_of_mem _ (mem_univ i)⟩

theorem partCalls : PartCalls := by
  intro O L RO Y π D c n
  refine ⟨fun hc hn => Prog.Calls.via (fun x => ?_) hn, fun hn => ?_, fun long long' h₁ h₂ h => ?_⟩
  · rcases x with y | l
    · exact Prog.Calls.call_zero rfl _
    · exact ((calls_every _ fun i => Prog.Calls.call_one _).mono (by simpa using hc l)).map
  · rw [← one_mul n]
    refine Prog.Calls.via (fun x => ?_) hn
    rcases x with y | l
    · exact Prog.Calls.call_one _
    · exact ((calls_every (a := 0) _ fun i => Prog.Calls.call_zero rfl _).mono (by simp)).map
  · simpa using distinct_asking π h₁ h₂ (by simp) (by simp) h
end Parts

end SeedEngine.Keyed.Proof
