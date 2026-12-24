import Cost.Proof.Sound
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Common Cost.Val Function
open Cost.Data (code)
open scoped ENNReal
variable {I Q α I' Q' α' σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {ρ : ℕ}

def Within (o : Q → Bool) (good : Q → Prop) (fine : α → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, _ => fine a
  | .draw l k, n => ∀ b ∈ l.support, Within o good fine (k b) n
  | .ask x k, n => if o x then ∀ r, Within o good fine (k r) n else good x ∧ 0 < n ∧ ∀ r, Within o good fine (k r) (n - 1)
theorem Within.of_calls {o bad : Q → Bool} {good : Q → Prop} {fine : α → Prop} (hf : ∀ x, ¬ o x → ¬ bad x → good x) :
    ∀ {p : Prog Q R α} {n : ℕ}, Law.Calls (!o ·) p n → Law.Calls bad p 0 →
      Law.Spends (fun _ => false) p 0 (fun a _ => fine a) → Within o good fine p n
  | .ret _, _, _, _, h => h
  | .draw _ _, _, h, h', h'' => fun c hc => of_calls hf (h c hc) (h' c hc) (h'' c hc)
  | .ask x k, n, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨_, h5⟩ => by
    have hb : bad x = false := by cases hx : bad x <;> simp_all
    simp only [hb, Bool.toNat_false, Nat.sub_zero] at h4 h5
    change ite _ _ _
    split_ifs with hx
    · simp only [hx, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at h2
      exact fun r => of_calls hf (h2 r) (h4 r) (h5 r)
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      exact ⟨hf x hx (by simp [hb]), h1, fun r => of_calls hf (h2 r) (h4 r) (h5 r)⟩
variable [Data Q'] [∀ x, Data (R' x)] [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
  [Data I'] [Data α'] [Nonempty α']
structure Bounded (E : Library) (δ : ℝ≥0∞) (M : Reduction) (o : Q → Bool) (good : Q → Prop) (fine : α → Prop)
    (L : Layer I R α I' R' α') (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (S : ℕ → Rep L.σ) (ι start b b₀ : ℕ) (τ : Q → ℕ)
    (f out : ℕ) : Prop where
  wide : b₀ ≤ b
  first : ∀ i, (code i).size ≤ ι → Sim δ J (fun y (z : Val × ℕ) g => sized b y.1 z.1.fst ∧ ∃ k, S k y.2 z.1.snd ∧
    z.2 + (code i).size + g + k ≤ start) (L.first i) (run E M.first (code i))
  ans : ∀ x s t k, o x → S k s t → Sim 0 J (fun y (z : Val × ℕ) g => sized b₀ y.1 z.1 ∧ y.2 = s ∧
    z.2 + (code x).size + g ≤ τ x) (L.host x s) (run E M.ans (pair (code x) t))
  host : ∀ x s t k, ¬ o x → good x → S k s t → Sim δ J (fun y (z : Val × ℕ) g => sized b y.1 z.1.fst ∧
    ∃ k', S k' y.2 z.1.snd ∧ z.2 + (code x).size + g + k' ≤ f + k) (L.host x s) (run E M.host (pair (code x) t))
  last : ∀ a s t k, fine a → S k s t → Sim δ J (fun b (z : Val × ℕ) g => z.1 = code b ∧
    z.2 + (code a).size + z.1.size + g ≤ out + k) (L.last a s) (run E M.last (pair (code a) t))
variable {M : Reduction} {o : Q → Bool} {good : Q → Prop} {fine : α → Prop} {L : Layer I R α I' R' α'}
  {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ} {ι start b b₀ f out : ℕ} {τ : Q → ℕ} [Inj Q'] {ok : Val → Prop}
theorem Bounded.quick (C : Bounded E δ M o good fine L J S ι start b b₀ τ f out) (G : Grounded E R' ρ J) {k s t} (hS : S k s t) :
    M.Quick R R' E o ρ b₀ τ t := fun y hy =>
  Ends.mono (fun z _ ⟨a, _, ⟨e, _, h⟩, _⟩ => ⟨by omega, ⟨a.1, e.1.symm⟩, e.2⟩) ((C.ans y s t k hy hS).ends G _)
theorem Bounded.own (C : Bounded E δ M o good fine L J S ι start b b₀ τ f out) (G : Grounded E R' ρ J)
    (hok : ∀ k s t, S k s t → ok t) (a : Prog Q R α) : ∀ s t k N n, S k s t → Within o good fine a N → N * f + out + k ≤ n →
    M.Own α' R' E o ρ b ok a t n := by
  induction a with
  | ret a =>
    refine fun s t k N n hS hc hn => ⟨hok _ _ _ hS, ?_⟩
    exact Ends.mono (fun z _ ⟨b, _, ⟨e, h⟩, _⟩ => ⟨by omega, ⟨b, e.symm⟩, by omega⟩) ((C.last a s t k hc hS).ends G _)
  | draw l f ih => exact fun s t k N n hS hc hn => ⟨hok _ _ _ hS, fun b hb => ih b s t k N n hS (hc b hb) hn⟩
  | ask x g ih =>
    refine fun s t k N n hS hc hn => ⟨hok _ _ _ hS, ?_⟩
    change ite _ _ _ at hc ⊢
    split_ifs at hc ⊢ with hx
    · exact fun r => ih r s t k N n hS (hc r) hn
    · obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := hc.2.1; omega⟩
      refine Ends.mono ?_ ((C.host x s t k hx hc.1 hS).ends G _)
      rintro z m ⟨y, g, ⟨e, k', h1, h2⟩, h3⟩
      rw [Nat.succ_mul] at hn
      exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, ih _ y.2 _ k' N _ h1 (hc.2.2 _) (by omega)⟩
section
variable {g : (x : Q' ⊕ L.Z) → σ₁ → PMF (Two R' L.V x × σ₁)}
  {g' : (x : Q' ⊕ ℕ × Val) → σ₂ → PMF (Two R' (fun _ => Val) x × σ₂)} {Rel : σ₁ → σ₂ → Prop}
theorem Bounded.served (C : Bounded E δ M o good fine L J S ι start b b₀ τ f out)
    (hc : Couples J g (fun u t => lawWith g' (down R' u) t) Rel) [∀ x, Inj (R x)] [Inj α'] {F : α' × σ₁ → ℝ≥0∞}
    {G : α' × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (H : ∀ a s t, Rel s t → F (a, s) ≤ G (a, t)) (a : Prog Q R α) :
    ∀ s t k N u v, S k s t → Within o good fine a N → Rel u v →
    avg (lawWith g ((a.serve L.host s).bind fun r => L.last r.1 r.2) u) F ≤
      avg (lawWith g' ((a.serve (answer E M o) t).bind (finish E M)) v) G + δ * (N * f + out + k : ℕ) := by
  induction a with
  | ret a =>
    intro s t k N u v hS hN hr
    refine step hc (C.last a s t k hN hS) _ hF hr ?_
    rintro b y j s' t' ⟨h1, h2⟩ hr'
    rw [h1, decode_code]
    gcongr
    · exact H _ _ _ hr'
    · omega
  | draw l f ih =>
    intro s t k N u v hS hN hr
    change avg (l.bind _) _ ≤ avg (l.bind _) _ + _
    rw [avg_bind', avg_bind', ← avg_add]
    exact avg_mono _ fun b hb => ih b s t k N u v hS (hN b hb) hr
  | ask x f ih =>
    intro s t k N u v hS hN hr
    rw [Prog.serve, Prog.serve, avg_two, avg_two, answer]
    change ite _ _ _ at hN
    by_cases hx : o x
    · rw [if_pos hx] at hN ⊢
      rw [← avg_add]
      refine (step (n := 0) hc (C.ans x s t k hx hS) _ (fun _ => avg_le_one _ hF) hr ?_).trans (by rw [zero_mul, add_zero])
      rintro y z j s' t' ⟨⟨h1, -⟩, h2, -⟩ hr'
      rw [h1, decode_code, zero_mul, zero_mul, add_zero, add_zero]
      exact ih y.1 y.2 t k N s' t' (h2 ▸ hS) (hN _) hr'
    · rw [if_neg hx] at hN ⊢
      obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := hN.2.1; omega⟩
      refine step hc (C.host x s t k hx hN.1 hS) _ (fun _ => avg_le_one _ hF) hr ?_
      rintro y z j s' t' ⟨⟨h1, -⟩, k', h2, h3⟩ hr'
      rw [h1, decode_code]
      refine (add_le_add_left (ih y.1 y.2 _ k' N s' t' h2 (hN.2.2 _) hr') _).trans ?_
      rw [add_assoc, ← mul_add, ← Nat.cast_add]
      exact add_le_add_right (mul_le_mul_right (Nat.cast_le.2 (by rw [Nat.succ_mul]; omega)) _) _
theorem Bounded.whole (C : Bounded E δ M o good fine L J S ι start b b₀ τ f out)
    (hc : Couples J g (fun u t => lawWith g' (down R' u) t) Rel) [Inj I] [∀ x, Inj (R x)] [Inj α']
    {F : α' × σ₁ → ℝ≥0∞} {G : α' × σ₂ → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (H : ∀ a s t, Rel s t → F (a, s) ≤ G (a, t))
    {A : I → Prog Q R α} {N T : ℕ} (hA : ∀ i, Within o good fine (A i) N) (hT : start + N * f + out ≤ T) {i : I'}
    (hi : (code i).size ≤ ι) {u v} (hr : Rel u v) :
    avg (lawWith g ((L.first i).bind fun y => ((A y.1).serve L.host y.2).bind fun r => L.last r.1 r.2) u) F ≤
      avg (lawWith g' (((fun r => (decode r.1.fst, r.1.snd)) <$> link E M.first (code i)).bind fun y =>
        ((A y.1).serve (answer E M o) y.2).bind (finish E M)) v) G + δ * T := by
  rw [lawWith_bind, lawWith_bind, avg_bind', avg_bind']
  refine step hc (C.first i hi) _ (fun _ => avg_le_one _ hF) hr ?_
  rintro y z j s' t' ⟨⟨h1, -⟩, k, h2, h3⟩ hr'
  rw [h1, decode_code]
  refine (add_le_add_left (C.served hc hF H _ y.2 _ k N s' t' h2 (hA _) hr') _).trans ?_
  rw [add_assoc, ← mul_add, ← Nat.cast_add]
  exact add_le_add_right (mul_le_mul_right (Nat.cast_le.2 (by omega)) _) _
end
theorem Bounded.sound [Inj I] [∀ x, Inj (R x)] [Inj α'] {e : L.Z → ℕ × Val} {m : (z : L.Z) → Val → L.V z}
    (C : Bounded E δ M o good fine L J S ι start b b₀ τ f out) (hJ : Lands J (Port.low E R' ρ e m)) (he : Injective e)
    (hm : ∀ z, (E.law (e z).1 (e z).2).map (m z) = L.ν z) {A : I → Prog Q R α} {N T : ℕ} (hA : ∀ i, Within o good fine (A i) N)
    (hT : start + N * f + out ≤ T) :
    ((∀ k s t, S k s t → M.Quick R R' E o ρ b₀ τ t → ok t) → M.Costs I' α' R' E o ρ b A ι T ok) ∧
    ∀ i : I', (code i).size ≤ ι → Close ρ (δ * T) (L.run A i) ((M.layer E o).run A i) := by
  refine ⟨fun hok i hi => ?_, fun i hi σ h s hρ φ hφ => ?_⟩
  · refine Ends.mono ?_ ((C.first i hi).ends hJ.grounded _)
    rintro z m ⟨y, g, ⟨e, k, h1, h2⟩, h3⟩
    exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, C.own hJ.grounded (fun k s t hS => hok k s t hS (C.quick hJ.grounded hS)) _ y.2 _ k N _
      h1 (hA _) (by omega)⟩
  rw [Layer.run, Layer.run, avg_aside, avg_aside]
  exact C.whole (fun x u s t F G hc hr H => low_couples he hm hρ x u s t F G (hJ x u hc).1 hr fun y w s' t' hy =>
    H y w s' t' ((hJ x u hc).2.1 y w hy)) (fun _ => hφ _) (fun a s t hr => by rw [hr.1]) hA hT hi
    ⟨rfl, fun z => ⟨rfl, fun w hw => by cases hw⟩⟩
end Cost
