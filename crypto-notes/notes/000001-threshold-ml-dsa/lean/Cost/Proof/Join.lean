import Cost.Proof.Sim
/-! # From certificates to the cost that the class states -/
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {I Q α β γ I' Q' α' Q₀ : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {δ : ℝ≥0∞} {E : Library}
  [Data Q'] [∀ x, Data (R' x)] {ρ : ℕ}

theorem Ends.mono {P P' : β → ℕ → Prop} (H : ∀ a n, P a n → P' a n) : ∀ {m : Run β} {n}, Ends R' E ρ P m n → Ends R' E ρ P' m n
  | .ret _, _, h => H _ _ h
  | .draw _ _, _, h => fun b hb => Ends.mono H (h b hb)
  | .ask (.inl _) _, _, h => ⟨h.1, fun x e r hr => Ends.mono H (h.2 x e r hr)⟩
  | .ask (.inr _) _, _, h => fun r hr => Ends.mono H (h r hr)
theorem Ends.alike {P : β → ℕ → Prop} {m m' : Run β} (h : Alike m m') : ∀ n, Ends R' E ρ P m n ↔ Ends R' E ρ P m' n := by
  induction h with
  | ret a => exact fun _ => .rfl
  | @ask x k k' _ ih =>
    intro n; cases x
    exacts [and_congr_right fun _ => forall₄_congr fun _ _ _ _ => ih _ _, forall₂_congr fun r _ => ih r _]
  | map q f _ ih =>
    refine fun n => ⟨fun h c hc => ?_, fun h b hb => (ih b hb n).2 (h _ ((PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩))⟩
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact (ih b hb n).1 (h b hb)
  | sure b k =>
    refine fun n => ⟨fun h => h b (by simp), fun h c hc => ?_⟩
    obtain rfl : c = b := by simpa using hc
    exact h
  | split q f k =>
    refine fun n => ⟨fun h b hb c hc => h c ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hc⟩), fun h c hc => ?_⟩
    obtain ⟨b, hb, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
    exact h b hb c hc
  | symm _ ih => exact fun n => (ih n).symm
  | trans _ _ ih ih' => exact fun n => (ih n).trans (ih' n)
omit [Data Q'] [∀ x, Data (R' x)] in
theorem alike_via {p p' : Prog Q R β} (h : Alike p p') (g : (x : Q) → Prog Q' R' (R x)) : Alike (p.via g) (p'.via g) := by
  induction h with
  | ret a => exact .refl _
  | ask x _ ih => exact Alike.bind_right _ ih
  | map q f _ ih => exact .map q f ih
  | sure b k => exact .sure b _
  | split q f k => exact .split q f _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
/-- Each call of the port is a call below, or one of the reduction's own oracle, and each reply there is a reply of the
port. The charge covers the toll. -/
def Grounded (E : Library) (R' : Q' → Type) [∀ x, Data (R' x)] (ρ : ℕ) (J : Port Q₀ R₀) : Prop := ∀ x u, J.call x u →
  E.toll u ≤ J.fee x ∧ ((∃ y : Q', u = .inl (code y) ∧ ∀ r : R' y, (code r).size ≤ ρ → ∃ a, J.reply x a (code r)) ∨
  ∃ z, u = .inr z ∧ ∀ w ∈ (E.law z.1 z.2).support, ∃ a, J.reply x a w)
theorem Sim.ends [i : Inj Q'] {J : Port Q₀ R₀} (G : Grounded E R' ρ J) {P : β → γ → ℕ → Prop} {p : Prog Q₀ R₀ β}
    {m : Run γ} (h : Sim δ J P p m) : ∀ u, Ends R' E ρ (fun y n => ∃ a g, P a y g ∧ n ≤ u + g) m u := by
  induction h with
  | ret h => exact fun u => ⟨_, _, h, le_rfl⟩
  | @ask P x u k k' hc _ ih =>
    intro n
    obtain ⟨t, ⟨y, rfl, H⟩ | ⟨z, rfl, H⟩⟩ := G x u hc
    · refine ⟨⟨y, rfl⟩, fun y' e => ?_⟩
      obtain rfl := i.out e
      intro r hr; obtain ⟨a, ha⟩ := H r hr
      exact Ends.mono (fun y _ ⟨a, g, h, e⟩ => ⟨a, _, h, by omega⟩) (ih a _ ha _)
    · intro r hr; obtain ⟨a, ha⟩ := H r hr
      exact Ends.mono (fun y _ ⟨a, g, h, e⟩ => ⟨a, _, h, by omega⟩) (ih a _ ha _)
  | draw C _ _ _ ih =>
    intro n b hb
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact Ends.mono (fun y _ ⟨a, g, h, e⟩ => ⟨a, _, h, by omega⟩) (ih z hz n)
  | alike _ h' _ ih => exact fun n => (Ends.alike h' n).2 (ih n)

/-- On each path the charges for unmarked calls and for the output come to at most N. -/
def Charged (o : Q → Bool) (fee : Q → ℕ) (out : α → ℕ) : Prog Q R α → ℕ → Prop
  | .ret a, N => out a ≤ N
  | .draw l k, N => ∀ b ∈ l.support, Charged o fee out (k b) N
  | .ask x k, N => if o x then ∀ r, Charged o fee out (k r) N else fee x ≤ N ∧ ∀ r, Charged o fee out (k r) (N - fee x)
omit [Data Q'] [∀ x, Data (R' x)] in
theorem Charged.mono {o : Q → Bool} {fee : Q → ℕ} {out : α → ℕ} : ∀ {p : Prog Q R α} {N N' : ℕ}, Charged o fee out p N →
    N ≤ N' → Charged o fee out p N'
  | .ret _, _, _, h, e => le_trans h e
  | .draw _ _, _, _, h, e => fun b hb => (h b hb).mono e
  | .ask x _, _, _, h, e => by
    change ite _ _ _ at h ⊢
    split_ifs at h ⊢
    exacts [fun r => (h r).mono e, ⟨h.1.trans e, fun r => (h.2 r).mono (by omega)⟩]
omit [Data Q'] [∀ x, Data (R' x)] in
/-- At most n unmarked calls, none of them bad, each charged at most f, and an output charged at most b. -/
theorem Charged.of_calls {o bad : Q → Bool} {fee : Q → ℕ} {out : α → ℕ} {f b : ℕ} (hf : ∀ x, ¬ o x → ¬ bad x → fee x ≤ f) :
    ∀ {p : Prog Q R α} {n : ℕ}, Law.Calls (!o ·) p n → Law.Calls bad p 0 →
      Law.Spends (fun _ => false) p 0 (fun a _ => out a ≤ b) → Charged o fee out p (n * f + b)
  | .ret _, _, _, _, h => le_trans h (Nat.le_add_left _ _)
  | .draw _ _, _, h, h', h'' => fun c hc => of_calls hf (h c hc) (h' c hc) (h'' c hc)
  | .ask x k, n, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨_, h5⟩ => by
    have hb : bad x = false := by cases hx : bad x <;> simp_all
    simp only [hb, Bool.toNat_false, Nat.sub_zero] at h4 h5
    change ite _ _ _
    split_ifs with hx
    · simp only [hx, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at h2
      exact fun r => of_calls hf (h2 r) (h4 r) (h5 r)
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      have := hf x hx (by simp [hb])
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨by rw [Nat.succ_mul]; omega, fun r => (of_calls hf (h2 r) (h4 r) (h5 r)).mono (by
        rw [Nat.add_sub_cancel, Nat.succ_mul]; omega)⟩
variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data α'] [Nonempty α']
/-- The certificate of a layer: the four codes of M play its steps. S k s t says that t holds the state s with the
credit k. Values for the adversary have at most b bits. -/
structure Certified (E : Library) (δ : ℝ≥0∞) (M : Reduction) (o : Q → Bool) (L : Layer I R α I' R' α')
    (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (S : ℕ → Rep L.σ) (ι start b : ℕ) (τ fee : Q → ℕ) (out : α → ℕ) : Prop where
  first : ∀ i, (code i).size ≤ ι → Sim δ J (fun y (z : Val × ℕ) g => sized b y.1 z.1.fst ∧ ∃ k, S k y.2 z.1.snd ∧
    z.2 + (code i).size + g + k ≤ start) (L.first i) (run E M.first (code i))
  ans : ∀ x s t k, o x → S k s t → Sim 0 J (fun y (z : Val × ℕ) g => sized b y.1 z.1 ∧ y.2 = s ∧
    z.2 + (code x).size + g ≤ τ x) (L.host x s) (run E M.ans (pair (code x) t))
  host : ∀ x s t k, ¬ o x → S k s t → Sim δ J (fun y (z : Val × ℕ) g => sized b y.1 z.1.fst ∧ ∃ k', S k' y.2 z.1.snd ∧
    z.2 + (code x).size + g + k' ≤ fee x + k) (L.host x s) (run E M.host (pair (code x) t))
  last : ∀ a s t k, S k s t → Sim δ J (fun b (z : Val × ℕ) g => z.1 = code b ∧
    z.2 + (code a).size + z.1.size + g ≤ out a + k) (L.last a s) (run E M.last (pair (code a) t))
variable {M : Reduction} {o : Q → Bool} {L : Layer I R α I' R' α'} {J : Port (Q' ⊕ L.Z) (Two R' L.V)}
  {S : ℕ → Rep L.σ} {ι start b : ℕ} {τ fee : Q → ℕ} {out : α → ℕ} [Inj Q'] {ok : Val → Prop}
theorem Certified.quick (C : Certified E δ M o L J S ι start b τ fee out) (G : Grounded E R' ρ J) {k s t} (hS : S k s t) :
    M.Quick R R' E o ρ b τ t := fun y hy =>
  Ends.mono (fun z _ ⟨a, _, ⟨e, _, h⟩, _⟩ => ⟨by omega, ⟨a.1, e.1.symm⟩, e.2⟩) ((C.ans y s t k hy hS).ends G _)
theorem Certified.own (C : Certified E δ M o L J S ι start b τ fee out) (G : Grounded E R' ρ J)
    (hok : ∀ k s t, S k s t → ok t) (a : Prog Q R α) : ∀ s t k N n, S k s t → Charged o fee out a N → N + k ≤ n →
    M.Own α' R' E o ρ b ok a t n := by
  induction a with
  | ret a =>
    refine fun s t k N n hS hc hn => ⟨hok _ _ _ hS, ?_⟩
    exact Ends.mono (fun z _ ⟨b, _, ⟨e, h⟩, _⟩ => by change out a ≤ N at hc; exact ⟨by omega, ⟨b, e.symm⟩, by omega⟩)
      ((C.last a s t k hS).ends G _)
  | draw l f ih => exact fun s t k N n hS hc hn => ⟨hok _ _ _ hS, fun b hb => ih b s t k N n hS (hc b hb) hn⟩
  | ask x f ih =>
    refine fun s t k N n hS hc hn => ⟨hok _ _ _ hS, ?_⟩
    change ite _ _ _ at hc ⊢
    split_ifs at hc ⊢ with hx
    · exact fun r => ih r s t k N n hS (hc r) hn
    · refine Ends.mono ?_ ((C.host x s t k hx hS).ends G _)
      rintro z m ⟨y, g, ⟨e, k', h1, h2⟩, h3⟩
      exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, ih _ y.2 _ k' _ _ h1 (hc.2 _) (by omega)⟩
/-- A certified reduction has the cost that the class states, for each test on states that the relation implies. -/
theorem Certified.costs (C : Certified E δ M o L J S ι start b τ fee out) (G : Grounded E R' ρ J)
    (hok : ∀ k s t, S k s t → ok t) {A : I → Prog Q R α} {N : ℕ} (hA : ∀ i, Charged o fee out (A i) N) :
    M.Costs I' α' R' E o ρ b A ι (start + N) ok := fun i hi => by
  refine Ends.mono ?_ ((C.first i hi).ends G _)
  rintro z m ⟨y, g, ⟨e, k, h1, h2⟩, h3⟩
  exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, C.own G hok _ y.2 _ k N _ h1 (hA _) (by omega)⟩
end Cost
