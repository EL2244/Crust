import Moulin.Counted.Bounded
/-! # Reductions whose calls have different fees -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
open Classical Common Cost Cost.Val
open Cost.Data (code)
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {E : Library} {ρ : ℕ} {o : Q → Bool} {good : Q → Prop} {fine : α → Prop}

/-- The unmarked calls are good, and their fees sum to at most n. -/
def Budget (o : Q → Bool) (good : Q → Prop) (fine : α → Prop) (fee : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret a, _ => fine a
  | .draw l k, n => ∀ b ∈ l.support, Budget o good fine fee (k b) n
  | .ask x k, n => if o x then ∀ r, Budget o good fine fee (k r) n else good x ∧ fee x ≤ n ∧ ∀ r, Budget o good fine fee (k r) (n - fee x)
theorem Budget.mono {fee} : ∀ {p : Prog Q R α} {n n'}, Budget o good fine fee p n → n ≤ n' → Budget o good fine fee p n'
  | .ret _, _, _, h, _ => h
  | .draw _ _, _, _, h, e => fun b hb => (h b hb).mono e
  | .ask x _, _, _, h, e => by
    change ite _ _ _ at h ⊢
    split_ifs at h ⊢
    exacts [fun r => (h r).mono e, ⟨h.1, h.2.1.trans e, fun r => (h.2.2 r).mono (by omega)⟩]
theorem Budget.within : ∀ {p : Prog Q R α} {n}, Budget o good fine (fun _ => 1) p n → Within o good fine p n
  | .ret _, _, h => h
  | .draw _ _, _, h => fun b hb => (h b hb).within
  | .ask x _, _, h => by
    change ite _ _ _ at h ⊢
    split_ifs at h ⊢
    exacts [fun r => (h r).within, ⟨h.1, h.2.1, fun r => (h.2.2 r).within⟩]
/-- At most a calls of the kind u at the fee f, and at most b calls of the kind v at the fee f'. -/
theorem Budget.of_calls {u v bad bad' : Q → Bool} {fee : Q → ℕ} {f f' : ℕ}
    (H : ∀ x, ¬ o x → ¬ bad x → ¬ bad' x → good x ∧ (u x ∧ fee x ≤ f ∨ v x ∧ fee x ≤ f')) :
    ∀ {p : Prog Q R α} {a b : ℕ}, Law.Calls u p a → Law.Calls v p b → Law.Calls bad p 0 → Law.Calls bad' p 0 →
      Law.Spends (fun _ => false) p 0 (fun a _ => fine a) → Budget o good fine fee p (a * f + b * f')
  | .ret _, _, _, _, _, _, _, h => h
  | .draw _ _, _, _, h₁, h₂, h₃, h₄, h₅ => fun c hc => of_calls H (h₁ c hc) (h₂ c hc) (h₃ c hc) (h₄ c hc) (h₅ c hc)
  | .ask x k, a, b, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, ⟨_, e⟩ => by
    have c : bad x = false := by cases hx : bad x <;> simp_all
    have d : bad' x = false := by cases hx : bad' x <;> simp_all
    simp only [c, d, Bool.toNat_false, Nat.sub_zero] at c₂ d₂ e
    have next (r) := of_calls H (a₂ r) (b₂ r) (c₂ r) (d₂ r) (e r)
    have l := Nat.mul_le_mul_right f (Nat.sub_le a (u x).toNat); have l' := Nat.mul_le_mul_right f' (Nat.sub_le b (v x).toNat)
    change ite _ _ _
    split_ifs with hx
    · exact fun r => (next r).mono (by omega)
    obtain ⟨g, ⟨t, h⟩ | ⟨t, h⟩⟩ := H x hx (by simp [c]) (by simp [d])
    all_goals
      simp only [t, Bool.toNat_true] at a₁ b₁ next l l'
      have := Nat.sub_one_mul a f; have := Nat.sub_one_mul b f'
    · have := Nat.le_mul_of_pos_left f a₁
      exact ⟨g, by omega, fun r => (next r).mono (by omega)⟩
    · have := Nat.le_mul_of_pos_left f' b₁
      exact ⟨g, by omega, fun r => (next r).mono (by omega)⟩
variable [Data Q'] [∀ x, Data (R' x)] [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
  [Data I'] [Data α'] [Nonempty α'] [Inj Q'] {M : Reduction} {L : Layer I R α I' R' α'} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ}
  {ι start b b₀ f out N : ℕ} {τ fee : Q → ℕ} {ok : Val → Prop} {δ}
/-- The cost of a reduction whose answers to unmarked calls take fee steps. -/
theorem costs_of (C : Bounded E δ M o good fine L J S ι start b b₀ τ f out) (G : Grounded E R' ρ J)
    (host : ∀ x s t k, ¬ o x → good x → S k s t → Sim δ J (fun y (z : Val × ℕ) g => sized b y.1 z.1.fst ∧
      ∃ k', S k' y.2 z.1.snd ∧ z.2 + (code x).size + g + k' ≤ fee x + k) (L.host x s) (run E M.host (pair (code x) t)))
    (hok : ∀ k s t, S k s t → ok t) {A : I → Prog Q R α} (hA : ∀ i, Budget o good fine fee (A i) N) {T : ℕ}
    (hT : start + N + out ≤ T) : M.Costs I' α' R' E o ρ b A ι T ok := by
  have own (a : Prog Q R α) : ∀ s t k N n, S k s t → Budget o good fine fee a N → N + out + k ≤ n → M.Own α' R' E o ρ b ok a t n := by
    induction a with
    | ret a =>
      exact fun s t k N n hS hc hn => ⟨hok _ _ _ hS,
        Ends.mono (fun z _ ⟨b, _, ⟨e, h⟩, _⟩ => ⟨by omega, ⟨b, e.symm⟩, by omega⟩) ((C.last a s t k hc hS).ends G _)⟩
    | draw l f ih => exact fun s t k N n hS hc hn => ⟨hok _ _ _ hS, fun b hb => ih b s t k N n hS (hc b hb) hn⟩
    | ask x g ih =>
      refine fun s t k N n hS hc hn => ⟨hok _ _ _ hS, ?_⟩
      change ite _ _ _ at hc ⊢
      split_ifs at hc ⊢ with hx
      · exact fun r => ih r s t k N n hS (hc r) hn
      refine Ends.mono ?_ ((host x s t k hx hc.1 hS).ends G _)
      rintro z m ⟨y, g, ⟨e, k', h1, h2⟩, h3⟩
      have := hc.2.1
      exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, ih _ y.2 _ k' _ _ h1 (hc.2.2 _) (by omega)⟩
  refine fun i hi => Ends.mono ?_ ((C.first i hi).ends G _)
  rintro z m ⟨y, g, ⟨e, k, h1, h2⟩, h3⟩
  exact ⟨by omega, ⟨⟨y.1, e.1.symm⟩, e.2⟩, own _ y.2 _ k N _ h1 (hA _) (by omega)⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver
