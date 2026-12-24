import Rime.Mldsa87.Proof.BoxFrontStep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {H : Mat → PMF (Head ρ)} {serves : Mldsa87.Bound 13 → Prop} {β γ : Type}
variable (serves) in
def Cpl (p : D ρ W (β × Front ρ W (Kept ρ W))) (q : D ρ W (β × Above ρ W × Shown ρ W.qC)) : Prop :=
  ∀ g, Eqv Dead (Dead' serves) (Rel serves) (fixed g p) (fixed g q)
theorem cpl_bind {r : D ρ W γ} {k : γ → D ρ W (β × Front ρ W (Kept ρ W))} {k' : γ → D ρ W (β × Above ρ W × Shown ρ W.qC)}
    (h : ∀ c, Cpl serves (k c) (k' c)) : Cpl serves (r >>= k) (r >>= k') := fun g => by
  rw [fixed_bind, fixed_bind]; exact eqv_bind fun c _ => h c g
theorem cpl_pure {b : β} {s : Front ρ W (Kept ρ W)} {p : Above ρ W × Shown ρ W.qC} (h : Rel serves s p) : Cpl serves (pure (b, s)) (pure (b, p)) := fun _ => eqv_pure (.inl h)
theorem cpl_map {r : D ρ W γ} {f : γ → β × Front ρ W (Kept ρ W)} {f' : γ → β × Above ρ W × Shown ρ W.qC}
    (h : ∀ c, (f c).1 = (f' c).1 ∧ (Rel serves (f c).2 (f' c).2 ∨ Dead (f c).2 ∧ Dead' serves (f' c).2)) :
    Cpl serves (f <$> r) (f' <$> r) := fun g => by
  rw [fixed_map, fixed_map]; exact eqv_map fun c _ => h c
theorem Ok.step {s s₁ : Front ρ W (Kept ρ W)} {t} (ok : Ok serves s t) (hk : s₁.k = s.k) (hx : s₁.x.head = s.x.head)
    (ht : s₁.book.toks = s.book.toks) (hn : s₁.book.next = s.book.next) (ha : s.book.asked ⊆ s₁.book.asked) (hb : s₁.book.Ok) :
    Ok serves s₁ t :=
  ⟨hk ▸ ok.A, ok.served, fun θ h e => hx ▸ ok.heads θ h e, fun θ i S e => ok.lead θ i S (ht ▸ e),
    fun θ e => ok.fresh θ (hn ▸ e), fun θ e => ha (ok.asked θ e), hb⟩
theorem deal_down (s : Front ρ W (Kept ρ W)) (img) : (down s).deal C' img = ((s.deal C' img).1, down (s.deal C' img).2) ∧
    (s.deal C' img).2.k = s.k ∧ (s.deal C' img).2.x = s.x ∧ (s.deal C' img).2.book = s.book ∧ (s.deal C' img).2.lost = s.lost := by
  unfold Front.deal; dsimp only [down]
  by_cases c : s.asked = true ∧ s.img = none <;> simp [c]
theorem load_down (s : Front ρ W (Kept ρ W)) (i E) : (down s).load C' i E = ((s.load C' i E).1, down (s.load C' i E).2) ∧
    (s.load C' i E).2.k = s.k ∧ (s.load C' i E).2.x = s.x ∧ (s.load C' i E).2.book = s.book := by
  obtain ⟨k, asked, img, shares, lost, book, x⟩ := s
  unfold Front.load; dsimp only [down]
  rcases img with _ | img
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only
    by_cases c : i ∉ W.C ∧ shares i = none
    · simp only [eq_true c, ↓reduceIte]
      by_cases d : (∀ C ∈ held (G := Gs ρ W) i, image k.A ((if i ∈ C'.1 then E else update E C' k.s) C) = img C) ∧
          ∀ S : SignerSet (Gs ρ W), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf (if i ∈ C'.1 then E else update E C' k.s) i S)
      · simp only [eq_true d, ↓reduceIte, and_self]
      · simp only [eq_false d, ↓reduceIte, and_self]
    · simp only [eq_false c, ↓reduceIte, and_self]
theorem activate_fields (b : Book ρ W) (tk total lists) : (b.activate tk total lists).2.toks = b.toks ∧
    (b.activate tk total lists).2.next = b.next ∧ (b.activate tk total lists).2.asked = b.asked := by
  unfold Book.activate; split
  · split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
theorem cpl_keys (x : Call ρ W) (s : Front ρ W (Kept ρ W)) (t) (ok : Ok serves s t) (hx : x = .tries ∨ (∃ img, x = .deal img) ∨
    (∃ i E, x = .load i E) ∨ ∃ tk total lists, x = .activate tk total lists) :
    Cpl serves (holding C' true H serves x s) (Law.nest (toTokens C').host (tok H) x (down s, t)) := by
  rcases hx with rfl | ⟨img, rfl⟩ | ⟨i, E, rfl⟩ | ⟨tk, total, lists, rfl⟩
  · exact cpl_pure (rel_down fun _ => ok.keep rfl rfl rfl)
  · obtain ⟨e, k, x, b, -⟩ := deal_down (C' := C') s img
    show Cpl serves (pure (s.deal C' img)) (pure (((down s).deal C' img).1, ((down s).deal C' img).2, t))
    rw [e]; exact cpl_pure (rel_down fun _ => ok.keep k (congrArg _ x) b)
  · obtain ⟨e, k, x, b⟩ := load_down (C' := C') s i E
    show Cpl serves (pure (s.load C' i E)) (pure (((down s).load C' i E).1, ((down s).load C' i E).2, t))
    rw [e]; exact cpl_pure (rel_down fun _ => ok.keep k (congrArg _ x) b)
  · obtain ⟨a, b, c⟩ := activate_fields s.book tk total lists
    exact cpl_pure (rel_down fun _ => ok.step rfl rfl a b (c ▸ subset_rfl) (ok.book.activate tk total lists))
end Rime.Mldsa87.Box
