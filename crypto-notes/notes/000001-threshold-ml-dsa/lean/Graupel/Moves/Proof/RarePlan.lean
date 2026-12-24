import Graupel.Moves.Proof.RareWalk
/-! # The classes of rare events on the stores, and their sum -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}

/-- The name of the secret of a capsule, the input of a pair key, and the input of a new coin key. -/
def Sealed : Label L CT → Prop | .capsule .. => True | _ => False
def Paired : PrfIn CT → Prop | .pair .. => True | _ => False
def Coined : PrfIn CT → Prop | .coinKey .. => True | _ => False
section
variable (l : List (Mark L CT)) (e : Mark L CT)
/-- A guess at a key whose name and input meet P. -/
def Guessed (P : Label L CT → PrfIn CT → Prop) : Prop :=
  (∃ k x h x', P h x' ∧ e = .event (.asked k x) ∧ tagOf x' = tagOf x ∧ Shut l h ∧ ∃ e' ∈ l, e'.Claims h k x') ∨
  ∃ h k x x', P h x ∧ e.Claims h k x ∧ tagOf x' = tagOf x ∧ .event (.asked k x') ∈ l
/-- The eight classes. -/
def CoinGuess : Prop := ¬ Clash l e ∧ Guessed l e fun _ x => Coined x
def KeyGuess : Prop := ¬ Clash l e ∧ (Guessed l e (fun h x => ¬ Sealed h ∧ ¬ Coined x) ∨
  ∃ h h' k x, e.Claims h k x ∧ h' ≠ h ∧ ∃ e' ∈ l, e'.Claims h' k x)
def Failure : Prop := ∃ c a b k k' x, e.Uses (.capsule c a b) k x ∧ .event (.wrapped c k' a b true) ∈ l ∧ k' ≠ k
def CapsuleGuess : Prop := ¬ Clash l e ∧ ¬ Failure l e ∧ Guessed l e fun h _ => Sealed h
def Twin : Prop := ∃ c k a b k' a' b', e = .event (.wrapped c k a b true) ∧ (.event (.wrapped c k' a' b' true) ∈ l ∨ .opened b c ∈ l)
def Forged : Prop := ∃ h x, e = .passed h x ∧ .told h x ∉ l
def Repeated : Prop := ∃ u, e = .drew u ∧ .drew u ∈ l
def Zero : Prop := e = .zero
/-- Some mark meets P after marks with no rare event and no clash. -/
def First (P : List (Mark L CT) → Mark L CT → Prop) : Prop := Ever l fun t e => P t e ∧ Calm t
end
/-- Callers of the stores. -/
abbrev Caller (L : Line) (kem : Kem) := (Seat L → kem.EK) → Prog (Door L kem) Door.Reply Bool
/-- The first rare event is of the class P with chance at most b. -/
def Part (P : ∀ {L : Line} {CT : Type}, List (Mark L CT) → Mark L CT → Prop)
    (b : ∀ {E L kem}, Prims E L kem.CT → Caller L kem → ℝ → ℝ → ℕ → ℕ → (L.Place → ℕ) → ℝ) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (B : Caller L kem) δ γ (q m : ℕ) n, (∀ i, Orderly [] false (B i)) →
    kem.Fails δ → kem.Spread γ → Counted B q m n → (hidden F fun _ l => First l P).chance B ≤ b F B δ γ q m n
/-- A sum over the members of all committees and the capsules that each can get. -/
def slots (L : Line) (n : L.Place → ℕ) (f : Seat L → ℕ → ℝ) : ℝ := ∑ s : Seat L with s.2.val < L.n s.1, ∑ j ∈ range (n s.1), f s j
def Coins : Prop := Part CoinGuess fun _ _ _ _ q m _ => (q + 128 * m) / 2 ^ 256
def Keys : Prop := Part KeyGuess fun _ _ _ _ q m _ => (2 * (q + 128 * m) + 128 * m) / 2 ^ 256
def Capsules : Prop := Part CapsuleGuess fun {_ L kem} F B _ _ q m n =>
  slots L n (fun s j => |kem.cca ((toCca F s j).run B)|) + (q + 128 * m) / 2 ^ 256
def Failures : Prop := Part Failure fun {_ L _} _ _ δ _ _ _ n => slots L n fun _ _ => δ
def Twins : Prop := Part Twin fun {_ L _} _ _ _ γ _ _ n => slots L n (fun _ _ => 256 * (∑ r, n r : ℕ) * γ) + (256 * (∑ r, n r : ℕ)) ^ 2 * γ
def Tags : Prop := Part Forged fun _ _ _ _ _ m _ => m / 2 ^ 256
def Nonces : Prop := Part Repeated fun _ _ _ _ _ m _ => m ^ 2 / 2 ^ 512
def Zeros : Prop := Part (fun _ => Zero) fun _ _ _ _ _ m _ => 128 * m / 2 ^ 256

theorem hidden_or (F : Prims E L kem.CT) (B : Caller L kem) {P P₁ P₂ : List (Mark L kem.CT) → Prop} (h : ∀ l, P l → P₁ l ∨ P₂ l) :
    (hidden F fun _ l => P l).chance B ≤ (hidden F fun _ l => P₁ l).chance B + (hidden F fun _ l => P₂ l).chance B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (chance_nonneg ..) (chance_nonneg ..)),
    ENNReal.ofReal_add (chance_nonneg ..) (chance_nonneg ..)]
  simp only [hidden_eq, ← mean_add, ← run_add]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => run_mono (fun s => (ind_mono (h _)).trans (ind_or_le ..)) _
theorem First.or {l : List (Mark L CT)} {P P₁ P₂} (h : ∀ t e, P t e → P₁ t e ∨ P₂ t e) (a : First l P) : First l P₁ ∨ First l P₂ :=
  let ⟨e, t, s, p, c⟩ := a; (h t e p).imp (⟨e, t, s, ·, c⟩) (⟨e, t, s, ·, c⟩)
theorem lucky_cases {l : List (Mark L CT)} {e} (a : Lucky l e) : CoinGuess l e ∨ KeyGuess l e ∨ CapsuleGuess l e ∨ Failure l e ∨
    Twin l e ∨ Forged l e ∨ Repeated l e ∨ Zero e := by
  by_cases o : Failure l e
  · exact .inr (.inr (.inr (.inl o)))
  rcases a with ⟨⟨k, x, h, x', a⟩ | ⟨h, k, x', x, a⟩, c⟩ | a | a | a | a | a | a
  iterate 2
    by_cases u : Coined x'
    · first | exact .inl ⟨c, .inl ⟨k, x, h, x', u, a⟩⟩ | exact .inl ⟨c, .inr ⟨h, k, x', x, u, a⟩⟩
    by_cases u' : Sealed h
    · first | exact .inr (.inr (.inl ⟨c, o, .inl ⟨k, x, h, x', u', a⟩⟩)) | exact .inr (.inr (.inl ⟨c, o, .inr ⟨h, k, x', x, u', a⟩⟩))
    first | exact .inr (.inl ⟨c, .inl (.inl ⟨k, x, h, x', ⟨u', u⟩, a⟩)⟩) | exact .inr (.inl ⟨c, .inl (.inr ⟨h, k, x', x, ⟨u', u⟩, a⟩)⟩)
  · exact .inr (.inr (.inr (.inl a)))
  · exact .inr (.inr (.inr (.inr (.inl a))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl a)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
  · exact .inr (.inl ⟨a.1, .inr a.2⟩)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))
/-- The classes add up. -/
theorem rarely_of (a : Coins) (b : Keys) (c : Capsules) (d : Failures) (e : Twins) (f : Tags) (g : Nonces) (h : Zeros) : Rarely := by
  intro E L kem F B δ γ q m n o u v w
  have s {P P₁ P₂ : List (Mark L kem.CT) → Mark L kem.CT → Prop} (i : ∀ t e, P t e → P₁ t e ∨ P₂ t e) := hidden_or F B fun l => First.or (l := l) i
  have := hidden_or F B (P := fun l => Ever l fun l' e => Lucky l' e ∧ ¬ Ever l' Clash ∧ ¬ Ever l' Lucky) (P₁ := fun l => First l CoinGuess)
    (P₂ := fun l => First l fun t e => KeyGuess t e ∨ CapsuleGuess t e ∨ Failure t e ∨ Twin t e ∨ Forged t e ∨ Repeated t e ∨ Zero e)
    fun l ⟨e, t, i, p, c, c'⟩ => First.or (fun _ _ => lucky_cases)
      ⟨e, t, i, p, fun ⟨e', t', j, z⟩ => z.elim (fun z => c' ⟨e', t', j, z⟩) fun z => c ⟨e', t', j, z⟩⟩
  have s₁ := s (P₁ := KeyGuess) (P₂ := fun t e => CapsuleGuess t e ∨ Failure t e ∨ Twin t e ∨ Forged t e ∨ Repeated t e ∨ Zero e) fun _ _ => id
  have s₂ := s (P₁ := CapsuleGuess) (P₂ := fun t e => Failure t e ∨ Twin t e ∨ Forged t e ∨ Repeated t e ∨ Zero e) fun _ _ => id
  have s₃ := s (P₁ := Failure) (P₂ := fun t e => Twin t e ∨ Forged t e ∨ Repeated t e ∨ Zero e) fun _ _ => id
  have s₄ := s (P₁ := Twin) (P₂ := fun t e => Forged t e ∨ Repeated t e ∨ Zero e) fun _ _ => id
  have s₅ := s (P₁ := Forged) (P₂ := fun t e => Repeated t e ∨ Zero e) fun _ _ => id
  have s₆ := s (P₁ := Repeated) (P₂ := fun _ e => Zero e) fun _ _ => id
  have a := a E L kem F B δ γ q m n o u v w; have b := b E L kem F B δ γ q m n o u v w; have c := c E L kem F B δ γ q m n o u v w
  have d := d E L kem F B δ γ q m n o u v w; have e := e E L kem F B δ γ q m n o u v w; have f := f E L kem F B δ γ q m n o u v w
  have g := g E L kem F B δ γ q m n o u v w; have h := h E L kem F B δ γ q m n o u v w
  simp only [slots] at c d e
  simp only [kemTerms, sum_add_distrib]
  have : (0 : ℝ) ≤ m / 2 ^ 256 := by positivity
  have : (0 : ℝ) ≤ m ^ 2 / 2 ^ 512 := by positivity
  have i : ((4 * q + 2 ^ 11 * m) / 2 ^ 256 : ℝ) = (q + 128 * m) / 2 ^ 256 + (2 * (q + 128 * m) + 128 * m) / 2 ^ 256 +
    (q + 128 * m) / 2 ^ 256 + m / 2 ^ 256 + 128 * m / 2 ^ 256 + 1279 * (m / 2 ^ 256) := by ring
  rw [i, mul_div_assoc (2 ^ 9 : ℝ)]
  linarith
end Graupel.Reshare.Moves.Rare
