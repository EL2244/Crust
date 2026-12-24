import Rime.Proof.End.Faces.Adds
import Rime.Proof.Lists.TopBound
open Common.Hop
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.End
variable {I Q α I₁ Q₁ α₁ I₂ Q₂ α₂ I' Q' α' T₁ T₂ U : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R' : Q' → Type}
theorem made_chain {F : Core.Frame} {D : Layer I R α I₁ R₁ α₁} {L : Layer I₁ R₁ α₁ I₂ R₂ α₂}
    {J : Layer I₂ R₂ α₂ (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)} {X : Layer In Hash (Bytes × Sig) I' R' α'}
    {o : Q → Bool} {o₁ : Q₁ → Bool} {o₂ : Q₂ → Bool} {o' : Q' → Bool} {d₁ : D.σ → T₁} {d₂ : L.σ → T₂} {dX : X.σ → U}
    {f₁ f₂ fX c₁ c₂ cJ cX w₁ w₂ wJ wX m₁ m₂ mJ j} (hj : 2 ≤ j) (hD : ShapedAbove D o o₁ d₁ f₁ c₁ w₁ m₁ j True)
    (hL : ShapedAbove L o₁ o₂ d₂ f₂ c₂ w₂ m₂ j True) (hJ : ShapedAbove J o₂ Core.Call.isOra (fun _ => ()) (fun _ => True) cJ wJ mJ j True)
    (hX : Shaped X (fun _ => true) o' dX fX cX wX j True) (two : cX 1 = 2) (five : wX ≤ 5) {n : ℕ}
    (hn : w₁ * max 1 (c₂ (cJ 2)) + (m₁ + 1) * (w₂ * max 1 (cJ 2) + (m₂ + 1) * (wJ * 2 + (mJ + 1) * (32 * (F.tries + 1) + 5))) ≤ n) :
    Shaped (D.comp (L.comp (J.comp ((Core.toMu F).comp X)))) o o'
      (fun s => (d₁ s.1, d₂ s.2.1, (), (s.2.2.2.1.g, s.2.2.2.1.set), dX s.2.2.2.2))
      (fun d => f₁ d.1 ∧ f₂ d.2.1 ∧ Written F.na d.2.2.2.1 ∧ fX d.2.2.2.2) (fun k => c₁ (c₂ (cJ (cX k)))) n j True := by
  have k : 1 ≤ j := by omega
  have t := (Shaped.comp' tools lasts k (adds_mu F hj) hX).mono (w' := 32 * (F.tries + 1) + 5) (fits' := fun d => Written F.na d.1 ∧ fX d.2)
    (by rw [two, show max 1 2 = 2 from rfl]; omega) fun _ d => d
  exact (Shaped.comp' tools lasts k hD (.comp' tools lasts k hL (.comp' tools lasts k hJ t))).mono
    (by simpa only [id, two, show max 1 2 = 2 from rfl] using hn) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩
def FromShape (o : Q → Bool) (j n m : ℕ) (P : OnRow I R α) : Prop := ∀ {I' Q' α' U : Type} {R' : Q' → Type} (X : Layer I R α I' R' α')
  o' G (d : X.σ → U) f c, Shaped X o o' d f c n j True → c 1 = j → c (j + 1) < (m + 1) * (j + 1) → (∀ A, G A = X.run A) → P X o' G d f
theorem four_of {F : Core.Frame} {D : Layer I R α I₁ R₁ α₁} {L : Layer I₁ R₁ α₁ I₂ R₂ α₂}
    {J : Layer I₂ R₂ α₂ (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)} {o : Q → Bool} {o₁ : Q₁ → Bool} {o₂ : Q₂ → Bool}
    {d₁ : D.σ → T₁} {d₂ : L.σ → T₂} {f₁ f₂ c₁ c₂ cJ w₁ w₂ wJ m₁ m₂ mJ j} (hj : 2 ≤ j) (hD : ShapedAbove D o o₁ d₁ f₁ c₁ w₁ m₁ j True)
    (hL : ShapedAbove L o₁ o₂ d₂ f₂ c₂ w₂ m₂ j True)
    (hJ : ShapedAbove J o₂ Core.Call.isOra (fun _ => ()) (fun _ => True) cJ wJ mJ j True) {n : ℕ} (hk : c₁ (c₂ (cJ 2)) = j)
    (few : c₁ (c₂ (cJ (2 * (j + 1)))) < 3 * (j + 1))
    (hn : w₁ * max 1 (c₂ (cJ 2)) + (m₁ + 1) * (w₂ * max 1 (cJ 2) + (m₂ + 1) * (wJ * 2 + (mJ + 1) * (32 * (F.tries + 1) + 5))) ≤ n)
    {P P' : OnRow I R α} (h : FromShape o j n 2 @P) (h' : FromShape o j n 1 @P') : Four F D L J d₁ d₂ f₁ f₂ @P @P' := by
  have c {A B C D E F G H J : Type} {R : B → Type} {R' : E → Type} {R'' : H → Type} := tools.composes A B C D E F G H J R R' R''
  have none : c₁ (c₂ (cJ 2)) < (1 + 1) * (j + 1) := by omega
  refine ⟨h _ _ _ _ _ _ (made_chain hj hD hL hJ (adds_renamer hj) rfl (by omega) hn) hk few fun A => ?_,
    h _ _ _ _ _ _ (made_chain hj hD hL hJ (adds_fill hj) rfl le_rfl hn) hk few fun A => ?_,
    h' _ _ _ _ _ _ (made_chain hj hD hL hJ (adds_judge hj) rfl le_rfl hn) hk none fun A => ?_,
    h' _ _ _ _ _ _ (made_chain hj hD hL hJ (adds_hide hj) rfl le_rfl hn) hk none fun A => ?_⟩
  · rw [c, c, c, c, run_renamer]
  · rw [c, c, c, c, c, run_filling, run_renamer]
  · rw [c, c, c, c, c, run_judging, run_renamer]
  · rw [c, c, c, c, c, c, run_judging, run_filling, run_renamer]
theorem second_end_of {F : Core.Frame} {D : Layer I R α I₁ R₁ α₁} {L : Layer I₁ R₁ α₁ I₂ R₂ α₂}
    {J : Layer I₂ R₂ α₂ (Key × Mat) (Core.Call.Reply (t := F.t)) (Bytes × Bytes)} {o : Q → Bool} {o₁ : Q₁ → Bool} {o₂ : Q₂ → Bool}
    {d₁ : D.σ → T₁} {d₂ : L.σ → T₂} {f₁ f₂ c₁ c₂ cJ w₁ w₂ wJ m₁ m₂ mJ j} (hj : 2 ≤ j) (hD : ShapedAbove D o o₁ d₁ f₁ c₁ w₁ m₁ j True)
    (hL : ShapedAbove L o₁ o₂ d₂ f₂ c₂ w₂ m₂ j True)
    (hJ : ShapedAbove J o₂ Core.Call.isOra (fun _ => ()) (fun _ => True) cJ wJ mJ j True) {n : ℕ} (hk : c₁ (c₂ (cJ 2)) = j)
    (few : c₁ (c₂ (cJ (2 * (j + 1)))) < 3 * (j + 1))
    (hn : w₁ * max 1 (c₂ (cJ 2)) + (m₁ + 1) * (w₂ * max 1 (cJ 2) + (m₂ + 1) * (wJ * 2 + (mJ + 1) * (32 * (F.tries + 1) + 5))) ≤ n) :
    SecondEnd F D L J o d₁ d₂ f₁ f₂ j n :=
  four_of hj hD hL hJ hk few hn (fun _ _ _ _ _ _ m e l g => m.solverAt tools 2 g e hj l)
    fun _ _ _ _ _ _ m e l g => (weights _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1.1 (m.solverAt tools 1 g e hj l)
theorem _root_.Common.Hop.Shaped.plain {L : Layer I R α I' R' α'} {o o'} {data : L.σ → U} {fits c w j} (h : Shaped L o o' data fits c w j True) :
    Shaped L o o' data fits c w j False := let ⟨a, b, r, s, f, _⟩ := h; ⟨a, b, r, s, f, False.elim⟩
def FromPlain (o : Q → Bool) (P : ℕ → ℕ → OnRow I R α) : Prop := ∀ j n {I' Q' α' U : Type} {R' : Q' → Type}
  (X : Layer I R α I' R' α') o' G (d : X.σ → U) f c, 1 ≤ j → Shaped X o o' d f c n j False → c 1 = j → (∀ A, G A = X.run A) →
  P j n X o' G d f
theorem fourOpen_of {ℓ : Line} (hℓ : ℓ ∈ lines) {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld} (f : Fit C' ld) (x : Choice) (r : ℕ)
    {P} (h : FromPlain Call.isOra P) : FourOpen C' ld x r P := by
  have k := two_le_width (Open.setting ℓ W); have hK := (line_sizes ℓ hℓ).2.2.2
  refine four_of k (leads_dealt tools (fitOpen hℓ f) r True) (leads_tries C' k True) (leads_single ℓ W mark k True) ?_ ?_ ?_
    (fun _ _ _ _ _ _ m e _ g => h _ _ _ _ _ _ _ _ (by omega) m.plain e g) fun _ _ _ _ _ _ m e _ g => h _ _ _ _ _ _ _ _ (by omega) m.plain e g
  · simp only [id, max_self]; omega
  · simp only [id]; omega
  · simp only [atop, id, max_self, max_eq_right hK, Core.Single.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
theorem fourMasked_of {ρ : Row} (hρ : ρ ∈ allowed) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Fit C' ld) (x : Choice) (r : ℕ)
    {P} (h : FromPlain Call.isOra P) : FourMasked C' ld x r P := by
  have k := two_le_width (Masked.setting ρ W); have hK := (row_sizes ρ hρ).2.2
  refine four_of k (leads_dealt tools (fitMasked hρ f) r True) (leads_sums C' k True) (leads_many C' k True) ?_ ?_ ?_
    (fun _ _ _ _ _ _ m e _ g => h _ _ _ _ _ _ _ _ (by omega) m.plain e g) fun _ _ _ _ _ _ m e _ g => h _ _ _ _ _ _ _ _ (by omega) m.plain e g
  · simp only [id, max_self]; omega
  · simp only [id]; omega
  · simp only [atop, id, max_self, max_eq_right hK, Core.Many.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
theorem second_endOpen {ℓ : Line} {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld} (hK : 1 ≤ ℓ.K)
    (h : Keygen.Fit (Open.signer ℓ W) C' ld (Sess.work ℓ)) (x : Choice) (r : ℕ) : SecondEndOpen C' ld x r := by
  have k := two_le_width (Open.setting ℓ W)
  refine second_end_of k (leads_dealt tools h r True) (leads_tries C' k True) (leads_single ℓ W mark k True) ?_ ?_ ?_
  · simp only [id, max_self]; omega
  · simp only [id]; omega
  · simp only [atop, id, max_self, max_eq_right hK, Core.Single.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
theorem second_endMasked {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Choice) (r : ℕ) : SecondEndMasked C' ld x r := by
  have k := two_le_width (Masked.setting ρ W)
  refine second_end_of k (leads_dealt tools h r True) (leads_sums C' k True) (leads_many C' k True) ?_ ?_ ?_
  · simp only [id, max_self]; omega
  · simp only [id]; omega
  · simp only [atop, id, max_self, max_eq_right hK, Core.Many.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
theorem forgeRows_of_end : ForgeRows := fun ρ hρ _ _ _ x f r =>
  let ⟨a, b, c, d⟩ := second_endMasked (row_sizes ρ hρ).2.2 (fitMasked hρ f) x r
  have w {I Q α I' Q' α' T R R' L o o' F data fits k w} := weights I Q α I' Q' α' T R R' L o o' F data fits k w
  ⟨w.2 2 a, w.2 2 b, w.2 1 (w.1.2 c), w.2 1 (w.1.2 d)⟩
theorem endRows : EndRows :=
  ⟨fun ℓ h _ _ _ x f _ r => second_endOpen (line_sizes ℓ h).2.2.2 (fitOpen h f) x r,
    fun ρ h _ _ _ x f _ r => second_endMasked (row_sizes ρ h).2.2 (fitMasked h f) x r⟩
end Rime.Bound

namespace Rime.Lists
open Classical Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
theorem endRows : EndRows := fun ℓ hℓ W C' ld x f _ r => by
  have k := two_le_width (Open.setting ℓ W); have hK := (line_sizes ℓ hℓ).2.2.2
  refine second_end_of k (leads_dealt tools (fitOpen hℓ f) r True) (leads_late C' k True) (leads_single ℓ W mark k True) ?_ ?_ ?_
  · simp only [id, max_self]; omega
  · simp only [id]; omega
  · simp only [atop, id, max_self, max_eq_right hK, Core.Single.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
end Rime.Lists
