import Rime.Counted.Proof.Chain.Up
import Rime.Counted.Proof.Forgery.LawInj
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Library.Tables (Since)
variable {x : Caps} {I' Q' α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞}

theorem work_le (h : x.ρ ∈ Rime.rows) : work x.G (Share.work x.ρ) ≤ 92850 := by
  have a := Costs.parts_length x.G
  obtain ⟨b, c, d⟩ := (by decide : ∀ ρ ∈ Rime.rows, ρ.n.choose (ρ.t - 1) ≤ 10 ∧ ρ.n ≤ 5 ∧ ρ.K ≤ 244) _ h
  change (pieceSets x.G).length ≤ x.ρ.n.choose (x.ρ.t - 1) at a
  have e : (x.ρ.n + (pieceSets x.G).length + 1) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have f : (2 * x.ρ.n + 24) * (x.ρ.K + 1) ≤ 34 * 245 := Nat.mul_le_mul (by omega) (by omega)
  change 200 * (x.ρ.n + (pieceSets x.G).length + 1) ^ 2 + 5 * ((2 * x.ρ.n + 24) * (x.ρ.K + 1)) ≤ _
  omega
theorem ops_lt (h : x.ρ ∈ Rime.rows) (hN : x.N < 2 ^ 256) : ops x < 2 ^ 290 :=
  (Nat.mul_le_mul_right (2 * x.N + 2) (work_le h)).trans_lt (by omega)
theorem strings_eq {φ φ' : Fees} (h : φ'.β = φ.β) : strings φ' = strings φ := by unfold strings; rw [h]
theorem claimed_eq {φ φ' : Fees} (h : φ'.β = φ.β) : claimed φ' = claimed φ := by unfold claimed; rw [h]
abbrev Rest (E : Library) (δ : ℝ≥0∞) (β : ℕ) (M : Reduction) (X : Chain x I' R' α') (θ : Ghost x) (J : Port (Q' ⊕ X.Z) (Two R' X.V)) (S : ℕ → _root_.Cost.Rep X.σ)
    (rα' : _root_.Cost.Rep α') (f out next : ℕ) : Prop :=
  Cert E δ M Sum.isLeft X (movePort θ (moves β f) _) J S never (sized β) never rα' 0 (fun _ => out) fun _ => next
structure Boxes (x : Caps) (E : Library) (p₂ : Price) (p r : Rates) (c : Price) (t φ₃ φ₂ φ₁ : Fees) : Prop where
  (l₀ : Lends E x t) (l₃ : Lends E x φ₃) (l₂ : Lends E x φ₂) (l₁ : Lends E x φ₁) (tolls : Tolls E t) (way : Raised 0 (way r c t) φ₃)
  (box : Raised 339 (p.at φ₃) φ₂) (β : φ₁.β = φ₂.β) (req : p₂.at φ₂ + 354 ≤ φ₁.req)
variable {s₁ s₂ s₃ s₄ s₅ s₆ r : ℕ} {p₁ e₁ p₂ e₂ e₃ p₄ e₄ c c' : Price} {p₃ w w' : Rates} {t φ₁ φ₂ φ₃ φ₄ : Fees}
theorem Boxes.β₃ (h : Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁) : φ₃.β = t.β := h.way.β
theorem Boxes.β₂ (h : Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁) : φ₂.β = t.β := h.box.β.trans h.β₃
theorem way_at {Z : Type} {V : Z → Type} {P : Ghost x → Fees → Port Z V} {route s} (W : Way x P route s w c) (l : Lends E x t) (h : Tolls E t)
    (θ : Ghost x) : Routes E (P θ (way w c t)) route (pieceAt θ) (pieceOf x.L) (Made.code W) := Made.spec W E t h θ
theorem Boxes.route (h : Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁) {spare} (W : BoxWay x spare s₅ w c) (θ : Ghost x) :
    Routes E (lowPort θ φ₃) (boxWay x spare) (pieceAt θ) (pieceOf x.L) W.code := (way_at W h.l₀ h.tolls θ).above h.way.onLow
theorem Boxes.cert (h : Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁) {θ : Ghost x} {M : Reduction} {k : Code}
    {L : Layer Unit (Keygen.Op.Reply (T := x.T)) (Option Dealt.Output) I' R' α'} {W : Port L.Z L.V} {route} {U' U'' : Port Q' R'} {S i i' rα' st out next}
    (C : CertTo E δ M Keygen.Op.isOra (ops x) L (opPort θ (p₃.at φ₃)) (asking U' W) S i (maybe (strings φ₃)) i' rα' st (fun _ => out) fun _ => next)
    (way : Routes E W route (pieceAt θ) (pieceOf x.L) k) (again : Resends E U' U'' .id) :
    Cert E δ ((pieces M .id k).limited (ops x) (.num 0)) Keygen.Op.isOra
      (limited (split L (Piece.law x.L) route) Keygen.Op.isOra (ops x) (noOp x)) (opPort θ φ₂)
      (onM θ E U'' idM) (counting (ops x) S) i (maybe (strings φ₂)) i' rα' (st + 8 + 300) (fun _ => out + 8 + 6) fun _ => next :=
  strings_eq (h.β₃.trans h.β₂.symm) ▸ boxed_cert C (ops_lt h.l₀.row (by have := h.l₀.caps; omega)) again way h.box.onOp (declines_zero no_op)
theorem size_box {M : Reduction} {k d : Code} {N s s' : ℕ} (hN : N < 2 ^ 290) (h : M.size ≤ s) (hk : k.size ≤ s') (hd : d.size ≤ 40) :
    ((pieces M .id k).limited N d).size ≤ s + 4 * s' + 496 := (size_limited hN (size_ways h hk) hd).trans (by omega)

theorem kem_up {j : ℕ} {m : Fin x.W.qRun} (A : SendCert x s₁ p₁ e₁) (B : UpperCert x s₂ p₂ e₂) (K : KemCert x s₃ p₃ e₃) (P : PairCert x s₄ p₄)
    (W : BoxWay x false s₅ w c) (W' : PairWay x s₆ w' c') (hr : r < x.W.qG) (hj : j < x.ρ.n ^ 2) (row : x.ρ ∈ Rime.rows) (hN : x.N < 2 ^ 256) :
    ∃ M, Small M (s₁ + s₂ + s₃ + s₄ + 4 * (s₅ + s₆) + 2000) ∧ ∀ E δ t φ₄ φ₃ φ₂ φ₁, Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁ → Lends E x φ₄ →
      Raised 0 (way w' c' t) φ₄ → t.req + 2 ^ 14 + 91 ≤ φ₄.req → p₄.at φ₄ + 25848 ≤ φ₃.op → ∃ S,
      Upper E δ t.β M (merged x (kemChain x r j m)) (fun θ => onM θ E (gamePort Decaps (2 ^ 14) t) idM) S exact (sized 2) (p₁.at φ₁ + 394)
           (e₂.at φ₂ + e₃.at φ₃ + 1300) (e₁.at φ₁ + e₂.at φ₂ + e₃.at φ₃ + 100) 0 := by
  obtain ⟨M₂, z₂, U⟩ := up_start A B hr hN
  obtain ⟨M₃, z₃, K⟩ := K
  obtain ⟨M₄, z₄, P⟩ := P j hj m
  have n := ops_lt row hN
  refine ⟨Library.Programs.below (Library.Programs.below M₂ ((pieces M₃ .id W.code).limited (ops x) (.num 0)))
    ((pieces M₄ .id W'.code).limited (ops x) (atTag 1 (ap .shl (.num 1) (.num (8 * 1568))))), ?_, fun E δ t φ₄ φ₃ φ₂ φ₁ h l₄ a b d => ?_⟩
  · exact ((z₂.below (size_box n z₃ W.choose_spec.2 (by decide))).below (size_box n z₄ W'.choose_spec.2 (by decide))).imp
      (·.trans (by omega)) (·.trans (by omega))
  have caps := h.l₀.caps
  obtain ⟨S₄, P⟩ := @P E φ₄ l₄ δ nofun _ 0 n
  obtain ⟨S₃, K⟩ := @K E φ₃ h.l₃ δ nofun _ 30 n
  obtain ⟨S₂, U⟩ := U E δ φ₂ φ₁ (e₃.at φ₃ + 44) h.l₂ h.l₁ h.β h.req
  let ψ : Fees := { φ₄ with op := p₄.at φ₄ + 12938 }
  have P' (θ : Ghost x) := boxed_cert (U₁ := pairPort x ψ) (U'' := gamePort Decaps (2 ^ 14) t) P n (resends_game b)
    ((way_at W' h.l₀ h.tolls θ).above a.onSeed) (above_pair (Nat.add_le_add_left (by norm_num) _)) pair_declines
  have K' (θ : Ghost x) := h.cert (K θ) (h.route W θ) (resends_pair (φ := ψ) (by omega) (by change _ + 12938 + _ ≤ _; omega))
  rw [h.β₂] at U
  exact ⟨_, (((U.below K' (fun _ => port_tagged) (by omega)).below P' (fun _ => port_tagged) (by omega)).merged).more
    (by omega) (by omega) (by omega)⟩

def dataOf (t : Val) : Val := t.fst.snd.snd.fst
def shownOf (d : Val) : Val := d.snd.snd.snd.fst
theorem prf_up {j : HiddenKey x.G} (A : SendCert x s₁ p₁ e₁) (B : UpperCert x s₂ p₂ e₂) (K : PrfCert x s₃ p₃ e₃) (P : RandCert x s₄ p₄ e₄)
    (W : BoxWay x false s₅ w c) (W' : KeyWay x s₆ w' c') (hr : r < x.W.qG) (row : x.ρ ∈ Rime.rows) (hN : x.N < 2 ^ 256) :
    ∃ M, Small M (s₁ + s₂ + s₃ + s₄ + 4 * (s₅ + s₆) + 2000) ∧ ∀ E δ t φ₄ φ₃ φ₂ φ₁, Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁ → Lends E x φ₄ →
      Raised 0 (way w' c' t) φ₄ → t.req + 2 ^ 10 + 91 ≤ φ₄.req → p₄.at φ₄ + 678 ≤ φ₃.op → ∃ S,
      let out := e₁.at φ₁ + e₂.at φ₂ + e₃.at φ₃ + 100
      Upper E δ t.β M (merged x (prfChain x r j)) (fun θ => onM θ E (gamePort Use.Ans (2 ^ 10) t) idM) S any (sized 2) (p₁.at φ₁ + 394)
           (e₂.at φ₂ + e₃.at φ₃ + e₄.at φ₄ + 1000) out 0 ∧
      (∀ θ k s u, S θ k s u → ∃ i ≤ ops x, dataAt i s.1.2.2.data (dataOf u)) ∧ ∀ θ a, ∃ S',
        Rest E δ t.β M (merged x (prfChain x r j)) θ (onM θ E (gamePort Use.Ans (2 ^ 10) t) idM) S' (sized 2) (p₁.at φ₁ + 394) out 0 ∧
        ∀ k s u, S' k s u ↔ S θ k s u ∧ Since 258 a (shownOf (dataOf u)) := by
  obtain ⟨M₂, z₂, U⟩ := up_start A B hr hN
  obtain ⟨M₃, z₃, K⟩ := K
  obtain ⟨M₄, z₄, P⟩ := P j
  have n := ops_lt row hN
  refine ⟨Library.Programs.below (Library.Programs.below M₂ ((pieces M₃ .id W.code).limited (ops x) (.num 0))) (pieces M₄ .id W'.code), ?_,
    fun E δ t φ₄ φ₃ φ₂ φ₁ h l₄ a b d => ?_⟩
  · exact ((z₂.below (size_box n z₃ W.choose_spec.2 (by decide))).below (size_ways z₄ W'.choose_spec.2)).imp
      (·.trans (by omega)) (·.trans (by omega))
  obtain ⟨S₄, P⟩ := @P E φ₄ l₄ δ nofun 0 0 (by norm_num)
  obtain ⟨S₃, K, K₁, K₂⟩ := @K E φ₃ h.l₃ δ nofun _ 24 n
  obtain ⟨S₂, U⟩ := U E δ φ₂ φ₁ (e₃.at φ₃ + 38) h.l₂ h.l₁ h.β h.req
  let ψ : Fees := { φ₄ with op := p₄.at φ₄ + 8 }
  have P' (θ : Ghost x) : Cert E δ _ _ (randL x j) (hiddenPort x ψ) (onM θ E (gamePort Use.Ans (2 ^ 10) t) idM) S₄ any (sized 2) any (sized 2)
      (e₄.at φ₄ + 8) (fun _ => 0 + 16 + 8) fun _ => 0 :=
    (Cert.split (ν := Piece.law x.L) P (resends_game b) ((way_at W' h.l₀ h.tolls θ).above a.onKey)).above
      (Above.more (n := 0) (above_hidden le_rfl))
  have again := resends_hidden (E := E) (φ := ψ) (φ' := φ₃) (parties_le row) (by change _ + 8 + _ ≤ _; omega)
  rw [h.β₂] at U
  refine ⟨_, (((U.below (fun θ => h.cert (K θ) (h.route W θ) again) (fun _ => port_tagged) (by omega)).below P' (fun _ => port_tagged)
    (by omega)).merged).more (by omega) (by omega) (by omega), ?_, fun θ a => ⟨_, (merged_rest (comp_rest (comp_rest (U.rest θ)
      (h.cert (K₂ θ a) (h.route W θ) again) port_tagged (by omega)) (P' θ) port_tagged (by omega))).more (fun _ => le_rfl) le_rfl fun _ => by omega,
      fun k s u => ⟨?_, ?_⟩⟩⟩
  · rintro θ k s u ⟨_, _, -, ⟨_, _, -, -, g⟩, -⟩
    exact ⟨_, g.1, K₁ _ _ _ _ g.1 g.2.2⟩
  · rintro ⟨_, _, e, ⟨_, _, e', a, b, c, d, f⟩, g⟩
    exact ⟨⟨_, _, e, ⟨_, _, e', a, b, c, d⟩, g⟩, f⟩
  · rintro ⟨⟨_, _, e, ⟨_, _, e', a, b, c, d⟩, g⟩, f⟩
    exact ⟨_, _, e, ⟨_, _, e', a, b, c, d, f⟩, g⟩
end Rime.Counted
