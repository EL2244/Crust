import Rime.Counted.Proof.Chain.Chain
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

def lifted (n : ℕ) (φ : Fees) : Fees := { φ with call := φ.call + n, big := φ.big + n, op := φ.op + n, req := φ.req + n }
theorem raised_lifted (n : ℕ) (φ : Fees) : Raised n φ (lifted n φ) := ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
structure Lats (x : Caps) (E : Library) (δ : ℝ≥0∞) (p₄ p₅ r : Rates) (c : Price) (t φ₅ φ₄ φ₃ : Fees) : Prop where
  (l₅ : Lends E x φ₅) (l₄ : Lends E x φ₄) (g₅ : Gauss E x δ φ₅) (g₄ : Gauss E x δ φ₄) (way : Raised 0 (way r c t) φ₄) (wide : 8 ≤ t.β)
  (sums : Resent (t.β + 2 ^ 23 + 99) (t.β + 2 ^ 23 + 99) (lifted 331 (p₅.at φ₅)) φ₄)
  (dealt : Resent (t.β + 2 ^ 23 + 99) (t.β + 2 ^ 10 + 91) (lifted 362 (p₄.at φ₄)) φ₃)
variable {s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ r : ℕ} {p₁ e₁ p₂ e₂ e₃ e₄ e₅ e₆ a₆ c c' c'' : Price} {p₃ p₄ p₅ p₆ w w' w'' : Rates}
abbrev latM : Merges x (latChain x r).V := two (two (two (two noM noM) idM) idM) noM
theorem lat_up (A : SendCert x s₁ p₁ e₁) (B : UpperCert x s₂ p₂ e₂) (K : BottomCert x s₃ p₃ e₃) (P : SumsCert x s₄ p₄ e₄)
    (T : IdealCert x s₅ p₅ e₅) (W : BoxWay x true s₇ w c) (W' : SideWay x s₈ w' c') (hr : r < x.W.qG) (row : x.ρ ∈ Rime.rows) (hN : x.N < 2 ^ 256) :
    ∃ M, Small M (s₁ + s₂ + s₃ + s₄ + s₅ + 4 * (s₇ + s₈) + 2400) ∧ ∀ E δ t φ₅ φ₄ φ₃ φ₂ φ₁ n, Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁ →
      Lats x E δ p₄ p₅ w' c' t φ₅ φ₄ φ₃ → ∃ S, let out := e₁.at φ₁ + e₂.at φ₂ + e₄.at φ₄ + 200 + n
      Upper E δ t.β M (latChain x r) (fun θ => onM θ E (corePort x φ₅) latM) S exact (claimed φ₅) (p₁.at φ₁ + 415)
           (e₂.at φ₂ + e₃.at φ₃ + e₄.at φ₄ + e₅.at φ₅ + 1600) out n ∧
      (∀ θ k s u, S θ k s u → (∃ i ≤ ops x, dataAt i s.1.1.2.2.1.data (dataOf u.fst)) ∧ ∃ j ≤ 2 * x.N + 2, cellsAt x j s.1.2.2 (dataOf u)) ∧
      ∀ θ a b, ∃ S', Rest E δ t.β M (latChain x r) θ (onM θ E (corePort x φ₅) latM) S' (claimed φ₅) (p₁.at φ₁ + 415) out n ∧
        ∀ k s u, S' k s u ↔ S θ k s u ∧ Since 258 a (shownOf (dataOf u.fst)) ∧ Since 400 b (dataOf u).snd := by
  obtain ⟨M₂, z₂, U⟩ := up_start A B hr hN
  obtain ⟨M₃, z₃, K⟩ := K
  obtain ⟨M₄, z₄, P⟩ := P
  obtain ⟨M₅, z₅, T⟩ := T
  have n₃ := ops_lt row hN
  have n₄ : 2 * x.N + 2 < 2 ^ 290 := by omega
  have n₅ : 4 * x.N + 8 < 2 ^ 290 := by omega
  refine ⟨Library.Programs.below (Library.Programs.below (Library.Programs.below M₂ ((pieces M₃ .id W.code).limited (ops x) (.num 0)))
    ((pieces M₄ .id W'.code).limited (2 * x.N + 2) (atTag 5 (.pair (.num 0) (.num 0))))) (M₅.limited (4 * x.N + 8) (.num 0)), ?_,
    fun E δ t φ₅ φ₄ φ₃ φ₂ φ₁ n h g => ?_⟩
  · exact (((z₂.below (size_box n₃ z₃ W.choose_spec.2 (by decide))).below (size_box n₄ z₄ W'.choose_spec.2 (by decide))).below
      (size_limited n₅ z₅ (by decide))).imp (·.trans (by omega)) (·.trans (by omega))
  obtain ⟨S₅, T⟩ := @T E φ₅ g.l₅ δ (fun _ => g.g₅) _ n n₅
  obtain ⟨S₄, P, P₁, P₂⟩ := @P E φ₄ g.l₄ δ (fun _ => g.g₄) _ (n + 22) n₄
  obtain ⟨S₃, K, K₁, K₂⟩ := @K E φ₃ h.l₃ δ nofun _ (e₄.at φ₄ + n + 36) n₃ (h.β₃ ▸ g.wide)
  obtain ⟨S₂, U⟩ := U E δ φ₂ φ₁ (e₄.at φ₄ + n + 114) h.l₂ h.l₁ h.β h.req
  have b₄ : φ₄.β = t.β := g.way.β
  have b₅ : φ₅.β = t.β := g.sums.β.symm.trans b₄
  have T' (θ : Ghost x) := (T.capped (d := noSums x) n₅ (raised_lifted 331 _).onSums (declines_zero no_sums)).at (atop_eq θ _)
  have P' (θ : Ghost x) {S i i'} (P : CertTo E δ M₄ Dealt.Call.isOra (2 * x.N + 2) (Share.toSums (W := x.W) x.U) (dealtPort θ (p₄.at φ₄))
      (asking (sumsPort x φ₄) (sidePort θ φ₄)) S i (strings φ₄) i' (claimed φ₄) (e₄.at φ₄) (fun _ => e₄.at φ₄ + (n + 22)) fun _ => n + 22) :=
    claimed_eq (b₄.trans b₅.symm) ▸ strings_eq (b₄.trans h.β₃.symm) ▸ boxed_cert (d := noDealt x) P n₄
      (g.sums.onSums (b₅ ▸ le_rfl) (b₅ ▸ le_rfl)) ((way_at W' h.l₀ h.tolls θ).above g.way.onSide) (raised_lifted 362 _).onDealt dealt_declines
  have again (θ : Ghost x) := g.dealt.onDealt (E := E) (θ := θ) (b₄ ▸ le_rfl) (b₄ ▸ le_rfl)
  rw [h.β₂] at U
  refine ⟨_, (((U.below (fun θ => h.cert (K θ) (h.route W θ) (again θ)) (fun _ => port_tagged) (by omega)).below (fun θ => P' θ (P θ))
    (fun _ => port_tagged) (by omega)).below T' (fun _ => port_tagged) (by omega)).more (by omega) (by omega) (by omega), ?_,
    fun θ a b => ⟨_, (comp_rest (comp_rest (comp_rest (U.rest θ) (h.cert (K₂ θ a) (h.route W θ) (again θ)) port_tagged (by omega)) (P' θ (P₂ θ b))
      port_tagged (by omega)) (T' θ) port_tagged (by omega)).more (fun _ => le_rfl) le_rfl fun _ => by omega, fun k s u => ⟨?_, ?_⟩⟩⟩
  · rintro θ k s u ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, -, g⟩, g'⟩, -⟩
    exact ⟨⟨_, g.1, K₁ _ _ _ _ g.1 g.2.2⟩, _, g'.1, P₁ _ _ _ _ g'.1 g'.2.2⟩
  · rintro ⟨_, _, e, ⟨_, _, e', ⟨_, _, e'', a, b, c, d, f⟩, b', c', d', f'⟩, g⟩
    exact ⟨⟨_, _, e, ⟨_, _, e', ⟨_, _, e'', a, b, c, d⟩, b', c', d'⟩, g⟩, f, f'⟩
  · rintro ⟨⟨_, _, e, ⟨_, _, e', ⟨_, _, e'', a, b, c, d⟩, b', c', d'⟩, g⟩, f, f'⟩
    exact ⟨_, _, e, ⟨_, _, e', ⟨_, _, e'', a, b, c, d, f⟩, b', c', d', f'⟩, g⟩

def Tables {σ : Type} (core : σ → Core.State) (n : ℕ) (s : (latChain x r).σ × σ) (u : Val) : Prop :=
  (∃ i ≤ ops x, dataAt i s.1.1.1.2.2.1.data (dataOf u.fst.fst)) ∧ (∃ j ≤ 2 * x.N + 2, cellsAt x j s.1.1.2.2 (dataOf u.fst)) ∧
    (core s.2).g = none ∧ setAt x n (core s.2).set u.snd.snd.fst
def Grown (a u : Val) : Prop := Since 258 (shownOf (dataOf a.fst.fst)) (shownOf (dataOf u.fst.fst)) ∧
  Since 400 (dataOf a.fst).snd (dataOf u.fst).snd ∧ Since (2 ^ 13) a.snd.snd.fst u.snd.snd.fst
def LatUp (E : Library) (δ : ℝ≥0∞) (β : ℕ) (M : Reduction) (r : ℕ) (L : Layer (Key × Mat) (Core.Call.Reply (t := .cells x.ρ.t)) (Bytes × Bytes) I' R' α')
    (m : Merges x L.V) (core : L.σ → Core.State) (n : ℕ) (U : Port Q' R') (rI' : _root_.Cost.Rep I') (rα' : _root_.Cost.Rep α') (f start out : ℕ) : Prop := ∃ S,
  Upper E δ β M (merged x ((latChain x r).comp L) (m := two latM m)) (fun θ => onM θ E U idM) S rI' rα' f start out 0 ∧
  (∀ θ k s u, S θ k s u → Tables core n s u) ∧ ∀ θ a, ∃ S',
    Rest E δ β M (merged x ((latChain x r).comp L) (m := two latM m)) θ (onM θ E U idM) S' rα' f out 0 ∧
    ∀ k s u, S' k s u ↔ S θ k s u ∧ Grown a u
theorem lat_end {β f start out n st o N : ℕ} {M M' : Reduction} {φ : Fees} {S} {L : Layer (Key × Mat) (Core.Call.Reply (t := .cells x.ρ.t)) (Bytes × Bytes) I' R' α'}
    {d} {m : Merges x L.V} {core : L.σ → Core.State} {U : Port Q' R'} {rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'} {S₆ : ℕ → ℕ → _root_.Cost.Rep L.σ}
    (C : Upper E δ β M (latChain x r) (fun θ => onM θ E (corePort x φ) latM) S exact (claimed φ) f start out o)
    (C₁ : ∀ θ k s u, S θ k s u → (∃ i ≤ ops x, dataAt i s.1.1.2.2.1.data (dataOf u.fst)) ∧ ∃ j ≤ 2 * x.N + 2, cellsAt x j s.1.2.2 (dataOf u))
    (C₂ : ∀ θ a b, ∃ S', Rest E δ β M (latChain x r) θ (onM θ E (corePort x φ) latM) S' (claimed φ) f out o ∧
      ∀ k s u, S' k s u ↔ S θ k s u ∧ Since 258 a (shownOf (dataOf u.fst)) ∧ Since 400 b (dataOf u).snd)
    (K : ∀ θ, Cert E δ M' Core.Call.isOra (limited L Core.Call.isOra N d) (corePort x φ) (onM θ E U m) (counting N S₆) exact (claimed φ) rI' rα' st
      (fun _ => o) fun _ => 0) (K₁ : ∀ j k s u, S₆ j k s u → (core s).g = none ∧ setAt x n (core s).set u.fst)
    (K₂ : ∀ θ a, Cert E δ M' Core.Call.isOra (limited L Core.Call.isOra N d) (corePort x φ) (onM θ E U m)
      (counting N fun j c s t => S₆ j c s t ∧ Since (2 ^ 13) a t.fst) never (claimed φ) never rα' st (fun _ => o) fun _ => 0) :
    LatUp E δ β (Library.Programs.below M M') r (limited L Core.Call.isOra N d) m (fun s => core s.2) n U rI' rα' (f + 21) (start + st + 12) (out + 12) := by
  refine ⟨_, (C.below K (fun _ => port_tagged) le_rfl).merged, ?_, fun θ a => ?_⟩
  · rintro θ k s u ⟨_, _, -, g, g'⟩
    exact ⟨(C₁ _ _ _ _ g).1, (C₁ _ _ _ _ g).2, K₁ _ _ _ _ g'.2.2⟩
  obtain ⟨S', C', e⟩ := C₂ θ (shownOf (dataOf a.fst.fst)) (dataOf a.fst).snd
  refine ⟨_, merged_rest (comp_rest C' (K₂ θ a.snd.snd.fst) port_tagged le_rfl), fun k s u => ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, q, g, b, c, d, f⟩
    exact ⟨⟨_, _, q, ((e ..).1 g).1, b, c, d⟩, ((e ..).1 g).2.1, ((e ..).1 g).2.2, f⟩
  · rintro ⟨⟨_, _, q, g, b, c, d⟩, f₁, f₂, f⟩
    exact ⟨_, _, q, (e ..).2 ⟨g, f₁, f₂⟩, b, c, d, f⟩
theorem draws_lt (h : x.ρ ∈ Rime.rows) (hN : x.N < 2 ^ 256) : x.ρ.K * (4 * x.N + 10) < 2 ^ 290 :=
  (Nat.mul_le_mul_right _ ((by decide : ∀ ρ ∈ Rime.rows, ρ.K ≤ 244) _ h)).trans_lt (by omega)
section
variable (A : SendCert x s₁ p₁ e₁) (B : UpperCert x s₂ p₂ e₂) (K : BottomCert x s₃ p₃ e₃) (P : SumsCert x s₄ p₄ e₄)
  (T : IdealCert x s₅ p₅ e₅) (W : BoxWay x true s₇ w c) (W' : SideWay x s₈ w' c') (hr : r < x.W.qG) (row : x.ρ ∈ Rime.rows) (hN : x.N < 2 ^ 256)
include A B K P T W W' hr row hN
theorem key_up (C : KeyCert x s₆ p₆ e₆ a₆) (W'' : FipsWay x s₉ w'' c'') :
    ∃ M, Small M (s₁ + s₂ + s₃ + s₄ + s₅ + s₆ + 4 * (s₇ + s₈ + s₉) + 3000) ∧ ∀ E δ t φ₆ φ₅ φ₄ φ₃ φ₂ φ₁, Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁ →
      Lats x E δ p₄ p₅ w' c' t φ₅ φ₄ φ₃ → Lends E x φ₆ → Gauss E x δ φ₆ → Raised 0 (way w'' c'' t) φ₆ → Raised 339 (p₆.at φ₆) φ₅ →
      LatUp E δ t.β M r (keyL x) idM (·.2) (8 * (x.W.qS * x.ρ.K)) nothing exact (sized 2) (p₁.at φ₁ + 415 + 21)
        (e₂.at φ₂ + e₃.at φ₃ + e₄.at φ₄ + e₅.at φ₅ + 1600 + (e₆.at φ₆ + attempts x * a₆.at φ₆ + 8 + 300) + 12)
        (e₁.at φ₁ + e₂.at φ₂ + e₄.at φ₄ + 200 + (e₆.at φ₆ + 0 + 8 + 6) + 12) := by
  obtain ⟨M₅, z₅, U⟩ := lat_up A B K P T W W' hr row hN
  obtain ⟨M₆, z₆, C⟩ := C
  have n := draws_lt row hN
  refine ⟨Library.Programs.below M₅ ((pieces M₆ .id W''.code).limited (x.ρ.K * (4 * x.N + 10)) (.num 0)),
    (z₅.below (size_box n z₆ W''.choose_spec.2 (by decide))).imp (·.trans (by omega)) (·.trans (by omega)),
    fun E δ t φ₆ φ₅ φ₄ φ₃ φ₂ φ₁ h g l₆ g₆ a b => ?_⟩
  obtain ⟨S₆, C, C₁, C₂⟩ := @C E φ₆ l₆ δ (fun _ => g₆) _ 0 n
  obtain ⟨S, U, U₁, U₂⟩ := U E δ t φ₅ φ₄ φ₃ φ₂ φ₁ (e₆.at φ₆ + 0 + 8 + 6) h g
  have way (θ : Ghost x) := (way_at W'' h.l₀ h.tolls θ).above a.onFips
  have e := claimed_eq b.β
  exact lat_end (core := id) U U₁ U₂ (fun θ => e ▸ boxed_cert C n resends_nothing (way θ) b.onCore (declines_zero no_core)) C₁
    fun θ a => e ▸ boxed_cert (C₂ a) n resends_nothing (way θ) b.onCore (declines_zero no_core)
theorem sis_up (C : SisCert x s₆ p₆ e₆ a₆) :
    ∃ M, Small M (s₁ + s₂ + s₃ + s₄ + s₅ + s₆ + 4 * (s₇ + s₈) + 3000) ∧ ∀ E δ t φ₆ φ₅ φ₄ φ₃ φ₂ φ₁, Boxes x E p₂ p₃ w c t φ₃ φ₂ φ₁ →
      Lats x E δ p₄ p₅ w' c' t φ₅ φ₄ φ₃ → Lends E x φ₆ → Gauss E x δ φ₆ → Raised 331 (p₆.at φ₆) φ₅ →
      LatUp E δ t.β M r (sisL x) noM (·.2) (2 * (x.W.qS * x.ρ.K)) (fipsPort φ₆) exact (sized (2 ^ 17)) (p₁.at φ₁ + 415 + 21)
        (e₂.at φ₂ + e₃.at φ₃ + e₄.at φ₄ + e₅.at φ₅ + 1600 + (e₆.at φ₆ + attempts x * a₆.at φ₆ + 300) + 12)
        (e₁.at φ₁ + e₂.at φ₂ + e₄.at φ₄ + 200 + (e₆.at φ₆ + 0 + 6) + 12) := by
  obtain ⟨M₅, z₅, U⟩ := lat_up A B K P T W W' hr row hN
  obtain ⟨M₆, z₆, C⟩ := C
  have n := draws_lt row hN
  refine ⟨Library.Programs.below M₅ (M₆.limited (x.ρ.K * (4 * x.N + 10)) (.num 0)),
    (z₅.below (size_limited n z₆ (by decide))).imp (·.trans (by omega)) (·.trans (by omega)), fun E δ t φ₆ φ₅ φ₄ φ₃ φ₂ φ₁ h g l₆ g₆ b => ?_⟩
  obtain ⟨S₆, C, C₁, C₂⟩ := @C E φ₆ l₆ δ (fun _ => g₆) _ 0 n
  obtain ⟨S, U, U₁, U₂⟩ := U E δ t φ₅ φ₄ φ₃ φ₂ φ₁ (e₆.at φ₆ + 0 + 6) h g
  have e := claimed_eq b.β
  exact lat_end (core := id) U U₁ U₂ (fun θ => e ▸ (C.capped n b.onCore (declines_zero no_core)).at (atop_eq θ _)) C₁
    fun θ a => e ▸ ((C₂ a).capped n b.onCore (declines_zero no_core)).at (atop_eq θ _)
end
end Rime.Counted
