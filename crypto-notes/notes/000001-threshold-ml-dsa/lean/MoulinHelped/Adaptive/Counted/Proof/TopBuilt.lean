import MoulinHelped.Adaptive.Counted.Proof.TopUp
/-! # The whole chain for one key, and what it costs as one reduction -/
noncomputable section
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Cost.Circuit Moulin.Proof MoulinHelped.Counted.Join
open Cost.Data (code)
open MoulinHelped.Counted (Caps Prices bits Forgery.steps)
open MoulinHelped.Counted.Programs (lift)
open MoulinHelped.Counted.Programs.Box (onePrices oneLast innerPrices)
open MoulinHelped.Counted.Forgery (Piece pieceAt pieceOf hashTo Tolls upForm)
open MoulinHelped.Counted.Forgery.Lattice (prices)
open scoped ENNReal MoulinHelped.Adaptive.Counted
variable {G : Setup} {k : Kit G} {I I' Q' α α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞} {β M f start out next : ℕ} {Y Y' : Reduction}
  {p q : List Bool}

/-- The certificate of the chain L over the port W, with its answers to queries and the places of its private oracles. -/
def Built (E : Library) (δ : ℝ≥0∞) (β M : ℕ) (Y : Reduction) (L : Layer Unit (Counted.Call.Reply (G := G)) Win I' R' α') (W : Port Q' R')
    (rI' : Rep I') (rα' : Rep α') (hash : Bytes → Prog (Q' ⊕ L.Z) (Two R' L.V) Out) (f start out next : ℕ) (p q : List Bool) : Prop :=
  ∃ e n S key set spot g, MoulinHelped.Counted.Join.Ready E δ Y Counted.Call.isOra (callPort β 0 (replyBits β (4 * M))) L (ontoPort E W 64 e n) S (sized β) rI' rα'
    f start out next key set (16 * (64 * (M + 2))) p q ∧ Passes L hash spot g key set ∧ Injective e ∧
    (∀ z, (E.law (e z).1 (e z).2).map (n z) = L.ν z) ∧ ∀ z, e (spot z) = pieceAt z ∧ ∀ w, g z (n (spot z) w) = pieceOf z w
/-- The fee for a call of H, and the fees for calls of the book, where g pays a call of a hash. -/
def hashFee (π g : ℕ) : ℕ := g + 2 ^ 30 + 16 * π
def bookFees (π g : ℕ) : Fees := bookPrices.at π (boxFees π (hashFee π g) (2 ^ 29 + 2 ^ 14 + 16 * π + g))
theorem built {J γ} [Data J] [Data I'] (s : StepsCert k) (b : BookCert k) (one : OneCert k (2 ^ 22) onePrices oneLast)
    (o : OraRoutes k ⟨2 ^ 29 + 2 ^ 14, 16, 1, 0⟩) {first a₆} (core : Each k true (2 ^ 17) fun M E β π δ φ N u => ∃ S,
      CertTo' E δ M MoulinMajority.IdealSigner.Call.isOra N (coreAt (J := J) G.caps first) (boxPort β (innerPrices.at π φ)) (asking (askPort β φ) (oraPort β φ.ora)) S any
        (output β) (fun i w => w = code i) (claimed β) (Price.at ⟨a₆, 0, 0, 0, 0, 0⟩ π φ) (fun _ => Price.at ⟨a₆, 0, 0, 0, 0, 0⟩ π φ + u) (fun _ => u) ∧
      ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1))
    {out' : Chain.Claim → Chain.State → γ} {first' : I' → _} {r a₇ b₇}
    (fin : EndCert k (endAt G.caps out' first') (·.set) r Empty.elim (·.elim) (2 ^ 23) prices ⟨a₇, b₇, 0, 0, 0, 0⟩) (all : Bool) {κ}
    (hκ : κ < G.maxKeys) (hM : M < 2 ^ 256) : ∃ Y : Reduction, Y.size ≤ 2 ^ 33 + 2 ^ 26 ∧
    ∀ E β π [Lends E G k β π] δ, Gauss E δ π → ∀ g₀ [Tolls E g₀] u, let ψ := bookFees π (MoulinHelped.Counted.Forgery.far β g₀)
    Built E δ β M Y (chain G.caps κ (64 * (M + 2)) (upper G all M) first out' first') (hashTo (big β) (hashFee π (MoulinHelped.Counted.Forgery.far β g₀)))
      (fun i w => w = code i) (r β) (fun y => call (R := Two _ _) (.inl y)) (stepPrice.at π ψ + lift + 63)
      (prepaid G M π ψ + 344 + a₆ + 2 ^ 27) (endPrice.at π ψ + 34 + a₆ + (a₇ + b₇ * π) + u + 2 ^ 21) u
      [false, true, true, false] [true, true, false, true] := by
  obtain ⟨M₀, z₀, U⟩ := upper_cert s b all (M := M) (by omega)
  obtain ⟨M₅, z₅, one⟩ := one κ hκ
  obtain ⟨M₆, z₆, core⟩ := core
  obtain ⟨M₇, z₇, fin⟩ := fin
  obtain ⟨c, o, z⟩ := o
  have hN : 64 * (M + 2) < 2 ^ 290 := by omega
  refine ⟨chained _ M₀ M₅ M₆ M₇ c, (size_chained hN _ _ _ _ z).trans (by omega), fun E β π L δ D g₀ _ u => ?_⟩
  obtain ⟨S, h⟩ := MoulinHelped.Counted.Join.ready (a₆ := a₆) (a₇ := a₇ + b₇ * π) (u := u) (r := 2 ^ 29 + 2 ^ 14 + 16 * π + MoulinHelped.Counted.Forgery.far β g₀) (h := hashFee π (MoulinHelped.Counted.Forgery.far β g₀)) hN L.large.2.1
    (U E β π δ D _) (fun φ u => one E β π δ (fun _ => D) φ _ u hN)
    (fun u => by simpa only [Price.at, Nat.zero_mul, Nat.add_zero] using core E β π δ (fun _ => D) (coreFees π _ _) _ u hN)
    (by
      have := fin E β π δ (fun _ => D) ⟨0, 0, 0, hashFee π (MoulinHelped.Counted.Forgery.far β g₀)⟩ _ u hN
      simp only [Price.at, Nat.zero_mul, Nat.add_zero] at this; exact this)
    fun f h => o E β π g₀ _ 0 le_rfl f (by simp only [MoulinHelped.Counted.Programs.Lin.at]; omega)
  refine ⟨_, _, S, _, _, _, _, h, passes_chain, spots_inj (Z := Empty ⊕ Empty) _, ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  rintro ((((z | z) | z) | z) | z)
  exacts [z.elim, z.elim, z.elim, piece_law E (fun u => (L.mat u).1) z, z.elim]
theorem Built.bottom {L : Layer Unit (Counted.Call.Reply (G := G)) Win I Hash α} {σ B h rI rα rI' rα' start' out' hash} {W : Port Q' R'}
    {first : I' → Prog Q' R' (I × σ)} {last : α → σ → Prog Q' R' α'} {S : ℕ → Rep σ}
    (C : Built E δ β M Y L (hashTo B h) rI rα (fun y => call (R := Two Hash L.V) (.inl y)) f start out next p q)
    (C' : Cert' E δ Y' (fun _ => true) (bottom hash first last) (hashTo B h) (atop E W) S rI rα rI' rα' start' (fun _ => out') fun _ => 0)
    (ho : out' ≤ next) (x : Bytes → Q') (g : ∀ y, R' (x y) → Out) (e : hash = fun y => .ask (x y) fun r => .ret (g y r)) :
    Built E δ β M (MoulinHelped.Counted.Programs.below Y Y') (L.comp (bottom hash first last)) W rI' rα'
      (fun y => .ask (.inl (x y)) fun r => .ret (g y r)) (f + 21) (start + start' + 12) (out + 12) 0 (false :: p) (false :: q) := by
  subst e
  obtain ⟨e, n, S, key, set, spot, g, a, b, c, d, u⟩ := C
  refine ⟨_, _, _, _, _, _, _, a.below C' (fun _ _ h => ⟨_, h.1, by simp [code, Val.fst]⟩) ho, b.bottom, MoulinHelped.Counted.Programs.At.left_inj c, ?_, u⟩
  rintro (z | z)
  exacts [d z, z.elim]

theorem tidy_mono {B B' : ℕ} (h : B ≤ B') {z : Call G} (t : z.Tidy B) : z.Tidy B' := by
  cases z <;> simp only [Counted.Call.Tidy, Counted.Cast.Tidy] at t ⊢ <;> grind
instance : ∀ z : Call G, Inj z.Reply
  | .h _ => inferInstanceAs (Inj Out) | .a _ => inferInstanceAs (Inj Mat) | .tie .. => inferInstanceAs (Inj (Vec 5 (Fin 256)))
  | .start .. | .reply .. | .abort _ | .look | .next .. | .sign .. | .watch _ | .fall _ | .fastSign .. | .fastNext .. | .peek .. => ⟨fun _ _ h => h⟩
theorem reply_sized {b b'} (h : b ≤ b') (h' : 2 ^ 44 ≤ b') {z : Call G} {r w} (u : (callPort β f b).reply z r w) : sized b' r w := by
  cases z
  case h | a | tie => exact u.elim
  case look | watch | fall => exact ⟨u.1, u.2.trans h⟩
  all_goals exact ⟨u.1, u.2.trans h'⟩
variable [Data I'] [Data Q'] [∀ z, Data (R' z)] [Data α'] [Nonempty α'] [Inj Q'] [Inj α'] {x : Caps} {y : Prices} {c c' : ℕ → ℕ}
theorem Built.finish {L : Layer Unit (Counted.Call.Reply (G := G)) Win I' R' α'} {W hash b' ρ a} {A : Counted.Adversary G Win}
    (C : Built E x.ε (bits x) x.M Y L W (fun i w => w = code i) (sized b') hash f start out 0 p q) (hp : p.length + q.length ≤ 10)
    (hW : ∀ e n, Lands (ontoPort E W 64 e n) (Port.low (V := L.V) E R' ρ e n))
    (ha : ∀ e n ora rho A set v, Holding (V := L.V) e n ora → Reads rho A set v → Answers (G := G) E y c' ρ e n (ansOf hash ora rho A set) a v)
    (more : ∀ j < 3, ∀ ℓ, Forgery.steps y c' j ℓ + 6 ≤ Forgery.steps y c j ℓ)
    (words : ∀ z : Call G, ¬ z.isOra → z.Tidy x.B → (code z).size ≤ 2 ^ 45 + 2 * x.B) (wide : 2 ^ 48 + 2 ^ 31 ≤ c 1 ∧ 2 ^ 11 ≤ c 2 ∧ 2 ^ 44 ≤ c 7)
    (hT : start + 41 + 2 ^ 20 + x.M * (f + 42 + (2 ^ 45 + 2 * x.B)) + (out + 6 + x.B + b') ≤ Counted.spent x y c G) (hA : Counted.Brief x A) :
    let M' := sealed Y (viewing p q) a; let φ := beside' (upForm 1)
    (∀ ok : Val → Prop, (∀ v, φ.Writes Circuit.keyBits (num 0) v (MoulinHelped.Counted.Join.held q v) → MoulinHelped.Counted.Join.held q v ≤ 16 * (64 * (x.M + 2)) * 34825 + 4 →
      (∀ z : Call G, ¬ z.isOra → z.Tidy x.B → Cost.Ends R' E ρ (fun r _ => ∃ m, φ.Writes Circuit.keyBits v r.1.snd m ∧ m + MoulinHelped.Counted.Join.held q v ≤ 4 + MoulinHelped.Counted.Join.held q r.1.snd)
        (run E M'.host (.pair (code z) v)) 0) → (φ.fill v).Holds v → (∃ rho A set, Reads rho A set v.snd) → ok v) →
      Counted.Takes x y E c A M' I' R' α' ρ ok) ∧
    ∀ i : I', (code i).size ≤ 2 ^ 20 → Counted.Within ρ (x.ε * Counted.spent x y c G) (L.run A i) (Counted.runs E A M' I' R' α' i) := by
  obtain ⟨e, n, S, key, set, spot, g, r, s, inj, law, u⟩ := C
  have b : 2 ^ 44 ≤ replyBits (bits x) (4 * x.M) ∧ replyBits (bits x) (4 * x.M) ≤ (c 1 + c 2 * x.B) * (x.M + 1) := by
    have := Nat.mul_le_mul_right (x.M + 1) (add_le_add wide.1 (Nat.mul_le_mul_right x.B wide.2.1))
    refine ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans' (by omega), le_trans ?_ this⟩
    unfold replyBits MoulinHelped.Counted.bits; nlinarith
  obtain ⟨h1, h2⟩ := r.close (good := (·.Tidy x.B)) (w := 2 ^ 45 + 2 * x.B) (b := (c 1 + c 2 * x.B) * (x.M + 1)) (b₀ := 2 ^ 18) (ι := 2 ^ 20) (B := x.B)
    (T := Counted.spent x y c G) (N := x.M) (a := a) (τ := fun z => Forgery.steps y c z.kind (code z).size) (A := A)
    (ans := fun s => ansOf hash (fun z => g z <$> call (R := Two R' L.V) (.inr (spot z))) (key s).1 (key s).2 (set s)) (hW e n) inj law
    (fun z o t => ⟨⟨rfl, o, tidy_mono (Nat.le_add_right ..) t⟩, words z o t, fun _ _ => reply_sized b.2 (b.1.trans b.2)⟩)
    (fun _ h => ⟨rfl, h.trans (Nat.le_add_right ..)⟩) ⟨by norm_num, by omega⟩ hp
    (fun s i t h z o => (ha e n _ _ _ _ _ (fun z => ⟨_, g z, (u z).1, (u z).2, rfl⟩) ⟨i, t, h, rfl⟩ z o).mono fun _ _ _ h =>
      ⟨h.1, by have := more _ (of_decide_eq_true o) (code z).size; omega⟩)
    (fun i => Within.of_calls (bad := fun z => ¬ z.Tidy x.B) (fun z _ h => by simpa using h) (hA.1 i) (hA.2 i).1 (hA.2 i).2) hT
  refine ⟨fun ok hok => h1 _ fun v a₁ a₂ a₃ a₄ a₅ ⟨s, i, t, _, a₆, a₇⟩ => ⟨a₁, fun z o t => ?_,
    hok v a₂ a₃ (fun z o t => (a₄ z o t).mono fun _ _ h => h.2) a₅ ⟨_, _, _, i, t, a₆, congrArg Val.snd a₇⟩⟩, fun i hi σ h t hρ U => ?_⟩
  · refine (a₄ z (by cases z <;> first | exact Bool.false_ne_true | cases o) t).mono fun _ _ h => ?_
    obtain ⟨⟨_, h⟩, -⟩ := h
    cases z <;> first | exact absurd o Bool.false_ne_true | exact le_trans h.2 wide.2.2
  have m (l : PMF (α' × σ)) : l.toOuterMeasure U = avg l (U.indicator 1) := by
    rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun a => by by_cases e : a ∈ U <;> simp [e]
  rw [m, m, s.same A i σ h t]
  exact h2 i hi σ h t hρ _ fun a => by by_cases e : a ∈ U <;> simp [e]
end MoulinHelped.Adaptive.Code
