import MoulinHelped.Adaptive.Counted.Proof.TopBuilt
import MoulinHelped.Adaptive.Counted.Numbers
/-! # The five programs for each key -/
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Cost.Circuit Moulin.Proof MoulinHelped.Counted.Join
open Cost.Data (code)
open MoulinHelped.Counted (Caps Prices Forgery.steps Forgery.units)
open MoulinHelped.Counted.Programs (lift size_below lands_hash)
open MoulinHelped.Counted.Programs.Flat (step_comp)
open MoulinHelped.Counted.Forgery (hashTo Tolls upForm hash_far)
open MoulinHelped.Counted.KeyOnly (size_instance)
open Quantum (Same)
variable {G : Setup} {x : Caps} {y : Prices} {c c' : ℕ → ℕ}

/-! ## What a table must cover -/
def Under (c : ℕ → ℕ) (i a b t : ℕ) : Prop := a + b * (2 ^ 20 + 2) ≤ c i ∧ b ≤ c (i + 1) ∧ t * 2 ^ 18 ≤ c (i + 2) ∧ t * 8 ≤ c (i + 3)
theorem Under.le {i a b t} (h : Under c i a b t) :
    a + b * price x y + t * MoulinHelped.Counted.Forgery.far (MoulinHelped.Counted.bits x) y.g ≤ Counted.bill x y c i := by
  have := Nat.mul_le_mul_left t (MoulinHelped.Counted.Programs.far_le x y.g)
  have := Nat.mul_le_mul_right (x.B + y.σ + y.γ) h.2.1; have := Nat.mul_le_mul_left y.g h.2.2.1
  have := Nat.mul_le_mul_left (y.g * (x.B / 1088 + 1)) h.2.2.2; have := h.1
  unfold price MoulinHelped.Counted.bits Counted.bill at *; nlinarith
/-- The table c pays six steps and six units more than c' for each query. -/
def More (c' c : ℕ → ℕ) : Prop := ∀ j < 3, ∀ i < 64, 48 ≤ i →
  if i = 48 ∨ i = 51 then c' (i + 16 * j) + 6 ≤ c (i + 16 * j) else c' (i + 16 * j) = c (i + 16 * j)
theorem More.same (h : More c' c) {j : ℕ} (hj : j < 3) (i : ℕ) (l : 48 < i ∧ i < 64 ∧ i ≠ 51) : c' (i + 16 * j) = c (i + 16 * j) := by
  have := h j hj i l.2.1 l.1.le; rwa [if_neg (by omega)] at this
theorem More.steps (h : More c' c) (j : ℕ) (hj : j < 3) (ℓ : ℕ) : Forgery.steps y c' j ℓ + 6 ≤ Forgery.steps y c j ℓ := by
  have := h j hj 48 (by omega) le_rfl; rw [if_pos (.inl rfl)] at this
  simp (disch := omega) only [Forgery.steps, h.same hj]; omega
theorem More.units (h : More c' c) (j : ℕ) (hj : j < 3) (a g ℓ p : ℕ) : Forgery.units c' a g j ℓ p + 6 ≤ Forgery.units c a g j ℓ p := by
  have := h j hj 51 (by omega) (by omega); rw [if_pos (.inr rfl)] at this
  simp (disch := omega) only [Forgery.units, h.same hj]; omega
/-- The fixed part has a steps, b uses of the price π, t calls of a hash, and u and v uses of the solver and of the stock signer. -/
def Covers (c : ℕ → ℕ) (a b t u v : ℕ) : Prop := 2 ^ 33 + 2 ^ 27 ≤ c 0 ∧ (2 ^ 48 + 2 ^ 31 ≤ c 1 ∧ 2 ^ 11 ≤ c 2 ∧ 2 ^ 44 ≤ c 7) ∧
  Under c 8 (2 ^ 39 + 2 ^ 34 + a) (2 ^ 14 + 2 ^ 7 + b) (2 + t) ∧ Under c 16 (335 * 2 ^ 45) (89 * 2 ^ 17) (19 * 2 ^ 9) ∧
  Under c 24 (459 * 2 ^ 48) (65 * 2 ^ 19) 0 ∧ Under c 40 (205 * 2 ^ 53 + 2 ^ 43) (5 * 2 ^ 20) 0 ∧ u ≤ c 32 ∧ v ≤ c 33
/-- The table pays for the circuits and for the copy of the table of programmed points. -/
def Roomy (c : ℕ → ℕ) : Prop := 2 ≤ c 3 ∧ 9 * 2 ^ 22 ≤ c 4 ∧ 9 * 2 ^ 22 ≤ c 5 ∧ 4 ≤ c 6
theorem covers : Covers (Counted.Numbers.c 0) 0 0 0 0 0 ∧ Covers (Counted.Numbers.c 1) (2 ^ 60 + 2 ^ 38) (2 ^ 19) (2 ^ 19) 0 0 ∧
    Covers (Counted.Numbers.c 2) (2 ^ 78) 0 (2 ^ 38) (2 ^ 56) (2 ^ 38) ∧ Covers (Counted.Numbers.c 3) (2 ^ 40) (2 ^ 20) 4 0 0 ∧
    Roomy (Counted.Numbers.c 0) ∧ Roomy (Counted.Numbers.c 1) ∧ Roomy (Counted.Numbers.c 3) := by
  unfold Covers Under Roomy; decide +kernel
theorem Covers.total {a b t u v f s o b'} (h : Covers c a b t u v) : let π := price x y; let g := MoulinHelped.Counted.Forgery.far (MoulinHelped.Counted.bits x) y.g
    f ≤ stepPrice.at π (bookFees π g) + lift + 84 → s + o + b' ≤ prepaid G x.M π (bookFees π g) + endPrice.at π (bookFees π g) + 2 ^ 33 +
      2 * π + a + b * π + t * g + u * y.κ + v * y.ζ →
    s + 41 + 2 ^ 20 + x.M * (f + 42 + (2 ^ 45 + 2 * x.B)) + (o + 6 + x.B + b') ≤ Counted.spent x y c G := by
  intro π g hf ho
  obtain ⟨-, -, h₁, h₂, h₃, h₆, h₄, h₅⟩ := h
  have b₁ : _ + _ * π + _ * g ≤ _ := h₁.le; have b₂ : _ + _ * π + _ * g ≤ _ := h₂.le
  have b₃ : _ + _ * π + _ * g ≤ _ := h₃.le; have b₆ : _ + _ * π + _ * g ≤ _ := h₆.le
  have e : x.B ≤ π := by simp only [π, price, MoulinHelped.Counted.bits]; omega
  have e' : stepPrice.at π (bookFees π g) + lift + 2 ^ 45 + 2 * π + 126 ≤ 335 * 2 ^ 45 + 89 * 2 ^ 17 * π + 19 * 2 ^ 9 * g ∧
      runPrice.at π (bookFees π g) ≤ 459 * 2 ^ 48 + 65 * 2 ^ 19 * π ∧
      patchPrice.at π (bookFees π g) ≤ 205 * 2 ^ 53 + 2 ^ 43 + 5 * 2 ^ 20 * π ∧ endPrice.at π (bookFees π g) ≤ 2 ^ 39 + 6 * 2 ^ 30 + (2 ^ 14 + 104) * π + 2 * g := by
    simp only [bookFees, hashFee, boxFees, innerFees, coreFees, askFees, MoulinHelped.Counted.Programs.Fees.up, MoulinHelped.Counted.Programs.Prices4.at, MoulinHelped.Counted.Programs.Price.at, lift]
    ring_nf; omega
  have := Nat.mul_le_mul (Nat.le_add_right x.M 1) (show f + 42 + (2 ^ 45 + 2 * x.B) ≤ Counted.bill x y c 16 by omega)
  have := Nat.mul_le_mul_left (min (x.M / 2) G.maxRuns) (show runPrice.at π (bookFees π g) ≤ Counted.bill x y c 24 by omega)
  have := Nat.mul_le_mul_left (min (x.M / 16) G.maxRuns) (show patchPrice.at π (bookFees π g) ≤ Counted.bill x y c 40 by omega)
  have := Nat.mul_le_mul_right y.κ h₄; have := Nat.mul_le_mul_right y.ζ h₅
  rw [Nat.add_mul _ b, Nat.add_mul 2] at b₁
  unfold prepaid at ho; unfold Counted.spent; omega

theorem Built.laid {I' α' E Y f start out p q b' h a} [Data I'] [Data α'] [Nonempty α'] [Inj α'] [Tolls E y.g]
    {L : Layer Unit (Counted.Call.Reply (G := G)) Win I' Hash α'} {A : Counted.Adversary G Win}
    (C : Built E x.ε (MoulinHelped.Counted.bits x) x.M Y L (hashTo (big (MoulinHelped.Counted.bits x)) h) (fun i w => w = code i) (sized b')
      (fun y => call (R := Two Hash L.V) (.inl y)) f start out 0 p q) (hp : p.length + q.length ≤ 10)
    (hh : MoulinHelped.Counted.Forgery.far (MoulinHelped.Counted.bits x) y.g ≤ h) (plain : Cost.Plain (fun _ => true) a 2)
    (ha : ∀ e n ora rho A set v, Holding (V := L.V) e n ora → Reads rho A set v →
      Answers (G := G) E y c' (2 ^ 14) e n (ansOf (fun y => call (R := Two Hash L.V) (.inl y)) ora rho A set) a v ∧ Lays c' a v) (more : More c' c)
    (words : ∀ z : Call G, ¬ z.isOra → z.Tidy x.B → (code z).size ≤ 2 ^ 45 + 2 * x.B) (size : Y.size + a.size + 2 ^ 10 ≤ c 0)
    (wide : 2 ^ 48 + 2 ^ 31 ≤ c 1 ∧ 2 ^ 11 ≤ c 2 ∧ 2 ^ 44 ≤ c 7) (room : Roomy c)
    (hT : start + 41 + 2 ^ 20 + x.M * (f + 42 + (2 ^ 45 + 2 * x.B)) + (out + 6 + x.B + b') ≤ Counted.spent x y c G) (hA : Counted.Brief x A) :
    Counted.Laid x y E c A (sealed Y (viewing p q) a) I' Hash α' ∧ ∀ i : I', (code i).size ≤ 2 ^ 20 →
      Counted.Within (2 ^ 14) (x.ε * Counted.spent x y c G) (L.run A i) (Counted.runs E A (sealed Y (viewing p q) a) I' Hash α' i) := by
  have r : 16 * (64 * (x.M + 2)) * 34825 + 4 ≤ MoulinHelped.Counted.room x c :=
    le_trans (by omega) (add_le_add room.2.1 (Nat.mul_le_mul_right (x.M + 1) room.2.2.1))
  obtain ⟨h1, h2⟩ := C.finish hp (fun _ _ => lands_hash fun w hw => (hash_far w hw).trans hh) (fun e n o r A s v u u' => (ha e n o r A s v u u').1)
    more.steps words wide hT hA
  obtain ⟨e, n, -, -, -, spot, g, -, -, -, -, u⟩ := C
  refine ⟨⟨beside' (upForm 1), MoulinHelped.Counted.Join.held q, ?_, h1 _ fun v w₁ w₂ w₃ w₄ w₅ => ⟨⟨w₁, le_trans w₂ r, fun z o t => (w₃ z o t).mono
    fun _ _ h => h.imp fun _ h => ⟨h.1, le_trans h.2 (add_le_add room.2.2.2 le_rfl)⟩⟩, fun j hj a' l g' u' => ⟨w₄, ?_⟩⟩, ?_⟩, h2⟩
  · have := size_sealed Y (viewing p q) a; have := (run_viewing (p := p) (q := q) E (num 0)).2
    have := MoulinHelped.Counted.Forgery.text_form (b := 1) (by norm_num)
    rw [text_beside']; omega
  · obtain ⟨rho, A, set, w₅⟩ := w₅
    obtain ⟨z, z₁, z₂⟩ := lay_view' (v := v.fst) ((ha e n _ rho A set _ (fun z => ⟨_, g z, (u z).1, (u z).2, rfl⟩) w₅).2 j hj a'
      (le_trans (Nat.size_pos.2 (by omega)) l) g' u')
    exact ⟨z, z₁, fun d => (z₂ d).trans (more.units j hj ..)⟩
  · have e : Sum.elim (fun _ : Bytes => true) (fun _ : ℕ × Val => true) = fun _ => true := funext fun z => by cases z <;> rfl
    exact e ▸ (sealed Y _ a).pointwise _ (Cost.Plain.mono (m := fun _ => true) (c := .comp a toView') inferInstance (by simpa using room.1)) fun _ _ => rfl

/-! ## The laws -/
theorem within_of {Q β : Type} {R : Q → Type} [∀ z, Data (R z)] {ρ e} {p p' q : Prog Q R β} (h : Same p p') (w : Counted.Within ρ e p' q) :
    Counted.Within ρ e p q := fun σ g s r U => h σ g s ▸ w σ g s r U
section
variable (F : Instance → P (Bytes × Sig)) (i : Instance) (pre : Bytes)
theorem mlwe_run : Ladder.toMlwe .rom true 55 F i.1 i.2 = toMlwe.run F i :=
  .symm <| (bottom_run ..).trans (by simp only [Common.via_self]; rfl)
theorem sis_run : Ladder.toStmsis .rom true F i.1 i.2 = toSis.run F i :=
  .symm <| (bottom_run ..).trans (by simp only [Common.via_self]; rfl)
theorem sign_run (B : Mat × Vec 6 Fq → P Pair) : Common.KeyOnly.signWith .rom pre (2 ^ 17) (fun k => B (k.1.2, k.2)) i = (toSign pre).run B i :=
  .symm <| (bottom_run ..).trans (by simp only [Common.via_self]; rfl)
theorem stock_run (S) : LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom F) i = (toStock pre S).run F i :=
  .symm <| (bottom_run ..).trans (by simp only [bind_map_left, bind_pure]; rfl)
end
theorem lands_signed {Z : Type} {V : Z → Type} {D S f} {e : Z → ℕ × Val} {n : (z : Z) → Val → V z} [T : Tolls (Counted.library G D S y) y.g] {β}
    (hf : MoulinHelped.Counted.Forgery.far β y.g ≤ f) : Lands (ontoPort (Counted.library G D S y) (signedAt β f y.ζ) 64 e n)
      (Port.low (Counted.library G D S y) Signed (2 ^ 16) e n)
  | .inl (.inl w), _, h => ⟨h.1, fun r _ u => ⟨u.1, u.1 ▸ (Small.out (α := Out) r).trans (by norm_num)⟩, by
      have : 1 + (code w).size + 1 ≤ big β + 3 := h.2
      refine (T.hash (Cost.pack w)).trans (le_trans (Nat.mul_le_mul_left _ ?_) (hf.trans (show f ≤ f + 64 + 6 by omega)))
      change (code w).size / 1088 + 2 ≤ _; omega⟩
  | .inl (.inr _), _, h => ⟨h.1, fun _ _ => id, show y.ζ ≤ y.ζ + 64 + 6 by omega⟩
  | .inr _, _, h => ⟨h, fun _ _ => id, le_rfl⟩
instance : Inj LowBits.Row := ⟨fun ⟨_, _⟩ ⟨_, _⟩ e => by cases Inj.out (α := (Fin 256 → ℤ) × Vec 6 ℤ) e; rfl⟩

theorem programs (s : ∀ G (k : Kit G), StepsCert k) (b : ∀ G (k : Kit G), BookCert k) (low : ∀ G (k : Kit G), Lower k) (lent : Lent)
    (bot : ∀ G (k : Kit G), Bottoms k) (probe : ∀ G (k : Kit G), Probes k) (p : ∀ G (k : Kit G), Parses k) (law : Stored.SameLaw) (ans : Answered c')
    (more : ∀ i < 4, More c' (Counted.Numbers.c i)) : Programs Counted.Numbers.c := by
  intro G D x pre S h
  have hM : x.M < 2 ^ 256 := by have := h.2.2.2.1; omega
  obtain ⟨one, core, core', hand, find, route⟩ := low G ⟨⟩
  have : Nonempty Reduction := ⟨⟨.id, .id, .id, .id⟩⟩
  choose! Y z hY using fun all κ hκ => built (s G ⟨⟩) (b G ⟨⟩) one route (first := (MoulinMajority.KeyOnly.coreFor G.caps).first) core
    (hand.imp fun _ h => ⟨h.1.trans (by norm_num), h.2⟩) all (κ := κ) hκ hM
  choose! Y' z' hY' using fun κ hκ => built (s G ⟨⟩) (b G ⟨⟩) one route (first := (MoulinMajority.Reduction.keyFree G.caps).first) core' find true (κ := κ) hκ hM
  obtain ⟨⟨M₁, z₁, b₁⟩, ⟨M₂, z₂, b₂⟩, b₃⟩ := bot G ⟨⟩
  obtain ⟨M₃, z₃, b₃⟩ := b₃ pre h.2.2.2.2.2.2
  obtain ⟨M₄, z₄, b₄⟩ := probe G ⟨⟩ pre S h.2.2.2.2.2.2
  obtain ⟨⟨a, za, plain, ha⟩, a', za', ha'⟩ := ans
  let under (Y M : Reduction) := sealed (MoulinHelped.Counted.Programs.below Y M) (viewing [false, false, true, true, false] [false, true, true, false, true])
  refine ⟨⟨fun all κ => sealed (Y all κ) (viewing [false, true, true, false] [true, true, false, true]) a, fun κ => under (Y' κ) M₃ a,
    fun κ => under (Y false κ) M₄ a', fun κ => under (Y false κ) M₁ a, fun κ => under (Y false κ) M₂ a⟩, fun y A => ?_⟩
  intro E hA
  obtain ⟨L, gauss, T⟩ := lent G D S x pre y h
  obtain ⟨c₀, c₁, c₂, c₃, r₀, r₁, r₃⟩ := covers
  have cut : (1 : ENNReal) / 2 ^ 1000 ≤ x.ε := by simpa using gauss.slack
  have le : MoulinHelped.Counted.bits x ≤ price x y := L.large.2.1
  have words := (p G ⟨⟩).2 x.B
  have mat (u) : E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25 := ⟨rfl, le_rfl⟩
  have size {Y M : Reduction} (h : Y.size ≤ 2 ^ 33 + 2 ^ 26) (h' : M.size ≤ 2 ^ 22) : (MoulinHelped.Counted.Programs.below Y M).size + 2 ^ 14 + 2 ^ 10 ≤ 2 ^ 33 + 2 ^ 27 := by
    have := size_below Y M; omega
  have up (all) := upper_same law h.1 all hA.1
  have same (all κ i) := Moulin.Counted.Same.trans (.of_eq (p := forgerFalls G all κ ((Counted.front G Win).run A) i) (by
    rw [forgerFalls, seenFrom, ← run_trimmedFalls]; exact MoulinHelped.Counted.KeyOnly.forger_run ..))
    (chain_same (N := 64 * (x.M + 2)) (first := (MoulinMajority.KeyOnly.coreFor G.caps).first) (up all).1 (by omega) (up all).2 (fun _ _ _ => trivial) i)
  have same' (κ i) := Moulin.Counted.Same.trans (.of_eq (p := MoulinMajority.KeyOnly.finder G.caps (seenFrom G true κ ((Counted.front G Win).run A)) i) (by
    rw [seenFrom, ← run_trimmedFalls]; rfl))
    (chain_same (N := 64 * (x.M + 2)) (C := G.caps) (κ := κ) (first := (MoulinMajority.Reduction.keyFree G.caps).first) (out := fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)
      (first' := (finding G.caps).first) (up true).1 (by omega) (up true).2 (fun _ _ _ => trivial) i)
  obtain ⟨_, b₁⟩ := b₁ E _ _ x.ε (MoulinHelped.Counted.Forgery.far (MoulinHelped.Counted.bits x) y.g) 0 0 0 cut trivial
  obtain ⟨_, b₂⟩ := b₂ E _ _ x.ε (MoulinHelped.Counted.Forgery.far (MoulinHelped.Counted.bits x) y.g) 0 0 0 cut trivial
  obtain ⟨_, b₃⟩ := b₃ E _ _ x.ε (MoulinHelped.Counted.Forgery.far (MoulinHelped.Counted.bits x) y.g) 0 0 0 cut trivial
  obtain ⟨_, b₄⟩ := b₄ E _ _ x.ε (MoulinHelped.Counted.Forgery.far (MoulinHelped.Counted.bits x) y.g) y.ζ y.κ 0 cut fun l =>
    MoulinHelped.Counted.ev_lent (f := fun l => modq (S.solve l)) rfl le_rfl rfl
  dsimp only [hashAt] at b₁ b₂ b₃ b₄
  dsimp only [hashFee] at hY hY'
  have f₀ (κ hκ all) := (hY all κ hκ E _ _ x.ε gauss y.g 0).laid (by decide) (by omega) plain
    (fun e n o r A s v => ha G _ _ E y e n o r A s v mat) (more 0 (by omega)) words (by have := z all κ hκ; have := c₀.1; omega) c₀.2.1 r₀
    (c₀.total (by omega) (by omega)) hA
  have f₁ (κ hκ) := ((hY' κ hκ E _ _ x.ε gauss y.g _).bottom b₃ le_rfl id (fun _ r => r) rfl).laid (by decide) le_rfl plain
      (fun e n o r A s v => ha G _ _ E y e n o r A s v mat) (more 1 (by omega)) words (by have := size (z' κ hκ) z₃; have := c₁.1; omega) c₁.2.1 r₁
      (c₁.total (s := _ + 12) (f := _ + 21) (by omega) (by omega)) hA
  have f₃ (κ hκ) := ((hY false κ hκ E _ _ x.ε gauss y.g _).bottom b₁ le_rfl id (fun _ r => r) rfl).laid (by decide) le_rfl plain
      (fun e n o r A s v => ha G _ _ E y e n o r A s v mat) (more 3 (by omega)) words
      (by have := size (z false κ hκ) (z₁.trans (by norm_num)); have := c₃.1; omega) c₃.2.1 r₃
      (c₃.total (s := _ + 12) (f := _ + 21) (by omega) (by omega)) hA
  have f₄ (κ hκ) := ((hY false κ hκ E _ _ x.ε gauss y.g _).bottom b₂ le_rfl id (fun _ r => r) rfl).laid (by decide) le_rfl plain
      (fun e n o r A s v => ha G _ _ E y e n o r A s v mat) (more 3 (by omega)) words
      (by have := size (z false κ hκ) (z₂.trans (by norm_num)); have := c₃.1; omega) c₃.2.1 r₃
      (c₃.total (s := _ + 12) (f := _ + 21) (by omega) (by omega)) hA
  have f₂ (κ hκ) := ((hY false κ hκ E _ _ x.ε gauss y.g _).bottom b₄ le_rfl .inl (fun _ r => r) rfl).finish (a := a') (by decide) (fun _ _ => lands_signed le_rfl)
      (fun e n o r A s v => ha' G _ _ E y e n o r A s v mat fun _ => rfl) (more 2 (by omega)).steps words c₂.2.1
      (c₂.total (f := _ + 21) (by omega) (by omega)) hA
  refine ⟨fun κ hκ => ⟨fun all => (f₀ κ hκ all).1, (f₁ κ hκ).1, ⟨?_, (f₂ κ hκ).1 _ fun _ _ _ _ _ _ => trivial⟩, (f₃ κ hκ).1, (f₄ κ hκ).1⟩, fun κ hκ i => ?_⟩
  · have := size_sealed (MoulinHelped.Counted.Programs.below (Y false κ) M₄) (viewing [false, false, true, true, false] [false, true, true, false, true]) a'
    have := size (z false κ hκ) z₄; have := c₂.1
    exact le_trans (by assumption) (by rw [(run_viewing E (num 0)).2]; simp only [List.length]; omega)
  have hi := size_instance i
  exact ⟨fun all => within_of (same all κ i) ((f₀ κ hκ all).2 i hi),
    within_of (.trans (.of_eq (sign_run ..)) (step_comp (L := toSign pre) (same' κ) (fun _ => .refl _) i)) ((f₁ κ hκ).2 i hi),
    within_of (.trans (.of_eq (stock_run ..)) (step_comp (L := toStock pre S) (same false κ) (fun _ => .refl _) i)) ((f₂ κ hκ).2 i hi),
    within_of (.trans (.of_eq (mlwe_run ..)) (step_comp (L := toMlwe) (same false κ) (fun _ => .refl _) i)) ((f₃ κ hκ).2 i hi),
    within_of (.trans (.of_eq (sis_run ..)) (step_comp (L := toSis) (same false κ) (fun _ => .refl _) i)) ((f₄ κ hκ).2 i hi)⟩
end MoulinHelped.Adaptive.Code
