import ThreeRound
import GateProtocol

/-! Section E inside the three-round model: the halvings over the slots, the gate protocol as the inner protocol,
and two mask rows. -/
set_option linter.unusedSectionVars false
open Finset Classical

noncomputable section
namespace ThreeRoundLeaf
open ColumnLeafSteps OneForkExtraction GateProtocolRounds Polynomial

lemma frac_le_of_card {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) {q c : ℕ} (hq : 0 < q)
    (h : (univ.filter p).card * q ≤ c * Fintype.card α) : frac p ≤ c / q := by
  unfold frac
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hq)]
  exact_mod_cast h

/-- the errors of two stages add -/
lemma frac_stages {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (p : α × β → Prop) (bad : α → Prop)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ a, ¬ bad a → frac (fun b => p (a, b)) ≤ e) : frac p ≤ frac bad + e := by
  have hA : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hB : (0:ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have k : ∀ a, frac (fun b => p (a, b)) ≤ (if bad a then 1 else 0) + e := fun a => by
    split_ifs with hb
    · exact ((frac_mono _ _ fun _ _ => trivial).trans frac_true.le).trans (le_add_of_nonneg_right he)
    · simpa using h a hb
  have s : frac p = (∑ a, frac (fun b => p (a, b))) / Fintype.card α := by
    unfold frac
    rw [← sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm]
    congr 1
    simp only [card_filter, Fintype.sum_prod_type]
    push_cast; rfl
  rw [s, div_le_iff₀ hA]
  refine (sum_le_sum fun a _ => k a).trans (le_of_eq ?_)
  unfold frac
  rw [sum_add_distrib, add_mul, div_mul_cancel₀ _ hA.ne', card_filter]
  simp [mul_comm]

section Halving
variable {K ρ X Θ Γ : Type} [Field K] [Fintype K] [Fintype ρ] [Fintype Θ] [Nonempty Θ] {φ : ℕ}

/-- The 64 cells of a row: its coefficients from degree 52 on. -/
def cells (p : K[X]) (j : Fin 64) : K := p.coeff (52 + j)
/-- A vector for each row, laid out in the slots. Empty slots hold zero. -/
def slots {α : Type} (slot : ρ → Tm φ) (c : ρ → α → K) (s : Tm φ) (j : α) : K := ∑ r, (if slot r = s then 1 else 0) * c r j
/-- The weight of each row in the folded row. -/
def rowWt (slot : ρ → Tm φ) (ξ : Fin φ → K) : ρ → K := foldAN ξ fun s r => if slot r = s then 1 else 0

lemma foldAN_sum {α : Type} (ξ : Fin φ → K) (I : Tm φ → ρ → K) (c : ρ → α → K) (j : α) :
    foldAN ξ (fun s j => ∑ r, I s r * c r j) j = ∑ r, foldAN ξ I r * c r j := by
  induction φ with
  | zero => rfl
  | succ n ih =>
    simp only [foldAN]
    rw [← ih]; congr 1; funext s j
    simp only [foldA, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring

lemma cells_fold (slot : ρ → Tm φ) (ξ : Fin φ → K) (W : ρ → K[X]) :
    cells (∑ r, rowWt slot ξ r • W r) = foldAN ξ (slots slot fun r => cells (W r)) := by
  funext j
  rw [show slots slot (fun r => cells (W r)) = fun s j => ∑ r, (if slot r = s then 1 else 0) * cells (W r) j from rfl, foldAN_sum]
  simp [cells, rowWt]

lemma ipT_slots {slot : ρ → Tm φ} (h : Function.Injective slot) (c B : ρ → Fin 64 → K) :
    ipT (slots slot c) (slots slot B) = ∑ r, ip (c r) (B r) := by
  have k : ∀ (f : ρ → Fin 64 → K) r, slots slot f (slot r) = f r := fun f r => funext fun j => by simp [slots, h.eq_iff]
  unfold ipT
  rw [← sum_subset (subset_univ (univ.image slot)), sum_image fun _ _ _ _ e => h e]
  · simp only [k]
  · intro s _ hs
    have : ∀ r, slot r ≠ s := fun r e => hs (mem_image.2 ⟨r, mem_univ _, e⟩)
    simp [ip, slots, this]

/-- the row in the first slot has weight 1 -/
lemma rowWt_first {slot : ρ → Tm φ} (h : Function.Injective slot) (ξ : Fin φ → K) {r : ρ} (hr : slot r = fun _ => false) :
    rowWt slot ξ r = 1 := by
  have k : ∀ {n : ℕ} (ξ : Fin n → K) (I : Tm n → ρ → K), (∀ s, s ≠ (fun _ => false) → I s r = 0) →
      foldAN ξ I r = I (fun _ => false) r := by
    intro n ξ I hI
    induction n with
    | zero => exact congrArg (I · r) (Subsingleton.elim _ _)
    | succ n ih =>
      have t : ∀ s : Tm n, I (Fin.cons true s) r = 0 := fun s => hI _ fun e => by simpa using congrFun e 0
      simp only [foldAN]
      rw [ih]
      · simp only [foldA, t, mul_zero, add_zero]
        congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
      · intro s hs
        simp only [foldA, t, mul_zero, add_zero]
        exact hI _ fun e => hs (funext fun i => by simpa using congrFun e i.succ)
  rw [rowWt, k ξ _ fun s hs => if_neg (hr ▸ hs.symm), if_pos hr]

/-- An inner protocol, as Section E asks. Under the rule γ and the challenges θ it ends in the claim that the cells,
weighted by B, sum to v. If the cells hold no witness, the claim is true with probability at most e. -/
structure Inner (K ρ X Θ Γ : Type) [Field K] [Fintype ρ] [Fintype Θ] where
  Rel : X → (ρ → Fin 64 → K) → Prop
  B : X → Γ → Θ → ρ → Fin 64 → K
  v : X → Γ → Θ → K
  e : ℝ
  he : 0 ≤ e
  sound : ∀ x c γ, ¬ Rel x c → frac (fun θ => v x γ θ = ∑ r, ip (c r) (B x γ θ r)) ≤ e

/-- The wallet proof over an inner protocol, at (k, t, a0) = (64, 52, 118). The last claim is halved φ times over the
slots, with row messages that may depend on all earlier challenges, and the folded row is tested against the result. -/
def Inner.leaf (I : Inner K ρ X Θ Γ) (slot : ρ ↪ Tm φ) (Pall : Finset K) (hM : Pall.card = 512) (g : ℕ)
    (shape : Finset K → Prop) : ColumnLeafIOP K ρ X (Θ × (Fin φ → K)) (Γ × (Θ → Strat K φ)) where
  d := 115
  a0 := 118
  t := 52
  g := g
  ha := by norm_num
  Pall := Pall
  t0 := by norm_num
  tM := by omega
  shape := shape
  Rel x W := I.Rel x fun r => cells (W r)
  om _ _ θ := rowWt slot θ.2
  chk x γ θ y := claimN (γ.2 θ.1) θ.2 (I.v x γ.1 θ.1) = ip (cells y) (foldBN θ.2 (slots slot (I.B x γ.1 θ.1)))
  e2 := I.e + (2 * φ : ℕ) / (Fintype.card K : ℕ)
  he2 := add_nonneg I.he (by positivity)
  inner x W γ _ h := by
    refine (frac_stages _ (fun θ => I.v x γ.1 θ = ∑ r, ip (cells (W r)) (I.B x γ.1 θ r)) (by positivity) fun θ hθ => ?_).trans
      (add_le_add (I.sound x _ γ.1 h) le_rfl)
    refine frac_le_of_card _ Fintype.card_pos ?_
    simp only [cells_fold]
    have := halve_sound (γ.2 θ) (slots slot fun r => cells (W r)) (slots slot (I.B x γ.1 θ)) _
      (by rw [ipT_slots slot.injective]; exact hθ)
    rw [Fintype.card_fun, Fintype.card_fin]
    convert this

/-- a true claim stays true under the cross terms -/
lemma Inner.leaf_chk (I : Inner K ρ X Θ Γ) (slot : ρ ↪ Tm φ) (Pall hM g shape) (x : X) (γ : Γ) (W : ρ → K[X])
    (h : ∀ θ, I.v x γ θ = ∑ r, ip (cells (W r)) (I.B x γ θ r)) :
    ∃ S, ∀ θ, (I.leaf slot Pall hM g shape).chk x (γ, S) θ (∑ r, (I.leaf slot Pall hM g shape).om x (γ, S) θ r • W r) :=
  ⟨fun θ => cross (slots slot fun r => cells (W r)) (slots slot (I.B x γ θ)), fun θ => by
    simp only [Inner.leaf, cells_fold]
    rw [h, ← ipT_slots slot.injective, cross_spec]⟩
end Halving

section Gates
variable {F K Cell Bit R P J W A E T ι β : Type} [Field F] [Field K] [Algebra F K] [Fintype K]
  [Fintype Cell] [Fintype Bit] [Fintype R] [Fintype P] [Fintype J] [Fintype W] [Fintype A] [Fintype E] [Fintype T] [Fintype ι]
  [Fintype β] [Nonempty J] {n m φ : ℕ} {ρ : Rel K Cell Bit R P J A E T} {Λ : Layout K R P J W E T ι n}

/-- The pads of the gate protocol other than the mask π*. -/
abbrev PadIx (Bit J ι : Type) (n m : ℕ) := J ⊕ (Fin n × Bool) ⊕ ι ⊕ (Fin m × Bool) ⊕ Bit ⊕ Bool

variable (pos : Cell ⊕ PadIx Bit J ι n m → β × Fin 64)

/-- The main rows are the masks M0 and M1 and the rows β, where pos places the witness and the pads. -/
def at' (c : Bool ⊕ β → Fin 64 → K) (i : Cell ⊕ PadIx Bit J ι n m) : K := c (.inr (pos i).1) (pos i).2
def wit (c : Bool ⊕ β → Fin 64 → K) (x : Cell) : K := at' pos c (.inl x)
/-- The pads, with π* = M0[0] + M1[1]. -/
def pads (c : Bool ⊕ β → Fin 64 → K) : Pads K Bit J ι n m where
  star := c (.inl false) 0 + c (.inl true) 1
  skip j := at' pos c (.inr (.inl j))
  half i := (at' pos c (.inr (.inr (.inl (i, false)))), at' pos c (.inr (.inr (.inl (i, true)))))
  mask i := at' pos c (.inr (.inr (.inr (.inl i))))
  half' i := (at' pos c (.inr (.inr (.inr (.inr (.inl (i, false)))))), at' pos c (.inr (.inr (.inr (.inr (.inl (i, true)))))))
  mu b := at' pos c (.inr (.inr (.inr (.inr (.inr (.inl b))))))
  p3 := at' pos c (.inr (.inr (.inr (.inr (.inr (.inr false))))))
  p5 := at' pos c (.inr (.inr (.inr (.inr (.inr (.inr true))))))

/-- The left side of the gate verifier's question. -/
def gateV (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (M : Prover K Bit R J W A ι n m) (θ : Ch5 K Bit R W A ι n m) : K :=
  θ.1.2 * value4 (ρ := ρ) (Λ := Λ) M θ.1.1 + M.c5 θ.1.1
    - ip (GateProtocolRounds.tr bs (M.s θ.1)) (foldBN θ.1.1.2 (U.g θ.1.1.1 (M.A' θ.1.1.1.1))) + ip (M.s θ.1) θ.2
/-- Its right side, as a function of the cells. Of the messages it reads only A'. -/
def gateL (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (A' : ι → K) (θ : Ch5 K Bit R W A ι n m)
    (c : Bool ⊕ β → Fin 64 → K) : K :=
  θ.1.2 * pads4 (Λ := Λ) (pads pos c) θ.1.1 + (pads pos c).p5 + ip θ.2 (pads pos c).mu
    + ∑ x, (∑ i, θ.2 i * algebraMap F K (bs.repr (θ.1.2 * foldAN θ.1.1.2 (U.om θ.1.1.1 A') x) i)) * wit pos c x

lemma claimN_pad (a : K) (p q : Fin n → K × K) (r : Fin n → K) (v l : K) :
    claimN (padStrat fun i => (a * (p i).1 + (q i).1, a * (p i).2 + (q i).2)) r (a * v + l)
      = a * claimN (padStrat p) r v + claimN (padStrat q) r l := by
  induction n generalizing v l with
  | zero => rfl
  | succ n ih =>
    simp only [padStrat, claimN]
    rw [← ih]; congr 1; ring

lemma Csent_lin (a : K) (h h' p q : J → K) (z : K) :
    (Csent h h' fun j => a * p j + q j).eval z = a * (Csent h h' p).eval z + (Csent h h' q).eval z := by
  unfold Csent
  rw [show Sum.elim (0 : J → K) (fun j => a * p j + q j) = a • Sum.elim (0 : J → K) p + Sum.elim (0 : J → K) q from
    funext fun j => by cases j <;> simp, map_add, map_smul]
  simp

lemma gateL_lin (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (A' θ) (a : K) (c c' : Bool ⊕ β → Fin 64 → K) :
    gateL pos U bs A' θ (a • c + c') = a * gateL pos U bs A' θ c + gateL pos U bs A' θ c' := by
  have i1 : ∀ {α : Type} [Fintype α] (p q z : α → K), ip (fun j => a * p j + q j) z = a * ip p z + ip q z := by
    intro α _ p q z
    simp only [ip, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have i2 : ∀ {α : Type} [Fintype α] (p q z : α → K), ip z (fun j => a * p j + q j) = a * ip z p + ip z q := by
    intro α _ p q z
    simp only [ip, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have k : pads4 (Λ := Λ) (pads pos (a • c + c')) θ.1.1
      = a * pads4 (Λ := Λ) (pads pos c) θ.1.1 + pads4 (Λ := Λ) (pads pos c') θ.1.1 := by
    simp only [pads4]
    rw [← claimN_pad]
    congr 1
    simp only [pads, at', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Csent_lin, i1]
    have := claimN_pad a (pads pos c).half (pads pos c').half θ.1.1.1.1.1.2
      ((pads pos c).star + (Csent Λ.h Λ.h' (pads pos c).skip).eval θ.1.1.1.1.1.1.2)
      ((pads pos c').star + (Csent Λ.h Λ.h' (pads pos c').skip).eval θ.1.1.1.1.1.1.2)
    simp only [pads, at'] at this
    rw [show ∀ x y x' y' u u' : K, a * x + x' + (a * y + y') + (a * u + u') = a * (x + y + u) + (x' + y' + u') from
      fun _ _ _ _ _ _ => by ring, this]
    ring
  unfold gateL
  rw [k]
  simp only [pads, wit, at', Pi.add_apply, Pi.smul_apply, smul_eq_mul, i2, mul_add, sum_add_distrib, mul_sum, mul_left_comm a]
  ring

lemma gateL_ip (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (A' θ) (c : Bool ⊕ β → Fin 64 → K) :
    gateL pos U bs A' θ c = ∑ r, ip (c r) fun j => gateL pos U bs A' θ (Pi.single r (Pi.single j 1)) := by
  have z : gateL pos U bs A' θ 0 = 0 := by simpa using gateL_lin pos U bs A' θ (-1) 0 0
  let L := IsLinearMap.mk' (R := K) (gateL pos U bs A' θ)
    ⟨fun c c' => by simpa using gateL_lin pos U bs A' θ 1 c c', fun a c => by simpa [z] using gateL_lin pos U bs A' θ a c 0⟩
  have e : c = ∑ r, ∑ j, c r j • (Pi.single r (Pi.single j 1) : Bool ⊕ β → Fin 64 → K) := by
    funext r j
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  calc _ = L c := rfl
    _ = L (∑ r, ∑ j, c r j • (Pi.single r (Pi.single j 1) : Bool ⊕ β → Fin 64 → K)) := congrArg L e
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]; rfl

/-- All the challenges of the gate protocol. -/
def Chal (K Bit R W A ι : Type) (n m : ℕ) := Ch5 K Bit R W A ι n m
instance : Fintype (Chal K Bit R W A ι n m) := inferInstanceAs (Fintype (Ch5 K Bit R W A ι n m))
instance : Nonempty (Chal K Bit R W A ι n m) := inferInstanceAs (Nonempty (Ch5 K Bit R W A ι n m))

/-- The gate protocol is an inner protocol, with the sum of the round errors of its Theorem 6. -/
def gates (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (G : Λ.Good ρ bs) :
    Inner K (Bool ⊕ β) Unit (Chal K Bit R W A ι n m) (Prover K Bit R J W A ι n m) where
  Rel _ c := ρ.Valid bs (wit pos c)
  B _ M θ r j := gateL pos U bs (M.A' θ.1.1.1.1) θ (Pi.single r (Pi.single j 1))
  v _ M θ := gateV U bs M θ
  e := (5 + (2 * Fintype.card J - 1) + 2 * n + 1 + 1 + 2 * m + 1 + 1 : ℕ) / (Fintype.card K : ℕ)
  he := by positivity
  sound _ c M h := by
    refine frac_le_of_card _ Fintype.card_pos ?_
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun θ hθ => ?_)) (gate_sound U bs G _ h (pads pos c) M)
    exact mf.2 ⟨mem_univ _, (mf.1 hθ).2.trans (gateL_ip pos U bs _ θ c).symm⟩

variable (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (G : Λ.Good ρ bs) (slot : Bool ⊕ β ↪ Tm φ) (Pall : Finset K)
  (hM : Pall.card = 512) (g : ℕ) (shape : Finset K → Prop)

/-- The wallet proof of Section E. -/
abbrev wallet := (gates pos U bs G).leaf slot Pall hM g shape

/-- The relation does not read the mask rows, and M0, in the first slot, has weight 1 in the folded row. -/
theorem wallet_masks : (∀ f f' : Bool ⊕ β → K[X], (∀ r, f (.inr r) = f' (.inr r)) →
      (wallet pos U bs G slot Pall hM g shape).Rel () f → (wallet pos U bs G slot Pall hM g shape).Rel () f') ∧
    ((slot (.inl false) = fun _ => false) → ∀ γ θ, (wallet pos U bs G slot Pall hM g shape).om () γ θ (.inl false) = 1) :=
  ⟨fun f f' h k => by
      have e : wit pos (fun r => cells (f r)) = wit pos fun r => cells (f' r) := funext fun x => by simp only [wit, at', h]
      show ρ.Valid bs (wit pos fun r => cells (f' r))
      exact e ▸ k,
    fun h _ θ => rowWt_first slot.injective θ.2 h⟩

variable {η : Type} [Fintype η]

/-- **Completeness.** Rows of degree ≤ 115 that hold a valid witness, with any pads and masks, have a rule under which
the honest U and y are accepted, whenever the last challenge has the shape and the ground bits. -/
theorem wallet_complete (f : Bool ⊕ β → K[X]) (μ : η → K[X]) (hf : ∀ r, (f r).natDegree ≤ 115)
    (hμ : ∀ h, (μ h).natDegree ≤ 115) (hv : ρ.Valid bs (wit pos fun r => cells (f r))) :
    ∃ γ, ∀ c1 c2 c3 : (wallet pos U bs G slot Pall hM g shape).Coin η, shape c3.2.2.1 → (c3.2.2.2 = fun _ => false) →
      (wallet pos U bs G slot Pall hM g shape).V () (ColumnLeafIOP.cols f μ, c1)
        (fun _ => .tst (fun h => μ h + ∑ r, c1.1 h r • f r) γ, c2) (fun _ => .opn (∑ r, rowWt slot c2.2.1.2 r • f r), c3) := by
  obtain ⟨S, hS⟩ := (gates pos U bs G).leaf_chk slot Pall hM g shape () (honest U bs _ (pads pos fun r => cells (f r))) f
    fun θ => (gate_complete U bs G _ hv _ θ).trans (gateL_ip pos U bs _ θ _)
  exact ⟨_, fun c1 c2 c3 hs hg => ColumnLeafIOP.V_complete _ () _ f μ hf hμ c1 c2 c3 (hS _) hs hg⟩

variable (hK : Fintype.card K = 2 ^ 128) (hη : Fintype.card η = 4) (hJ : Fintype.card J = 32) (hn : n + m + φ ≤ 19)
include hK hJ hn

/-- 32 copies and at most 19 halvings in all give an inner error of at most 110/2^128. The page has 17, and 106/2^128. -/
theorem wallet_error : (wallet pos U bs G slot Pall hM g shape).e2 = (72 + 2 * (n + m + φ) : ℕ) / 2 ^ 128 ∧
    (wallet pos U bs G slot Pall hM g shape).e2 ≤ 110 / 2 ^ 128 := by
  have e : (wallet pos U bs G slot Pall hM g shape).e2 = (72 + 2 * (n + m + φ) : ℕ) / 2 ^ 128 := by
    simp only [Inner.leaf, gates, hK, hJ]
    push_cast; ring
  refine ⟨e, e ▸ div_le_div_of_nonneg_right ?_ (by positivity)⟩
  exact_mod_cast (by omega : 72 + 2 * (n + m + φ) ≤ 110)

include hη

/-- **Knowledge.** For every interactive prover, the extractor misses a witness on an accepted run with probability
at most 2^-119. -/
theorem wallet_extract (a b e) :
    (wallet pos U bs G slot Pall hM g shape).miss (η := η) () a b e 2056 ≤ 1 / 2 ^ 119 :=
  interactive_params _ () a b e hK hη hM rfl rfl rfl (wallet_error pos U bs G slot Pall hM g shape hK hJ hn).2

/-- **Soundness.** If no rows of degree ≤ 115 that agree with the committed columns at more than 118 points hold a valid
witness, every interactive prover is accepted with probability at most 2^-119. -/
theorem wallet_sound (a b e) (hx : ∀ f : Bool ⊕ β → K[X], (∀ r, (f r).natDegree ≤ 115) →
      (wallet pos U bs G slot Pall hM g shape).Agrees (η := η) a f → ¬ ρ.Valid bs (wit pos fun r => cells (f r))) :
    (wallet pos U bs G slot Pall hM g shape).accept (η := η) () a b e ≤ 1 / 2 ^ 119 :=
  sound_params _ () a b e hK hη hM rfl rfl rfl (wallet_error pos U bs G slot Pall hM g shape hK hJ hn).2 hx
end Gates
end ThreeRoundLeaf
#print axioms ThreeRoundLeaf.wallet_masks
#print axioms ThreeRoundLeaf.wallet_complete
#print axioms ThreeRoundLeaf.wallet_error
#print axioms ThreeRoundLeaf.wallet_extract
#print axioms ThreeRoundLeaf.wallet_sound
