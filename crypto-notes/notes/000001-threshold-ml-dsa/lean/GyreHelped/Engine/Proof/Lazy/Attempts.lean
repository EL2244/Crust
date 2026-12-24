import GyreHelped.Engine.Proof.Lazy.Cost
import GyreHelped.Engine.Statement.Solvers
/-! # The bits that an attempt draws in the layers above the simulator -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
variable {Q α β : Type} {R : Q → Type} {w : Q → ℕ}

/-- The distribution takes at most `2^b` values. -/
def Bits (μ : PMF α) (b : ℕ) : Prop := μ.support.encard ≤ 2 ^ b
theorem Bits.mono {μ : PMF α} {a b : ℕ} (h : Bits μ a) (e : a ≤ b) : Bits μ b :=
  h.trans (pow_le_pow_right₀ one_le_two e)
theorem Bits.pure (a : α) : Bits (PMF.pure a) 0 := by simp [Bits]
theorem Bits.map {μ : PMF α} {b : ℕ} (h : Bits μ b) (f : α → β) : Bits (μ.map f) b := by
  unfold Bits
  rw [PMF.support_map]
  exact (Set.encard_image_le _ _).trans h
theorem Bits.bind {μ : PMF α} {f : α → PMF β} {a b : ℕ} (h : Bits μ a) (hf : ∀ x, Bits (f x) b) : Bits (μ.bind f) (a + b) := by
  have key (s : Set α) (hs : s.Finite) : (⋃ x ∈ s, (f x).support).encard ≤ s.encard * 2 ^ b := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simp
    | insert hx _ ih =>
      rw [Set.biUnion_insert, Set.encard_insert_of_notMem hx, add_mul, one_mul, add_comm]
      exact (Set.encard_union_le _ _).trans (by rw [add_comm]; exact add_le_add (hf _) ih |>.trans_eq' (add_comm _ _))
  unfold Bits
  rw [PMF.support_bind, pow_add]
  exact (key _ (Set.finite_of_encard_le_coe (k := 2 ^ a) (by exact_mod_cast h))).trans (mul_le_mul_left h _)
theorem bits_unif (β : Type) [Fintype β] [Nonempty β] {k : ℕ} (h : Nat.card β ≤ q ^ k) : Bits (unif β) (23 * k) := encard_le _ h
theorem bits_vec (n : ℕ) : Bits (unif (Vec n Fq)) (23 * (n * 256)) :=
  bits_unif _ (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin])
theorem bits_digits : Bits (unif (Vec 6 (ZMod 16))) (23 * 1536) :=
  bits_unif _ (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; exact Nat.pow_le_pow_left (by norm_num [q]) _)
theorem bits_box (n : ℕ) (lo : ℤ) {k : ℕ} (h : k < q) : Bits (boxInt n lo k) (23 * (n * 256)) :=
  (bits_unif _ (by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]; exact Nat.pow_le_pow_left h _)).map _
theorem bits_pair {μ : PMF (Vec 5 ℤ)} {ν : PMF (Vec 6 ℤ)} (h : Bits μ (23 * (5 * 256))) (h' : Bits ν (23 * (6 * 256)))
    (f : Vec 5 ℤ → Vec 6 ℤ → Pair) : Bits (μ.bind fun a => ν.bind fun b => PMF.pure (f a b)) (23 * 2816) :=
  Bits.mono (a := 23 * (5 * 256) + (23 * (6 * 256) + 0)) (h.bind fun _ => h'.bind fun _ => .pure _) (by omega)
theorem bits_key : Bits Stock.key (23 * 2816) := bits_pair (bits_box _ _ (by norm_num [q])) (bits_box _ _ (by norm_num [q])) _
theorem bits_masks : Bits maskKey (23 * 2816) := bits_pair (bits_box _ _ (by norm_num [q])) (bits_box _ _ (by norm_num [q])) _
theorem bits_widening : Bits widening (23 * 2816) := bits_pair (bits_box _ _ (by norm_num [q])) (bits_box _ _ (by norm_num [q])) _
theorem bits_view : Bits (unif Gyre.Online.View) (23 * 4352) := bits_unif _ (by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  calc _ ≤ q ^ (6 * 256) * (q ^ (5 * 256) * q ^ (6 * 256)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num [q]) _)
    _ = _ := by rw [← pow_add, ← pow_add])
theorem bits_late : Bits (unif (Vec 5 Fq × Vec 6 Fq)) (23 * 2816) := bits_unif _ (by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_add, le_refl])
theorem bits_law {c : Prog Empty (fun _ => Unit) α} {n : ℕ} {w} (h : Cost w c n) : Bits (law c) n := by
  have key {n} (h : Cost w c n) : Bits (lawWith Env.closed.answer c ()) n := by
    clear * - h
    induction c generalizing n with
    | ret a => exact (Bits.pure _).mono (Nat.zero_le _)
    | draw μ k ih => obtain ⟨b, hb, hs, h⟩ := h; exact (Bits.bind hs fun x => ih x (h x)).mono (by omega)
    | ask x => exact x.elim
  exact ((Bits.pure ()).bind fun _ => (key h).map _).mono (by omega)
theorem Cost.draw {μ : PMF α} {b m : ℕ} (h : Bits μ b) {f : α → Prog Q R β} (hf : ∀ a, Cost w (f a) m) :
    Cost w (Common.sample μ >>= f) (b + m) := (Cost.sample h).bind hf
theorem Cost.firstSome {c : Prog Q R (Option α)} {a : ℕ} (h : Cost w c a) (n : ℕ) : Cost w (firstSome c n) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Cost.mono (n := a + n * a) (h.bind fun o => ?_) (by nlinarith)
    cases o
    exacts [ih, .pure _ _]

variable (H : Bytes → Out)
theorem cost_view (A s b d mu) : Cost w (view (fun x => (pure (H x) : Prog Q R Out)) A s b d mu) (23 * 2816) :=
  Cost.mono (n := 23 * (5 * 256) + (23 * 1536 + 0)) (.draw (bits_vec 5) fun _ => .draw bits_digits fun _ => .pure _ _) (by norm_num)
theorem cost_attempt (A s d mu) : Cost w (attempt (fun x => (pure (H x) : Prog Q R Out)) A s d mu) (23 * 5632) :=
  Cost.mono (n := 23 * 2816 + (23 * 2816 + 0)) (.draw bits_masks fun _ => (cost_view H ..).bind fun _ => .pure _ _) (by norm_num)
theorem cost_fit (A t d σ) : Cost w (fit (fun x => (pure (H x) : Prog Q R Out)) A t d σ) (23 * 5632) :=
  Cost.mono (n := 23 * 2816 + (23 * (5 * 256) + (23 * 1536 + 0))) (.draw bits_masks fun _ =>
    .draw (bits_box 5 0 (k := 7) (by norm_num [q])) fun _ => .draw bits_digits fun _ => .pure _ _) (by norm_num)
theorem cost_failing (k g t mu n) : Cost w (prep.failing (Q := Q) (R := R) H k g t mu n) (n * (23 * 4352 + 0)) :=
  (Cost.firstSome (.draw bits_view fun _ => .pure _ _) n).map _
theorem cost_failures (t mu n) : Cost w (Gyre.Online.failures (fun x => (pure (H x) : Prog Q R Out)) t mu n) (n * (23 * 2816)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Cost.mono (n := 23 * (5 * 256) + (23 * (6 * 256) + 0) + n * (23 * 2816)) (Cost.bind (.draw
      (bits_box 5 _ (k := 1048575) (by norm_num [q])) fun _ => .draw (bits_vec 6) fun _ => .pure _ _) fun _ => ?_) (by omega)
    dsimp only
    split_ifs
    exacts [.pure _ _, ih.map _]
theorem cost_asks (L t mu) :
    Cost w (Gyre.Online.asks (fun x => (pure (H x) : Prog Q R Out)) L t mu) (208 * L * (L * (23 * 2816 + 1)) + 1) := by
  have hf : Bits (unif (Fin (L - 1 + 1))) (L - 1) := by
    unfold Bits
    rw [PMF.support_uniformOfFintype, Set.top_eq_univ, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    exact_mod_cast Nat.lt_two_pow_self
  have hc (x) : Bits (Ladder.coin x) 1 := by
    refine (Set.encard_le_encard (Set.subset_univ _)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_prop]
    rfl
  refine Cost.bind (m := 1 + 0) (.firstSome (Cost.mono (n := L - 1 + (L - 1) * (23 * 2816)) (.draw hf fun i =>
    (cost_failures H t mu i).mono (Nat.mul_le_mul_right _ (by omega))) ?_) _) fun _ => .draw (hc _) fun _ => .pure _ _
  omega
theorem cost_sign (L a s msg) : Cost w (Stock.sign (fun x => (pure (H x) : Prog Q R Out)) 55 L a s msg) (L * (23 * (5 * 256) + 0)) :=
  Cost.firstSome (.draw (bits_box 5 _ (k := 1048575) (by norm_num [q])) fun _ => .pure _ _) L
/-- The bits of one attempt in the wrapped layer, at most. -/
def perAttempt (L : ℕ) : ℕ := 208 * L * (L * (23 * 2816 + 1)) + 1 + 23 * (1280 * L + 5632 + 128 * 4352)
theorem cost_simulated {L A t k g a mu} {signer : Prog Q R (Option Sig)} (h : Cost w signer (L * (23 * (5 * 256) + 0))) :
    Cost w (prep.simulated H L A t k g a signer mu) (perAttempt L) := by
  have rest (σ : Option Sig) : Cost w (do
      let shown ← σ.elim (pure none) fun σ => sample (prep.fit H A t k g a σ)
      pure (← shown.elim ((·, none) <$> prep.failing H k g t mu 128) pure, σ) : Prog Q R _) (23 * 5632 + (128 * (23 * 4352 + 0) + 0)) := by
    refine Cost.bind ?_ fun shown => Cost.bind ?_ fun _ => .pure _ _
    · cases σ
      exacts [.pure _ _, .sample (bits_law (w := fun _ => 0) (cost_fit H ..))]
    · cases shown
      exacts [(cost_failing H ..).map _, .pure _ _]
  refine Cost.mono (n := _ + (L * (23 * (5 * 256) + 0) + (23 * 5632 + (128 * (23 * 4352 + 0) + 0)))) ((cost_asks H L t mu).bind fun b => ?_) (by unfold perAttempt; omega)
  dsimp only
  split_ifs
  exacts [h.bind rest, (Cost.pure _ _).bind rest]
theorem cost_probe (L A s k g a mu b) : Cost w (prep.probe (Q := Q) (R := R) H A s k g a mu b) (perAttempt L) := by
  refine Cost.mono (n := 23 * 2816 + (127 * (23 * 4352 + 0) + 0)) (.draw ((bits_law (w := fun _ => 0) (cost_view H ..)).map _)
    fun v => ?_) (by unfold perAttempt; omega)
  dsimp only
  split_ifs
  exacts [(cost_failing H ..).bind fun _ => .pure _ _, .pure _ _]
end GyreHelped.Engine.Lazy
