import GyreHelped.Engine.Proof.Key.GenRun
/-! # Batch 1 of key generation draws the key

The tape of batch 1 is the tape of key generation over the arithmetic black box (draws for bits and trits, masks of the
squares) with the coin's sixteen sharings beside it. The exchange of hidden values of that circuit, kept to the tapes that are
not void and with the coin's sharings left in place, keeps every opening of batch 1 and gives the drawn key and seed. -/
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common
open Gyre.Circuit (nth nth_lt nth_val nth_fun KeyTape KeyDraw KeyFits kA kT kL keyPrepare keyPrepare_on keyOn_run keyOn_void
  IsBit bitVal tritVal bitAt number small exists_number number_eq number_bits cast_inj word_lt byte_eq isBit_bitVal Material)

/-- A bijection that keeps a property, made the identity where the property fails. -/
theorem exists_restrict {X : Type} (e : X ≃ X) (p : X → Prop) (h : ∀ x, p (e x) ↔ p x) :
    ∃ e' : X ≃ X, ∀ x, e' x = if p x then e x else x := by
  refine ⟨⟨fun x => if p x then e x else x, fun x => if p x then e.symm x else x, fun x => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · by_cases hx : p x
    · simp only [hx, if_true, (h x).2 hx, Equiv.symm_apply_apply]
    · simp only [hx, if_false]
  · by_cases hx : p x
    · have : p (e.symm x) := (h _).1 (by rwa [Equiv.apply_symm_apply])
      simp only [hx, if_true, this, Equiv.apply_symm_apply]
    · simp only [hx, if_false]

/-- The draws and masks of a tape, without the coin's sharings. -/
def inner (τ : Tape) : KeyTape Fq := fun i => if i.val < 5904 then nth τ i else nth τ (i + 16)
/-- The coin's sharings of a tape. -/
def coinsOf (τ : Tape) : Fin 16 → Fq := fun i => nth τ (5904 + i)
/-- The tape with the given draws, masks and coin's sharings. -/
def joinAt (κ : KeyTape Fq) (c : Fin 16 → Fq) (i : ℕ) : Fq :=
  if i < 5904 then nth κ i else if i < 5920 then nth c (i - 5904) else nth κ (i - 16)
def join (κ : KeyTape Fq) (c : Fin 16 → Fq) : Tape := fun i => joinAt κ c i

theorem nth_join (κ : KeyTape Fq) (c : Fin 16 → Fq) {i : ℕ} (h : i < 11560) : nth (join κ c) i = joinAt κ c i :=
  nth_fun (n := tapeLen) (joinAt κ c) h
theorem nth_inner (τ : Tape) {i : ℕ} (h : i < 11544) :
    nth (inner τ) i = if i < 5904 then nth τ i else nth τ (i + 16) :=
  nth_fun (n := 11544) (fun i => if i < 5904 then nth τ i else nth τ (i + 16)) h
theorem nth_coinsOf (τ : Tape) {i : ℕ} (h : i < 16) : nth (coinsOf τ) i = nth τ (5904 + i) :=
  nth_fun (n := 16) (fun i => nth τ (5904 + i)) h
theorem inner_join (κ : KeyTape Fq) (c : Fin 16 → Fq) : inner (join κ c) = κ := by
  funext i
  have := i.2
  rw [← nth_val κ i, inner]
  split_ifs with h
  · rw [nth_join _ _ (by omega), joinAt, if_pos h]
  · rw [nth_join _ _ (by omega), joinAt, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
theorem coinsOf_join (κ : KeyTape Fq) (c : Fin 16 → Fq) : coinsOf (join κ c) = c := by
  funext i
  have := i.2
  rw [← nth_val c i, coinsOf, nth_join _ _ (by omega), joinAt, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem join_inner (τ : Tape) : join (inner τ) (coinsOf τ) = τ := by
  funext i
  have : i.val < 11560 := i.2
  rw [← nth_val τ i, join, joinAt]
  split_ifs with h h'
  · rw [nth_inner _ (by omega), if_pos h]
  · rw [nth_coinsOf _ (by omega), Nat.add_sub_cancel' (by omega)]
  · rw [nth_inner _ (by omega), if_neg (by omega), Nat.sub_add_cancel (by omega)]

theorem clear_bit (τ : Tape) (i : ℕ) (hi : i < 264) : clear τ (bitPlace i) = one (kA (inner τ) i) := by
  rw [kA, nth_inner _ (by omega), if_pos (by omega)]; rfl
theorem clear_trit (τ : Tape) (i : ℕ) (hi : i < 5640) : clear τ (tritPlace i) = one (kT (inner τ) i) := by
  rw [kT, nth_inner _ (by omega), if_pos (by omega)]; rfl
theorem clear_mask (τ : Tape) (i : ℕ) (hi : i < 5640) : clear τ (maskPlace i) = one (kL (inner τ) i) := by
  rw [kL, nth_inner _ (by omega), if_neg (by omega), show 5904 + i + 16 = 5920 + i by omega]; rfl

/-- A bijection on the inner tapes and draws, moved onto batch 1's tapes with the coin's sharings left in place. -/
def lift (e : KeyTape Fq × KeyDraw ≃ KeyTape Fq × KeyDraw) : Tape × KeyDraw ≃ Tape × KeyDraw where
  toFun x := (join (e (inner x.1, x.2)).1 (coinsOf x.1), (e (inner x.1, x.2)).2)
  invFun x := (join (e.symm (inner x.1, x.2)).1 (coinsOf x.1), (e.symm (inner x.1, x.2)).2)
  left_inv x := by simp only [inner_join, coinsOf_join, Prod.mk.eta, Equiv.symm_apply_apply, join_inner]
  right_inv x := by simp only [inner_join, coinsOf_join, Prod.mk.eta, Equiv.apply_symm_apply, join_inner]

/-- Bits whose words of sixteen write a seed write each of its bytes. -/
theorem byte_of_words {β : ℕ → Fq} {k : KeyDraw} (hβ : ∀ i < 256, IsBit (β i))
    (hw : ∀ j < 16, number β (16 * j) 16 = (k.word j : Fq)) (b : Fin 32) :
    number β (8 * b) 8 = ((k.2.2 b).val : Fq) := by
  have hb := b.2
  obtain ⟨V, hV, e⟩ := exists_number (β := fun i => β (16 * (b / 2) + i)) (len := 16) fun i hi => hβ _ (by omega)
  have := word_lt k (b / 2)
  have hVw : V = k.word (b / 2) := cast_inj (by unfold q; omega) (by unfold q; omega)
    ((number_eq hV e).symm.trans (hw _ (by omega)))
  rw [← byte_eq, ← hVw, number_bits (V := V) (s := 8 * (b % 2 : ℕ)) fun j hj => by
    rw [← e _ (by omega), show 8 * (b : ℕ) + j = 16 * (b / 2) + (8 * (b % 2) + j) by omega], pow_mul]
  rfl

theorem out_ext {S : Type} {o o' : Out1 S} (h₁ : o.s1 = o'.s1) (h₂ : o.s2 = o'.s2) (h₃ : o.rho = o'.rho)
    (h₄ : o.coins = o'.coins) : o = o' := by
  cases o; cases o'; cases h₁; cases h₂; cases h₃; cases h₄; rfl

theorem outOf_drawn {β θ β' θ' : ℕ → Fq} {c c' : Fin 16 → Fin 1 → Fq} {k : KeyDraw}
    (h₁ : ∀ i : Fin (5 * 256), small θ i = modq k.key.1 i) (h₂ : ∀ i : Fin (6 * 256), small θ (1280 + i) = modq k.key.2 i)
    (h₃ : ∀ b : Fin 32, number β (8 * b) 8 = ((k.2.2 b).val : Fq)) (h₄ : c = c') :
    outOf β θ c = Out1.drawn k (outOf β' θ' c') := by
  refine out_ext (funext fun i => ?_) (funext fun i => ?_) (funext fun b => ?_) h₄
  · show one (small θ i) = one (modq k.key.1 i)
    rw [h₁]
  · show one (small θ (1280 + i)) = one (modq k.key.2 i)
    rw [h₂]
  · show one (number β (8 * b) 8) = one ((k.2.2 b).val : Fq)
    rw [h₃]

/-- The inner tape is not void. -/
def Good (κ : KeyTape Fq) : Prop := ∃ x : (ℕ → ℕ) × (ℕ → ℕ), KeyFits (kA κ) (kT κ) x.1 x.2
theorem good_iff (κ : KeyTape Fq) : Good κ ↔ (keyPrepare κ).run.2 ≠ none := by
  rw [keyPrepare_on]
  refine ⟨fun ⟨x, hx⟩ => ?_, fun h => by_contra fun g => h (keyOn_void g)⟩
  rw [keyOn_run hx]
  exact Option.some_ne_none _

attribute [local irreducible] keyPrepare circuit Gyre.Circuit.keyOn Gyre.Circuit.keyOpen kA kT kL join inner coinsOf

/-- **Batch 1 draws the key.** -/
theorem generates : Generates := by
  refine ⟨?_, fun k => funext fun b => Fin.ext ?_, Gyre.Circuit.matAct_eq⟩
  swap
  · have := (k.2.2 b).2
    show (((k.2.2 b).val : ℕ) : Fq).val % 256 = _
    rw [ZMod.val_cast_of_lt (by unfold q; omega), Nat.mod_eq_of_lt this]
  obtain ⟨Ψ₀, h₀⟩ := Gyre.Circuit.generates.1
  have hgood (x : KeyTape Fq × KeyDraw) : Good (Ψ₀ x).1 ↔ Good x.1 := by
    obtain ⟨κ, k⟩ := x
    rw [good_iff, good_iff, h₀]
    cases (keyPrepare κ).run.2 <;> simp
  obtain ⟨Ψ₁, h₁⟩ := exists_restrict Ψ₀ (fun x => Good x.1) hgood
  refine ⟨lift Ψ₁, fun τ k => ?_⟩
  have hτ : (lift Ψ₁ (τ, k)).1 = join (Ψ₁ (inner τ, k)).1 (coinsOf τ) := rfl
  have hcoin (i : ℕ) (hi : i < 16) : nth (join (Ψ₁ (inner τ, k)).1 (coinsOf τ)) (coinPlace i) = nth τ (coinPlace i) := by
    rw [coinPlace, ← nth_coinsOf _ hi, coinsOf_join, nth_coinsOf _ hi]
  rw [hτ]
  refine ⟨?_, ?_, hcoin⟩ <;> rw [h₁] at hcoin ⊢ <;> by_cases g : Good (inner τ)
  · obtain ⟨x, hx⟩ := g
    obtain ⟨y, hy⟩ := (hgood (inner τ, k)).2 ⟨x, hx⟩
    have e := h₀ (inner τ) k
    rw [keyPrepare_on, keyPrepare_on, keyOn_run hy, keyOn_run hx] at e
    rw [if_pos ⟨x, hx⟩, (circuit_run (clear_bit _) (clear_trit _) (clear_mask _)).1,
      (circuit_run (clear_bit τ) (clear_trit τ) (clear_mask τ)).1, inner_join]
    exact congrArg _ (congrArg Prod.fst e)
  · rw [if_neg g, join_inner]
  · obtain ⟨x, hx⟩ := g
    obtain ⟨y, hy⟩ := (hgood (inner τ, k)).2 ⟨x, hx⟩
    have e := h₀ (inner τ) k
    rw [keyPrepare_on, keyPrepare_on, keyOn_run hy, keyOn_run hx] at e
    have em := Option.some.inj (congrArg Prod.snd e)
    rw [if_pos ⟨x, hx⟩] at hcoin ⊢
    rw [circuit_live (clear_bit _) (clear_trit _) (clear_mask _) (by rw [inner_join]; exact hy),
      circuit_live (clear_bit τ) (clear_trit τ) (clear_mask τ) hx, inner_join]
    have e1 := congrArg Material.s1 em
    have e2 := congrArg Material.s2 em
    have e3 := congrArg Material.rho em
    have hρ (b : Fin 32) := byte_of_words (k := k) (β := fun i => bitVal (kA (Ψ₀ (inner τ, k)).1 (y.1 i)))
      (fun i hi => isBit_bitVal (hy.a_ne hi)) (fun j hj => congrFun e3 ⟨j, hj⟩) b
    rw [Option.map_some]
    refine congrArg some (outOf_drawn (fun c => congrFun e1 c) (fun c => congrFun e2 c) hρ (funext fun i => ?_))
    exact congrArg one (hcoin i i.2)
  · rw [if_neg g, join_inner, circuit_void (clear_bit τ) (clear_trit τ) (clear_mask τ) g]; rfl
end GyreHelped.Engine.Key
