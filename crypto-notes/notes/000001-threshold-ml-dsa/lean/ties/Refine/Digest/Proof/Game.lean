import Refine.Digest.Statement.Games
import Digest.Proof.Hiding
import Digest.Proof.Plant
import Refine.Digest.Proof.Trapdoor
import Refine.Digest.Proof.Matrix

/-! # The coins of the code are the coins of the model

Uniform bytes give the model's coins one for one, and the calls return the values that the model computes from them. -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

/-- The trapdoor that from_coins reads from its coins. -/
def trapdoorOf (c : Array U8 2048#usize) : Trapdoor := .of fun r t => small (coins 1 c.val (16 * r.val + t.val))
/-- The error that encrypt reads from its coins. -/
def errorOf (c : Array U8 1536#usize) : Matrix (Fin 2) (Fin 2) RZ := .of fun r a => small (coins 6 c.val (2 * r.val + a.val))

/-- The trapdoor and the table that from_coins and encrypt compute from uniform coins, as the claims Trapdoors say. -/
noncomputable def codeWorld (A : Type) [Fintype A] [DecidableEq A] : PMF (Trapdoor × (A → KeyMatrix)) :=
  (PMF.uniformOfFintype ((Fin 2048 → Fin 256) × (A → Matrix (Fin 16) (Fin 2) RP × (Fin 1536 → Fin 256)))).map
    fun z => (trapdoorOf (bytesOf z.1), fun α =>
      .fromRows (z.2 α).1 (red (trapdoorOf (bytesOf z.1)) * (z.2 α).1 + red (errorOf (bytesOf (z.2 α).2))))

/-- The coins of m polynomials read every bit of 64 η m bytes. -/
theorem coins_injective {N : Usize} (η m : ℕ) (hη : 0 < η) (hN : N.val = 64 * η * m) {b b' : Fin N.val → Fin 256}
    (h : ∀ n < m, coins η (bytesOf b).val n = coins η (bytesOf b').val n) : b = b' := by
  refine bytes_ext fun j hj => ?_
  have hq : j / 2 / η < 256 * m := by
    rw [Nat.div_lt_iff_lt_mul hη]
    have : 256 * m * η = 4 * (64 * η * m) := by ring
    omega
  have := congrFun (congrFun (h (j / 2 / η / 256) (by omega)) ⟨j / 2 / η % 256, Nat.mod_lt _ (by decide)⟩)
    ⟨j / 2 % η, Nat.mod_lt _ hη⟩
  simp only [coins, Nat.div_add_mod, Prod.mk.injEq] at this
  rcases Nat.mod_two_eq_zero_or_one j with e | e
  · rw [show j = 2 * (j / 2) by omega]; exact this.1
  · rw [show j = 2 * (j / 2) + 1 by omega]; exact this.2

theorem card_coins (η r s : ℕ) : Nat.card (Fin r → Fin s → Coins η) = 2 ^ (2 * η * 256 * s * r) := by
  simp only [Nat.card_fun, Nat.card_fin, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, pow_mul]
  rfl

/-- The bytes of from_coins, as the coins of the model's trapdoor. -/
noncomputable def keyCoins : (Fin 2048 → Fin 256) ≃ (Fin 2 → Fin 16 → Coins 1) :=
  .ofBijective (fun b r t => coins 1 (bytesOf (N := 2048#usize) b).val (16 * r.val + t.val)) <|
    (Nat.bijective_iff_injective_and_card _).2 ⟨fun b b' h => coins_injective (N := 2048#usize) 1 32 one_pos rfl fun n hn => by
      have := congrFun (congrFun h ⟨n / 16, by omega⟩) ⟨n % 16, by omega⟩
      simpa only [Nat.div_add_mod] using this, by rw [card_bytes, card_coins]⟩

/-- The bytes of encrypt, as the coins of the model's errors, column by column. -/
noncomputable def errorCoins : (Fin 1536 → Fin 256) ≃ (Fin 2 → Fin 2 → Coins 6) :=
  .ofBijective (fun b c r => coins 6 (bytesOf (N := 1536#usize) b).val (2 * r.val + c.val)) <|
    (Nat.bijective_iff_injective_and_card _).2 ⟨fun b b' h => coins_injective (N := 1536#usize) 6 4 (by decide) rfl fun n hn => by
      have := congrFun (congrFun h ⟨n % 2, by omega⟩) ⟨n / 2, by omega⟩
      simpa only [Nat.div_add_mod] using this, by rw [card_bytes, card_coins]⟩

private instance (η : ℕ) : Nonempty (Coins η) := inferInstance

/-- The coins of from_coins and encrypt, read as bytes, give the coins of the model one for one. -/
theorem codeWorld_eq (A : Type) [Fintype A] [DecidableEq A] : codeWorld A = world A := by
  let one : Matrix (Fin 16) (Fin 2) RP × (Fin 1536 → Fin 256) ≃ (Fin 2 → (Fin 16 → RP) × (Fin 2 → Coins 6)) :=
    { toFun z c := (fun t => z.1 t c, errorCoins z.2 c)
      invFun z := (.of fun t c => (z c).1 t, errorCoins.symm fun c => (z c).2)
      left_inv z := Prod.ext rfl (errorCoins.symm_apply_apply _)
      right_inv z := funext fun c => Prod.ext rfl (congrFun (errorCoins.apply_symm_apply fun c => (z c).2) c) }
  unfold codeWorld world PMF.map
  rw [← bind_uniform_equiv (keyCoins.prodCongr (.piCongrRight fun _ : A => one))]
  rfl

theorem okOr_ok {α : Type} (x d : α) : okOr (Result.ok x) d = x := by
  have h : ∃ y, (Result.ok x : Result α) = .ok y := ⟨x, rfl⟩
  have e : ∀ y, (Result.ok x : Result α) = .ok y → y = x := fun y hy => by simpa using hy.symm
  unfold okOr
  rw [dif_pos h]
  exact e _ h.choose_spec

/-- A call that meets its claim gives, through okOr, a value that meets it. -/
theorem okOr_spec {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ x => p x ⦄) (d : α) : p (okOr r d) := by
  obtain ⟨x, rfl, hx⟩ := spec_imp_exists h
  rwa [okOr_ok]

theorem make_get {α : Type} [Inhabited α] {n : ℕ} (N : Usize) (f : Fin n → α) (h : (List.ofFn f).length = N.val)
    (i : ℕ) (hi : i < n) : (Array.make N (List.ofFn f) h).val[i]! = f ⟨i, hi⟩ := by
  have e : (Array.make N (List.ofFn f) h).val = List.ofFn f := by simp
  rw [e, getElem!_pos _ _ (by simpa using hi), List.getElem_ofFn]

theorem keyOf_holds (c : Fin 2048 → Fin 256) : HoldsTrapdoor (keyOf c) (trapdoorOf (bytesOf c)) :=
  okOr_spec (p := fun k => HoldsTrapdoor k _) (from_coins_spec (bytesOf c)) _

theorem bytesOf_byte {N : Usize} (y : Array U8 N) : bytesOf (fun i : Fin N.val => Rust.byte y.val[i.val]!) = y := by
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp [bytesOf]) fun i h h' => ?_)
  have hi : i < N.val := by simpa using h'
  rw [← getElem!_pos _ i h, ← getElem!_pos _ i h']
  exact UScalar.eq_of_val_eq (bytesOf_get _ i hi)

/-- The matrix that encrypt makes from G. -/
noncomputable def encrypted (K : Trapdoor) (e : Fin 1536 → Fin 256) (marked : Bool) (G : KeyMatrix) : KeyMatrix :=
  .fromRows G.toRows₁ (red K * G.toRows₁ + red (errorOf (bytesOf e)) + mark marked)

theorem plant_none {x : Stream} (h : matrixOf x = none) (G : KeyMatrix) : plant x G = x := by
  by_cases short : (kept x).length < 9216
  · rw [plant, if_pos short]
  · rw [matrixOf, if_neg short] at h; cases h

/-- The programmed stream is the model's plant of the matrix that encrypt makes. -/
theorem programmed_draws {k : trapdoor.Trapdoor} {K : Trapdoor} (hk : HoldsTrapdoor k K) (marked : Bool) (z : AddressCoins) :
    streamDraws (programmed k marked z) =
      plant (streamDraws z.1) (encrypted K z.2 marked ((matrixOf (streamDraws z.1)).getD 0)) := by
  refine (congrArg draws (bytesOf_byte (N := 57936#usize) _)).trans (okOr_spec (p := fun y => draws y =
    plant (draws (bytesOf z.1)) (encrypted K z.2 marked ((matrixOf (draws (bytesOf z.1))).getD 0))) ?_ _)
  refine spec_bind (matrix_of_spec (bytesOf z.1)) ?_
  rintro _ (⟨rfl, h⟩ | ⟨m, G, rfl, h, hm⟩)
  · exact (spec_ok _).2 (plant_none h _).symm
  · rw [h]
    exact spec_bind (encrypt_spec k K m G (bytesOf z.2) marked hk hm) fun m' hm' => plant_spec _ m' _ hm'

end Refine.Digest
