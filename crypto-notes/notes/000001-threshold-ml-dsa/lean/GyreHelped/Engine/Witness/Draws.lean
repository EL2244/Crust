import GyreHelped.Engine.Proof.Lazy.Solvers
import GyreHelped.Engine.Witness.Lazy
/-! # The count of draws is attained

An adversary with two moves and no draw of its own makes the simulator on cells draw a run's cell (`draws_cell`). The forger of
the stock signer meets the terms for the `N` shares and for a call of `G` (`start_attained`, `call_attained`), and on the whole table it draws
22 bits a place (`whole_solver`). The table has a place for each list of `M` numbers of processes, so these bits pass `2^213` at `2^20`
processes from seven helpers on, and `2^263` at `2^64` processes from three helpers on (`whole_size`). -/
noncomputable section
namespace GyreHelped.Engine.Witness.Lazy
open Classical Finset Function Common GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

/-- **A run's cell is drawn.** An honest holder of setting B starts its key generation and deals. The adversary draws nothing and
starts one key generation, and the simulator draws at least 22 bits for each place of streams in a run's cell. -/
theorem draws_cell (hA : p.settingA = false) (hn : 0 < p.procs) {i : Fin p.N} (hi : i ∉ p.Cs) (r b m₀ m₁ σ g n pk) :
    let 𝒜 : Adversary p L := probe i r b m₀ m₁ σ
    Draws 𝒜 0 ∧ 𝒜.Calls acts 2 ∧ 𝒜.Calls (fun mv => mv matches .keygen ..) 1 ∧
      ∀ m, Draws (Lazy.toBare H expandA sl g n 𝒜 pk) m → 22 * Fintype.card (Spot p) ≤ m := by
  refine ⟨fun _ _ => trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun m h => ?_⟩
  have hc : ¬ Role.Bad (.inr i : Role p) ∧ (p.settingA = true → (Sum.inr i : Role p).isLeft = true) ∧
      ((State.empty : State p L).keyProc (.inr i) r).isNone = true ∧ (State.empty : State p L).keys.length < p.procs :=
    ⟨hi, by simp [hA], rfl, hn⟩
  let s₁ : State p L := { State.empty with keys := [Proc.start (.inr i) r 0 (fun _ => 0, 0)] }
  have e1 : Lazy.answer H expandA sl g n pk (.keygen (.inr i) r) ⟨State.empty, false, 0, fun _ => none⟩ =
      pure (some 0, ⟨s₁, false, 0, fun _ => none⟩) := by
    have eb : batchOf (State.empty : State p L) (.keygen (.inr i) r) = none := rfl
    have er : runOf (State.empty : State p L) (.keygen (.inr i) r) = none := rfl
    simp only [Lazy.answer, eb, er, Option.elim_none, pure_bind, simAnswer, simHost, answerWith, if_pos hc, serve_pure, map_pure]
    rfl
  have er : runOf s₁ (.deal (.inr 0) 0) = some r := by simp [runOf, runNamed, stepped, s₁, Proc.start]
  have eb : batchOf s₁ (.deal (.inr 0) 0) = none := rfl
  simp only [Lazy.toBare, code, probe, serve_seq, serve_call, e1, pure_bind] at h
  simp only [Lazy.answer, eb, er, Option.elim_none, Option.elim_some, pure_bind] at h
  obtain ⟨k, hk, hs, -⟩ : ∃ k ≤ m, (unif (Keys p L)).support.encard ≤ 2 ^ k ∧ _ := h
  rw [PMF.support_uniformOfFintype, Set.top_eq_univ, Set.encard_univ, ENat.card_eq_coe_natCard] at hs
  have h1 : Nat.card (Keys p L) ≤ 2 ^ k := by exact_mod_cast hs
  have h2 : Nat.card (Spot p → Fq) ≤ Nat.card (Keys p L) :=
    Nat.card_le_card_of_injective (fun f => ((f, 0, 0) : Keys p L)) fun _ _ e => congrArg Prod.fst e
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at h2
  have h3 : 2 ^ (22 * Fintype.card (Spot p)) ≤ q ^ Fintype.card (Spot p) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num [q]) _
  exact ((Nat.pow_le_pow_iff_right one_lt_two).1 (h3.trans (h2.trans h1))).trans hk
theorem bits_lower {β : Type} [Fintype β] [Nonempty β] {k b : ℕ} (hk : q ^ k ≤ Nat.card β) (hs : (unif β).support.encard ≤ 2 ^ b) : 22 * k ≤ b := by
  rw [PMF.support_uniformOfFintype, Set.top_eq_univ, Set.encard_univ, ENat.card_eq_coe_natCard] at hs
  have h1 : Nat.card β ≤ 2 ^ b := by exact_mod_cast hs
  have h3 : 2 ^ (22 * k) ≤ q ^ k := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num [q]) _
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (h3.trans (hk.trans h1))
/-- **Control.** The forger of the stock signer on the whole table draws at least 22 bits for each place. -/
theorem whole_solver (𝒜 : Adversary p L) (g n P m : ℕ) (pk)
    (h : Draws (prep.toStock H expandA P (Online.toWrapped H expandA (Layer.toOnline H expandA p.T
      (Bare.toLayer H expandA L p.Cs (Engine.toBare H expandA sl g n 𝒜)))) pk) m) : 22 * Fintype.card (Slot p) ≤ m := by
  obtain ⟨b, hb, hs, -⟩ : ∃ b ≤ m, (unif (Table p L)).support.encard ≤ 2 ^ b ∧ _ := h
  refine (bits_lower ?_ hs).trans hb
  have h2 : Nat.card (Slot p → Fq) ≤ Nat.card (Table p L) :=
    Nat.card_le_card_of_injective (fun f => ((f, 0, 0) : Table p L)) fun _ _ e => congrArg Prod.fst e
  rwa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at h2
set_option exponentiation.threshold 300 in
/-- **The size of the whole table**, in the bits of `Whole` and `whole_solver`. A committee that bears one corrupt helper has at least three. -/
theorem whole_size (hp : p.Ok) (hr : 0 < p.runs) :
    (2 ^ 20 ≤ p.procs → 7 ≤ p.M → 2 ^ 213 ≤ 22 * Fintype.card (Slot p)) ∧
    (2 ^ 64 ≤ p.procs → 3 ≤ p.M → 2 ^ 263 ≤ 22 * Fintype.card (Slot p)) ∧ (1 ≤ p.h → 3 ≤ p.M) := by
  obtain ⟨⟨hκ, -, hD, -⟩, hT, hN, -, -, -, -, -, -, hl⟩ := hp
  have size (e m : ℕ) (he : 2 ^ e ≤ p.procs) (hm : m ≤ p.M) :
      1 * ((2 ^ e) ^ m * (8 * ((m + 1) * ((m + 1) * 2 ^ 60)))) ≤ Fintype.card (Slot p) := by
    have h1 : (2 ^ e) ^ m ≤ (p.groups + 1) * p.procs ^ p.M + 1 :=
      ((Nat.pow_le_pow_left he m).trans (Nat.pow_le_pow_right ((Nat.two_pow_pos e).trans_le he) hm)).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_succ _))
    have h2 : m + 1 ≤ p.M + p.N := by omega
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
    exact Nat.mul_le_mul hr (Nat.mul_le_mul h1 (Nat.mul_le_mul le_rfl (Nat.mul_le_mul h2 (Nat.mul_le_mul h2 hl))))
  refine ⟨fun he hm => le_trans (by norm_num) (Nat.mul_le_mul_left 22 (size 20 7 he hm)),
    fun he hm => le_trans (by norm_num) (Nat.mul_le_mul_left 22 (size 64 3 he hm)), fun h => ?_⟩
  unfold Geometry.D₀ at hD
  omega
/-- An adversary with no move makes the forger of the stock signer draw the `N` shares of a key. -/
theorem start_attained (hT : #p.Cs < p.T) (y : Run p × Bytes × Sig) (g n P m : ℕ) (pk)
    (h : Draws (prep.toStock H expandA P (Online.toWrapped H expandA (Layer.toOnline H expandA p.T
      (Bare.toLayer H expandA L p.Cs (Lazy.toBare H expandA sl g n (.ret y))))) pk) m) :
    22 * (p.N * (1280 + p.N * 256 * sl.d)) ≤ m := by
  unfold Wrapped.Prep.toStock Online.toWrapped Layer.toOnline Bare.toLayer at h
  dsimp only at h
  have hn : ¬ p.T ≤ #p.Cs := not_le.2 hT
  change Draws (Prod.fst <$> (Prog.serve _ (Prod.fst <$> (Prog.serve _ (if p.T ≤ #p.Cs then _ else _) _)) _)) m at h
  rw [if_neg hn] at h
  obtain ⟨b, hb, hs, -⟩ : ∃ b ≤ m, (unif (Fin p.N → Layer.KeyShare L p.N)).support.encard ≤ 2 ^ b ∧ _ := h
  refine (bits_lower ?_ hs).trans hb
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, card_field sl, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num [q]) (le_of_eq (by ring))
set_option linter.constructorNameAsVariable false in
/-- One call of `G` makes the forger of the stock signer draw 640 field elements. -/
theorem call_attained (x : GIn p L) (y : Run p × Bytes × Sig) (g n P m : ℕ) (pk)
    (h : Draws (prep.toStock H expandA P (Online.toWrapped H expandA (Layer.toOnline H expandA p.T
      (Bare.toLayer H expandA L p.Cs (Lazy.toBare H expandA sl g n (.ask (.oracle x) fun _ => .ret y))))) pk) m) :
    22 * 640 ≤ m := by
  have e : Lazy.toBare H expandA sl g n (.ask (.oracle x) fun _ => .ret y : Adversary p L) =
      fun _ => .ask (.inr (.oracle x.1 x.2.1 x.2.2)) fun _ => .ret y.2 := by
    funext pk; rfl
  rw [e] at h
  unfold Wrapped.Prep.toStock Online.toWrapped Layer.toOnline Bare.toLayer at h
  dsimp only at h
  simp only [Bare.upTo, Bare.isKeys, Sum.elim_inr, Bare.Ask.isKeys, Bare.early, Layer.oracleAt, Bool.false_eq_true, if_false] at h
  generalize hμ : unif (Fin 640 → Fq) = μ at h
  obtain ⟨b, hb, hs, -⟩ : ∃ b ≤ m, μ.support.encard ≤ 2 ^ b ∧ _ := h
  subst hμ
  refine (bits_lower ?_ hs).trans hb
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
end GyreHelped.Engine.Witness.Lazy
