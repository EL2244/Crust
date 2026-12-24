import SeedEngine.Setup.Witness.Small
import SeedEngine.Setup.Proof.Families
import SeedEngine.Setup.Proof.HonestWired
/-! # The premises can be met: a setting of the designs' form, and a toy KEM -/
noncomputable section
namespace SeedEngine.Setup.Witness
open Finset Classical Common Setting Proof
open Function hiding eval
open Common.Channels (Capsule)
open GyreHelped.Links (Key Digest eachOf)
open scoped ENNReal

/-- Terms among `N + 3` parties: holders, a degree `f ≥ 1` with `2f + 1` or more holders, and anchors for covers. -/
abbrev Profile (N : ℕ) := {t : Finset (Fin (N + 3)) × Fin (N + 3) × Finset (Finset (Fin (N + 3))) //
  1 ≤ t.2.1.val ∧ 2 * t.2.1.val + 1 ≤ #t.1 ∧ ∀ A ∈ t.2.2, A ⊆ t.1 ∧ A.Nonempty}
instance (N : ℕ) : Nonempty (Profile N) := ⟨⟨(univ, ⟨1, by omega⟩, ∅), le_rfl, by simp, by simp⟩⟩

/-- Names of sets: the set that a seed leaves out, or the set that holds a key for covers. -/
abbrev Sets (N : ℕ) := Finset (Fin (N + 3)) ⊕ Finset (Fin (N + 3))
/-- Seeds come before keys for covers, and sets rise as the numbers with a bit for each member. -/
@[reducible] def rising (N : ℕ) : LinearOrder (Sets N) :=
  LinearOrder.lift' (fun U => toLex (U.map toColex toColex)) fun _ _ e =>
    Sum.map_injective.2 ⟨toColex.injective, toColex.injective⟩ (toLex.injective e)
/-- The holders of the key of a set. -/
def Profile.members {N : ℕ} (τ : Profile N) : Sets N → Finset (Fin (N + 3)) := family τ.1.2.1 τ.1.1 τ.1.2.2
/-- The sum of the holders that do not hold the key of a set. -/
def Profile.total {N : ℕ} (τ : Profile N) (U : Sets N) : ℕ := ∑ j ∈ τ.1.1 \ τ.members U, j.val

/-- Seeds for all sets of `f` holders and keys for covers, with keys of 32 bytes and digests of 64 bytes, for any corrupt set, `n` runs,
any labels of other steps and any three hashes. Terms also list a KEM key of the type `Ek` for each party. The maker and the next holder
of a key have the ranks `σ` and `σ + 1` among its holders, where `σ` is the sum of all other holders. On terms whose holders are the
first parties this is the rule of Algorithm 6 of `specs/seed-engine.md`. -/
@[reducible] def designs (N n : ℕ) (C : Finset (Fin (N + 3))) (Ek : Type) [Fintype Ek] [Nonempty Ek] (X : Type) [Fintype X]
    (Out : X → Type) [∀ y, Fintype (Out y)] [∀ y, Nonempty (Out y)]
    (h₁ : (Profile N × (Fin (N + 3) → Ek)) × (Fin (N + 3) → Option Digest) → Digest) (h₂ : Key × Digest × Sets N → Digest)
    (h₃ : List Digest → Digest) : Setting where
  H := Fin (N + 3)
  Terms := Profile N × (Fin (N + 3) → Ek)
  S := Sets N
  rank := rising N
  Id := Fin n
  holders τ := τ.1.1.1
  members τ := τ.1.members
  maker τ U := ranked 0 (τ.1.members U) (τ.1.total U)
  next τ U := ranked 0 (τ.1.members U) (τ.1.total U + 1)
  corrupt := C
  K := Key
  Dg := Digest
  X := X
  Out := Out
  hashName := h₁
  hashKey := h₂
  hashList := h₃

section
variable {N n : ℕ} {C : Finset (Fin (N + 3))} {Ek : Type} [Fintype Ek] [Nonempty Ek] {X : Type} [Fintype X] {Out : X → Type}
  [∀ y, Fintype (Out y)] [∀ y, Nonempty (Out y)] {h₁ h₂ h₃}

/-- **The designs' setting meets the premise of the theorems.** -/
theorem designs_ok : (designs N n C Ek X Out h₁ h₂ h₃).Ok := fun τ U =>
  (families _ _ 0 _ _ (by have := τ.1.2; omega) τ.1.2.2.2).1 U _

/-- **The seed of a set of `f` holders that includes all corrupt holders is hidden,** and all other holders hold it. -/
theorem designs_hidden (τ : Profile N) (ek) (U : Finset (Fin (N + 3))) (a : U ⊆ τ.1.1) (b : #U = τ.1.2.1) (c : C ∩ τ.1.1 ⊆ U) :
    Hidden (G := designs N n C Ek X Out h₁ h₂ h₃) (τ, ek) (.inl U) ∧
      (designs N n C Ek X Out h₁ h₂ h₃).members (τ, ek) (.inl U) = τ.1.1 \ U :=
  ⟨(families _ τ.1.2.1 0 _ _ (by have := τ.2; omega) τ.2.2.2).2 U C c, if_pos ⟨a, b⟩⟩

/-- **The number that picks the makers.** For a seed it is the sum of the set that the seed leaves out. For a key for covers it is the sum
of the holders outside its set. -/
theorem designs_makers (τ : Profile N) (U : Finset (Fin (N + 3))) :
    (U ⊆ τ.1.1 → #U = τ.1.2.1 → τ.total (.inl U) = ∑ j ∈ U, j.val) ∧
    ∀ A ∈ τ.1.2.2, ∀ l ∈ τ.1.1 \ A, U = insert l A → τ.members (.inr U) = U ∧ τ.total (.inr U) = ∑ j ∈ τ.1.1 \ U, j.val := by
  refine ⟨fun a b => ?_, fun A a l b c => ?_⟩
  · rw [Profile.total, show τ.members (.inl U) = τ.1.1 \ U from if_pos ⟨a, b⟩, Finset.sdiff_sdiff_eq_self a]
  · have : τ.members (.inr U) = U := if_pos ⟨A, a, l, b, c⟩
    exact ⟨this, by rw [Profile.total, this]⟩

/-- **Its sizes** are those of the figures. -/
theorem designs_sizes : Fintype.card (designs N n C Ek X Out h₁ h₂ h₃).K = 2 ^ 256 ∧
    Fintype.card (designs N n C Ek X Out h₁ h₂ h₃).Dg = 2 ^ 512 := by
  constructor <;> simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
end

/-! ## A toy KEM -/

/-- A scheme that never fails and hides nothing: the ciphertext is the secret plus the key. -/
@[reducible] def toyKem : Capsule Key :=
  ⟨Key, Key, Key, (unif Key).map fun k => (k, k), fun e => (unif Key).map fun s => (s + e, s), fun d c => c - d⟩

/-- The toy scheme never fails to decapsulate. -/
theorem toy_failure : toyKem.failure = 0 := by
  rw [Capsule.failure, ← mean_ind_true]
  simp only [mean_bind', mean_map, mean_pure', add_sub_cancel_right, ne_eq, not_true, ind_false, mean_const, ENNReal.toReal_zero]

/-- The toy scheme under any keyed function. -/
def toy (G : Setting) (F : G.K → G.Known) : G.Wiring := ⟨toyKem, fun _ _ => 0, F⟩

theorem relay_calls {G : Setting} {W : G.Wiring} (τ run) (c₀ : W.κ.CT) : (wiredRelay τ run c₀).Calls Wire.isHash 0 := by
  have k {β : Type} (f : G.H → Network W (Option β)) (h : ∀ j, (f j).Calls Wire.isHash 0) :
      (atHolders τ f).Calls Wire.isHash 0 := (Prog.Calls.each (a := 0) fun _ => Prog.Calls.ite (h _) (Prog.Calls.pure _ _)).map
  have a (c) (h : Wire.isHash (W := W) c = false) : (.ask c .ret : Network W _).Calls Wire.isHash 0 := Prog.Calls.call_zero h 0
  exact (k _ fun _ => a _ rfl).bind (b := 0) fun _ => (k _ fun _ => a _ rfl).bind (b := 0) fun _ =>
    (k _ fun _ => a _ rfl).bind (b := 0) fun _ => (k _ fun _ => a _ rfl).bind (b := 0) fun _ =>
    (k _ fun _ => (a _ rfl).map).bind (b := 0) fun _ => k _ fun _ => a _ rfl

variable {K : Type} [AddCommGroup K] [Fintype K] (F : K → (small ∅ K).Known)

/-- The event that three honest holders store one key under one name, on the toy scheme. -/
def toyRun : Network (toy (small ∅ K) F) Prop :=
  AllStored () <$> wiredRelay (G := small ∅ K) (W := toy (small ∅ K) F) () Fin.castSucc (0 : Key)

/-- **The premises of the claim for a KEM can be met:** a setting, a scheme, and an honest coordinator that does not call the hash. -/
theorem toy_premises : (small ∅ K).Ok ∧ (toyRun F).Calls Wire.isHash 0 := ⟨small_ok, (relay_calls ..).map⟩

/-- **An honest run on the toy scheme stores** at all three holders, under any keyed function. -/
theorem toy_stores : wired (toyRun F) = 1 := by
  refine le_antisymm (Env.pr_le_one ..) ?_
  have := wiredStores (small ∅ K) small_ok (toy _ F) () Fin.castSucc (0 : Key) (fun _ _ => notMem_empty _)
    (Fin.castSucc_injective _).injOn
  rwa [show (toy (small ∅ K) F).κ.failure = 0 from toy_failure, mul_zero, sub_zero] at this

end SeedEngine.Setup.Witness
