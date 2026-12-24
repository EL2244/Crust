import MoulinHelped.Sealed.Witness
import MoulinHelped.Proof.Programs.All
/-! # A code that decodes the messages of sealed rounds -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed
open Classical Finset Function Common Shared.Games Moulin.Proof MoulinMajority.Check
open MoulinHelped.Sessions (Mac)
open Moulin.Engine (nth)
open Moulin (Fp)
variable {G : Setup} {α β O Q : Type} {R : Q → Type}

/-! ## Finite types in strings of bytes -/
def Coded (α : Type) (n : ℕ) : Prop := Finite α ∧ Nat.card α ≤ 256 ^ n
theorem Coded.mono {m n : ℕ} (h : Coded α m) (l : m ≤ n) : Coded α n := ⟨h.1, h.2.trans (Nat.pow_le_pow_right (by norm_num) l)⟩
theorem Coded.prod {m n : ℕ} (h : Coded α m) (h' : Coded β n) : Coded (α × β) (m + n) :=
  have := h.1; have := h'.1; ⟨inferInstance, by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul h.2 h'.2⟩
theorem Coded.pi {m : ℕ} (h : Coded α m) (k : ℕ) : Coded (Fin k → α) (m * k) :=
  have := h.1; ⟨inferInstance, by rw [Nat.card_fun, Nat.card_fin, pow_mul]; exact Nat.pow_le_pow_left h.2 k⟩
theorem Coded.option {m : ℕ} (h : Coded α m) : Coded (Option α) (m + 1) :=
  have := h.1; ⟨inferInstance, by
    have := Nat.one_le_pow m 256 (by norm_num); have := h.2
    rw [Finite.card_option, pow_succ]; omega⟩
theorem short_byte : Coded (Fin 256) 1 := ⟨inferInstance, by rw [Nat.card_fin]; norm_num⟩
theorem short_p : Coded Fp 6 := ⟨inferInstance, by rw [Nat.card_zmod]; norm_num⟩
theorem short_q : Coded Fq 3 := ⟨inferInstance, by rw [Nat.card_zmod]; norm_num⟩
theorem Coded.code {n : ℕ} (h : Coded α n) : Nonempty (α ↪ (Fin n → Fin 256)) := by
  have := h.1; have := Fintype.ofFinite α
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact h.2

/-! ## Vectors that end -/
/-- The vector is 0 from the places n on. -/
def Closes (n : ℕ × ℕ) (v : Vals) : Prop := ∀ k, (n.1 ≤ k → (v k).1 = 0) ∧ (n.2 ≤ k → (v k).2 = 0)
theorem cut_iff {n v} : cut n v = v ↔ Closes n v := by
  refine ⟨fun h k => ⟨fun u => ?_, fun u => ?_⟩, fun h => funext fun k => Prod.ext ?_ ?_⟩
  · rw [← h]; exact if_neg (Nat.not_lt.2 u)
  · rw [← h]; exact if_neg (Nat.not_lt.2 u)
  · show ite _ _ _ = _; split_ifs with u
    exacts [rfl, ((h k).1 (Nat.not_lt.1 u)).symm]
  · show ite _ _ _ = _; split_ifs with u
    exacts [rfl, ((h k).2 (Nat.not_lt.1 u)).symm]
theorem Closes.mono {m n v} (h : Closes m v) (l : m.1 ≤ n.1) (l' : m.2 ≤ n.2) : Closes n v :=
  fun k => ⟨fun u => (h k).1 (l.trans u), fun u => (h k).2 (l'.trans u)⟩
theorem ends_zero (n) : Closes n 0 := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
theorem ends_cut (n v) : Closes n (cut n v) := fun _ => ⟨fun u => if_neg (Nat.not_lt.2 u), fun u => if_neg (Nat.not_lt.2 u)⟩
theorem ends_narrow (x) : Closes (8, 16) (narrow x) := fun _ => ⟨fun u => dif_neg (Nat.not_lt.2 u), fun u => dif_neg (Nat.not_lt.2 u)⟩
theorem ends_cat (n) {m} (x) {y} (h : Closes m y) : Closes (n.1 + m.1, n.2 + m.2) (cat n x y) := fun k =>
  ⟨fun u => (if_neg (by dsimp only at u; omega)).trans ((h _).1 (by dsimp only at u; omega)),
    fun u => (if_neg (by dsimp only at u; omega)).trans ((h _).2 (by dsimp only at u; omega))⟩
theorem Closes.ite {n x y} (c : Prop) [Decidable c] (h : Closes n x) (h' : Closes n y) : Closes n (if c then x else y) := by split_ifs <;> assumption
theorem ends_codeword {n : ℕ} {x} (h : Closes (n, n) x) (f e : ℕ) : Closes (n, n) (codeword f x e) := fun k => by
  have z (u : n ≤ k) : codeword f x e k = 0 := by
    rw [codeword, curve, Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    have l : n ≤ (f + 1) * k + j := by nlinarith
    rw [Pi.smul_apply, show x ((f + 1) * k + j) = 0 from Prod.ext ((h _).1 l) ((h _).2 l), smul_zero]
  exact ⟨fun u => by rw [z u]; rfl, fun u => by rw [z u]; rfl⟩
theorem narrow_iff {b : Message G} : Narrow b ↔ Closes (2 ^ 21, 2 ^ 16) b.sum ∧ Closes (2 ^ 18, 2 ^ 18) b.toCoordinator ∧
    (∀ j, Closes (2 ^ 12, 2 ^ 12) (b.entry j)) ∧ b.deal = 0 ∧ b.covered = 0 := by simp only [Narrow, cut_iff]

/-! ## The code -/
abbrev Stuffed (G : Setup) (a a' b c : ℕ) := ((Fin a → Fp) × (Fin a' → Fq)) × (Fin b → Twin) × (Party G → Fin c → Twin) × (Fin 64 → Option Dig) × (Party G → Mac)
def pack (a a' b c : ℕ) (x : Inner G) : Stuffed G a a' b c :=
  ((fun k => (x.1.sum k).1, fun k => (x.1.sum k).2), fun k => x.1.toCoordinator k, fun j k => x.1.entry j k, x.2.1, x.2.2)
def unpack {a a' b c : ℕ} (y : Stuffed G a a' b c) : Inner G :=
  ({ sum := fun k => (nth y.1.1 k, nth y.1.2 k), toCoordinator := nth y.2.1, entry := fun j => nth (y.2.2.1 j) }, y.2.2.2.1, y.2.2.2.2)
theorem nth_ends {n : ℕ} {v : Vals} (h : Closes (n, n) v) : nth (fun k : Fin n => v k) = v := funext fun k => by
  unfold nth; split_ifs with u
  exacts [rfl, (Prod.ext ((h k).1 (Nat.not_lt.1 u)) ((h k).2 (Nat.not_lt.1 u))).symm]
theorem unpack_pack {a a' b c : ℕ} {x : Inner G} (h₁ : Closes (a, a') x.1.sum) (h₂ : Closes (b, b) x.1.toCoordinator)
    (h₃ : ∀ j, Closes (c, c) (x.1.entry j)) (h₄ : x.1.deal = 0) (h₅ : x.1.covered = 0) (h₆ : x.1.seeds = fun _ => none) :
    unpack (pack a a' b c x) = x := by
  obtain ⟨⟨s, m, e, d, z, w⟩, u, v⟩ := x
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆
  subst h₄ h₅ h₆
  have e₁ : (fun k => (nth (fun k : Fin a => (s k).1) k, nth (fun k : Fin a' => (s k).2) k)) = s := funext fun k => Prod.ext (by
    show nth (fun k : Fin a => (s k).1) k = (s k).1; unfold nth; split_ifs with u
    exacts [rfl, ((h₁ k).1 (Nat.not_lt.1 u)).symm]) (by
    show nth (fun k : Fin a' => (s k).2) k = (s k).2; unfold nth; split_ifs with u
    exacts [rfl, ((h₁ k).2 (Nat.not_lt.1 u)).symm])
  simp only [unpack, pack, e₁, nth_ends h₂, fun j => nth_ends (h₃ j)]
theorem short_packed (a a' b c : ℕ) : Coded (Stuffed G a a' b c) (6 * a + 3 * a' + ((6 + 3) * b + ((6 + 3) * c * G.n + ((1 * 64 + 1) * 64 + 1 * 32 * G.n)))) :=
  ((short_p.pi a).prod (short_q.pi a')).prod (((short_p.prod short_q).pi b).prod ((((short_p.prod short_q).pi c).pi G.n).prod
    (((short_byte.pi 64).option.pi 64).prod ((short_byte.pi 32).pi G.n))))
theorem wire_of {a a' b c n : ℕ} (h : Coded (Stuffed G a a' b c) n) (fits : 48 + n ≤ 2 ^ 25) : ∃ (W : Wire G) (dec : Bytes → Inner G),
    ∀ t i past x, unpack (pack a a' b c x) = x → dec (List.ofFn (W.code t i past x)) = x := by
  obtain ⟨e⟩ := h.code
  have : Nonempty (Stuffed G a a' b c) := ⟨(0, 0, 0, fun _ => none, 0)⟩
  refine ⟨⟨fun _ _ _ => n, fun _ _ _ x => e (pack a a' b c x), fun _ _ _ => fits⟩,
    fun y => unpack (invFun e fun k : Fin n => y.getD k 0), fun t i past x u => ?_⟩
  have : (fun k : Fin n => (List.ofFn (e (pack a a' b c x))).getD k 0) = e (pack a a' b c x) := funext fun k => by
    simp [List.getD_eq_getElem?_getD]
  show unpack (invFun e fun k : Fin n => (List.ofFn (e (pack a a' b c x))).getD k 0) = x
  rw [this, leftInverse_invFun e.injective, u]
theorem undoes (h : G.n ≤ 128) : ∃ (W : Wire G) (dec : _), W.Undoes dec := by
  obtain ⟨W, dec, u⟩ := wire_of (short_packed (G := G) (2 ^ 21) (2 ^ 16) (2 ^ 18) (2 ^ 12)) (by omega)
  refine ⟨W, dec, fun t i past x n s => u t i past x ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := narrow_iff.1 n
  exact unpack_pack h₁ h₂ h₃ h₄ h₅ s

/-! ## The messages are narrow -/
variable {P : Message G → Prop}
theorem Each.bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Each P p) (h' : ∀ a, Each P (f a)) : Each P (p >>= f) := by
  show Each P (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem each_pure (a : α) : Each P (pure a : PartySteps G O Q R α) := trivial
theorem each_exchange {m : Outgoing G O} (h : ∀ o, P (m.body o)) : Each P (exchange m : PartySteps G O Q R _) := ⟨h, fun _ _ => trivial⟩
theorem each_require (p : Prop) : Each P (require p : PartySteps G O Q R Unit) := by unfold require; split <;> trivial
theorem each_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Each P (fitted s f l : PartySteps G O Q R _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem narrow_of {s m : Vals} {e : Party G → Vals} {z} (h₁ : Closes (2 ^ 21, 2 ^ 16) s) (h₂ : Closes (2 ^ 18, 2 ^ 18) m) (h₃ : ∀ j, Closes (2 ^ 12, 2 ^ 12) (e j)) :
    Narrow ({ sum := s, toCoordinator := m, entry := e, seeds := z } : Message G) := narrow_iff.2 ⟨h₁, h₂, h₃, rfl, rfl⟩
variable (t : Task G) (i : Party G)
theorem each_listing (s e : Finset (Party G)) {x : O → Vals} (st : Step) (h : ∀ o, Closes (2 ^ 12, 2 ^ 12) (x o)) :
    Each Narrow (listing i s e x st : PartySteps G O Q R _) :=
  Each.bind (p := exchange _) (each_exchange fun o => narrow_of (ends_zero _) (ends_zero _) fun _ => .ite _ (h o) (ends_zero _)) fun _ => trivial
theorem ends_padded (o : PartyState G) (n : ℕ) {k : ℕ} (x) (h : k ≤ 2 ^ 21) : Closes (2 ^ 21, 2 ^ 16) (o.padded t i n k x) := (ends_cut _ _).mono h (Nat.zero_le _)
theorem each_coin (x : PartyState G → Kp × Kq) : Each Narrow (openCoin t i fun o => narrow (x o)) := by
  unfold openCoin
  exact (each_listing i _ _ _ fun o => (ends_narrow _).mono (by norm_num) (by norm_num)).bind fun _ => (each_fitted ..).bind fun _ => trivial
theorem each_fold (n : ℕ) (F : Fold) (x) (h : F.len ≤ 2 ^ 12) : Each Narrow (foldRound t i n F x) := by
  unfold foldRound
  exact (each_exchange fun o => narrow_of (ends_padded t i o _ _ (by omega)) (ends_zero _) fun _ => ends_zero _).bind fun _ => trivial
theorem each_check (L : Plan) (h : L.k1 + L.k2 ≤ 3183) (l : List OpenedRelation) (n : ℕ) : Each Narrow (L.check t i l n) := by
  unfold Plan.check
  refine (each_coin t i _).bind fun r₀ => ?_
  refine (each_fold t i _ _ _ (show L.k1 ≤ _ by omega)).bind fun τ₂ => ?_
  refine (each_coin t i _).bind fun ⟨r₁, _⟩ => ?_
  refine (each_fold t i _ _ _ (show L.k2 + 1 ≤ _ by omega)).bind fun τ₄ => ?_
  refine (each_coin t i _).bind fun ⟨r₂, _⟩ => ?_
  refine (each_require _).bind fun _ => ?_
  refine (each_listing i _ _ _ fun o => (ends_cat (8, 16) _ (m := (32, 0)) (.ite _ (ends_cut _ _) (ends_zero _))).mono (by norm_num) (by norm_num)).bind fun l => ?_
  exact (each_fitted ..).bind fun v => (each_require _).bind fun _ => (each_fitted ..).bind fun _ => trivial
theorem length_assign : ∀ (c : List (Relation Affine)) (n : Bool → ℕ), (assign c n).1.length = c.length
  | [], _ => rfl
  | _ :: c, n => by simp [assign, length_assign c]
theorem each_openings (L : Plan) {top : Bool → ℕ} {last : β → Prop} : ∀ (F : Program Affine β) (n : Bool → ℕ) (s cl pr : ℕ)
    (seen : List OpenedRelation) (m : ℕ) (x : PartyState G → Message G), F.Within top last n s cl pr → (∀ o, Narrow (x o)) →
    Each Narrow (L.openings t i F n seen m x) := by
  intro F
  induction F with
  | done b => intro _ _ _ _ _ _ _ _ _; trivial
  | fail => intro _ _ _ _ _ _ _ _ _; trivial
  | step c k ih =>
    intro n s cl pr seen m x hW hx
    obtain ⟨-, -, hc, -, -, -, hk⟩ := hW
    simp only [Plan.openings]
    refine ⟨fun o => ?_, fun r _ => ih _ _ _ _ _ _ _ _ (hk _ (by simp [length_assign])) fun _ => narrow_of (ends_zero _) (ends_zero _) fun _ => ends_zero _⟩
    obtain ⟨-, h₂, h₃, h₄, h₅⟩ := narrow_iff.1 (hx o)
    exact narrow_iff.2 ⟨ends_padded t i o _ _ (by simpa [length_assign] using hc), h₂, h₃, h₄, h₅⟩
theorem each_engine (L : Plan) (h : L.Fits t) (c : t.candidates ≤ 64) : Each Narrow (L.engine t i) := by
  unfold Plan.engine
  refine (each_exchange fun o => narrow_of (ends_padded t i o _ _ h.counts.1)
    (.ite _ ((ends_cut _ _).mono (Nat.zero_le _) (show 2816 * t.candidates ≤ _ by omega)) (ends_zero _)) fun _ => ends_zero _).bind fun ⟨r, _⟩ => ?_
  refine (each_require _).bind fun _ => ?_
  refine (each_openings t i L _ _ 20 _ _ _ _ _ (h.within r.sum r) fun o => ?_).bind fun ⟨out, seen, n⟩ => ?_
  · split_ifs
    exacts [narrow_of (ends_zero _) (ends_zero _) fun _ => ends_zero _,
      narrow_of (ends_zero _) ((ends_cut _ _).mono (by norm_num) (by norm_num)) fun _ => ends_zero _]
  refine (each_check t i L h.sized.2.2.2 _ _).bind fun _ => ?_
  exact (each_exchange fun _ => narrow_of (ends_zero _) (ends_zero _) fun _ => ends_zero _).bind fun _ => trivial
theorem ceil_le (n f : ℕ) : ceilDiv n (f + 1) ≤ n + 1 := by
  unfold ceilDiv
  refine (Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos f)).2 ?_
  have := Nat.mul_le_mul_right n (Nat.succ_pos f); simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_add] at *; omega
theorem each_loading (key word told) : Each Narrow (openMaskedKey t i key word told) := by
  unfold openMaskedKey openBatched
  refine Each.bind (Each.bind (each_exchange fun o => narrow_of (ends_zero _) ((ends_cut _ _).mono (by norm_num) (by norm_num)) fun j =>
    .ite _ (ends_codeword ((ends_cut _ _).mono (by norm_num) (by norm_num)) _ _) (ends_zero _)) fun ⟨_, l⟩ => ?_) fun ⟨d, _⟩ => fun _ => trivial
  refine (each_fitted ..).bind fun own => (each_listing i _ _ _ fun o => (ends_cat _ _ (ends_zero (0, 0))).mono ?_ ?_).bind fun _ =>
    (each_fitted ..).bind fun _ => trivial
  · have := ceil_le 2816 t.f; dsimp only; omega
  · have := ceil_le 0 t.f; dsimp only; omega

theorem decodes : Decodes := fun G hG hn => ⟨undoes hn, fun S key K i ok k0 => by
  obtain ⟨n, k, w, W⟩ := K
  obtain rfl : k = 0 := k0
  have le : n ≤ 32 := ok.2.2.2.2.1
  refine ⟨each_engine _ i _ (planned G hG _ ok rfl) ?_, each_loading _ i key, fun p o => narrow_of ((ends_cut _ _).mono ?_ ?_) (ends_zero _) fun _ => ends_zero _⟩
  · show n + (if (0 : ℕ) = 0 then n else _) ≤ 64
    rw [if_pos rfl]; omega
  · show 512 + 2788 * n ≤ 2 ^ 21; omega
  · have c : #(Task.batch S key ⟨n, 0, w, W⟩ : Task G).signers ≤ 128 := (card_le_univ _).trans (by rw [Fintype.card_fin]; exact hn)
    show (8 + 8 * #(Task.batch S key ⟨n, 0, w, W⟩ : Task G).signers) * n ≤ 2 ^ 16
    exact (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 8 c) 8) le).trans (by norm_num)⟩
end MoulinHelped.Sealed
