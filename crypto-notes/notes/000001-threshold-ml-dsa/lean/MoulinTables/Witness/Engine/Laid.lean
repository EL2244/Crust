import MoulinTables.Witness.Engine.Lanes

/-! # A build that reads its streams by these samplers

The label of a seed has four keys of pages, for sources (0), masks (1), blinds (2) and pieces (3). Each entry lies under the key of its use, and has its strings and spares at
places of its own. These places are taken by choice, and are not the positions of the specifications. Pads, Verdict and covers are read in turn, and a MAC is 32 bytes. Time shows each refused string under seeds, pads, Verdict and covers, and nothing of coins. KEM, dealer and hashes
of the set-up are the toys of `Witness/Engine/Opened`. -/
noncomputable section
namespace MoulinTables.Opened.Lanes
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified Opened.Witness
open SeedEngine.Specified.Witness.Size (Coded flat)
open SeedEngine.Setup.Witness SeedEngine.Setup.Witness.Serving
open GyreHelped.Links (Key Digest)
variable (G : Setting) [G.Chosen] [IsEmpty G.Mod] [IsEmpty (Fin (parts G.deep))]

/-- The entries of the types of a setting with no link, and the key of pages for each entry of a stream. -/
structure Codes where
  (stream : Laned G.Stream) (home : stream.ι → Fin 4) (ring : (c : G.Rg) → Laned (G.ring c).Λ) (value : (x : G.Place) → Laned (G.kind (G.sort x)).V)
  (carrier : (b : G.Bundle) → Laned (G.carrier b).T) (mac : (Fin 32 → Fin 256) ≃ G.Mac)
namespace Codes
variable {G} (K : Codes G)
/-- The two coins, the masks of the levels and the last masks. -/
@[reducible] def side : Laned G.Side := .via
  ((Coded.pi fun _ : Bool => K.ring .two).prod ((Coded.pi fun c => .pi fun _ : Fin G.top => .pi fun _ : Fin 14 => K.ring c).prod (.pi fun c => .pi fun _ : G.σ => K.ring c)))
  { toFun x := ⟨fun _ t => isEmptyElim t.1, x.1, fun _ t => isEmptyElim t.1, fun _ t => isEmptyElim t.1, fun _ i => isEmptyElim i, x.2.1, x.2.2⟩
    invFun s := (s.coin, s.level, s.last)
    left_inv _ := rfl
    right_inv := by
      rintro ⟨_, _, _, _, _, _, _⟩
      dsimp only
      congr <;> funext _ t <;> first | exact isEmptyElim t.1 | exact isEmptyElim t }
/-- All that a seed gives under a name, and the key under which each entry lies. -/
@[reducible] def seeded : Laned (Seeded G) := K.stream.prod (K.side.prod (.pi fun _ => .pi fun c => .pi fun _ => K.ring c))
@[inherit_doc seeded] def key : K.seeded.ι → Fin 4 | .inl i => K.home i | .inr (.inl (.inl _)) => 0 | .inr (.inl (.inr _)) => 1 | .inr (.inr _) => 2
/-- The entries at a place of a round. -/
@[reducible] def spot : (x : G.Spot) → Laned (Spot.V G x)
  | .prog x => K.value x | .nbit _ t _ | .kbit _ t _ | .note _ t => isEmptyElim t.1 | .coin _ => K.ring .two | .part _ i => isEmptyElim i
  | .level c .. | .opened c _ => K.ring c | .bundle b => K.carrier b
theorem seeded_within {w t u v : ℕ} (s : Within K.stream w t) (r : ∀ c, Within (K.ring c) u v) (top : G.top ≤ 13) (rings : Fintype.card G.Rg ≤ 3)
    (slots : Fintype.card G.σ ≤ 9) (holders : Fintype.card G.H ≤ 25) : Within K.seeded (w + 1400 * u) (t + 1400 * v) := by
  have tested : Fintype.card G.Tested ≤ 11 := by simp only [Fintype.card_option]; omega
  exact (s.prod ((((Within.pi (fun _ : Bool => r .two) Fintype.card_bool.le).prod
    ((Within.pi (fun c => .pi (fun _ : Fin G.top => .pi (fun _ : Fin 14 => r c) (Fintype.card_fin _).le) ((Fintype.card_fin _).trans_le top)) rings).prod
      (.pi (fun c => .pi (fun _ : G.σ => r c) slots) rings))).via _).prod
    (.pi (fun _ : G.H => .pi (fun c => .pi (fun _ : G.Tested => r c) tested) rings) holders))).mono (by omega) (by omega)

variable (n : ℕ) (join : (reach 1 n).Pages Page ≃ G.Tail) (place : Spots K.seeded ↪ Fin n × Fin 1088 × Fin 8)
/-- What `F` gives beside keys of pages. -/
@[reducible] def Plain : G.Use ⊕ Unit → Type
  | .inl (.seed ..) => Unit | .inl (.join ..) | .inr _ => Fin 32 → Fin 256 | .inl (.pad ..) => Roomy (.pi K.spot) | .inl (.verdict ..) => Roomy (.pi K.ring)
  | .inl (.cover ..) => Roomy (.pi K.carrier)
/-- The bits of the pages under four keys. -/
def pageBits : (reach 4 n).Pages Page × Unit ≃ (Fin 4 × Fin n × Fin 1088 × Fin 8 → Fin 2) :=
  (Equiv.prodUnique (Fin 4 → Fin n → Page) _).trans ((Equiv.piCongrRight fun _ => (Equiv.piCongrRight fun _ =>
    (Equiv.piCongrRight fun _ => (finFunctionFinEquiv (m := 2) (n := 8)).symm).trans (Equiv.curry _ _ _).symm).trans (Equiv.curry _ _ _).symm).trans (Equiv.curry _ _ _).symm)
/-- The place of a bit: under the key of its entry. -/
def under' : Spots K.seeded ↪ Fin 4 × Fin n × Fin 1088 × Fin 8 := ⟨fun x => (K.key x.1, place x), fun _ _ e => place.injective (congrArg Prod.snd e)⟩
instance : Unique ((reach 0 n).Pages Page) := Pi.uniqueOfIsEmpty _
@[reducible] def streaming : Streaming (hashing G n join) where
  Key := Key
  Other := Unit
  reach l := reach (keysAt G l) n
  Plain := K.Plain
  plain | .inl (.seed ..) | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr _ => inferInstance
  plain' | .inl (.seed ..) | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr _ => inferInstance
  read _
    | .seed .. => readAt K.seeded (pageBits n) (K.under' n place)
    | .join .. => fun w => K.mac w.2
    | .pad .. => inTurn (T := (reach 0 n).Pages Page) (.pi K.spot)
    | .verdict .. => inTurn (T := (reach 0 n).Pages Page) (.pi K.ring)
    | .cover .. => inTurn (T := (reach 0 n).Pages Page) (.pi K.carrier)
  seeds u h := by cases u <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl h
  Shown := List Bool
  shown _
    | .seed .. => refusedIn K.seeded (pageBits n) (K.under' n place)
    | .join .. => fun _ => []
    | .pad .. => refusedInTurn (T := (reach 0 n).Pages Page) (.pi K.spot)
    | .verdict .. => refusedInTurn (T := (reach 0 n).Pages Page) (.pi K.ring)
    | .cover .. => refusedInTurn (T := (reach 0 n).Pages Page) (.pi K.carrier)
variable [Nonempty G.H]
@[reducible] def setup : Setup.Setting :=
  under G (K.streaming n join place).short (Classical.arbitrary _) Key (fun _ => 0) (fun _ => 0) fun _ => 0
/-- On the toy KEM, or from a dealer. -/
def origin : Bool → Origin (K.setup n join place)
  | true => .kem _ (Fresh.toyHedging _ (fun _ z => Classical.choice (Setup.Setting.Label.some _ z)) (Fin 64 → Fin 256))
  | false => .dealer { Fresh := Fin 64 → Fin 256, derive := fun k _ => k, F := Classical.arbitrary _ }
/-- **The build.** -/
@[reducible] def build (kem : Bool) : Build G :=
  ⟨hashing G n join, K.streaming n join place, K.setup n join place, serves (.refl _), ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩, Prod.mk, K.origin n join place kem⟩

theorem near_any {A V : Type} {a a' : Fintype A} {b b' : Nonempty A} {c c' : Fintype V} {d d' : Nonempty V} {f : A → V} {δ : ℝ}
    (h : statDist ((@unif A a b).map f) (@unif V c d) ≤ δ) : statDist ((@unif A a' b').map f) (@unif V c' d') ≤ δ := by
  cases Subsingleton.elim a a'
  cases Subsingleton.elim c c'
  exact h
theorem leak_any {A V W : Type} {a a' : Fintype A} {b b' : Nonempty A} {c c' : Fintype V} {d d' : Nonempty V} {f : A → V} {h : A → W} {δ : ℝ}
    (e : @leak A V W a b c d f h ≤ δ) : @leak A V W a' b' c' d' f h ≤ δ := by
  cases Subsingleton.elim a a'
  cases Subsingleton.elim c c'
  exact e
omit [Nonempty G.H] in
theorem exists_place {w t : ℕ} (h : Within K.seeded w t) (d : w ≤ 8704 * n) : Nonempty (Spots K.seeded ↪ Fin n × Fin 1088 × Fin 8) :=
  Embedding.nonempty_of_card_le ((card_spots h).trans (d.trans_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)))
set_option exponentiation.threshold 500 in
/-- It has the sizes of the specification and meets the premises at `δ = 2^-250`. -/
theorem build_ok {w : ℕ} (h : Within K.seeded w (2 ^ 40)) (a : G.f + 2 ≤ Fintype.card G.H) (b : ∀ B ∈ G.family, 2 ≤ #B) (kem : Bool) :
    let V := K.build n join place kem
    onKem V.O = kem ∧ AsSpecified V ∧ ∀ (X : G.Profile) (k l : ℕ) (η : ℝ), Suffices X η → V.Ok X ⟨k, l, 1, 4, 1 / 2 ^ 250, η⟩ (4 * n) := by
  have most (l) : keysAt G l ≤ 4 := by rcases l with (_ | _ | _ | _ | _) | _ <;> simp [keysAt]
  have bytes (m : ℕ) : Fintype.card (Fin m → Fin 256) = 2 ^ (8 * m) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  refine ⟨by cases kem <;> rfl, ⟨card_page, ?_, bytes 64, rfl, ?_, fun _ _ => ⟨rfl, Fintype.card_unit⟩, ⟨(), ?_⟩,
    rfl, ⟨(), trivial⟩, ⟨id, injective_id⟩, ?_⟩, fun X k l η s =>
    ⟨under_ok a b, ⟨by positivity, fun x y _ u => ?_, .inl rfl⟩, ⟨fun x y _ u => ?_, .inl rfl⟩, s, most, ?_, fun l => ?_⟩⟩
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · change Nat.card ((Fin 0 → Fin n → Page) × (Fin 32 → Fin 256)) = _
    rw [Nat.card_prod, Nat.card_unique, Nat.card_eq_fintype_card, bytes, one_mul]
  · cases kem
    · exact div_nonneg (sq_nonneg _) (by positivity)
    · change _ * toyKem.failure + (Fintype.card G.H : ℝ) * Fintype.card G.H / Fintype.card (Fin 64 → Fin 256) ≤ _
      rw [toy_failure, mul_zero, zero_add, bytes, sq, Nat.cast_pow, Nat.cast_ofNat]
  · have few : (1 : ℝ) / 2 ^ 450 ≤ 1 / 2 ^ 250 := by norm_num
    cases u with
    | seed rid U => exact near_any ((readAt_near h (pageBits n) (K.under' n place)).trans (by norm_num))
    | join r j v =>
      exact near_any ((statDist_eq_zero.2 (unif_map_equiv ((Equiv.uniqueProd _ ((reach 0 n).Pages Page)).trans K.mac))).trans_le (by positivity))
    | pad r g a => exact near_any ((inTurn_near (T := (reach 0 n).Pages Page) (.pi K.spot)).trans few)
    | verdict g v a => exact near_any ((inTurn_near (T := (reach 0 n).Pages Page) (.pi K.ring)).trans few)
    | cover r g B => exact near_any ((inTurn_near (T := (reach 0 n).Pages Page) (.pi K.carrier)).trans few)
  · have few : (1 : ℝ) / 2 ^ 450 ≤ 1 / 2 ^ 250 := by norm_num
    cases u with
    | seed rid U => exact leak_any ((readAt_timed h (pageBits n) (K.under' n place)).trans (by norm_num))
    | join r j v =>
      exact leak_any ((Proof.leak_const _ ([] : List Bool)).trans
        ((statDist_eq_zero.2 (unif_map_equiv ((Equiv.uniqueProd _ ((reach 0 n).Pages Page)).trans K.mac))).trans_le (by positivity)))
    | pad r g a => exact leak_any ((inTurn_timed (T := (reach 0 n).Pages Page) (.pi K.spot)).trans few)
    | verdict g v a => exact leak_any ((inTurn_timed (T := (reach 0 n).Pages Page) (.pi K.ring)).trans few)
    | cover r g B => exact leak_any ((inTurn_timed (T := (reach 0 n).Pages Page) (.pi K.carrier)).trans few)
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; exact Nat.mul_le_mul_right _ (most l)
end Codes

/-! ## Coins -/
/-- The bytes of the pages in an answer of the hash. -/
def tailBytes {Tail : Type} {n : ℕ} (join : (reach 1 n).Pages Page ≃ Tail) : Tail ≃ (Fin 1 → Fin (n * 1088) → Fin 256) := join.symm.trans (Equiv.piCongrRight fun _ => flat)
/-- The course for coins (`true`), and the one for the link, which reads nothing. -/
def courses {Tail V : Type} {n : ℕ} (join : (reach 1 n).Pages Page ≃ Tail) (C : Laned V) : Bool → Course Tail
  | true => turn C (tailBytes join) | false => still (tailBytes join)
omit [IsEmpty (Fin (parts G.deep))] [IsEmpty G.Mod] in
set_option exponentiation.threshold 500 in
theorem suffices_of {V : Type} {n t : ℕ} (join : (reach 1 n).Pages Page ≃ G.Tail) (C : Laned V) (ht : Fintype.card C.ι ≤ t) (room : 32 * (2 * t + 64) ≤ n * 1088)
    (X : G.Profile) (h : ∀ x y, X.parse x = some y → Follows (courses join C) y.prog) : Suffices X (1 / 2 ^ 260) := by
  obtain ⟨-, s, b, c⟩ := Proof.followed G X _ (courses join C) (1 / 2 ^ 450) (fun
    | true => turn_seldom C _ ht room
    | false => by
      rw [filter_false_of_mem (p := fun t => (courses join C false).Short t) fun t _ => still_long _ t, card_empty, Nat.cast_zero]; positivity) h
  refine ⟨s, b.trans ?_, c⟩
  gcongr
  norm_num

/-! ## Entries by size -/
theorem card_bytes (m : ℕ) : Fintype.card (Fin m → Fin 256) = 2 ^ (8 * m) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
/-- A type with `2^w` elements, as `w` bits. -/
theorem exists_bits {V : Type} [Finite V] (h : ∃ w, Nat.card V = 2 ^ w) : Nonempty (Σ w, (Fin w → ZMod 2) ≃ V) :=
  let ⟨w, e⟩ := h
  ⟨w, (Finite.card_eq.1 (by rw [e, Nat.card_fun, Nat.card_zmod, Nat.card_fin])).some⟩
theorem exists_many {V : Type} [Finite V] (m w : ℕ) [NeZero m] (h : Nat.card V = m ^ w) : Nonempty ((Fin w → ZMod m) ≃ V) :=
  Finite.card_eq.1 (by rw [h, Nat.card_fun, Nat.card_zmod, Nat.card_fin])
/-- A number of 256 bits. -/
abbrev element : Lane := .bits ⟨256, by norm_num, le_rfl⟩
/-- A value modulo `2^(k + 1)`. -/
@[reducible] def word (k : Fin 22) : Laned (ZMod (2 ^ (k.val + 1))) := .one (.bits ⟨k.val + 1, Nat.succ_pos _, by omega⟩) (.refl _)
theorem word_within (k : Fin 22) : Within (word k) 22 0 := (Within.one ..).mono (by simp only [Lane.width, Lane.spares, Lane.cell, Lane.b]; omega) le_rfl

end MoulinTables.Opened.Lanes
