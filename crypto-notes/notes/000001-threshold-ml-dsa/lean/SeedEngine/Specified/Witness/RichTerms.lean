import SeedEngine.Specified.Witness.RichSetting
import SeedEngine.Specified.Witness.Size

/-! # A second instance at the sizes of the specification: keys for covers, the set-up, and terms among 25 holders -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common SeedEngine.Witness
open SeedEngine.Setting (perKey hiddenKeys)
open Setup.Setting (Serves Hedging)
open Setup.Witness (toyKem toy_failure)
open Setup.Witness.Served (setup designs_serve Anchored anchors mem_anchors groups)
open GyreHelped.Links (Key)

variable (Z : Terms)

theorem mem_family {B} : B ∈ (G Z).family ↔ ∃ O ∈ Z.anchors, ∃ j ∉ O, B = insert j O := by simp

theorem anchored : Anchored (E := G Z) Z.anchors := fun B => by
  convert mem_family Z (B := B)

/-- **With no folds the rule on spare parties holds** for each program in which all holders prepare. -/
theorem spare (P : (G Z).Program) (h : P.preparers = univ) (flat : Z.fold = false) : P.Spare := by
  have := Z.spare
  refine ⟨?_, (Fintype.card_fin _).trans_le Z.cap, fun B hB => ?_, fun (A : Finset (Fin Z.N)) _ hA => ?_⟩
  · rw [h, card_univ, Fintype.card_fin, Fintype.card_fin]; exact this
  · obtain ⟨O, x, j, y, rfl⟩ := (mem_family Z).1 hB
    rw [card_insert_of_notMem y, Z.size O x]
    exact congrArg (· + 1) (Fintype.card_fin _).symm
  · rw [h, card_univ, Fintype.card_fin] at hA
    obtain ⟨O, x, y⟩ := (Z.flat flat).2.2 A hA
    exact ⟨O, y, (Z.size O x).trans (Fintype.card_fin _).symm, fun j _ k => (anchored Z _).2 ⟨O, x, j, k, by convert rfl⟩⟩

theorem card_family : #(G Z).family ≤ 2 ^ 15 := by
  have a : (G Z).family ⊆ (Z.anchors ×ˢ (univ : Finset (Fin Z.N))).image fun y => insert y.2 y.1 := fun B hB =>
    let ⟨O, x, j, _, e⟩ := (mem_family Z).1 hB
    mem_image.2 ⟨(O, j), mem_product.2 ⟨x, mem_univ _⟩, e.symm⟩
  refine (card_le_card a).trans (card_image_le.trans ?_)
  rw [card_product, card_univ, Fintype.card_fin]
  exact (Nat.mul_le_mul Z.small Z.few).trans (by norm_num)

theorem perStep_le : (G Z).perStep ≤ 2 ^ 21 := by
  have := Z.few
  have n : Fintype.card (G Z).H = Z.N := Fintype.card_fin _
  have b : (Fintype.card (G Z).H - #(G Z).corrupt).choose 2 ≤ Nat.choose 31 2 := Nat.choose_le_choose _ (by omega)
  have c := Keyed.termCount (G Z) {(G Z).plus}
  have d : #{B ∈ (G Z).family | Disjoint B (G Z).corrupt} ≤ 2 ^ 15 := (card_filter_le _ _).trans (card_family Z)
  rw [card_singleton] at c
  rw [show Nat.choose 31 2 = 465 by decide] at b
  refine (sum_le_card_nsmul _ _ 33 fun a _ => ?_).trans ?_
  · unfold perKey; split <;> omega
  · rw [smul_eq_mul]; omega

section SetUp
variable {Z} {Y : Hashing (G Z)} (S : Streaming Y) (n : ℕ) (h₁ h₂ h₃)

/-- The set-up of the designs among 31 parties with `n` runs. Its terms list keys of the toy KEM. -/
abbrev setUp : Setup.Setting := setup (E := G Z) (N := 28) (Fin.castLEEmb Z.few) S.short n Key h₁ h₂ h₃

/-- The set-up serves the engine on some terms. On terms that fit it makes a key for each set for covers, held by the members of this set, and no
key that the engine does not name. Its keys have 32 bytes and its digests 64, and both a run on a KEM and a dealer can draw 64 fresh bytes. -/
def Ready : Prop := let P := setUp S n h₁ h₂ h₃
  (∃ T : Serves (G Z) S.short P, (∃ τ, T.fits τ) ∧ ∀ τ, T.fits τ →
      (∀ B : (G Z).family, P.members τ (T.set (.inr B)) = B.1.map T.same) ∧ ∀ U, (P.members τ U).Nonempty → U ∈ Set.range T.set) ∧
    Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧
    (∀ F, ∃ (W : P.Wiring) (D : Hedging W), W.F = F ∧ W.κ.failure = 0 ∧ Fintype.card D.Fresh = 2 ^ 512) ∧
    ∀ derive F, ∃ D : Dealing P, D.derive = derive ∧ D.F = F ∧ Fintype.card D.Fresh = 2 ^ 512

theorem ready (k : Key ≃ S.Key) : (setUp S n h₁ h₂ h₃).Ok ∧ Ready S n h₁ h₂ h₃ := by
  obtain ⟨a, T, -, b, c⟩ := designs_serve (E := G Z) (N := 28) (A := Z.anchors) (K := S.short) (Fin.castLEEmb Z.few) n Key h₁ h₂ h₃
    (anchored Z) k Z.one (Z.many.trans_eq (Fintype.card_fin _).symm) fun O x => card_pos.1 (Z.size O x ▸ NeZero.pos Z.κ)
  have d : Fintype.card Key = 2 ^ 256 ∧ Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by
    constructor <;> simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨a, ⟨T, ⟨_, (b 0).choose_spec⟩, fun τ fit => ⟨fun B => (T.has τ fit _).trans (congrArg _ ?_), c τ fit⟩⟩, d.1, d.2,
    fun F => ⟨⟨toyKem, Prod.snd, F⟩,
    ⟨Key, Key, GyreHelped.Links.Digest, fun k => (k, k), fun (e : Key) (s : Key) => ((s + e : Key), s), rfl, fun _ => rfl⟩,
    rfl, toy_failure, d.2⟩, fun derive F => ⟨⟨GyreHelped.Links.Digest, derive, F⟩, rfl, rfl, d.2⟩⟩
  ext l
  rw [mem_filter, and_iff_right (mem_univ l)]
  exact and_iff_left B.2
end SetUp

/-! ## Terms among 25 holders -/

/-- The holders with even numbers, or those with odd numbers. -/
def group (i : ℕ) : Finset (Fin 25) := {j | j.val % 2 = i}

theorem mem_nine {O} : O ∈ anchors 25 8 9 ↔ #O = 9 ∧ ∃ i, O ⊆ group i := mem_anchors.trans (and_congr_right' (exists_congr fun _ =>
  forall₂_congr fun j _ => ⟨fun h => mem_filter.2 ⟨mem_univ _, h.2⟩, fun h => ⟨j.2, (mem_filter.1 h).2⟩⟩))

theorem card_nine : #(anchors 25 8 9) ≤ 2 ^ 10 := by
  have a : anchors 25 8 9 ⊆ powersetCard 9 (group 0) ∪ powersetCard 9 (group 1) := fun O h => by
    obtain ⟨c, i, s⟩ := mem_nine.1 h
    obtain ⟨j, hj⟩ := card_pos.1 (c ▸ by decide : 0 < #O)
    have := (mem_filter.1 (s hj)).2
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    exacts [mem_union_left _ (mem_powersetCard.2 ⟨s, c⟩), mem_union_right _ (mem_powersetCard.2 ⟨s, c⟩)]
  refine (card_le_card a).trans ((card_union_le _ _).trans ?_)
  rw [card_powersetCard, card_powersetCard, show #(group 0) = 13 by decide, show #(group 1) = 12 by decide]
  decide

/-- Twenty-five holders with `f = 8`, nine slots, no folds, and the anchors of section 9 of `specs/seed-engine.md`. -/
def nine (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (h : C ⊆ plus.1) : Terms where
  N := 25
  f := 8
  κ := 9
  one := by decide
  spare := by decide
  cap := by decide
  few := by decide
  corrupt := C
  plus := plus
  within := h
  anchors := anchors 25 8 9
  size _ x := (mem_nine.1 x).1
  fold := false
  folded := nofun
  flat _ := ⟨by decide, by decide, fun A hA => by
    obtain ⟨O, x, y, i, z⟩ := SeedEngine.Proof.anchors (Fin 25) 2 9 8 univ A (fun j => ⟨j.val % 2, Nat.mod_lt _ two_pos⟩) (by
      have : #A + #Aᶜ = 25 := (card_add_card_compl A).trans (Fintype.card_fin _)
      convert (by omega : #Aᶜ ≤ 8)) (by simp)
    exact ⟨O, mem_nine.2 ⟨x, i, fun j k => mem_filter.2 ⟨mem_univ _, congrArg Fin.val (z j k)⟩⟩, fun j k => by simpa using y k⟩⟩
  small := card_nine

/-- Twenty-five holders with `f = 12`, one slot, folds, and no key for covers. -/
def single (C : Finset (Fin 25)) (plus : Sets (Fin 25) 12) (h : C ⊆ plus.1) : Terms where
  N := 25
  f := 12
  κ := 1
  one := by decide
  spare := by decide
  cap := by decide
  few := by decide
  corrupt := C
  plus := plus
  within := h
  anchors := ∅
  size := nofun
  small := Nat.zero_le _
  fold := true
  folded _ := ⟨rfl, rfl⟩
  flat := nofun

/-- The last `f` of 25 holders. -/
def last (f : ℕ) : Finset (Fin 25) := {j | 25 - f ≤ j.val}

/-- Nine slots, with the last eight holders corrupt. -/
def nineLast : Terms := nine (last 8) ⟨last 8, by decide⟩ Subset.rfl
/-- One slot, with the last twelve holders corrupt. -/
def singleLast : Terms := single (last 12) ⟨last 12, by decide⟩ Subset.rfl

/-- Exactly `f` holders are corrupt, holders 0 and 1 are honest, and some key for covers is hidden. -/
def Covered : Prop := #Z.corrupt = Z.f ∧ (∀ b, owner Z b ∉ Z.corrupt) ∧
  ∃ B ∈ (G Z).family, Disjoint B Z.corrupt ∧ .inr (.inr B) ∈ hiddenKeys (G := G Z) {(G Z).plus}

theorem covered (a : #Z.corrupt = Z.f) (b : ∀ b, owner Z b ∉ Z.corrupt) {O j} (x : O ∈ Z.anchors) (y : j ∉ O)
    (z : Disjoint (insert j O) Z.corrupt) : Covered Z :=
  have m := (mem_family Z).2 ⟨O, x, j, y, rfl⟩
  ⟨a, b, _, m, z, mem_filter.2 ⟨mem_univ _, z, m⟩⟩

/-- **On nine slots a key for covers is hidden:** that of holder 1 and the nine holders with even numbers below 17. -/
theorem nine_covered : Covered nineLast :=
  covered nineLast (by decide) (by decide) (O := {j : Fin 25 | j.val % 2 = 0 ∧ j.val < 17}) (j := (1 : Fin 25))
    (mem_nine.2 ⟨by decide, 0, fun _ h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩⟩) (fun h => absurd (mem_filter.1 h).2.1 (by decide))
    (by decide)

end SeedEngine.Specified.Witness.Rich
