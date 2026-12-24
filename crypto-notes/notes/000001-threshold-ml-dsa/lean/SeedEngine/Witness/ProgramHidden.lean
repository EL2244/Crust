import SeedEngine.Main
import SeedEngine.Witness.ProgramNarrowed
import SeedEngine.Witness.ProgramPlainShields

/-! # The engine hides a lasting value at the sizes in use

The two plain programs, with the rings of bits and residues only. The first reads a lasting residue at a loose place. -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Common Setting Sizes

variable (Z : Sizes)

/-- The values 0 and 1 for the lasting residue, with the points zero on `C⁺`. -/
def offer : (G Z).Offer :=
  ⟨.res, (), fun b => (b.toNat : ZMod q), fun b => Z.res.pts.fill (Z.res.slot 0) Z.plus.1 (b.toNat : ZMod q) 0⟩

theorem offer_fair : (offer Z).Fair := by
  have k (v) := Proof.fills _ _ Z.res.pts _ (Z.res.isSlot 0) Z.plus.1 v 0
  refine ⟨fun b => ⟨trivial, ?_⟩, fun j hj => ?_⟩
  · have := (k (b.toNat : ZMod q)).1
    rwa [Z.plus.2] at this
  · have m := (Z.setting_ok (names Z)).within hj
    exact ((k _).2.1 j m).trans ((k _).2.1 j m).symm

theorem shields_narrowed {G : Setting} [G.Chosen] {P : G.Program} {M : G.Matching} (h : P.Shields M) : (narrowed P).Shields M :=
  fun a b x named r => by
    rw [narrowed_run, narrowed_run]
    exact h a b x named r

theorem narrow_matching : (narrow (profile (parse Z) (Z.N + 1))).Ok matching ∧
    ∀ x y, (narrow (profile (parse Z) (Z.N + 1))).parse x = some y → y.prog.Shields (matching y.prog) := by
  have checks (P : (G Z).Program) (e : P.into = Z.ways _) (s : Row4) (hs : s ≠ .word) : (narrowed P).Checks s := by
    cases s
    exacts [⟨.two, by change (P.into _ _).isSome; rw [e]; rfl⟩, ⟨.odd (), by change (P.into _ _).isSome; rw [e]; rfl⟩,
      ⟨.odd (), by change (P.into _ _).isSome; rw [e]; rfl⟩, absurd rfl hs]
  refine ⟨⟨?_, by have := Z.many; have := Z.one; show 2 ≤ Z.N + 1; omega, ⟨.two, by simp [narrow]⟩, Subset.rfl⟩, ?_⟩
  · rintro ⟨salt, _ | ⟨rid, g⟩⟩ y ⟨⟩
    · exact ⟨good_narrowed (first_good Z _) (fun p => checks _ rfl _ (by cases p <;> nofun)) fun _ => checks _ rfl _ nofun,
        (card_fields (S := G Z) _ 0 fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩
    · exact ⟨good_narrowed (second_good Z _ rid) (fun p => checks _ rfl _ (by cases p <;> nofun)) fun _ => checks _ rfl _ nofun,
        (card_fields (S := G Z) _ g fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩
  · rintro ⟨salt, _ | ⟨rid, g⟩⟩ y ⟨⟩
    exacts [shields_narrowed (first_shields Z), shields_narrowed (second_shields Z rid)]

/-- The environment `A`, after value `b` is stored. -/
def after {α : Type} (b : Bool) (A : Prog (G Z).Call (Call.Ans (G Z)) α) : Prog (G Z).Call (Call.Ans (G Z)) α :=
  call (Call.store (offer Z).s (offer Z).l ((offer Z).v b) ((offer Z).y b)) >>= fun _ => A

/-- **The premises can be met.** The first program needs the wire and the two values differ. An environment that reads no result,
with at most `2¹²⁷` calls of the hash, `2¹¹²` steps, `2¹²⁸` salts, `2⁸⁰` tests and `2⁶⁴` names, tells them apart with advantage
under `2⁻¹¹⁹`. -/
theorem hidden : (first Z).needs (offer Z).s (offer Z).l ∧ (offer Z).v false ≠ (offer Z).v true ∧
    ∀ (α : Type) (A : Prog (G Z).Call (Call.Ans (G Z)) α) (N : Counts), N.Bound A →
      A.Calls (fun | .result .. => true | _ => false) 0 → N.hashes ≤ 2 ^ 127 → N.steps ≤ 2 ^ 112 → N.salts ≤ 2 ^ 128 →
      N.tests ≤ 2 ^ 80 → N.names ≤ 2 ^ 64 →
        statDist ((real (narrow (profile (parse Z) (Z.N + 1)))).law (after Z false A))
          ((real (narrow (profile (parse Z) (Z.N + 1)))).law (after Z true A)) < 1 / 2 ^ 119 := by
  refine ⟨rfl, by show ((0 : ℕ) : ZMod q) ≠ ((1 : ℕ) : ZMod q); simp, fun α A N hN no a b c d e => ?_⟩
  let B : (G Z).Testing α := call (R := Two (Call.Ans (G Z)) (Pick.Ans (G Z))) (.inr (.inl (offer Z))) >>= fun _ =>
    A.via fun c => call (R := Two (Call.Ans (G Z)) (Pick.Ans (G Z))) (.inl c)
  have eq (X) (b : Bool) : B.via (taking X b) = after Z b A := by
    simp only [B, via_bind, via_call, via_via, taking, if_pos (offer_fair Z), via_self, after]
  have sized : (G Z).Sized 256 := ⟨residues_galoisField 2 256, ⟨(), ⟨rfl, residues_galoisField q 11⟩, fun _ => rfl⟩, rfl,
    (Z.setting_sizes _).2.2.2.1, (Z.setting_sizes _).2.2.2.2.1⟩
  have := hidesAtSize _ (Z.setting_ok _) _ matching (narrow_matching Z).1 256 (.inl sized) ⟨.inl rfl, fun r k => by simp [narrow] at k⟩
    α B N (fun b => by
      rw [eq]
      exact ⟨⟨Nat.zero_le _, fun _ => hN.1⟩, ⟨Nat.zero_le _, fun _ => hN.2.1⟩, ⟨Nat.zero_le _, fun _ => hN.2.2.1⟩,
        ⟨Nat.zero_le _, fun _ => hN.2.2.2.1⟩, fun _ => by
          rw [@empty_union _ (fun a b => propDecidable (a = b))]; exact hN.2.2.2.2⟩)
    ⟨?_, e, d, c, (Nat.succ_le_succ Z.few).trans (by norm_num)⟩
    (.inr ⟨.bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => Prog.Calls.via (k := 1) (fun c => by cases c <;> exact .call _) no,
      (narrow_matching Z).2, .inl (.bind (a := 0) (b := 0) (.call_zero rfl _) fun _ =>
        Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none A 0))⟩)
  · rwa [eq, eq] at this
  change N.hashes + (2 + (Fintype.card (Fin Z.N) + 1) * parts 10) * N.steps ≤ _
  have := Z.few
  rw [Fintype.card_fin, show parts 10 = 55 from rfl]
  calc _ ≤ 2 ^ 127 + (2 + (255 + 1) * 55) * 2 ^ 112 := by gcongr
    _ ≤ _ := by norm_num

end SeedEngine.Witness.Pair
