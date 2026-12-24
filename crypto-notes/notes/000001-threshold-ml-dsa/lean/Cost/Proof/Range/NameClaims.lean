import Cost.Proof.Range.NameQuery
import Cost.Proof.Range.SeedTop
/-! # Factors and shapes in the game with digests -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Circuit Shape
theorem up {own u k : ℕ} (h : 148000 ≤ own) (a : 10 * (own + 2 * u) ≤ k * own) : 10 * (own + 2 * (u + movedUnits 0 148000)) ≤ (k + 24) * own := by
  rw [Nat.add_mul, show movedUnits 0 148000 = 175300 from rfl]
  generalize k * own = z at *
  linarith
set_option maxHeartbeats 1600000 in
theorem factor_claim : Factor := by
  obtain ⟨f₂, -, f₁, -⟩ := Seeds.factor_claim
  refine ⟨fun r hr m m' => ?_, fun m => ?_, fun m m' => ?_, fun m hm n hn o ho => by
    have : (640 * m + 1087) / 1088 ≤ 753 ∧ (512 * n + 1087) / 1088 ≤ 723 ∧ (25 * o + 1087) / 1088 ≤ 1 := ⟨by omega, by omega, by omega⟩
    simp only [Seeds.drawUnits, Seeds.streams, movedUnits, blocks, blocks']; split_ifs <;> omega, fun N h c hc ℓ => by simp only [nameUnits]; omega, fun j hj ℓ => ?_, fun n r h => by simp only [lookUnits, perms]; omega, fun p h => by omega⟩
  · have : r.b ∈ [9, 10, 11, 12, 13] := (by decide +kernel : ∀ r ∈ rows, r.b ∈ [9, 10, 11, 12, 13]) r hr
    simp only [commitUnits, movedUnits, blocks, blocks']
    generalize r.b = b at *
    obtain ⟨c, d, e, e₁, e₂, e₃, h₁, h₂, h₃⟩ : ∃ c d e, (512 + 24 * m + b * m' + 1087) / 1088 = c ∧ (25 * m + 1087) / 1088 = d ∧ (b * m' + 1087) / 1088 = e ∧
        512 + 24 * m + b * m' ≤ 1088 * c ∧ 1088 * d ≤ 25 * m + 1087 ∧ 1088 * e ≤ b * m' + 1087 := ⟨_, _, _, rfl, rfl, rfl, by omega, by omega, by omega⟩
    rw [e₁, e₂, e₃]; clear e₁ e₂ e₃
    have one : c = 1 ∧ d ≤ 1 ∧ e ≤ 1 ∨ 2 ≤ c := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rcases one with ⟨rfl, _, _⟩ | _ <;> split_ifs <;> exact ⟨by omega, by omega, by omega, by omega⟩
  · intro own f h
    have : 148000 ≤ own := Nat.le_mul_of_pos_right _ (lt_max_of_lt_left Nat.one_pos)
    exact ⟨up this (f₁ m h).1, fun z => up this ((f₁ m h).2 z)⟩
  · intro own
    have : 148000 ≤ own := Nat.le_mul_of_pos_right _ (lt_max_of_lt_left Nat.one_pos)
    exact up this (f₂ m m')
  · simp only [nameUnits]
    interval_cases j <;> exact ⟨by omega, fun ℓ' h => by omega⟩
theorem shapes_claim : Shapes := fun P ok E => by
  have : Sound P := ⟨ok⟩
  have ⟨n₁, n₂⟩ := parties (P := P)
  obtain ⟨hb, hb', -⟩ := small (F := P.form)
  have rows {α : Type} [Data α] {t : Shape} {n : ℕ} (h : ∀ y : α, t.Holds (code y)) (f : Fin n → α) : (entries n t).Holds (code (List.ofFn f)) := by
    have := Nilas.entries_holds h (List.ofFn f); rwa [List.length_ofFn] at this
  have dig (d : Dig) : (bits 513).Holds (code d) := Nat.le_of_succ_le_succ (Nilas.dig_size d)
  have cov (c : Vec 6 Fq × Pad P.r.b) : (cover P.r.b).Holds (code c) := ⟨Nilas.Entries.holds c.1, rows (fun y : ZMod (2 ^ P.r.b) => Nilas.bits_holds (Nat.size_le.2 (ZMod.val_lt y))) c.2⟩
  have str (ℓ) (x : Bytes) (h : 8 * x.length ≤ ℓ) : (bits (ℓ + 1)).Holds (code x) := (size_pack x).trans_le (Nat.succ_le_succ h)
  have tags {t : Shape} {i j : ℕ} (e₁ : t.left = known (num i)) (e₂ : t.right.left = known (num j)) (x : Bytes ⊕ Most P) (hx : t.Holds (code x)) (hi : i ≠ 0) :
      ∃ z, x = .inr z ∧ (code z).fst = num j := by
    have l := Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)
    rw [e₁] at l
    obtain y | z := x
    · exact absurd (num.inj l.1).symm hi
    · have := (Shape.sides (p := (code z).fst) (q := (code z).snd) (by rcases z with ((_ | _ | _) | _) | _ | _ | _ <;> exact l.2)).1
      rw [e₂] at this; exact ⟨z, rfl, this⟩
  refine ⟨⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, ⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, fun e op => ?_, fun ℓ x h =>
    ⟨⟨rfl, str ℓ x h⟩, ⟨rfl, rfl, rfl, str ℓ x h⟩, fun L => ⟨rfl, rfl, rfl, rows (fun o => ?_) L, str ℓ x h⟩, fun d ℓ' y h' => ⟨rfl, rfl, dig d, str ℓ x h, str ℓ' y h'⟩⟩⟩
  · simp only [allLent] at e
    split at e
    · rename_i e₁ e₂; cases e
      obtain ⟨z, rfl, c⟩ := tags e₁ e₂ x hx one_ne_zero
      rcases z with ((_ | _ | _) | _) | _ | _ | _ <;> first | exact ⟨dig r.1, cov r.2⟩ | (have := num.inj c; simp at this; done)
    · rename_i e₁ e₂; cases e
      obtain ⟨z, rfl, c⟩ := tags e₁ e₂ x hx one_ne_zero
      rcases z with ((_ | _ | _) | _) | _ | _ | _ <;> first | exact Nilas.bits_holds (Nat.size_le.2 r.isLt) | (have := num.inj c; simp at this; done)
    · rename_i e₁ e₂; cases e
      obtain ⟨z, rfl, c⟩ := tags e₁ e₂ x hx one_ne_zero
      rcases z with ((_ | _ | _) | _) | _ | _ | _ <;> first
        | (have := num.inj c; simp at this; done) | exact rows (fun y : ZMod 2 => Nilas.bits_holds (Nat.size_le.2 (ZMod.val_lt y))) r
    · rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
      · simp only [sideLent] at e
        split at e <;> cases e <;> rename_i e₁ e₂ <;> obtain ⟨z, rfl, c⟩ := tags e₁ e₂ x hx one_ne_zero <;> rcases z with ((_ | _ | _) | _) | _ | _ | _ <;>
          first | (have := num.inj c; simp at this; done) | exact dig r | exact cov r
      · simp only [Seeds.drawLent] at e
        split at e <;> cases e
        rename_i e₁ e₂
        obtain ⟨z, rfl, c⟩ := tags e₁ e₂ x hx one_ne_zero
        rcases z with ((_ | _ | _) | _) | _ | _ | _ <;> first | (have := num.inj c; simp at this; done) | exact Seeds.drawn_holds r
  · have l := (Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)).1
    simp only [hashLent] at e
    split at e <;> cases e
    rename_i e₁
    rw [e₁] at l
    cases x
    exacts [Nat.le_of_succ_le_succ (out_size r).le, absurd (num.inj l) one_ne_zero]
  · have lot : (Shape.node (.node (bits 512) (.node (bits 7) (bits 13))) (entries 17 (bits 23))).Holds (code (e, op)) :=
      ⟨⟨Nilas.bits_holds (Nat.size_le.2 (e.1.isLt.trans_eq (pow_mul 2 8 64).symm)), Nilas.bits_holds (Nat.size_le.2 (e.2.1.isLt.trans_le n₂)),
        Nilas.bits_holds (Nat.size_le.2 (e.2.2.isLt.trans_le ok.1.2.2.2.2.2.1))⟩, rows (fun y : Fq => Nilas.bits_holds (Nat.size_le.2 ((ZMod.val_lt y).trans (by decide)))) op⟩
    exact ⟨⟨rfl, lot⟩, rfl, lot⟩
  · cases o with
    | none => exact Nat.size_zero.le
    | some j => exact ⟨rfl, Nilas.bits_holds (Nat.size_le.2 (j.isLt.trans_le ok.2.2.2.1))⟩
end Cost.Range.Lists
