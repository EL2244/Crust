import KeyMoves.Statement.Symbols
import Mathlib.Combinatorics.Colex
import Mathlib.Data.ZMod.Basic

/-! # A small instance: names are numbers

A word is written as one number, whose length in bits is linear in the size of the word. The code has no collision. -/
namespace KeyMoves.Witness
open Finset Function

/-- A search by halves for the number of bytes of `b`, less one. -/
def bytes (b i : ℕ) : ℕ → ℕ := i.rec (fun k => k) fun i r k => let k' := k.add (Nat.pow 2 i); r (cond ((b.shiftRight (k'.mul 8)).beq 0) k k')
/-- A pair of numbers as one number: the bits of `a`, the bits of `b` and the length of `b`. A short `b` takes one byte. -/
def pr (a b : ℕ) : ℕ := cond (b.ble 255) ((a.shiftLeft 10).add ((b.mul 4).add 1)) <|
  let n := ((bytes b (cond ((b.shiftRight 1024).beq 0) 7 21) 0).add 1).mul 8
  cond ((b.shiftRight n).beq 0 && n.ble 16777215) ((a.shiftLeft (n.add 26)).add ((b.shiftLeft 26).add ((n.mul 4).add 2))) (((a.pair b).mul 4).add 3)
theorem glue_inj {a b c d n : ℕ} (hb : b < 2 ^ n) (hd : d < 2 ^ n) (h : a * 2 ^ n + b = c * 2 ^ n + d) : a = c ∧ b = d := by
  have e : b = d := by rw [← Nat.mul_add_mod_of_lt (a := a) hb, h, Nat.mul_add_mod_of_lt hd]
  subst e
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos n) (Nat.add_right_cancel h), rfl⟩
theorem pr_form (a b : ℕ) : (b < 2 ^ 8 ∧ pr a b = (a * 2 ^ 8 + b) * 4 + 1) ∨
    (∃ n < 2 ^ 24, b < 2 ^ n ∧ pr a b = ((a * 2 ^ n + b) * 2 ^ 24 + n) * 4 + 2) ∨ pr a b = a.pair b * 4 + 3 := by
  unfold pr
  cases h : b.ble 255
  · generalize ((bytes b (cond ((b.shiftRight 1024).beq 0) 7 21) 0).add 1).mul 8 = n
    cases h' : (b.shiftRight n).beq 0 && n.ble 16777215
    · exact .inr (.inr (by simp only [h', cond_false]; rfl))
    · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h'
      refine .inr (.inl ⟨n, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h₂), ?_, by simp only [h', cond_false, cond_true]; simp [Nat.shiftLeft_eq]; ring⟩)
      simpa [Nat.shiftRight_eq_div_pow] using Nat.eq_of_beq_eq_true h₁
  · exact .inl ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h), by simp [Nat.shiftLeft_eq]; ring⟩
@[simp] theorem pr_inj {a b c d : ℕ} : pr a b = pr c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  rcases pr_form a b with ⟨h₁, e⟩ | ⟨n, h₁, h₂, e⟩ | e <;> rcases pr_form c d with ⟨g₁, e'⟩ | ⟨m, g₁, g₂, e'⟩ | e' <;> rw [e, e'] at h <;> try omega
  · obtain ⟨h, rfl⟩ := glue_inj h₁ g₁ (Nat.eq_of_mul_eq_mul_right (by decide) (Nat.add_right_cancel h))
    exact glue_inj h₂ g₂ h
  · exact Nat.pair_eq_pair.1 (by omega)
theorem pr_ne (a b : ℕ) : pr a b ≠ 0 := by rcases pr_form a b with ⟨-, e⟩ | ⟨n, -, -, e⟩ | e <;> omega

/-- A code with no collision. -/
class Coded (α : Type) where
  code : α → ℕ
  inj : Injective code
export Coded (code)
@[simp] theorem code_inj {α : Type} [Coded α] {a b : α} : code a = code b ↔ a = b := Coded.inj.eq_iff
variable {α β : Type} [Coded α] [Coded β]
instance : Coded ℕ := ⟨fun n => n, fun _ _ h => h⟩
instance : Coded Bool := ⟨Bool.toNat, by rintro (_ | _) (_ | _) <;> simp⟩
instance : Coded (α × β) := ⟨fun x => pr (code x.1) (code x.2), by rintro ⟨⟩ ⟨⟩; simp⟩
instance : Coded (Option α) := ⟨fun | none => 0 | some x => code x + 1, by rintro (_ | _) (_ | _) <;> simp⟩
def codeList : List α → ℕ | [] => 0 | a :: l => pr (codeList l) (code a)
instance : Coded (List α) := ⟨codeList, fun a => by
  induction a with
  | nil => rintro (_ | _) <;> simp [codeList, (pr_ne _ _).symm]
  | cons a l ih => rintro (_ | _) <;> simp [codeList, pr_ne]; exact fun h e => ⟨e, ih h⟩⟩
instance : Coded (Finset ℕ) := ⟨fun s => ∑ i ∈ s, 2 ^ i, geomSum_injective le_rfl⟩

/-- The field of the instance has `2 ^ 61 - 1` elements. -/
abbrev F := ZMod 2305843009213693951
instance : Coded F := ⟨ZMod.val, ZMod.val_injective _⟩
/-- A key has two coordinates. A profile says whether the signer is one for large groups. -/
abbrev T₀ : Sorts := { A := F, V := F × F, B := F, S := F, Prof := Bool, Name := ℕ }

instance : Coded (Com T₀) := ⟨fun K => code (K.setting.word, K.setting.profile, K.epoch, K.lines), by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩; simp +contextual⟩
instance : Coded Kind := ⟨fun | .whole => 0 | .own => 1 | .pairs => 2, by rintro (_ | _ | _) (_ | _ | _) <;> simp⟩
instance : Coded Role := ⟨fun r => code (r.index, r.new), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Invite T₀) := ⟨fun | .setup a b c => pr (code (a, b, c)) 0 | .rows a b c d e f => pr (code (c, a, b, d, e, f)) 1,
  by rintro (_ | _) (_ | _) <;> simp +contextual⟩
instance : Coded (Task T₀) := ⟨fun | .setup a b c => pr (code (a, b, c)) 0 | .rows a b c d => pr (code (a, b, c, d)) 1, by rintro (_ | _) (_ | _) <;> simp⟩
def codeKey : Key T₀ → ℕ
  | .own n => pr n 0 | .common => pr 0 1 | .kept p K j n => pr (code (K, p, j, n)) 2 | .stray p q k => pr (pr (codeKey k) (pr p q)) 3
  | .seed p n => pr (pr p n) 4 | .salts p => pr p 5 | .prf k l => pr (pr (codeKey k) l) 6 | .both a b => pr (pr (codeKey a) (codeKey b)) 7
instance : Coded (Key T₀) := ⟨codeKey, fun a => by
  induction a <;> intro b <;> cases b <;> simp +contextual [codeKey] <;> grind⟩
instance : Coded (Ct T₀) := ⟨fun x => code (x.secret, x.target), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Leaf T₀) := ⟨fun x => code (x.half, x.tagKey, x.ct, x.src, x.dst, x.ek), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Seal T₀) := ⟨fun | .honest s => pr (code s) 0 | .named s c => pr (code (s, c)) 1, by rintro (_ | _) (_ | _) <;> simp⟩
instance : Coded (Wrap T₀) := ⟨fun x => code (x.stream, x.keys), by rintro ⟨⟩ ⟨⟩; simp⟩
instance : Coded (Sheet T₀) := ⟨fun x => code (x.seals, x.rid, x.old, x.new, x.set, x.coin, x.rows, x.offset, x.key), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Genesis T₀) := ⟨fun x => code (x.kid, x.first, x.key, x.profile), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Request T₀) := ⟨fun x => code (x.names, x.K, x.asker, x.nonce, x.ct), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Answer T₀) := ⟨fun x => code (x.cells, x.claims, x.ct), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Order T₀) := ⟨fun x => code (x.source, x.su, x.gen, x.K, x.preparers, x.salts), by rintro ⟨⟩ ⟨⟩; simp +contextual⟩
instance : Coded (Entry T₀) := ⟨fun | .empty => pr 0 0 | .part w => pr (code w) 1 | .seals x => pr (code x) 2 | .vec v => pr (code v) 3,
  by rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp⟩
instance : Coded Tag := ⟨fun | .accept => 0 | .loaded => 1 | .other n => n + 2, by rintro (_ | _ | _) (_ | _ | _) <;> simp⟩
instance : Coded (Use T₀) := ⟨fun | .shift r => pr r 0 | .mask r => pr r 1 | .blind r v => pr (pr r v) 2 | .other n => pr n 3,
  by rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp⟩
instance : Coded (PairUse T₀) := ⟨fun | .pad r => pr r 0 | .verdict r v => pr (pr r v) 1 | .other n => pr n 2,
  by rintro (_ | _ | _) (_ | _ | _) <;> simp⟩

end KeyMoves.Witness
