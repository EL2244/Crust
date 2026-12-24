import Refine.MoulinSealed.Statement.Party
import Rust.Std.Spec
import Refine.MoulinCore.Proof.Encode.Math
/-! # Two points of the layer read two inputs -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof
variable {G : Setup} (R : Reading G)

theorem le_inj {k m n : ℕ} (hm : m < 256 ^ k) (hn : n < 256 ^ k) (e : MoulinMajority.le k m = MoulinMajority.le k n) : m = n := by
  have := congrArg Rust.number e
  rwa [show MoulinMajority.le k m = Rust.le k m from rfl, show MoulinMajority.le k n = Rust.le k n from rfl, Rust.number_le, Rust.number_le, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt hn] at this
theorem rows_inj {α : Type} {n : ℕ} {f g : α → Fin n → Fin 256} : ∀ {l : List α},
    (l.flatMap fun j => List.ofFn (f j)) = l.flatMap (fun j => List.ofFn (g j)) → ∀ j ∈ l, f j = g j
  | [], _, _, h => nomatch h
  | a :: l, e, j, h => by
    obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
    rcases List.mem_cons.1 h with rfl | h
    exacts [List.ofFn_injective e₁, rows_inj e₂ j h]
def names : List String := ["sealed draw", "sealed nonce", "sealed secret", "sealed seed", "view tag", "failed tag", "sealed tag hash", "view stream",
  "failed stream", "private"]
theorem label_inj : ∀ s ∈ names, ∀ t ∈ names, label s = label t → s = t := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem apart : Apart R := by
  rintro ⟨hd, hp, hl⟩ x y sx sy ne e
  have num {a b} (ha : a ∈ R.listed) (hb : b ∈ R.listed) (e : R.num a = R.num b) : a = b :=
    (hd a ha).2.2 b hb (.inl (le_inj (k := 2) (hd a ha).1 (hd b hb).1 e))
  have nl (a) : (R.num a).length = 2 := by simp [Reading.num, MoulinMajority.le]
  have l8 (n) : (MoulinMajority.le 8 n).length = 8 := by simp [MoulinMajority.le]
  have lab {s t} (e : label s = label t) (hs : s ∈ names := by simp [names]) (ht : t ∈ names := by simp [names]) : s = t := label_inj s hs t ht e
  have rows (f : Party G → Dig) : (R.listed.flatMap fun j => List.ofFn (f j)).length ≤ 2 ^ 14 := by
    rw [List.length_flatMap]; simp; omega
  have lv : (label "view").length ≤ 64 := by decide +kernel
  have enc {p q : List Bytes} (e : encode p = encode q) (hp : Code.ShortParts p) (hq : Code.ShortParts q) : p = q := Code.encode_inj hp hq e
  rcases x with (_ | _ | _ | _ | ⟨h, t, s⟩) | ⟨k, _ | _ | ⟨_ | _, a, b, v⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ <;> try exact (ne rfl).elim
  all_goals
    rcases y with (_ | _ | _ | _ | ⟨h', t', s'⟩) | ⟨k', _ | _ | ⟨_ | _, a', b', v'⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ <;>
      simp only [Reading.input, Option.some.injEq, reduceCtorEq, Fun.hash.injEq, Fun.g.injEq, Fun.prf.injEq, markLabel, coverLabel] at e <;>
      try (first | exact absurd (lab e.2.1) (by simp) | exact absurd (lab e.1) (by simp))
  all_goals simp only [Small, Alike] at sx sy ⊢
  · have q := enc e (by simp only [Code.short_cons, List.length_ofFn]; exact ⟨by omega, by omega, by omega, (rows _).trans_lt (by norm_num), Code.short_nil⟩)
      (by simp only [Code.short_cons, List.length_ofFn]; exact ⟨by omega, by omega, by omega, (rows _).trans_lt (by norm_num), Code.short_nil⟩)
    simp only [List.cons.injEq, List.ofFn_inj] at q
    exact ⟨q.2.1, q.2.2.1, rows_inj q.2.2.2.1⟩
  · have z (o : Option Mark) : (o.elim [] List.ofFn).length = if o.isSome then 48 else 0 := by cases o <;> simp
    have q := enc e.2 (by simp only [Code.short_cons, List.length_append, z]; exact ⟨by split <;> omega, Code.short_nil⟩)
      (by simp only [Code.short_cons, List.length_append, z]; exact ⟨by split <;> omega, Code.short_nil⟩)
    intro same
    obtain ⟨q₁, q₂⟩ := List.append_inj' (List.cons.inj q).1 (by rw [z, z, same])
    refine ⟨q₁, ?_⟩
    rcases s with _ | s <;> rcases s' with _ | s' <;> first | rfl | exact congrArg some (List.ofFn_injective q₂) | cases same
  iterate 2
    have q := Code.encode_inj_of_lengths (by simp [nl]) e.2.2
    simp only [List.cons.injEq, List.ofFn_inj] at q e
    rw [e.1, num sx.1 sy.1 q.1, num sx.2 sy.2 q.2.1, q.2.2.1]
  · have q := Code.encode_inj_of_lengths (by simp [l8]) e.2.2
    simp only [List.cons.injEq, List.ofFn_inj] at q e
    rw [e.1, Prod.ext (le_inj (k := 8) sx sy q.2.1) q.2.2.1]
  iterate 2
    have q := enc e.2.2 (by simp only [Code.short_cons, l8]; have := (hd _ sx.1).2.1; exact ⟨by omega, by omega, Code.short_nil⟩)
      (by simp only [Code.short_cons, l8]; have := (hd _ sy.1).2.1; exact ⟨by omega, by omega, Code.short_nil⟩)
    simp only [List.cons.injEq, List.ofFn_inj] at q e
    rw [e.1, (hd _ sx.1).2.2 _ sy.1 (.inr q.1), le_inj (k := 8) sx.2 sy.2 q.2.1]
  · have q := Code.encode_inj_of_lengths (by simp [nl]) e.2.2
    simp only [List.cons.injEq, List.ofFn_inj] at q e
    rw [e.1, q.1, num sx sy q.2.1]
  · have q := Code.encode_inj_of_lengths (by simp [nl]) e.2
    simp only [List.cons.injEq, List.ofFn_inj] at q
    rw [q.1, num sx.1 sy.1 q.2.1, num sx.2 sy.2 q.2.2.1, q.2.2.2.1]
  all_goals
    have q := Code.encode_inj_of_lengths (by simp [nl]) e.2
    simp only [List.cons.injEq, List.ofFn_inj] at q
    rw [q.1, q.2.1, num sx sy q.2.2.1]
end Refine.MoulinSealed
