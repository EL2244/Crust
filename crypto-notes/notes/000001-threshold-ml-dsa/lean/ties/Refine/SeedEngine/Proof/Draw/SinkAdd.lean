import Refine.SeedEngine.Proof.Draw.SinkBits
/-! # Sums of strings modulo 2^64 -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The sum for string n, modulo 2^64. -/
def pairAt (p : draw.Pair) (n : ℕ) : ZMod (2 ^ 64) := (roomAt (if n % 2 = 0 then p.low else p.high) (n / 2)).val
def PairOk (p : draw.Pair) (len : ℕ) : Prop := RoomOk p.low len ∧ RoomOk p.high len
/-- The sums have room for len words, and the plain ones only if OWN is set. -/
def SumsOk {OWN : Bool} (s : draw.Sums OWN) (len : ℕ) : Prop := PairOk s.weighed len ∧ PairOk s.plain (if OWN then len else 0)
/-- The pair p' is p with d added. -/
def PairAdds (p p' : draw.Pair) (len : ℕ) (d : ℕ → ZMod (2 ^ 64)) : Prop := PairOk p' len ∧ ∀ n < 2 * len, pairAt p' n = pairAt p n + d n
/-- The sums s' are s with d added, times the weight and plain. -/
def Adds {OWN : Bool} (s s' : draw.Sums OWN) (len : ℕ) (d : ℕ → ZMod (2 ^ 64)) : Prop := SumsOk s' len ∧ s'.weight = s.weight ∧
  ∀ n < 2 * len, pairAt s'.weighed n = pairAt s.weighed n + d n * s.weight.val ∧ (OWN = true → pairAt s'.plain n = pairAt s.plain n + d n)
variable {OWN : Bool} {len : ℕ}

theorem Adds.trans {s s' s'' : draw.Sums OWN} {d d' e} (h : Adds s s' len d) (h' : Adds s' s'' len d') (he : ∀ n < 2 * len, e n = d n + d' n) :
    Adds s s'' len e := ⟨h'.1, h'.2.1.trans h.2.1, fun n hn => ⟨by rw [(h'.2.2 n hn).1, (h.2.2 n hn).1, h.2.1, he n hn]; ring,
      fun o => by rw [(h'.2.2 n hn).2 o, (h.2.2 n hn).2 o, he n hn]; ring⟩⟩
theorem Adds.congr {s s' : draw.Sums OWN} {d e} (h : Adds s s' len d) (he : ∀ n < 2 * len, e n = d n) : Adds s s' len e :=
  ⟨h.1, h.2.1, fun n hn => he n hn ▸ h.2.2 n hn⟩

theorem cell_add (W : Words64) (r : draw.Room) (h : RoomOk r len) (i : Usize) (hi : i.val < len) (x : U64) {β : Type} {f : draw.Room → Result β}
    {post : β → Prop} (hf : ∀ r', RoomOk r' len →
      (∀ w < len, ((roomAt r' w).val : ZMod (2 ^ 64)) = (roomAt r w).val + if w = i.val then (x.val : ZMod (2 ^ 64)) else 0) → f r' ⦃ post ⦄) :
    (do let (sum, back) ← draw.Room.part r i 1#usize
        let i1 ← Slice.index_usize sum 0#usize
        let i2 ← lift (core.num.U64.wrapping_add i1 x)
        let sum1 ← Slice.update sum 0#usize i2
        f (back sum1)) ⦃ post ⦄ := by
  step with room_part_spec W r h i 1#usize (by simp; omega) as ⟨sum, back, l, g, b⟩
  have l : sum.val.length = 1 := l
  step with Residue.slice_at_spec sum 0#usize (by simp [l]) as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨s1, h3⟩
  obtain ⟨b1, b2⟩ := b s1 (by simp [h3, l])
  refine hf _ b1 fun w hw => ?_
  rw [b2 w hw]
  by_cases c : w = i.val
  · subst c
    have := g 0 (by simp)
    rw [if_pos (by simp), if_pos rfl, Nat.sub_self, show s1.val[0]! = i2 by rw [h3]; simp_lists, h2, cast_add, h1]
    exact congrArg (fun y : U64 => (y.val : ZMod (2 ^ 64)) + x.val) this
  · rw [if_neg (by simp; omega), if_neg c, add_zero]

theorem pair_add_spec (W : Words64) (p : draw.Pair) (h : PairOk p len) (j : Usize) (hj : j.val < 2 * len) (x : U64) :
    draw.Pair.add p j x ⦃ p' => PairAdds p p' len fun n => if n = j.val then x.val else 0 ⦄ := by
  unfold draw.Pair.add
  step as ⟨b, hb⟩
  split
  · rename_i c
    have c : j.val % 2 = 0 := by simpa [hb] using c
    step as ⟨i, hi⟩
    refine cell_add W p.low h.1 i (by omega) x (f := fun r => ok { p with low := r }) fun r h1 h2 => ?_
    refine (spec_ok _).2 (And.intro ⟨h1, h.2⟩ fun n hn => ?_)
    unfold pairAt
    by_cases e : n % 2 = 0
    · simp only [if_pos e]; rw [h2 _ (by omega)]; exact congrArg _ (if_congr (by omega) rfl rfl)
    · simp only [if_neg e]; rw [if_neg (by omega), add_zero]
  · rename_i c
    have c : ¬ j.val % 2 = 0 := by simpa [hb] using c
    step as ⟨i, hi⟩
    refine cell_add W p.high h.2 i (by omega) x (f := fun r => ok { p with high := r }) fun r h1 h2 => ?_
    refine (spec_ok _).2 (And.intro ⟨h.1, h1⟩ fun n hn => ?_)
    unfold pairAt
    by_cases e : n % 2 = 0
    · simp only [if_pos e]; rw [if_neg (by omega), add_zero]
    · simp only [if_neg e]; rw [h2 _ (by omega)]; exact congrArg _ (if_congr (by omega) rfl rfl)

theorem sums_add_spec (W : Words64) (s : draw.Sums OWN) (h : SumsOk s len) (j : Usize) (hj : j.val < 2 * len) (x : U64) :
    draw.Sums.add s j x ⦃ s' => (Adds s s' len fun n => if n = j.val then x.val else 0) ∧ s'.refused = s.refused ⦄ := by
  unfold draw.Sums.add
  step as ⟨i, hi⟩
  have hi : i.val = s.weight.val := by rw [hi]; scalar_tac
  step as ⟨i1, h1⟩
  step with pair_add_spec W s.weighed h.1 j hj as ⟨p, p0⟩
  obtain ⟨p1, p2⟩ := p0
  have p3 : ∀ n < 2 * len, pairAt p n = pairAt s.weighed n + (if n = j.val then (x.val : ZMod (2 ^ 64)) else 0) * s.weight.val := fun n hn => by
    rw [p2 n hn, h1, cast_mul, hi, ite_mul, zero_mul]
  split
  · rename_i o
    have h2 := h.2
    rw [if_pos o] at h2
    step with pair_add_spec W s.plain h2 j hj as ⟨p', q0⟩
    obtain ⟨q1, q2⟩ := q0
    exact ⟨⟨p1, by rwa [if_pos o]⟩, rfl, fun n hn => ⟨p3 n hn, fun _ => q2 n hn⟩⟩
  · rename_i o
    exact (spec_ok _).2 ⟨⟨⟨p1, h.2⟩, rfl, fun n hn => ⟨p3 n hn, fun c => absurd c o⟩⟩, rfl⟩

end Refine.SeedEngine.Batch.Proof.Draw
