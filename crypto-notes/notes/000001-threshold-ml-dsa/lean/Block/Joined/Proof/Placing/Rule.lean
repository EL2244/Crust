import Block.Joined.Proof.Placing.Ok
import Block.Joined.Proof.Placing.RuleFull
import MoulinUnaided.Proof.Placing.Rule
/-! # The table of squared ciphertexts is what the scan gives -/
noncomputable section
namespace Block.Joined.Placing
open Finset MoulinUnaided.Box Block.Joined.Layout
open MoulinUnaided.Proof.Placing (Numbers len low high left_eq tritNo_surj)
variable {k : Kind}

/-- Ciphertext `n` in runs of slots that are full (1), empty (0) or of either kind (2). -/
def tiles : Kind → ℕ → List (ℕ × ℕ)
  | .keygen, n => (MoulinUnaided.Proof.Placing.tiles .keygen).getD n []
  | .reshare, n => (MoulinUnaided.Proof.Placing.tiles .reshare).getD n []
  | .block, n =>
    if n < 126 then let z := if n % 6 < 4 then 1 else 0
      if n < 6 then [(1, 2946), (1, 982), (z, 161), (1, 12267), (z, 28)] else if n < 120 then [(1, 16356), (z, 28)]
      else [(1, 1363), (z, 15021)]
    else if n < 146 then [(1, 16384)]
    else if n < 150 then [(1, 4440), (if n = 147 ∨ n = 148 then 0 else 1, 11944)]
    else if n < 162 then let m := if n % 3 = 2 then 938 else 939
      (List.replicate 12 [(1, m), (0, 1363 - m)]).flatten ++ [(0, 28)]
    else if n < 324 then [(1, 16384)] else [(1, 1560), (0, 14824)]
def Tiled (f : Numbers) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | a, x :: l => (x.1 = 0 → Idle f a x.2) ∧ (x.1 = 1 → Full f a x.2) ∧ Tiled f (a + x.2) l
instance tiledDec (f : Numbers) : (a : ℕ) → (l : List (ℕ × ℕ)) → Decidable (Tiled f a l)
  | _, [] => isTrue trivial
  | a, x :: l => have := tiledDec f (a + x.2) l; by unfold Tiled; infer_instance
def signed (k : Kind) (n : ℕ) : Prop := (k.blind = 7040 ∧ k.tries = 0 ∧ (n = 3 ∨ n = 4)) ∨ k.tries ≠ 0 ∧ k.twinsAt ≤ n ∧ (n - k.twinsAt) % 2 = 0 ∧
  k.blind - k.spare < 16384 * ((n - k.twinsAt) / 2 + 1) ∧ 16384 * ((n - k.twinsAt) / 2) < k.blind - k.spare + 2816 * k.tries
instance (n : ℕ) : Decidable (signed k n) := by unfold signed; infer_instance
def bounded (k : Kind) : ℕ → Option (List ℕ × (ℕ × ℕ) × ℕ × ℕ)
  | 0 => some ([], (0, 0), 0, 0)
  | n + 1 => (bounded k n).bind fun x => let t := tiles k n; let c := x.2.2.1
    let lo := c + low t - max c k.plains; let hi := c + high t - max c k.plains
    if c = x.2.2.2 ∧ Tiled (fig k) (16384 * n) t ∧ len t = 16384 then
      if signed k n ∨ 5461 ≤ lo ∧ x.2.1.2 < k.needs then some (x.1 ++ [n], (x.2.1.1 + lo, x.2.1.2 + hi), c + low t, c + high t)
      else if hi < 5461 ∨ k.needs ≤ x.2.1.1 then some (x.1, x.2.1, c + low t, c + high t) else none
    else none
def Agrees (k : Kind) : Prop := ∃ x ∈ bounded k k.plainAt, k.squares.1 = x.1 ∧
  k.squares.2 = (k.needs - x.2.1.1 + 16383) / 16384 ∧ k.squares.2 = (k.needs - x.2.1.2 + 16383) / 16384
instance : Decidable (Agrees k) := by unfold Agrees; infer_instance
theorem agrees : Agrees k := by cases k <;> decide +kernel
open Classical
theorem tiled_count (l : List (ℕ × ℕ)) (a : ℕ) (h : Tiled (fig k) a l) :
    Nat.count k.Empty a + low l ≤ Nat.count k.Empty (a + len l) ∧ Nat.count k.Empty (a + len l) ≤ Nat.count k.Empty a + high l := by
  induction l generalizing a with
  | nil => simp [low, high, len]
  | cons x l ih =>
    obtain ⟨h0, h1, h2⟩ := h
    have i := ih _ h2
    have c := Nat.count_add k.Empty a x.2
    have u : Nat.count (fun i => k.Empty (a + i)) x.2 ≤ x.2 := Nat.count_le _
    have e0 (h : x.1 = 0) : Nat.count (fun i => k.Empty (a + i)) x.2 = x.2 :=
      Nat.count_iff_forall.2 fun i hi => empty_of (idle_all (h0 h) _ (by omega) (by omega)).1
    have e1 (h : x.1 = 1) : Nat.count (fun i => k.Empty (a + i)) x.2 = 0 :=
      Nat.count_iff_forall_not.2 fun i hi => not_empty (full_one (h1 h) _ (by omega) (by omega))
    simp only [low, high, len, List.map_cons, List.sum_cons, ← add_assoc] at i ⊢
    split_ifs with p q q
    · omega
    · have := e0 p; omega
    · have := e1 q; omega
    · omega
theorem signed_iff (n : ℕ) : k.Signed n ↔ signed k n := by
  have sp := spare_le (k := k)
  have at' (v : Coord) : k.address (.sign (.sg v)) / 16384 = k.twinsAt + 2 * ((k.blind + v - k.spare) / 16384) := by
    show k.twinAt _ 0 / 16384 = _
    rw [Kind.twinAt, if_neg (by omega)]; omega
  unfold Kind.Signed signed
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨hb, v, e⟩ | ⟨rfl, i, e⟩
    · have := block_lt v hb; rw [at'] at e; exact .inr (by omega)
    · rw [source_div] at e; exact .inl ⟨rfl, rfl, by omega⟩
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3, h4⟩
  · rcases k with _ | _ | _
    · obtain ⟨i, e⟩ := tritNo_surj (n := n - 3) (by omega)
      exact .inr ⟨rfl, i, by rw [source_div]; omega⟩
    · simp only [Kind.blind, Kind.tries] at h0 h1; omega
    · simp only [Kind.blind, Kind.tries] at h0; omega
  · refine .inl ?_
    rcases k with _ | _ | _
    · exact absurd rfl h0
    · have hb : Kind.block.tries = 238 := rfl
      rw [hb] at h4
      generalize Kind.block.blind = B at *; generalize Kind.block.spare = S at *
      obtain ⟨t, t1, t2, t3⟩ : ∃ t, t < 670208 ∧ 16384 * ((n - Kind.block.twinsAt) / 2) ≤ B - S + t ∧
          B - S + t < 16384 * ((n - Kind.block.twinsAt) / 2 + 1) :=
        ⟨16384 * ((n - Kind.block.twinsAt) / 2) - (B - S), by omega, by omega, by omega⟩
      refine ⟨rfl, ⟨t, t1⟩, ?_⟩
      rw [at']; dsimp only; omega
    · exact absurd rfl h0
theorem bounded_scan (n : ℕ) : ∀ x ∈ bounded k n, (k.scan n).1 = x.1 ∧ x.2.1.1 ≤ (k.scan n).2 ∧
    (k.scan n).2 ≤ x.2.1.2 ∧ x.2.2.1 ≤ Nat.count k.Empty (16384 * n) ∧ Nat.count k.Empty (16384 * n) ≤ x.2.2.2 := by
  induction n with
  | zero => rintro _ ⟨⟩; simp [Kind.scan]
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih y hy
    dsimp only at hx
    split_ifs at hx with h0 h1 h2
    all_goals
      obtain rfl := Option.some.inj hx
      have t := tiled_count _ _ h0.2.1
      rw [h0.2.2, ← mul_add_one] at t
      have l : k.left n = Nat.count k.Empty (16384 * (n + 1)) - max (Nat.count k.Empty (16384 * n)) k.plains :=
        (left_eq k.Empty _ _ _).trans (by rw [mul_add_one])
      have c := h0.1
      simp only [Kind.scan, signed_iff]
    · rw [if_pos (h1.imp_right fun h => by omega), i1]
      exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, by omega, by omega⟩
    · rw [if_neg fun h => h.elim (fun s => h1 (.inl s)) fun h => by omega]
      exact ⟨i1, i2, i3, by omega, by omega⟩
theorem ruled : Ruled := fun k => by
  obtain ⟨x, hx, a1, a2, a3⟩ := agrees (k := k)
  obtain ⟨b1, b2, b3, -⟩ := bounded_scan _ x hx
  exact Prod.ext (a1.trans b1.symm) (by dsimp only; omega)
end Block.Joined.Placing
