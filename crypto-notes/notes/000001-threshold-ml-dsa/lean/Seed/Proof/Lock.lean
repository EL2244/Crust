import Seed.Proof.LockTimelock
/-! # The second world of the lock is toTimelock's, path by path, and the claim -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Lk
open Classical Common Seed.Keys Function
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)

/-- Draws that the lock does not read, which make its draws as many as those of toTimelock under the seal's game. -/
abbrev Spare (Lb C : Type) := ((Fin 8224 → Zp) × (Fin 44 → Zp)) × (Timelock.Word × Bool × Timelock.Tables Lb C) × (Fin 205 → Zp)
abbrev Wide (p : Setup Zp S U V P) (K Y Lb C : Type) := p.LockDraws K Y Lb C × Spare Lb C

def regroup : Wide p K Y Lb C ≃ Both p K Y Lb C where
  toFun z := ((z.2.1.1, z.2.1.2, z.1.2.2), z.1.1, (z.1.2.1, z.2.2.1), z.2.2.2)
  invFun y := ((y.2.1, y.2.2.1.1, y.1.2.2), (y.1.1, y.1.2.1), y.2.2.1.2, y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tail τ with o in its first 205 places. -/
def setTail {v : V} (τ : p.Tail v) (o : Fin 205 → Zp) : p.Tail v := fun i => if h : i.val < 205 then o ⟨i, h⟩ else τ i
theorem tail_set {v : V} (hv : 205 ≤ p.t v) (τ : p.Tail v) (o : Fin 205 → Zp) : tail205 p (setTail τ o) = o := by
  funext i
  have h : i.val < p.t v := lt_of_lt_of_le i.isLt hv
  simp [tail205, setTail, h, i.isLt]
theorem set_back {v : V} (τ : p.Tail v) (o : Fin 205 → Zp) : setTail (setTail τ o) (tail205 p τ) = τ := by
  funext i
  by_cases h : i.val < 205 <;> simp [tail205, setTail, h, i.isLt]

/-- pack s of the key that the values give, or zeros. -/
def pk (r : (Fin 8224 → Zp) × (Fin 44 → Zp)) : Fin 205 → Zp := ((secret r.1).map fun y => pack (y 0)).getD 0
def withTail (ω : p.Draws K Y) (s : S) (v : V) (τ : p.Tail v) : p.Draws K Y :=
  { ω with freshTail := update ω.freshTail s (update (ω.freshTail s) v τ) }

/-- For the named row (s, v): its values trade places with the spare ones, and its offset with the fresh tail. -/
def turn (s : S) (v : V) (z : Wide p K Y Lb C) : Wide p K Y Lb C :=
  ((withTail z.1.1 s v (setTail (z.1.1.freshTail s v) z.2.2.2), update z.1.2.1 s (update (z.1.2.1 s) v z.2.1), z.1.2.2),
    z.1.2.1 s v, z.2.2.1, pk (z.1.2.1 s v) - tail205 p (z.1.1.freshTail s v))
def back (s : S) (v : V) (z : Wide p K Y Lb C) : Wide p K Y Lb C :=
  ((withTail z.1.1 s v (setTail (z.1.1.freshTail s v) (pk z.2.1 - z.2.2.2)), update z.1.2.1 s (update (z.1.2.1 s) v z.2.1),
    z.1.2.2), z.1.2.1 s v, z.2.2.1, tail205 p (z.1.1.freshTail s v))
theorem back_turn {s : S} {v : V} (hv : 205 ≤ p.t v) (z : Wide p K Y Lb C) : back s v (turn s v z) = z := by
  obtain ⟨⟨ω, rows, rest⟩, r, j, o⟩ := z
  simp [back, turn, withTail, set_back, tail_set hv]

theorem reply_withTail (g : p.State K) (ω : p.Draws K Y) (s : S) (v : V) (τ : p.Tail v) (y : p.Call K) :
    reply g true (withTail ω s v τ) y = reply g true ω y := by
  cases y <;> rfl
theorem point_withTail (ω : p.Draws K Y) (s : S) (v : V) (τ : p.Tail v) (s' : S) (D : p.Deal) (v' : V) (j : Zp) :
    point (withTail ω s v τ) s' D v' j = point ω s' D v' j := rfl

/-- The map of the draws on a path. -/
def pathMap (xs : List (p.LockCall K Lb C)) (z : Wide p K Y Lb C) : Both p K Y Lb C :=
  regroup (match (aft keyed xs).named with | none => z | some (s, v) => turn s v z)

theorem pathMap_injective (ht : ∀ v, keyed v → 205 ≤ p.t v) (xs : List (p.LockCall K Lb C)) :
    Injective (pathMap (Y := Y) keyed xs) := by
  intro z z' h
  have h := regroup.injective h
  cases hn : (aft keyed xs).named with
  | none => simpa only [hn] using h
  | some y =>
    obtain ⟨s, v⟩ := y
    simp only [hn] at h
    have hv := ht v ((aft_inv xs).2 _ hn).2
    rw [← back_turn (s := s) hv z, h, back_turn hv]

theorem pathMap_bit (xs : List (p.LockCall K Lb C)) (z : Wide p K Y Lb C) :
    (pathMap keyed xs z).1.2.2.2.1 = z.1.2.2.2.1 := by
  unfold pathMap
  cases (aft keyed xs).named with
  | none => rfl
  | some y => rfl

theorem keys_named (σ : p.LockState K Lb) (s : S) (v : V) :
    (lockStep keyed (.keys s v : p.LockCall K Lb C) σ).named = σ.named := by
  simp only [lockStep]; split_ifs <;> rfl

theorem pathMap_reply (xs : List (p.LockCall K Lb C)) (z : Wide p K Y Lb C) (x : p.LockCall K Lb C)
    (ys : List (p.LockCall K Lb C)) (hs : x :: ys <:+ xs) :
    sealRep k keyed (pathMap keyed xs z) ys x = midRep k keyed false z.1 ys x := by
  have hy : ys <:+ xs := (List.suffix_cons x ys).trans hs
  unfold pathMap sealRep midRep
  cases hn : (aft keyed xs).named with
  | none =>
    have h0 : (aft keyed ys).named = none := by
      cases e : (aft keyed ys).named with
      | none => rfl
      | some y => rw [named_stays hy e] at hn; cases hn
    cases x with
    | game y => cases y <;> rfl
    | name s v => rfl
    | keys s v =>
      simp only [sealReply, mid, lockReply, tailAt, keys_named, h0, reduceCtorEq, false_and, and_false, if_false]
      rfl
    | «seal» u =>
      simp only [sealReply, mid, lockReply, lockStep, h0, Option.isSome_none]
      cases u <;> rfl
  | some y =>
    obtain ⟨s, v⟩ := y
    have h0 : (aft keyed ys).named = none ∨ (aft keyed ys).named = some (s, v) := by
      cases e : (aft keyed ys).named with
      | none => exact .inl rfl
      | some y => rw [named_stays hy e] at hn; exact .inr hn
    cases x with
    | game y => cases y <;> rfl
    | name s' v' => rfl
    | keys s' v' =>
      by_cases he : (s', v') = (s, v)
      · cases he
        have hk : keyed v := ((aft_inv xs).2 _ hn).2
        rcases h0 with h0 | h0
        · have hu := named_unshown hs hn
          rw [aft_cons] at hu
          simp only [sealReply, mid, lockReply, keys_named, h0, reduceCtorEq, false_and, or_false, hu, and_false, if_false]
        · have hst : lockStep keyed (.keys s v : p.LockCall K Lb C) (aft keyed ys) = aft keyed ys := by
            simp only [lockStep, h0, or_true, if_true]
          simp only [sealReply, mid, hst, h0, hk, and_self, or_true, if_true, tailAt, regroup, turn, Equiv.coe_fn_mk,
            Timelock.keyOf, rowKey, pk]
          generalize secret (z.1.2.1 s v).1 = o
          cases o <;> simp only [Option.map_none, Option.map_some, Option.getD_some, Timelock.Kem.keyOf]
      · have hne : (aft keyed ys).named ≠ some (s', v') := by
          rcases h0 with h0 | h0 <;> rw [h0]
          · simp
          · exact fun e => he (Option.some.inj e).symm
        have hr : update z.1.2.1 s (update (z.1.2.1 s) v z.2.1) s' v' = z.1.2.1 s' v' := by
          by_cases e : s' = s
          · subst e
            rw [update_self, update_of_ne fun e' => he (by rw [e'])]
          · rw [update_of_ne e]
        simp only [sealReply, mid, lockReply, tailAt, keys_named, hne, false_and, and_false, if_false, regroup, turn,
          Equiv.coe_fn_mk, rowKey, hr, point_withTail]
    | «seal» u =>
      rcases h0 with h0 | h0
      · simp only [sealReply, mid, lockReply, lockStep, h0, Option.isSome_none]
        cases u <;> rfl
      · simp only [sealReply, mid, lockReply, lockStep, h0, Option.isSome_some, if_true]
        rfl

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]

theorem second_eq (ht : ∀ v, keyed v → 205 ≤ p.t v) (𝒜 : p.LockAdversary K Y Lb C) :
    play Safe false (toGame k keyed 𝒜) (fun b _ _ => b = true) = Timelock.win k (toTimelock k keyed 𝒜) := by
  have f1 : Finite (Spare Lb C) := inferInstance
  have f2 : Finite (Wide p K Y Lb C) := Finite.instProd
  let I1 : Fintype (Wide p K Y Lb C) := .ofFinite _
  have f3 : Finite (Both p K Y Lb C) := Finite.of_equiv _ regroup
  let I2 : Fintype (Both p K Y Lb C) := .ofFinite _
  rw [toGame_eq, toTimelock_eq k keyed I2,
    ← Tree.prob_comp (Equiv.refl (Wide p K Y Lb C)) (midRep k keyed false) 𝒜 fun b d _ => b = d.2.2.2.1]
  exact Tree.prob_eq_of_paths (Fintype.card_congr regroup) (pathMap keyed) (pathMap_injective keyed ht)
    (pathMap_reply k keyed) (fun b z => b = z.1.2.2.2.1) (fun b z => b = z.1.2.2.2.1)
    (fun b z xs => by rw [pathMap_bit]) 𝒜
end Lk

variable {S U V P K Y Lb C : Type} {p : Setup Keys.Zp S U V P} [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb]
/-- The lock's advantage is at most the sum of its two reductions' advantages. -/
theorem lockClaim (k : Timelock.Kem C) (keyed : V → Prop) : LockClaim (p := p) (K := K) (Y := Y) (Lb := Lb) k keyed := by
  intro ht 𝒜
  rw [Lk.lockWin_eq, ← Lk.toGame_eq, ← Lk.second_eq k keyed ht]
  exact abs_sub_le _ _ _
end Seed.Setup
