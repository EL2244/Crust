import RobustTables.Statement.Batches.Translator
import MoulinTables.Witness.Engine.Controls

/-! # Controls on the program of a robust batch -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common hiding square
open Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinCores.Circuits (square root)
open RobustTools.Extra (Robust)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (o : Request F) (L : F.Layout C C')

/-! ## Odd replies at squares -/
theorem parity_even {n : ℕ} (θ : ZMod (2 ^ (n + 1))) : parity (even θ) = 0 := by
  rw [even, Proof.parity_eq, map_sub, map_natCast, ← Proof.parity_eq, parity, ZMod.natCast_mod, sub_self]
/-- **An odd reply has no root, and the even number below it has one.** The map `root` finds this root, and `-1 - 2 root` is a unit. A true square is read as it is. -/
theorem odd_reply {n : ℕ} (θ : ZMod (2 ^ (n + 1))) : (parity θ = 1 → even θ = θ - 1 ∧ ∀ ϱ, square ϱ ≠ θ) ∧
    square (root (even θ)) = even θ ∧ IsUnit (-1 - 2 * root (even θ)) ∧ ∀ ϱ, square ϱ = θ → even θ = θ := by
  have h : ∃ r, parity r = 0 ∧ square r = even θ := let ⟨r, a, b⟩ := Proof.exists_root _ (parity_even θ) 0; ⟨r, b, a⟩
  refine ⟨fun odd => ⟨?_, fun ϱ e => ?_⟩, by rw [root, dif_pos h]; exact h.choose_spec.2, ?_, fun ϱ e => ?_⟩
  · rw [even, (ZMod.natCast_eq_one_iff_odd.1 odd |> Nat.odd_iff.1), Nat.cast_one]
  · exact absurd ((Proof.parity_square ϱ).symm.trans (e ▸ odd)) (by decide)
  · have nil : IsNilpotent (2 * root (even θ)) := ⟨n + 1, by
      rw [mul_pow, show (2 : ZMod (2 ^ (n + 1))) ^ (n + 1) = 0 by exact_mod_cast ZMod.natCast_self (2 ^ (n + 1)), zero_mul]⟩
    rw [show -1 - 2 * root (even θ) = -(2 * root (even θ) + 1) by ring]
    exact nil.isUnit_add_one.neg
  · have : parity θ = 0 := e ▸ Proof.parity_square ϱ
    rw [even, Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 this), Nat.cast_zero, sub_zero]
/-- **Control.** On an odd reply at a square that is in use, the public test of the base fails after round 1, so a party would stop there. The robust program lets it go on. -/
theorem odd_stops_base {r : F.Root} (hr : o.Has r.item) (e : F.Values) (odd : parity (e (.square r)) = 1) :
    (let P := o.toOrder.program L; ¬ P.test 1 (P.pub (P.before 2 e))) ∧ let P := o.program L; ∀ k, P.test k (P.pub (P.before (k + 1) e)) := by
  refine ⟨fun t => ?_, fun _ => trivial⟩
  have role : (o.toOrder.program L).role (.square r) = .opened _ (MoulinCores.Run.squared (rootWire r)) .fixed := if_pos hr
  have round : (o.toOrder.program L).round (.square r) = 1 := if_pos hr
  have := t rfl r
  simp only [Program.pub, role, Program.before, round, Nat.one_lt_ofNat, if_true] at this
  exact absurd (this.symm.trans odd) (by decide)

/-! ## Bare and covered places -/
/-- The place is a lifted bit or `e_o`, and its item is in use. -/
def Bare (x : F.Spot) : Prop := o.Has x.item ∧ ((∃ l, x = .lifted l) ∨ ∃ a, x = .difference a)
theorem bare_iff (x) : (o.program L).Opens x .bare ↔ Bare o x := by
  refine ⟨fun ⟨S, φ, h⟩ => ?_, fun ⟨h, k⟩ => ?_⟩
  · change o.role L x = _ at h
    cases x <;> simp only [Request.role, Order.role] at h <;> (try split_ifs at h with z) <;> cases h
    exacts [⟨z, .inl ⟨_, rfl⟩⟩, ⟨z, .inr ⟨_, rfl⟩⟩]
  · rcases k with ⟨l, rfl⟩ | ⟨a, rfl⟩ <;> exact ⟨_, _, if_pos h⟩
theorem sealed_iff (P : (F.setting C C').Program) (sums : ∀ x S t w c b, P.role x ≠ .sum S t w c b) : P.Sealed ↔ ∀ x, ¬ P.Opens x .bare := by
  refine forall_congr' fun x => ?_
  have := sums x
  unfold Program.Opens
  generalize P.role x = r at this ⊢
  rcases r with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | _ <;> first | exact absurd rfl (this _ _ _ _ _) | simp
theorem no_sum (x S t w c b) : (o.program L).role x ≠ .sum S t w c b := fun h => by
  change o.role L x = _ at h
  cases x <;> simp only [Request.role, Order.role] at h <;> (try split_ifs at h) <;> cases h
/-- The program in which the bare places among `S` are marked as covered. -/
def marked (S : Set F.Spot) : (F.setting C C').Program := { o.program L with
  role := fun x => match (o.program L).role x with | .opened T φ .bare => .opened T φ (if x ∈ S then .covered else .bare) | r => r }
theorem marked_opens (S : Set F.Spot) (x) : ((marked o L S).Opens x .bare ↔ Bare o x ∧ x ∉ S) ∧ (Bare o x → x ∈ S → (marked o L S).Opens x .covered) := by
  rw [← bare_iff o L]
  unfold Program.Opens marked
  dsimp only
  generalize (o.program L).role x = r
  rcases r with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | _ <;> by_cases h : x ∈ S <;> simp [h]
/-- **Control.** Let `e_o` or a lifted bit that is in use be marked as covered. If a bare place is left, the program is not sealed and breaks the rule of the engine that only sealed programs
have covered places, under each matching. If none is left, the program is sealed, and so it is no program of a robust batch. -/
theorem covered_fails (S : Set F.Spot) {x} (hx : Bare o x) (hS : x ∈ S) :
    ((∃ y, Bare o y ∧ y ∉ S) → ¬ (marked o L S).Sealed ∧ ∀ M, ¬ (marked o L S).Unread M) ∧
    ((∀ y, Bare o y → y ∈ S) → (marked o L S).Sealed ∧ ¬ Robust (marked o L S)) := by
  have sums (y T t w c b) : (marked o L S).role y ≠ .sum T t w c b := by
    have := no_sum o L y T t w c b
    unfold marked
    dsimp only
    generalize (o.program L).role y = r at this ⊢
    rcases r with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | _ <;> first | exact this | nofun
  refine ⟨fun ⟨y, hy⟩ => ?_, fun all => ?_⟩
  · have n : ¬ (marked o L S).Sealed := fun s => (sealed_iff _ sums).1 s y ((marked_opens o L S y).1.2 hy)
    exact ⟨n, fun M u => n (u.2 x ((marked_opens o L S x).2 hx hS))⟩
  · have s := (sealed_iff _ sums).2 fun y hy => let h := (marked_opens o L S y).1.1 hy; h.2 (all y h.1)
    exact ⟨s, fun r => r.1 s⟩
/-- **The premises of this control are met.** A request that fits has a bare place, and one with a kit has `e_o` beside a lifted bit. -/
theorem bare_met (fits : o.Fits) : (∃ x, Bare o x) ∧ (0 < o.kits → ∃ a l, Bare o (.difference a) ∧ Bare o (.lifted l)) := by
  obtain ⟨⟨n, k, -⟩, -, h⟩ := fits
  have kit (h : 0 < o.kits) : Bare o (.difference ⟨0, h.trans_le k⟩) ∧ Bare o (.lifted (.low ⟨0, h.trans_le k⟩ 0)) := ⟨⟨h, .inr ⟨_, rfl⟩⟩, h, .inl ⟨_, rfl⟩⟩
  refine ⟨h.elim (fun h => ⟨.lifted (.wide ⟨0, h.trans_le n⟩ 0 0), h, .inl ⟨_, rfl⟩⟩) fun h => ⟨_, (kit h).1⟩, fun h => ⟨_, _, kit h⟩⟩
/-- **Control.** A batch of coins alone is sealed, and so it is no program of a robust batch. The rules refuse each string that holds it. -/
theorem coins_sealed (n : o.nonces = 0) (k : o.kits = 0) : (o.program L).Sealed ∧ ¬ Robust (o.program L) ∧
    ∀ (X : Rules F C C') s, X.decode s = some o → X.profile.parse (.inr s) = none := by
  have s : (o.program L).Sealed := (sealed_iff _ (no_sum o L)).2 fun x hx => by
    have := ((bare_iff o L x).1 hx).1
    unfold Order.Has at this
    split_ifs at this <;> omega
  refine ⟨s, fun r => r.1 s, fun X t h => ?_⟩
  have : ¬ o.Fits := fun f => by have := f.2.2; omega
  simp [Rules.profile, Rules.request, h, this]

end RobustTables.Batch.Witness
