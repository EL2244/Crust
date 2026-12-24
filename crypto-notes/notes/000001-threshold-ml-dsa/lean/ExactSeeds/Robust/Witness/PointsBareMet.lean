import ExactSeeds.Robust.Witness.PointsBare
import ExactSeeds.Robust.Witness.IdealPlay
import ExactSeeds.Robust.Proof.Premises
/-! # One slot for bare places: the control beside the rule, and its premises -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open Shares (Rg Wire)
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {t₀ : Vec 6 Fq} {u : G.Sight} {a : Fin G.most} {k : Fin (6 * 256)} {n : G.Sl} {P : Finset G.H}

/-- The list of values with the first coefficient of each kept part raised by one. -/
def Dealt.raised (d : Dealt G) : Dealt G :=
  ⟨fun | .long, .kept x i => d.val .long (.kept x i) + (if i = 0 then 1 else 0 : Fq) | c, w => d.val c w, d.named⟩
theorem response_raised (s : G.Seen) (d : Dealt G) (t : G.Streams) : d.raised.response A s t = d.response A s t + Pi.single 0 1 := by
  have e (d : Dealt G) (i) : d.response A s t i = s.nonce (d.hand t s) i + scale s.c (fun i => d.val .long (.key₁ i)) i := by
    show (0 : Fq) + (s.nonce (d.hand t s) i + scale s.c (fun i => d.val .long (.key₁ i)) i) + 0 - 0 = _
    rw [zero_add, add_zero, sub_zero]
  funext i
  rw [Pi.add_apply, e, e, add_right_comm]
  refine congrArg₂ (· + ·) ?_ rfl
  unfold Seen.nonce
  split_ifs with h
  · show (d.val .long (.kept s.kept ⟨i, h⟩) + (if (⟨i, h⟩ : Fin (3 * 256)) = 0 then 1 else 0) : Fq) = d.val .long (.kept s.kept ⟨i, h⟩) + _
    rw [Pi.single_apply]
    exact congrArg _ (if_congr (by rw [Fin.ext_iff, Fin.ext_iff]; rfl) rfl rfl)
  · rw [Pi.single_eq_of_ne (fun z => h (by rw [z]; decide)), add_zero]; rfl
/-- **Control beside the rule.** Take a view at Low, a place where the first column of the matrix is not zero, and two members of a panel outside
`C⁺`. For each list of values there is another with the same named points and the same public key, on which all bare points at this place are the
same, while the two messages differ if the gate is read in another slot. Values range over all residues here, and no bound on gates is read. -/
theorem other_slot_apart (h : u.Holds t₀ a (.plain .long (.low k))) (row : A k.divNat 0 k.modNat ≠ 0) (ne : n ≠ (u.seen a).slot) {j l : G.H}
    (hj : j ∈ P \ G.plus.1) (hl : l ∈ P \ G.plus.1) (jl : j ≠ l) (d : Dealt G) (t : G.Streams) :
    ∃ d' : Dealt G, d'.named = d.named ∧ d'.pk A = d.pk A ∧
      (∀ i, speech A t₀ d' t u i .long (.bare (.low k)) = speech A t₀ d t u i .long (.bare (.low k))) ∧
      (twoSlots A (u.seen a) k n P j (d'.own t j), twoSlots A (u.seen a) k n P l (d'.own t l)) ≠
        (twoSlots A (u.seen a) k n P j (d.own t j), twoSlots A (u.seen a) k n P l (d.own t l)) := by
  obtain ⟨d', named, pk, z, v⟩ := gate_masks A (u.seen a) k d.raised t (formAt A d t (u.seen a) false .long (.low k))
  refine ⟨d', named, pk, one_slot_same h t t named v, other_slot_tells A _ k d' t ne hj hl jl t named fun e => row ?_⟩
  rw [z, pk, response_raised, app_add, app_one, show d.raised.pk A = d.pk A from rfl] at e
  simpa only [Pi.sub_apply, Pi.add_apply, sub_left_inj, add_eq_left] using e

/-- The view of a run in which no place is marked and check 1 has passed. -/
def atLow (u : G.Sight) (r : Request Γ) (l : List G.Lay) : G.Sight :=
  { u with task := .run r l, view := [.tops 0, .shifts 0, .marks 0, .shifts 0, .marks 0] ++ if r.short then [.pass] else [.tick, .tick, .pass] }
/-- On a request with one attempt and one gate in its slot, this view holds Low. -/
theorem atLow_holds {r : Request Γ} (l) (one : r.attempts.length = 1) (gate : r.gates.length = 1) (slot : r.gateSlot 0 = r.slot 0) (k) :
    (atLow u r l).Holds t₀ 0 (.plain .long (.low k)) := by
  refine ⟨0, ?_⟩
  show r.tail _ _ (r.unmarked [0, 0]) (List.range r.gates.length) _ = _
  rw [show r.unmarked [0, 0] = [0] by simp [Request.unmarked, one], gate]
  cases h : r.short <;> simp [Request.tail, h, slot]
/-- The values that the ideal engine holds have the public key of the game. -/
theorem pk_value {ρ : Rule} (s : Pair) (h : Held ρ) (named : G.H → G.Wires) : Dealt.pk A ⟨Shares.Wire.value A s h, named⟩ = image A s := rfl
/-- Among four holders with holder 0 corrupt, an engine at the sizes of the design meets all premises. It admits all layouts. -/
theorem engine_of_four (most : ℕ) (small : most ≤ 2 ^ 16) :
    ∃ G : Engine Play.four, G.Fits ∧ G.Sized ∧ G.most = most ∧ (∀ L, G.admits L) ∧ G.corrupt = {0} ∧ G.plus.1 = {0} := by
  obtain ⟨G, z, m, -, -, all, -, -, -, -, fits⟩ := premisesMet Play.four most 1 1 Play.four_valid rfl (by decide) small
  obtain ⟨U, fits, -⟩ := fits {0} (by simp)
  exact ⟨{ G with corrupt := {0}, plus := U }, fits, ⟨z.two, z.short, z.long, z.dg, z.salt, z.most⟩, m, all, rfl,
    (eq_of_subset_of_card_le fits.corrupt (by rw [U.2]; simp)).symm⟩
/-- **The premises of the control can be met.** Among four holders with holder 0 corrupt there is an engine at the sizes of the design that
fits. On it views at Low exist, each slot has another beside it, and the honest holders 1 and 2 form a panel of `f + 1` outside `C⁺`. -/
theorem other_slot_met : ∃ (G : Engine Play.four) (a : Fin G.most) (P : Finset G.H) (j l : G.H), G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧
    #P = 2 ∧ j ∈ P \ G.plus.1 ∧ l ∈ P \ G.plus.1 ∧ j ≠ l ∧ (∀ s : G.Sl, ∃ n, n ≠ s) ∧
    ∀ (t₀ : Vec 6 Fq) (O : Finset G.H) (k : Fin (6 * 256)), ∃ u : G.Sight, u.O = O ∧ u.Holds t₀ a (.plain .long (.low k)) := by
  obtain ⟨G, fits, z, m, -, c, p⟩ := engine_of_four 1 (by decide)
  refine ⟨G, ⟨0, by omega⟩, {1, 2}, 1, 2, fits, z, c, (by decide : #({1, 2} : Finset (Fin 4)) = 2),
    p ▸ (by decide : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) \ {0}), p ▸ (by decide : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) \ {0}),
    (by decide : (1 : Fin 4) ≠ 2), (by decide : ∀ s : Fin 2, ∃ n, n ≠ s), fun t₀ O k => ?_⟩
  let r : Request Play.four := ⟨[], O, [default], [default], 0, 0⟩
  exact ⟨atLow ((Mem.start G Play.noCoins).first r [] (Classical.arbitrary _)) r [], rfl, atLow_holds [] rfl rfl rfl k⟩
end ExactSeeds.Robust.Witness.Controls
