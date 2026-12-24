import KeyMoves.Bytes.Witness.Figures

/-! # Limits of the claims on bytes

* `slot_figures`: two counts of the `2 n² cap` slots. `past_cap`: past the cap a place refuses each new encapsulation. `request_counts`: a request with no proof moves the count.
* `ciphertext_floor`: the least value of the term on ciphertexts for coins of 32 bytes.
* `ideal_blind`: the ideal step reads the keys at points and pieces only. `names_unread`: the acts that fall to the table game do not read the map to names. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Common Finset Classical
variable {T : Sorts} {F : Frame T}

theorem past_cap (P : Public) (p : Place) (own K : Com (On T)) (j n : ℕ) (h : F.cap ≤ n) : (encaps (F := F) P p own K j n).run = pure none := by
  simp [encaps, guard, Nat.not_lt.2 h]; rfl
theorem request_counts (P : Public) (st : State (On T)) (p j : ℕ) (K G) (q : Request (On T)) (hp : p < F.n) (hg : (st.place p).gone = false)
    (hs : (st.place p).seat = some (K, j)) (hG : (st.place p).gen = some G) (hK : q.K = K) (ha : q.asker = j) :
    Leaves (fun r => ∃ y, r = some y ∧ (y.2.2.place p).count = (st.place p).count + 1) (Bytes.answer (F := F) P st p q).run := by
  simp only [Bytes.answer, member, seat, need, hp, hg, hs, hG, hK, ha, guard, decaps, mac, Bytes.hash, str, Bytes.ask, and_self, if_true, dif_pos, ne_eq, not_true,
    false_and, if_false, OptionT.run, OptionT.mk, Bind.bind, OptionT.bind, pure, OptionT.pure, OptionT.lift, Prog.bind, call, Functor.map, Function.comp, Leaves]
  intro a b c
  simp [State.put, Local.keep]
theorem ciphertext_floor (γ : ℝ) (h : F.suite.Spread γ) (hc : Fintype.card F.suite.Coins ≤ 2 ^ 256) (calls made held : ℕ) :
    16 * (F.n : ℝ) ^ 4 * (F.cap : ℝ) ^ 2 / 2 ^ 256 ≤ 4 * (made + Fintype.card F.Slot) * (calls + held + Fintype.card F.Slot) * γ ∧
    (16 * (2 ^ 10 : ℝ) ^ 4 * (2 ^ 64) ^ 2 / 2 ^ 256 = 1 / 2 ^ 84 ∧ 16 * (2 ^ 31 : ℝ) ^ 4 * (2 ^ 64) ^ 2 / 2 ^ 256 = 1) := by
  have a := spread_ge h hc
  refine ⟨?_, by norm_num⟩
  rw [card_slot]; push_cast
  calc 16 * (F.n : ℝ) ^ 4 * (F.cap : ℝ) ^ 2 / 2 ^ 256 = 4 * (2 * F.n ^ 2 * F.cap) * (2 * F.n ^ 2 * F.cap) * (1 / 2 ^ 256) := by ring
    _ ≤ _ := by gcongr <;> exact le_add_of_nonneg_left (by positivity)
/-- Slots at a cap of `2 ^ 20`, for two committees of 25 and for a new one on each day of a century: `2 ^ 32.3` and `2 ^ 60.6`, each to the nearest tenth. -/
theorem slot_figures : let s (n : ℕ) := (2 * n ^ 2 * 2 ^ 20) ^ 20
    2 ^ 645 < s 50 ∧ s 50 < 2 ^ 647 ∧ 2 ^ 1211 < s (25 * 36525) ∧ s (25 * 36525) < 2 ^ 1213 := by decide +kernel
theorem ideal_blind (P : Public) (C : Picks (On T)) (k k' : ℕ → T.V) (x : Act (On T)) (h : x.reads = false) (ev z) :
    idealStep (F := F) P C k x ev z = idealStep P C k' x ev z := by cases x <;> first | rfl | cases h
theorem names_unread (D : Design (On T)) (H : Word (On T) → ℕ) (C k) (x : Act (On T)) (st) (h : match x with
      | .bear .. | .takeGenesis _ | .dropSetup .. | .grow .. | .see .. | .erase .. | .restart _ | .lose .. | .point .. => True
      | _ => False) : KeyMoves.step D C k x st = KeyMoves.step { D with H := H } C k x st := by cases x <;> first | exact h.elim | rfl

end KeyMoves.Bytes.Witness
