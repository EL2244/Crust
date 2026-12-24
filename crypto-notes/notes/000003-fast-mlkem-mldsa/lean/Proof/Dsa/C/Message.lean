import Proof.Dsa.C.Sponge
/-! # message_state -/
namespace PQ.Dsa.C
open NistP.Edge Spec.Keccak
variable [Perm]

variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat}

theorem short_end {c H : List UInt8} (l : H.length < 136) (h : ∀ k < 25, wd c k = wd (padded H) k) :
    permute (state c) = absorb 136 (pad 136 0x1f (cooked H)) := by
  rw [sponge_eq, Nat.div_eq_of_lt l, state_xor (s := .replicate 200 0) (b := padded H) fun k hk => ?_, state_zero]
  · rfl
  · rw [show wd (.replicate 200 0) k = 0 by rw [wd, slice_replicate (by omega)]; rfl, Nat.zero_xor, h k hk]

theorem long_end {c1 c2 c3 d e H R : List UInt8} {n b : Nat} (lH : H.length = n) (hb : b = R.length / 136) (z : R.length = 0 ∨ n % 136 = 0)
    (h1 : state c1 = taken (state (.replicate 200 0)) (slice H 0 (136 * (n / 136))) (n / 136)) (h2 : state c2 = taken (state c1) e b)
    (h3 : ∀ k < 25, wd c3 k = wd c2 k ^^^ wd (padded d) k) (he : e = R.take (136 * b)) (hd : d = (H ++ R).drop (136 * (n / 136 + b))) :
    permute (state c3) = absorb 136 (pad 136 0x1f (cooked (H ++ R))) := by
  have e' : slice (H ++ R) (136 * (n / 136)) (136 * b) = e := by
    by_cases y : n % 136 = 0
    · rw [slice_right (by omega), show 136 * (n / 136) - H.length = 0 by omega, he]; rfl
    · rw [slice_none (by omega), he, show b = 0 by omega]; rfl
  have := taken_add zero (H ++ R) 0 (n / 136)
  rw [Nat.zero_add, Nat.mul_zero, slice_left (by omega)] at this
  rw [sponge_eq, show (H ++ R).length / 136 = n / 136 + b by simp; omega, ← hd, taken_add, e', state_xor h3, h2, h1, state_zero, this]
  rfl

set_option maxHeartbeats 1000000 in
theorem message_call (hP : P.Has msg ρ γ) (hk : Absorbing P X (ρ "fastpq_keccak_one136")) {m : Mem} {p r q t : Ptr} {dom : Nat} {tr cx tx : List UInt8}
    (ltr : tr.length = 64) (hdom : dom < 256) (lcx : cx.length < 256) (ltx : tx.length < 2 ^ 64)
    (hp : m.room p 200 8 = true) (hr : m.Holds r tr) (hq : m.Holds q cx) (ht : m.Holds t tx) (ha : p.apart 200 t tx.length = true) :
    Call P X (ρ "message_state") [.ptr p, .ptr r, .int dom, .ptr q, .int cx.length, .ptr t, .int tx.length] m fun v m' =>
      ∃ c, c.length = 200 ∧ v = .unset ∧ m' = m.write p (bytes c) ∧
        permute (state c) = absorb 136 (pad 136 0x1f (cooked (tr ++ [UInt8.ofNat dom, UInt8.ofNat cx.length] ++ cx ++ tx))) := by
  have ha := Ly.apart_iff.1 ha
  edge_enter hP
  edge
  generalize hz : 135 - (66 + (cx.length + 135)) % 136 = z
  generalize hz' : 135 - (66 + cx.length + 135) % 136 = z'
  obtain rfl : z = z' := by omega
  edge_split empty
  · obtain rfl : tx = [] := List.length_eq_zero_iff.1 (by omega)
    edge
    edge_join (fun _ : Unit => ([] : List (Nat × Val)))
      (fun _ : Unit => m.push ⟨(bytes (tr ++ [UInt8.ofNat dom, UInt8.ofNat cx.length] ++ cx) ++ List.replicate (342 - cx.length) Cell.unset).toArray, true, 1, none, 0⟩) (fun _ => True)
    · edge_split h0
      · edge
        edge_again ()
        rfl
      · edge
        edge_again ()
        rw [List.length_eq_zero_iff.1 (show cx.length = 0 by omega)]; rfl
    edge_turn a -
    intro _
    generalize hN : tr ++ [UInt8.ofNat dom, UInt8.ofNat cx.length] ++ cx = N
    have lN : N.length = 66 + cx.length := by simp [← hN]; omega
    have none : (if 0 < z then 0 else z) = 0 := by split <;> omega
    edge [none]
    generalize hn : 66 + cx.length = n at *
    have div := Nat.div_add_mod n 136
    have lt := Nat.mod_lt n (show 0 < 136 by decide)
    edge_split h1
    · edge calls [short_call hP (d := N)]
      exact ⟨_, ‹_›, rfl, rfl, by rw [List.append_nil]; exact short_end (by omega) ‹_›⟩
    · edge calls [@hk _ _ _ (n / 136) (.replicate 200 0) (slice N 0 (136 * (n / 136))), absorb_call hP hk (d := [])]
      edge_split h2
      · have lp := length_padded (d := slice N (n - n % 136) (n % 136)) (by rw [length_slice_le] <;> omega)
        edge calls [pad_ran hP (d := slice N (n - n % 136) (n % 136)), add_call hP]
        refine ⟨_, ‹_›, rfl, rfl, long_end lN rfl (.inl rfl) ‹_› ‹_› ‹_› rfl ?_⟩
        rw [List.append_nil, slice, List.take_of_length_le (by simp; omega)]
        congr 1; simp; omega
      · have lp := length_padded (d := []) (by simp)
        edge calls [pad_ran hP (d := []), add_call hP]
        refine ⟨_, ‹_›, rfl, rfl, long_end lN rfl (.inl rfl) ‹_› ‹_› ‹_› rfl ?_⟩
        rw [List.drop_of_length_le (by simp; omega)]
  · edge
    edge_join (fun _ : Unit => ([] : List (Nat × Val)))
      (fun _ : Unit => m.push ⟨(bytes (tr ++ [UInt8.ofNat dom, UInt8.ofNat cx.length] ++ cx) ++ List.replicate (342 - cx.length) Cell.unset).toArray, true, 1, none, 0⟩) (fun _ => True)
    · edge_split h0
      · edge
        edge_again ()
        rfl
      · edge
        edge_again ()
        rw [List.length_eq_zero_iff.1 (show cx.length = 0 by omega)]; rfl
    edge_turn a -
    intro _
    generalize hN : tr ++ [UInt8.ofNat dom, UInt8.ofNat cx.length] ++ cx = N
    have lN : N.length = 66 + cx.length := by simp [← hN]; omega
    edge
    generalize hw : (if tx.length < z then tx.length else z) = w
    have bw : w ≤ tx.length ∧ 66 + cx.length + w ≤ 408 ∧ (w = tx.length ∨ (66 + cx.length + w) % 136 = 0) := by split at hw <;> omega
    edge_join (fun _ : Unit => ([] : List (Nat × Val)))
      (fun _ : Unit => m.push ⟨(bytes (N ++ slice tx 0 w) ++ List.replicate (342 - cx.length - w) Cell.unset).toArray, true, 1, none, 0⟩) (fun _ => True)
    · edge_split h0
      · edge
        edge_again ()
      · edge
        edge_again ()
        rw [show w = 0 by omega]; simp [slice]
    edge_turn a -
    intro _
    generalize hH : N ++ slice tx 0 w = H
    have lH : H.length = 66 + (cx.length + w) := by rw [← hH, List.length_append, length_slice_le (by omega), lN, Nat.add_assoc]
    have eM : N ++ tx = H ++ tx.drop w := by rw [← hH, List.append_assoc]; simp [slice]
    rw [eM]
    edge
    rw [Nat.add_assoc] at bw
    generalize hn : 66 + (cx.length + w) = n at *
    have div := Nat.div_add_mod n 136
    have div' := Nat.div_add_mod (tx.length - w) 136
    have lt := Nat.mod_lt n (show 0 < 136 by decide)
    have lt' := Nat.mod_lt (tx.length - w) (show 0 < 136 by decide)
    edge_split h1
    · edge calls [short_call hP (d := H)]
      exact ⟨_, ‹_›, rfl, rfl, by rw [List.drop_of_length_le (by omega), List.append_nil]; exact short_end (by omega) ‹_›⟩
    · edge calls [@hk _ _ _ (n / 136) (.replicate 200 0) (slice H 0 (136 * (n / 136))),
        absorb_call hP hk (d := slice tx w (136 * ((tx.length - w) / 136)))]
      edge_split h2
      · have lp := length_padded (d := slice H (n - n % 136) (n % 136)) (by rw [length_slice_le] <;> omega)
        edge calls [pad_ran hP (d := slice H (n - n % 136) (n % 136)), add_call hP]
        refine ⟨_, ‹_›, rfl, rfl, long_end (b := (tx.length - w) / 136) lH (by simp) (by simp; omega) ‹_› ‹_› ‹_› rfl ?_⟩
        rw [List.drop_of_length_le (l := tx) (by omega), List.append_nil, slice, List.take_of_length_le (by simp; omega)]
        congr 1; omega
      · have lp := length_padded (d := slice tx (tx.length - (tx.length - w) % 136) ((tx.length - w) % 136)) (by rw [length_slice_le] <;> omega)
        edge calls [pad_ran hP (d := slice tx (tx.length - (tx.length - w) % 136) ((tx.length - w) % 136)), add_call hP]
        refine ⟨_, ‹_›, rfl, rfl, long_end (b := (tx.length - w) / 136) lH (by simp) (by simp; omega) ‹_› ‹_› ‹_› rfl ?_⟩
        rw [List.drop_append, List.drop_of_length_le (l := H) (by omega), List.nil_append, List.drop_drop, slice, List.take_of_length_le (by simp; omega)]
        congr 1; omega

end PQ.Dsa.C
