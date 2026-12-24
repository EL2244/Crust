import Model.PW.Stmt
import Model.PF2.CountGood
import Model.PF2.ChalIxA
/-! The texts of strings, and the bits up to the challenge that opens. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel PF2
attribute [local instance] Semiring.natCast Ring.intCast

theorem len_tab {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by unfold tab; rw [List.length_map, List.length_range]
theorem digit_lt {n : Nat} {f : Nat → Nat} {x : Nat} (h : x ∈ tab n fun k => f k % 256) : x < 256 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 h
  exact Nat.mod_lt _ (by decide)
theorem pack_lt : ∀ l : List FP, ∀ x ∈ packP l, x < 256
  | [], _, h => nomatch h
  | [_], _, h => digit_lt h
  | _ :: _ :: l, x, h => (List.mem_append.1 h).elim digit_lt (pack_lt l x)
theorem pack_len : ∀ l : List FP, (packP l).length = 9 * (l.length / 2) + 5 * (l.length % 2)
  | [] => rfl
  | [_] => by rw [packP, len_tab, List.length_singleton]
  | _ :: _ :: l => by
    rw [packP, List.length_append, len_tab, pack_len l, List.length_cons, List.length_cons]; omega
theorem zero_lt {x : Nat} (h : x ∈ List.replicate 64 0) : x < 256 := by rw [List.eq_of_mem_replicate h]; decide
theorem encResp_lt (z : List Fq) : ∀ x ∈ encRespText z, x < 256 := fun _ h => (List.mem_append.1 h).elim zero_lt fun h => by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
  exact digit_lt h
theorem encResp_len (f : Nat → Fq) : (encRespText (tab 1280 f)).length = 3904 := by
  unfold encRespText
  rw [List.length_append, length_flat _ _ 3 (fun _ => len_tab ..), len_tab, List.length_replicate]
theorem rests_len (G : PartySlot) (c : Acc) (d n : Nat) : (restsA G c d n).length = (G.peers.length - d) * 10 := by
  unfold restsA
  rw [length_flat _ _ 10 (fun _ => len_tab ..), List.length_drop]
theorem partA_len (G : PartySlot) (c : Acc) (j : Nat) (x : FP) :
    (partA G c j x).length = 11 + 10 * (G.peers.length + (G.peers.length - G.f) + (G.peers.length - 2 * G.f)) := by
  unfold partA
  simp only [List.length_append, List.length_cons, rests_len, len_tab]
  rw [length_flat _ _ 10 (fun _ => len_tab ..)]
  omega
theorem peers_le {B : HBat} {V : Views} (h : V.Ok B) {i : Id} (hi : i ∈ B.H) : (V.partySlot B i).peers.length ≤ 127 := by
  obtain ⟨n, -, r, -, -, e⟩ := h.sets
  have iw : i ∈ V.W := (List.mem_filter.1 (e ▸ hi)).1
  have nd : (i :: (V.partySlot B i).peers).Nodup :=
    List.nodup_cons.2 ⟨fun m => of_decide_eq_true (List.mem_filter.1 m).2 rfl, n.filter _⟩
  have := (nodup_map' (fun x : Id => x.val) nd fun _ _ => Fin.ext).length_le_of_subset (l₂ := List.range 128) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    refine List.mem_range.2 (r j (List.mem_append_left _ ?_))
    rcases List.mem_cons.1 hj with rfl | m
    · exact iw
    · exact (List.mem_filter.1 m).1
  rw [List.length_map, List.length_cons, List.length_range] at this
  omega
theorem text_len (B : HBat) (V : Views) (I y i u) : (text B V I y i u).length = if u < 6 then 3904 else
    let m := (V.partySlot B i).peers.length; let w := 11 + 10 * (m + (m - B.f) + (m - 2 * B.f)); 64 + (9 * (w / 2) + 5 * (w % 2)) := by
  unfold text
  split
  · exact encResp_len _
  · unfold partY
    rw [List.length_append, List.length_replicate, pack_len, partA_len]; rfl
theorem texts : StText := fun B V hB hV I y i u => by
  refine ⟨fun x h => ?_, fun hi => ?_, fun y' => by rw [text_len, text_len]⟩
  · unfold text at h
    split at h
    · exact encResp_lt _ x h
    · exact (List.mem_append.1 h).elim zero_lt (pack_lt _ x)
  · have := peers_le hV hi
    have := hB.1
    rw [text_len]
    split
    · decide
    · dsimp only; omega

theorem getD_bit {bs : List FP} (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) (i : Nat) : bs.getD i 0 = 0 ∨ bs.getD i 0 = 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : bs[i]? with
  | none => exact .inl rfl
  | some x => exact hb x (List.mem_of_getElem? e)
theorem no_open {bs : List FP} (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) (m : Nat) (h : ∀ g, g < 2 * m → ¬ Opens6 bs g) :
    ∀ j, j < m → bs.getD (2 * j) 0 = bs.getD (2 * j + 1) 0 := by
  induction m with
  | zero => exact fun _ c => nomatch c
  | succ m ih =>
    have ih := ih fun g c => h g (by omega)
    intro j c
    by_cases l : j < m
    · exact ih j l
    obtain rfl : j = m := by omega
    have m0 : mateG (2 * j) = 2 * j + 1 := by unfold mateG; rw [if_pos (by omega)]
    have m1 : mateG (2 * j + 1) = 2 * j := by unfold mateG; rw [if_neg (by omega)]; rfl
    rcases getD_bit hb (2 * j) with a | a <;> rcases getD_bit hb (2 * j + 1) with b | b
    · rw [a, b]
    · exact absurd ⟨fun u c => ih u (by omega), b, by rw [m1]; exact a⟩ (h (2 * j + 1) (by omega))
    · exact absurd ⟨fun u c => ih u (by omega), a, by rw [m0]; exact b⟩ (h (2 * j) (by omega))
    · rw [a, b]
theorem b_zero {bs : List FP} {j : Nat} (h : bs.getD (2 * j) 0 = bs.getD (2 * j + 1) 0) : bOf bs j = cOf (3 * j) := by
  unfold bOf cOf
  rw [h, if_pos (by omega)]; grind
theorem bits_of {bs : List FP} (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) {j : Nat} (hj : j < 3) (h : sOf (firstChalIx bs) j / 3 = j) :
    bOf bs j = cOf (sOf (firstChalIx bs) j) := by
  cases e : firstChalIx bs with
  | none =>
    refine b_zero (no_open hb 3 (fun g c o => ?_) j hj)
    have := (firstChalIx_iff bs hb g).2 ⟨c, o⟩
    rw [e] at this; cases this
  | some g =>
    obtain ⟨-, o1, o2, o3⟩ := (firstChalIx_iff bs hb g).1 e
    rw [e] at h
    by_cases c : g / 2 ≤ j
    · have s : sOf (some g) j = 3 * (g / 2) + 1 + g % 2 := if_pos c
      rw [s] at h ⊢
      unfold mateG at o3
      unfold bOf cOf
      rw [if_neg (by omega)]
      by_cases p : g % 2 = 0
      · rw [if_pos p] at o3
        rw [if_pos (by omega), show 2 * j = g by omega, o2, o3]; grind
      · rw [if_neg p] at o3
        rw [if_neg (by omega), show 2 * j + 1 = g by omega, show 2 * j = g - 1 by omega, o2, o3]; grind
    · have s : sOf (some g) j = 3 * j := if_neg c
      rw [s]; exact b_zero (o1 j (by omega))
theorem rows_bit (k B I ts er cs) : ∀ b ∈ (rowsOf k B I ts er cs).map (·.2.1), b = 0 ∨ b = 1 := fun b h => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
  dsimp only
  unfold HBat.bit Sig.iv
  split
  · exact .inr rfl
  · exact .inl rfl
attribute [local irreducible] rowsOf firstChalIx in
theorem bits : StBits := fun k B I ts er cs _ =>
  ⟨fun g e => ((firstChalIx_iff _ (rows_bit k B I ts er cs) g).1 e).1, fun _ hj h => bits_of (rows_bit k B I ts er cs) hj h⟩

end E2E.PW
