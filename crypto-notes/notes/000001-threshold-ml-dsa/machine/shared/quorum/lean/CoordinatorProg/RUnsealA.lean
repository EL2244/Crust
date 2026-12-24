import CoordinatorProg.RSeal
/-! Masks in the answer to unseal. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

/-- The tags that were given and are not in V count as denied. -/
def un_deny (V : List Place) (g : Place → Bool) (h : PartySlot) : PartySlot := { h with said := upd h.said 0 fun j => h.said 0 j || (g j && decide (j ∉ V)) }
theorem un_unlock (V : List Place) (g : Place → Bool) (v : Place) (t : Bytes) : unlock o s (un_deny V g h) v t = (unlock o s h v t).map (un_deny V g) ∧
    ∀ y, unlock o s h v t = some y → y.gave = h.gave := by
  unfold unlock un_deny
  dsimp only
  split
  · exact ⟨rfl, nofun⟩
  · split <;> exact ⟨rfl, fun y e => by cases e; rfl⟩
theorem un_same {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : bit p = bit q := by by_cases hp : p <;> simp [bit, hp, ← h]
theorem un_one {p : Prop} {_ : Decidable p} {r : Nat} (h : r = bit p) : r = 1 ↔ p := h ▸ bit_eq_one
theorem un_and {p q r t : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} {_ : Decidable t} (h : p ∧ q ∧ r ↔ t) :
    bit p &&& bit q &&& bit r = bit t := by by_cases p <;> by_cases q <;> by_cases r <;> simp_all [bit]
variable (H : Hd o s hd)
include H
theorem marked_spec (hm : m = Lang.zeros 128) (ha : a.size = 16 ∧ Bnd a 256) (hi : i < s.S.length) : r_marked.Does O [i] [m, hd, a] fun r out =>
    (out 0).size = 128 ∧ Bnd (out 0) 2 ∧ Mk s (out 0) 0 (· ∈ inMask a.toList 0) ∧ r = bit (inMask a.toList 0 ⊆ s.peers (s.at i)) := by
  obtain ⟨-, -, -, -, n4, -, -⟩ := H.nums
  have sh := H.size
  have bh := H.bnd
  have w := H.ok.2.2.1
  obtain ⟨sa, ba⟩ := ha
  have sm : m.size = 128 := hm ▸ size_zeros
  have bm : Bnd m 2 := hm ▸ Bnd.zeros (by decide)
  clear hm
  obtain ⟨B, hB⟩ : ∃ B : Nat → Prop, B = fun z => ¬ (rd a (z / 8)).testBit (z % 8) = true := ⟨_, rfl⟩
  have e : inMask a.toList 0 ⊆ s.peers (s.at i) ↔ ∀ z, z < 128 → B z ∨ ∃ u, u < rd hd 4 ∧ rd hd (384 + u) = z ∧ u ≠ i := by
    subst hB
    refine ⟨fun x z hz => Classical.or_iff_not_imp_left.2 fun y => ?_, fun x j hj => ?_⟩
    · have := x (a := ⟨z, by omega⟩) (mem_mask.2 ⟨hz, by rw [Nat.zero_add, getD_toList]; exact Classical.not_not.1 y⟩)
      obtain ⟨u, hu, g⟩ := H.pos (List.mem_filter.1 this).1
      exact ⟨u, by omega, by rw [H.place u hu, ← g], (H.peer hu hi).1.1 (g ▸ this)⟩
    · rw [mem_mask, Nat.zero_add, getD_toList] at hj
      obtain ⟨u, hu, g, ne⟩ := (x j hj.1).resolve_left (not_not_intro hj.2)
      rw [n4] at hu
      rw [H.place u hu] at g
      exact Fin.ext g ▸ (H.peer hu hi).1.2 ne
  rw [bit_congr e]
  clear e
  vc_start; vc
  vc_for Bnd v 2 ∧ ∀ u, u < k → rd v u = bit (s.at u ∈ inMask a.toList 0)
  · exact ⟨bm, nofun⟩
  · have hk : k < s.S.length := by omega
    vc_call (bit_at O (j := s.at k) _ (H.place k hk) ⟨sa, ba⟩ (H.mem hk).2.1)
    have b1 := bit_le (p := s.at k ∈ inMask a.toList 0)
    vc
    refine ⟨inv.1.wr (by omega), fun u hu => ?_⟩
    rw [rd_wr]; split
    · next c => rw [c.1]; exact h_j_bit
    · exact inv.2 u (by omega)
  have iv := inv
  clear inv
  vc_for ok = bit (∀ z, z < j → B z ∨ ∃ u, u < rd hd 4 ∧ rd hd (384 + u) = z ∧ u ≠ i)
  · exact (bit_pos nofun).symm
  · vc_call (bit_raw O sa ba (by omega))
    vc
    vc_for hit = bit (B j ∨ ∃ u, u < k ∧ rd hd (384 + u) = j ∧ u ≠ i)
    · subst_vars
      by_cases g : (rd a (j / 8)).testBit (j % 8) = true <;> simp [bit, g]
    · have := bit_le (p := B j ∨ ∃ u, u < k ∧ rd hd (384 + u) = j ∧ u ≠ i)
      vc
      rw [hhit, inv, mk_or]
      refine bit_congr ⟨fun x => ?_, fun x => ?_⟩
      · rcases x with (x | ⟨z, x, y⟩) | x
        · exact .inl x
        · exact .inr ⟨z, by omega, y⟩
        · exact .inr ⟨_, by omega, x⟩
      · rcases x with x | ⟨z, x, y⟩
        · exact .inl (.inl x)
        · by_cases g : z = k
          · exact .inr (g ▸ y)
          · exact .inl (.inr ⟨z, by omega, y⟩)
    · vc
      rw [hok, inv, inv_0, mk_and]
      refine bit_congr ⟨fun x z hz => ?_, fun x => ⟨fun z hz => x z (by omega), x _ (by omega)⟩⟩
      by_cases g : z = j
      · exact g ▸ x.2
      · exact x.1 z (by omega)
  · vc
    exact ⟨sz_v, iv.1, fun u hu => by rw [Nat.zero_add, iv.2 u (by omega)]; exact un_same Iff.rfl, by with_reducible exact inv⟩
theorem covers_spec {V G : Place → Prop} (hm : m.size = 128 ∧ x.size = 128) (M : Mk s m 0 V) (N : Mk s x 0 G) (hi : i < s.S.length) :
    r_covers.Does O [i] [hd, m, x] fun r _ => r = bit (∀ j ∈ s.bound (s.at i), V j ∧ G j) := by
  obtain ⟨-, -, -, -, n4, -, -⟩ := H.nums
  have sh := H.size
  have bh := H.bnd
  have w := H.ok.2.2.1
  obtain ⟨sm, sx⟩ := hm
  have mk := H.masks.1
  have e : (∀ j ∈ s.bound (s.at i), V j ∧ G j) ↔ ∀ u, u < rd hd 4 → u ≠ i ∧ s.at u ∈ inMask s.ms 0 → V (s.at u) ∧ G (s.at u) := by
    rw [n4]
    refine ⟨fun y u hu c => y _ (List.mem_filter.2 ⟨(H.peer hu hi).1.2 c.1, decide_eq_true c.2⟩), fun y j hj => ?_⟩
    obtain ⟨p, q⟩ := List.mem_filter.1 hj
    obtain ⟨u, hu, rfl⟩ := H.pos (List.mem_filter.1 p).1
    exact y u hu ⟨(H.peer hu hi).1.1 p, of_decide_eq_true q⟩
  rw [bit_congr e]
  clear e
  vc_start; vc
  vc_for all = bit (∀ u, u < k → u ≠ i ∧ s.at u ∈ inMask s.ms 0 → V (s.at u) ∧ G (s.at u))
  · exact (bit_pos nofun).symm
  · have hk : k < s.S.length := by omega
    vc_call (bit_at O (j := s.at k) _ (H.place k hk) ⟨size_slice (by omega), bh.slice⟩ (H.mem hk).2.1)
    rw [mk] at h_j_bit
    vc_split
    · have c : k ≠ i ∧ s.at k ∈ inMask s.ms 0 := ⟨hc.1, bit_eq_one.1 (h_j_bit ▸ hc.2)⟩
      have m1 := M k hk
      have m2 := N k hk
      rw [Nat.zero_add] at m1 m2
      vc
      rw [hall, inv, m1, m2]
      exact un_and (by rw [forall_lt_succ']; exact and_congr_right fun _ => ⟨fun y _ => y, fun y => y c⟩)
    · vc
      rw [inv]
      exact bit_congr (by rw [forall_lt_succ']; exact ⟨fun y => ⟨y, fun c => absurd ⟨c.1, h_j_bit.trans (bit_pos c.2)⟩ hc⟩, And.left⟩)
  · vc
    with_reducible exact inv
end Threshold.RPf
