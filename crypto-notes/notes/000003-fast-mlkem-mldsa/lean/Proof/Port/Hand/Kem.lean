import Proof.Port.Hand.Base
import Proof.Sample.Link
/-! # The portable sampler of ML-KEM -/
namespace PQ.Port.Hand
open NistP.Edge PQ.Dsa.C

def pair (d : List UInt8) (t : Nat) : List Nat :=
  [(d.getD (3 * t) 0).toNat + 256 * ((d.getD (3 * t + 1) 0).toNat % 16), (d.getD (3 * t + 1) 0).toNat / 16 + 16 * (d.getD (3 * t + 2) 0).toNat].filter (· < 3329)

theorem or_shift {a b k : Nat} (h : a < 2 ^ k) : a ||| b <<< k = a + 2 ^ k * b := by
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem sample_call {m : Mem} {p r : Ptr} {b n : Nat} {d : List UInt8} {c0 : List Cell} {l0 : List Nat}
    (hb : b ≤ 5) (hn : n < 256) (hp : m.room p 576 64 = true) (hd : m.Holds r d) (hl : d.length = 168 * b) (ha : p.apart 576 r (168 * b) = true)
    (h0 : m.read p 576 = c0) (hl0 : l0.length = n) :
    Call own nowhere "fastpq_kem_sample_portable" [.ptr p, .ptr r, .int b, .int n] m fun v m' => ∃ c, Grown c0 c ∧ m' = m.write p c ∧
      let l := (l0 ++ (List.range (56 * b)).flatMap (pair d)).take 256
      v = .int l.length ∧ (Has 2 c0 l0 → Has 2 c l) := by
  have ha := Ly.apart_iff.1 ha
  have hP := Program.Extends.refl own
  have len0 : c0.length = 576 := by simp [← h0]
  edge_enter hP
  edge
  edge_loop (fun a : Nat × List Nat × List Cell × Val × Val => [(1, .ptr { r with off := r.off + 3 * a.1 }), (3, .int a.2.1.length), (4, .int (56 * b - a.1)), (6, a.2.2.2.1), (7, a.2.2.2.2)])
    (fun a : Nat × List Nat × List Cell × Val × Val => m.write p a.2.2.1)
    (fun a => a.1 ≤ 56 * b ∧ a.2.1.length ≤ 257 ∧ Grown c0 a.2.2.1 ∧ (Has 2 c0 l0 → Has 2 a.2.2.1 a.2.1) ∧ a.2.1 = l0 ++ (List.range a.1).flatMap (pair d))
    (fun a => 56 * b - a.1)
  · edge_again ((0 : Nat), l0, c0, Val.unset, Val.unset)
    all_goals first | exact Grown.refl _ | exact id | exact Ly.unwritten h0.symm | simp
  edge_turn ⟨t, l, c, u, w⟩ ⟨ht, hc, gr, hh, hf⟩
  have len : c.length = 576 := gr.1.trans len0
  edge
  edge_split h1
  · have x0 := (d.getD (3 * t) 0).toNat_lt
    have x1 := (d.getD (3 * t + 1) 0).toNat_lt
    have x2 := (d.getD (3 * t + 2) 0).toNat_lt
    edge
    rw [or_shift x0, or_shift (k := 4) (by omega), show 15 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have e : l ++ pair d t = (l ++ if decide ((d.getD (3 * t) 0).toNat + 2 ^ 8 * ((d.getD (3 * t + 1) 0).toNat % 2 ^ 4) < 3329) then [(d.getD (3 * t) 0).toNat + 2 ^ 8 * ((d.getD (3 * t + 1) 0).toNat % 2 ^ 4)] else []) ++
        if decide ((d.getD (3 * t + 1) 0).toNat / 2 ^ 4 + 2 ^ 4 * (d.getD (3 * t + 2) 0).toNat < 3329) then [(d.getD (3 * t + 1) 0).toNat / 2 ^ 4 + 2 ^ 4 * (d.getD (3 * t + 2) 0).toNat] else [] := by
      simp only [pair, List.filter_cons, List.append_assoc]; split <;> split <;> simp_all
    generalize (d.getD (3 * t) 0).toNat + 2 ^ 8 * ((d.getD (3 * t + 1) 0).toNat % 2 ^ 4) = y at *
    generalize (d.getD (3 * t + 1) 0).toNat / 2 ^ 4 + 2 ^ 4 * (d.getD (3 * t + 2) 0).toNat = z at *
    have l1 : (l ++ if decide (y < 3329) then [y] else []).length = l.length + (decide (y < 3329)).toNat := by cases decide (y < 3329) <;> simp
    have l2 : (l ++ pair d t).length = l.length + ((decide (y < 3329)).toNat + (decide (z < 3329)).toNat) := by
      rw [e, List.length_append, l1]; cases decide (z < 3329) <;> simp <;> omega
    have b1 := Bool.toNat_le (decide (y < 3329))
    have b2 := Bool.toNat_le (decide (z < 3329))
    have s1 : (splice c (2 * l.length) (bytes (le 2 y))).length = 576 := by rw [length_splice_le (by simp; omega), len]
    edge_again (t + 1, l ++ pair d t, splice (splice c (2 * l.length) (bytes (le 2 y))) (2 * (l.length + (decide (y < 3329)).toNat)) (bytes (le 2 z)), Val.int y, Val.int z)
    · first | omega | exact congrArg _ l2.symm | exact congrArg _ l2
    · omega
    · exact (gr.splice (by simp; omega)).splice (by simp; omega)
    · intro h; rw [e, ← l1]; exact ((hh h).push (by omega) _).push (by omega) _
    · rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ← hf]; simp
  · edge
    have : (l0 ++ (List.range (56 * b)).flatMap (pair d)).take 256 = l.take 256 := by
      by_cases e : t = 56 * b
      · rw [hf, e]
      · obtain ⟨x, e'⟩ := range_split (pair d) ht
        rw [e', ← List.append_assoc, ← hf, take_more (by omega)]
    refine ⟨c, gr, rfl, ?_, fun h => this ▸ (hh h).take _⟩
    rw [this, List.length_take]; refine congrArg _ ?_; split <;> omega

theorem accepted_pairs (i : Bytes) : ∀ t, 3 * t ≤ i.length → (Sample.kemSample false).accepted (i.take (3 * t)) = (List.range t).flatMap (pair (raw i))
  | 0, _ => by simp [Sample.Shape.accepted, Sample.Shape.verdicts]
  | t + 1, h => by
    have e : i.take (3 * (t + 1)) = i.take (3 * t) ++ [i.getD (3 * t) 0, i.getD (3 * t + 1) 0, i.getD (3 * t + 2) 0] := by
      rw [show 3 * (t + 1) = 3 * t + 1 + 1 + 1 by omega, List.take_add_one, List.take_add_one, List.take_add_one]
      simp only [List.getD_eq_getElem?_getD, Option.getD_some, Option.toList_some, List.append_assoc, List.cons_append, List.nil_append, List.getElem?_eq_getElem (show 3 * t < i.length by omega), List.getElem?_eq_getElem (show 3 * t + 1 < i.length by omega),
        List.getElem?_eq_getElem (show 3 * t + 1 + 1 < i.length by omega)]
    rw [e, Sample.Shape.accepted_append (n := 2 * t) (by decide) (by decide) _ _ (by simp [Sample.kemSample]; omega), accepted_pairs i t (by omega),
      Sample.kem_three, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pair, raw_getD]

theorem kem_sample {P X Λ} (hP : Program.Extends P own) {a64 b} (hb : b ≤ 5) :
    Steady P X Λ "fastpq_kem_sample_portable" (Kem.sample a64 b).tight := by
  refine Draws.tight (cs := [b]) (N := 576) (al := 64) (K := 512) (k := 168 * b) (key := id) (post := fun a i n o x =>
      let l := ((Kem.entries a).take n ++ (Sample.kemSample false).accepted i).take 256
      x = l.length ∧ (Kem.entries o).take l.length = l)
    (draws_public hP fun m p r i n hn hp hd li ap => ?_) (by decide)
    (by match b, hb with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact ⟨rfl, rfl⟩) rfl (fun _ => rfl) (fun _ h => h) fun a i z n o x hn hx _ _ _ h => ?_
  · have acc := accepted_pairs i (56 * b) (by omega)
    rw [List.take_of_length_le (by omega)] at acc
    obtain ⟨l0, ln, pk⟩ := pick (slice (m.read p 576) 0 512) (fun a => (Kem.entries a).take n) (n := n) fun a => by
      simp [Kem.entries, Math.Dsa.digits]; omega
    obtain ⟨v, m', run, c, gr, rfl, rfl, has⟩ := sample_call (l0 := l0) hb hn hp hd (by simp [li]) ap rfl ln
    refine ⟨_, _, run, _, c, by rw [List.length_take]; omega, gr, rfl, rfl, fun a o ea eo => ?_⟩
    obtain rfl := pk a ea
    have lc : c.length = 576 := by simpa using gr.1
    have has := has ((Has.digits (w := 2) (n := 256) ea (by simp) (by decide)).take n)
    rw [← acc] at has ⊢
    refine ⟨rfl, List.ext_getElem (by simp [Kem.entries, Math.Dsa.digits]) fun j h1 h2 => ?_⟩
    have j256 : j < 256 := by simp at h2; omega
    have := has.digit eo (by omega) h2 (by omega)
    rw [Nat.mod_eq_of_lt] at this
    · simpa [Kem.entries, Math.Dsa.digits] using this
    · have mem := List.mem_of_mem_take (List.getElem_mem h2)
      rcases List.mem_append.1 mem with e | e
      · obtain ⟨_, _, e⟩ := List.mem_map.1 (List.mem_of_mem_take e); exact e ▸ Math.Dsa.digit_lt 16 ..
      · have := Sample.kem_accepted_lt false i _ e; omega
  · simp only [Kem.sample, List.getElem!_cons_zero, List.getElem!_cons_succ, little_word hx, little_word (show n < 2 ^ 64 by omega)]
    exact h

end PQ.Port.Hand
