import Proof.Port.Hand.Kem
/-! # The portable sampler of the matrix of ML-DSA -/
namespace PQ.Port.Hand
open NistP.Edge PQ.Dsa.C Math.Dsa

def cand (d : List UInt8) (t : Nat) : Nat :=
  (d.getD (3 * t) 0).toNat + 2 ^ 8 * (d.getD (3 * t + 1) 0).toNat + 2 ^ 16 * ((d.getD (3 * t + 2) 0).toNat % 2 ^ 7)
def triple (d : List UInt8) (t : Nat) : List Nat := if decide (cand d t < 8380417) then [cand d t] else []

theorem dsa_call {m : Mem} {p r : Ptr} {b n : Nat} {d : List UInt8} {c0 : List Cell} {l0 : List Nat}
    (hb : b ≤ 5) (hn : n < 256) (hp : m.room p 1024 4 = true) (hd : m.Holds r d) (hl : d.length = 168 * b) (ha : p.apart 1024 r (168 * b) = true)
    (h0 : m.read p 1024 = c0) (hl0 : l0.length = n) :
    Call own nowhere "fastpq_dsa_sample_portable" [.ptr p, .ptr r, .int b, .int n] m fun v m' => ∃ c, Grown c0 c ∧ m' = m.write p c ∧
      let l := (l0 ++ (List.range (56 * b)).flatMap (triple d)).take 256
      v = .int l.length ∧ (Has 4 c0 l0 → Has 4 c l) := by
  have ha := Ly.apart_iff.1 ha
  have hP := Program.Extends.refl own
  have len0 : c0.length = 1024 := by simp [← h0]
  edge_enter hP
  edge
  edge_loop (fun a : Nat × List Nat × List Cell => [(1, .ptr { r with off := r.off + 3 * a.1 }), (3, .int a.2.1.length), (4, .int (56 * b - a.1))])
    (fun a : Nat × List Nat × List Cell => m.write p a.2.2)
    (fun a => a.1 ≤ 56 * b ∧ a.2.1.length ≤ 256 ∧ Grown c0 a.2.2 ∧ (Has 4 c0 l0 → Has 4 a.2.2 a.2.1) ∧ a.2.1 = l0 ++ (List.range a.1).flatMap (triple d))
    (fun a => 56 * b - a.1)
  · edge_again ((0 : Nat), l0, c0)
    all_goals first | exact Grown.refl _ | exact id | exact Ly.unwritten h0.symm | simp
  edge_turn ⟨t, l, c⟩ ⟨ht, hc, gr, hh, hf⟩
  have len : c.length = 1024 := gr.1.trans len0
  edge
  edge_split h1
  · have x0 := (d.getD (3 * t) 0).toNat_lt
    have x1 := (d.getD (3 * t + 1) 0).toNat_lt
    have x2 := (d.getD (3 * t + 2) 0).toNat_lt
    have e : (d.getD (3 * t) 0).toNat ||| (d.getD (3 * t + 1) 0).toNat <<< 8 ||| ((d.getD (3 * t + 2) 0).toNat &&& 127) <<< 16 = cand d t := by
      rw [or_shift x0, or_shift (k := 16) (by omega), show 127 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, cand]
    have lt : cand d t < 2 ^ 23 := by unfold cand; omega
    edge [e]
    have l1 : (l ++ triple d t).length = l.length + (decide (cand d t < 8380417)).toNat := by unfold triple; cases decide (cand d t < 8380417) <;> simp
    have b1 := Bool.toNat_le (decide (cand d t < 8380417))
    edge_again (t + 1, l ++ triple d t, splice c (4 * l.length) (bytes (le 4 (cand d t))))
    all_goals first | omega | exact congrArg _ l1.symm | exact gr.splice (by simp; omega) | exact fun h => (hh h).push (by omega) _ | (rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ← hf]; simp)
  · edge
    have : (l0 ++ (List.range (56 * b)).flatMap (triple d)).take 256 = l := by
      by_cases e : t = 56 * b
      · rw [← e, ← hf, List.take_of_length_le hc]
      · obtain ⟨x, e'⟩ := range_split (triple d) ht
        rw [e', ← List.append_assoc, ← hf, take_more (by omega), List.take_of_length_le hc]
    exact ⟨c, gr, rfl, by rw [this], fun h => this ▸ hh h⟩

theorem triples_eq (i : Bytes) : ∀ t, 3 * t ≤ i.length → triples (i.take (3 * t)) = ((List.range t).flatMap (triple (raw i))).map Int.ofNat
  | 0, _ => by simp [triples]
  | t + 1, h => by
    have e : i.take (3 * (t + 1)) = i.take (3 * t) ++ [i.getD (3 * t) 0, i.getD (3 * t + 1) 0, i.getD (3 * t + 2) 0] := by
      rw [show 3 * (t + 1) = 3 * t + 1 + 1 + 1 by omega, List.take_add_one, List.take_add_one, List.take_add_one]
      simp only [List.getD_eq_getElem?_getD, Option.getD_some, Option.toList_some, List.append_assoc, List.cons_append, List.nil_append,
        List.getElem?_eq_getElem (show 3 * t < i.length by omega), List.getElem?_eq_getElem (show 3 * t + 1 < i.length by omega),
        List.getElem?_eq_getElem (show 3 * t + 1 + 1 < i.length by omega)]
    rw [e, triples_append t (by simp; omega), triples_eq i t (by omega), List.range_succ, List.flatMap_append, List.map_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, triple, cand, raw_getD, triples, Spec.Dsa.coeffFromThreeBytes, Spec.Dsa.q]
    have := (i.getD (3 * t + 2) 0).isLt
    generalize (i.getD (3 * t) 0).toNat = x at *
    generalize (i.getD (3 * t + 1) 0).toNat = y at *
    generalize (i.getD (3 * t + 2) 0).toNat = z at *
    have e : 2 ^ 16 * (if z > 127 then z - 128 else z) + 2 ^ 8 * y + x = x + 2 ^ 8 * y + 2 ^ 16 * (z % 2 ^ 7) := by split <;> omega
    rw [e]; generalize x + 2 ^ 8 * y + 2 ^ 16 * (z % 2 ^ 7) = u
    by_cases c : u < 8380417 <;> simp [c]

/-- A number of `w` bits, with its sign. -/
def sgn (w x : Nat) : Int := if 2 ^ w ≤ 2 * x then (x : Int) - (2 ^ w : Nat) else x

theorem field_list (w : Nat) (a : Bytes) : (Spec.Dsa.poly (Dsa.field w true a)).toList = (digits w (Spec.Keccak.little a) 256).map (sgn w) := by
  refine List.ext_getElem (by simp [digits]) fun j h1 h2 => ?_
  simp [Spec.Dsa.poly, Dsa.field, Lanes.bits, digits, digit, sgn, Nat.shiftRight_eq_div_pow]

theorem appends {w N : Nat} {c0 c : List Cell} {a o : Bytes} {n : Nat} {found : List Nat} {F : List Int} (hN : 256 * w ≤ N) (hn : n < 256)
    (l0 : c0.length = N) (lc : c.length = N) (ea : slice c0 0 (256 * w) = cells a) (eo : slice c 0 (256 * w) = cells o)
    (lt : ∀ x ∈ found, x < 256 ^ w) (hF : found.map (sgn (8 * w)) = F)
    (has : Has w c0 ((digits (8 * w) (Spec.Keccak.little a) 256).take n) → Has w c (((digits (8 * w) (Spec.Keccak.little a) 256).take n ++ found).take 256)) :
    let l := fill ((Spec.Dsa.poly (Dsa.field (8 * w) true a)).toList.take n) F
    (((digits (8 * w) (Spec.Keccak.little a) 256).take n ++ found).take 256).length = l.length ∧
      (Spec.Dsa.poly (Dsa.field (8 * w) true o)).toList.take l.length = l := by
  have has := has ((Has.digits (n := 256) ea (by omega) (by omega)).take n)
  have e : fill ((Spec.Dsa.poly (Dsa.field (8 * w) true a)).toList.take n) F =
      (((digits (8 * w) (Spec.Keccak.little a) 256).take n ++ found).take 256).map (sgn (8 * w)) := by
    rw [fill, field_list, ← hF, List.map_take, List.map_append, List.map_take]
  dsimp only
  rw [e, List.length_map, field_list, ← List.map_take]
  refine ⟨rfl, congrArg _ (List.ext_getElem (by simp [digits]) fun j h1 h2 => ?_)⟩
  have j256 : j < 256 := by simp at h2; omega
  have := has.digit eo (by omega) h2 (by rw [← Nat.mul_succ, Nat.mul_comm 256]; exact Nat.mul_le_mul_left _ j256)
  rw [Nat.mod_eq_of_lt] at this
  · simpa [digits] using this
  · rcases List.mem_append.1 (List.mem_of_mem_take (List.getElem_mem h2)) with e | e
    · obtain ⟨k, _, e⟩ := List.mem_map.1 (List.mem_of_mem_take e)
      have := digit_lt (8 * w) (Spec.Keccak.little a) k; rw [Nat.pow_mul] at this; exact e ▸ this
    · exact lt _ e

theorem dsa_sample {P X Λ} (hP : Program.Extends P own) {T s b} (hb : b ≤ 5) :
    Steady P X Λ "fastpq_dsa_sample_portable" (Dsa.sample T s b).tight := by
  refine Draws.tight (cs := [b]) (N := 1024) (al := 4) (K := 1024) (k := 168 * b) (key := id) (post := fun a i n o x =>
      let l := fill ((Dsa.large a).toList.take n) (triples i)
      x = l.length ∧ (Dsa.large o).toList.take l.length = l)
    (draws_public hP fun m p r i n hn hp hd li ap => ?_) (by decide)
    (by match b, hb with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact ⟨rfl, rfl⟩) rfl (fun _ => rfl) (fun _ h => h) fun a i z n o x hn hx _ _ _ h => ?_
  · have acc := triples_eq i (56 * b) (by omega)
    rw [List.take_of_length_le (by omega)] at acc
    obtain ⟨l0, ln, pk⟩ := pick (slice (m.read p 1024) 0 1024) (fun a => (digits 32 (Spec.Keccak.little a) 256).take n) (n := n) fun a => by
      simp [digits]; omega
    obtain ⟨v, m', run, c, gr, rfl, rfl, has⟩ := dsa_call (l0 := l0) hb hn hp hd (by simp [li]) ap rfl ln
    refine ⟨_, _, run, _, c, by rw [List.length_take]; omega, gr, rfl, rfl, fun a o ea eo => ?_⟩
    obtain rfl := pk a ea
    have lt : ∀ x ∈ (List.range (56 * b)).flatMap (triple (raw i)), x < 8380417 := fun x hx => by
      obtain ⟨t, _, h⟩ := List.mem_flatMap.1 hx
      unfold triple at h; split at h <;> simp_all
    refine appends (w := 4) (N := 1024) (by decide) hn (by simp) (by simpa using gr.1) ea eo (fun x hx => by have := lt x hx; omega) ?_ has
    rw [acc]; exact List.map_congr_left fun x hx => by have := lt x hx; rw [sgn, ite_eq_right (by omega)]; rfl
  · simp only [Dsa.sample, Dsa.Appends, List.getElem!_cons_zero, List.getElem!_cons_succ, little_word hx, little_word (show n < 2 ^ 64 by omega)]
    exact h

end PQ.Port.Hand
