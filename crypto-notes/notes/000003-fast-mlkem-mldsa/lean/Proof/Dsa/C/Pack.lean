import Proof.Dsa.C.Base
/-! # pack_hints -/
namespace PQ.Dsa.C
open NistP.Edge Math.Dsa

theorem word_ran {P X} (hP : Program.Extends P plain) {m : Mem} {r : Ptr} {d : List UInt8} (hl : d.length = 8) (hd : m.Holds r d) :
    Ran P X "word_from" [.ptr r] m (.int (unle d)) m := by
  edge_enter hP
  edge

def ones (a w : Nat) : List Nat := ((List.range 64).filter w.testBit).map (64 * a + ·)
def from' (m a : Nat) : List Nat := (List.range' a (4 - a)).flatMap fun a => ones a (digit 64 m a)
def laid (ω : Nat) (D : List Nat) : List UInt8 := D.map .ofNat ++ .replicate (ω - D.length) 0
def counts (ms : List Nat) (i : Nat) : List UInt8 := (List.range i).map fun i => .ofNat ((ms.take (i + 1)).flatMap places).length

theorem from_zero (m : Nat) : from' m 0 = places m := by rw [places_words, from', List.range_eq_range']; rfl
theorem from_succ (m : Nat) {a : Nat} (h : a < 4) : from' m a = ones a (digit 64 m a) ++ from' m (a + 1) := by
  rw [from', show 4 - a = 4 - (a + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]; rfl
theorem length_laid {ω D} (h : D.length ≤ ω) : (laid ω D).length = ω := by simp [laid]; omega
theorem laid_set {ω D} (h : D.length < ω) (x : Nat) : splice (laid ω D) D.length [UInt8.ofNat x] = laid ω (D ++ [x]) := by
  rw [laid, splice_right (by simp), List.length_map, Nat.sub_self, laid, List.map_append, List.append_assoc, List.length_append,
    show ω - D.length = ω - (D.length + [x].length) + 1 by simp; omega, List.replicate_succ]
  simp [splice]

theorem ctz_eq {w : Nat} (h0 : w ≠ 0) (h : w < 2 ^ 64) : ∃ t < 64, Op.eval .ctz ⟨64, false, true⟩ w 0 = some t ∧
    ∀ a, ones a w = (64 * a + t) :: ones a (w &&& (w - 1)) := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
  have li : i < 64 := Nat.lt_of_not_le fun c => by
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) c))] at hi; cases hi
  cases e : (List.range 64).find? w.testBit with
  | none => exact absurd hi (by simpa using List.find?_eq_none.1 e i (List.mem_range.2 li))
  | some t =>
    obtain ⟨a, b, c⟩ := List.find?_range_eq_some.1 e
    have b := List.mem_range.1 b
    exact ⟨t, b, e, fun _ => by rw [ones, lowest_one a (fun j hj => by simpa using c j hj) b]; rfl⟩

theorem pack_ran {P X} (hP : Program.Extends P plain) {m : Mem} {p r : Ptr} {k ω : Nat} {d : List UInt8} {ms : List Nat} (hk : k ≤ 8) (hω : ω ≤ 255)
    (hp : m.room p (ω + k) 1 = true) (hd : m.Holds r d) (hl : d.length = 32 * k) (ha : p.apart (ω + k) r (32 * k) = true)
    (hm : ms = (List.range k).map fun i => unle (slice d (32 * i) 32)) (few : (ms.flatMap places).length ≤ ω) :
    Ran P X "pack_hints" [.ptr p, .ptr r, .int k, .int ω] m .unset (m.write p (bytes (laid ω (ms.flatMap places) ++ counts ms k))) := by
  have ha := Ly.apart_iff.1 ha
  have lm : ms.length = k := by simp [hm]
  have le (i : Nat) : ((ms.take i).flatMap places).length ≤ ω := by
    rw [← List.take_append_drop i ms, List.flatMap_append, List.length_append] at few; omega
  edge_enter hP
  edge
  edge_loop (fun i : Nat => [(4, .int ((ms.take i).flatMap places).length), (5, .int i)])
    (fun i : Nat => m.write p (bytes (laid ω ((ms.take i).flatMap places) ++ counts ms i))) (fun i => i ≤ k) (fun i => k - i)
  · edge_again 0
    all_goals simp [laid, counts]
  edge_turn i hi
  have lc : (counts ms i).length = i := by simp [counts]
  edge
  edge_split h0
  · generalize hw : unle (slice d (32 * i) 32) = w
    have all : (ms.take (i + 1)).flatMap places = (ms.take i).flatMap places ++ places w := by
      rw [List.take_add_one, List.flatMap_append]; simp [hm, h0, hw]
    have le := le (i + 1)
    generalize hA : (ms.take (i + 1)).flatMap places = A at all le
    edge
    edge_loop (fun a : Nat × List Nat => [(4, .int a.2.length), (7, .int (64 * a.1))])
      (fun a : Nat × List Nat => m.write p (bytes (laid ω a.2 ++ counts ms i))) (fun a => a.1 ≤ 4 ∧ a.2 ++ from' w a.1 = A) (fun a => 4 - a.1)
    · edge_again ((0 : Nat), (ms.take i).flatMap places)
      rw [from_zero, all]
    edge_turn ⟨a, D⟩ ⟨h1, hD⟩
    have lD : D.length ≤ ω := by rw [← hD, List.length_append] at le; omega
    have ll := length_laid lD
    edge
    edge_split h2
    · have h2' : a < 4 := by omega
      edge calls [word_ran hP]
      edge_loop (fun b : Nat × List Nat => [(4, .int b.2.length), (8, .int b.1)])
        (fun b : Nat × List Nat => m.write p (bytes (laid ω b.2 ++ counts ms i)))
        (fun b => b.1 < 2 ^ 64 ∧ b.2 ++ (ones a b.1 ++ from' w (a + 1)) = A) (fun b => b.1)
      · edge_again (digit 64 w a, D)
        · rw [← hw, digit, unle_slice, unle_slice, show 256 = 2 ^ 8 from rfl]
          simp only [← Nat.pow_mul]
          congr 1
          refine Nat.eq_of_testBit_eq fun t => ?_
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
          by_cases c : t < 64
          · rw [decide_eq_true (show t + 64 * a < 8 * 32 by omega), Bool.true_and, show t + 64 * a + 8 * (32 * i) = t + 8 * (32 * i + 64 * a / 8) by omega]
          · simp [c]
        · exact digit_lt ..
        · rw [← from_succ w h2', hD]
      edge_turn ⟨u, E⟩ ⟨hu, hE⟩
      edge
      edge_split h3
      · obtain ⟨t, ht, e, o⟩ := ctz_eq h3 hu
        have lE : E.length < ω := by rw [← hE, o] at le; simp at le; omega
        have ll := length_laid (Nat.le_of_lt lE)
        edge
        refine Opt.intro e ?_
        have less : u &&& (u - 1) < u := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        edge
        edge_again (u &&& (u - 1), E ++ [64 * a + t])
        all_goals first | rw [laid_set lE] | (rw [← hE, o]; simp)
      · edge
        edge_again (a + 1, E)
        rw [← hE, show u = 0 by omega]; simp [ones]
    · have e : D = A := by rw [← hD, show a = 4 by omega]; simp [from']
      edge
      edge_again (i + 1)
      all_goals simp only [counts, List.range_succ, List.map_append, List.map_cons, List.map_nil, hA, e]
  · edge
    rw [show i = k by omega, List.take_of_length_le (by omega)]

theorem pack_serves {P X Λ} (hP : Program.Extends P plain) {T s k ω} (hk : k ≤ 8) (hω : ω ≤ 255) (g : Sig)
    (like : Like (packHintsC T s k ω).sig g) : 
    Serves P X Λ "pack_hints" { packHintsC T s k ω with sig := g } ∧ Steady P X Λ "pack_hints" { packHintsC T s k ω with sig := g } :=
  steady (cs := [k, ω]) (status := false) hP (like_params like (by simp [packHintsC, sig, Param.output, Param.input, Param.free])) like.1 (fun _ => rfl)
    fun m p r i hp _ hd hl ha few => by
      have few : ((masks k i).flatMap places).length ≤ ω := few
      have e : raw (packHints ω (masks k i)) = laid ω ((masks k i).flatMap places) ++ counts (masks k i) k := by
        have : (masks k i).length = k := by simp [masks]
        simp only [raw, packHints, laid, counts, List.map_append, List.map_map, List.map_replicate, this]; rfl
      refine ⟨packHints ω (masks k i), 0, ?_, by decide, ?_, rfl⟩
      · rw [← length_raw, e, List.length_append, length_laid few]; simp [counts]
      · rw [e]; exact pack_ran (.refl _) hk hω hp hd (by simp [hl]) ha (by simp [masks, little_part]) few

end PQ.Dsa.C
