import NistP.Small.Check.ExtraClaims
import NistP.Small.Text.Units
/-! # Lanes of the further units -/
namespace NistP.Small.Extra
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Arith Text
open NistP.SmallBase.Bits (const eval_const)
set_option exponentiation.threshold 700
variable {F : Calls} {C : Curve} {R : C.S} {X : Format C.p} {x : List W}

omit rt in
theorem of_bits {g : Fn} {k} (l : g.outs.length = k) (form : ℕ → SmallBase.Bits.Form) (h : givesAt g ((grid k 64).map fun e => (e.1, e.2, form (64 * e.1 + e.2))) = true) {v} (hv : v < 2 ^ (64 * k))
    (e : ∀ i < 64 * k, (form i).eval (SmallBase.Words.val 64 x) = v.testBit i) : words ((List.range k).map ((g.eval F x).getD · 0)) (List.range k) = g.eval F x ∧ number (g.eval F x) = v := by
  have ly : (g.eval F x).length = k := by simp [Fn.eval, l]
  refine ⟨by rw [Cert.Inv.range_map_getD ly]; exact Cert.Inv.range_map_getD ly, Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [number_val (g.eval F x), SmallBase.Bits.testBit_val]
  by_cases c : i < 64 * k
  · rw [(givesAt_sound h x (i / 64, i % 64, _) (List.mem_map.2 ⟨_, mem_grid (by omega) (Nat.mod_lt _ (by decide)), rfl⟩)).2.2, Nat.div_add_mod, e i c]
  · rw [Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))), List.getD_eq_default _ _ (by omega)]; simp

theorem bit_lane {w lo name} {l : List ℕ} (ne : name ≠ "") (h : givesAt (bitFn w lo) ((grid 1 64).map fun e => (e.1, e.2, if 64 * e.1 + e.2 = 0 then bitOf r9 (64 * w + lo) else const false)) = true)
    (g : ∀ a < 2 ^ 576, gives C R name ([a] :: l.map ([·])) = [[(a.testBit (64 * w + lo)).toNat]]) :
    Lane.Holds X (ideal C R) x ((List.range 1).map (((bitFn w lo).eval F x).getD · 0)) ⟨name, .data 0 r9 :: l.map .const, [.data 0 [0] 0, .fields 0 [(32, 0)]], []⟩ := by
  have cs : ∀ (l : List ℕ) vs, List.Forall₂ (Arg.Holds X x) (l.map .const) vs → vs.map (·.2) = l.map ([·]) := fun l => by
    induction l with
    | nil => rintro _ ⟨⟩; rfl
    | cons a l ih => rintro _ (_ | ⟨h, t⟩); exact congrArg₂ _ h (ih _ t)
  refine Lane.named ne ?_
  rintro _ (_ | ⟨h1, t⟩) -
  have h1 : _ = [number (words x r9)] := h1
  have lt : number (words x r9) < 2 ^ 576 := by simpa [words] using number_lt (words x r9)
  have sm (b : Bool) : b.toNat < 2 ^ 32 := by cases b <;> decide
  obtain ⟨a, b⟩ := of_bits (F := F) (x := x) (k := 1) rfl (fun i => if i = 0 then bitOf r9 (64 * w + lo) else const false) h (v := ((number (words x r9)).testBit (64 * w + lo)).toNat) ((sm _).trans (by decide)) fun i _ => by
    split <;> rename_i c
    · rw [bitOf_eval, c]; cases Nat.testBit _ _ <;> rfl
    · rw [eval_const, Nat.testBit_lt_two_pow]
      exact (Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow c)
  obtain ⟨y, ey⟩ : ∃ y, (bitFn w lo).eval F x = [y] := ⟨_, rfl⟩
  rw [ey] at b
  have k : y.toNat = ((number (words x r9)).testBit (64 * w + lo)).toNat := by simpa [number] using b
  rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> simp only [Out.Holds, Format.has, Fields, if_true, ideal, List.map_cons, h1, cs _ _ t, g _ lt, ey, List.getD_cons_zero, List.range_one, List.map_nil]
  · rw [← k]; simp [words, number]
  · exact ⟨congrArg ([·]) ((Nat.mod_eq_of_lt (sm _)).symm.trans (congrArg (· % 2 ^ 32) k.symm)), trivial⟩

theorem up_lane {k} (h : givesAt (upFn k) ((grid 9 64).map fun e => (e.1, e.2, if 64 * e.1 + e.2 < k then const false else bitOf r9 (64 * e.1 + e.2 - k))) = true) :
    Lane.Holds X (ideal C R) x (r9.map (((upFn k).eval F x).getD · 0)) ⟨"up", [.data 0 r9, .const k], [Text.number9], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x r9)] := h1
  have h2 : _ = [k] := h2
  obtain ⟨a, b⟩ := of_bits (F := F) (x := x) (k := 9) (by simp [upFn]) (fun i => if i < k then const false else bitOf r9 (i - k)) h (v := number (words x r9) * 2 ^ k % 2 ^ 576) (Nat.mod_lt _ (Nat.two_pow_pos _)) fun i hi => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
    split <;> rename_i c
    · simp [eval_const, Nat.not_le.2 c]
    · simp [bitOf_eval, Nat.not_lt.1 c, hi]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, a, b]

theorem large_lane (h : givesAt largeFn ((grid 1 64).map fun e => (e.1, e.2, bitOf r9 (64 * e.1 + e.2 + 574))) = true) :
    Lane.Holds X (ideal C R) x ((List.range 1).map ((largeFn.eval F x).getD · 0)) ⟨"shift", [.data 0 r9, .const 574], [.data 0 [0] 0], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x r9)] := h1
  have h2 : _ = [574] := h2
  have lt : number (words x r9) < 2 ^ 576 := by simpa [words] using number_lt (words x r9)
  obtain ⟨a, b⟩ := of_bits (F := F) (x := x) (k := 1) rfl (fun i => bitOf r9 (i + 574)) h (v := number (words x r9) / 2 ^ 574) (by omega) fun i _ => by
    rw [bitOf_eval, Nat.testBit_div_two_pow]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, show words _ [0] = _ from a, b]

theorem hiding_lane {L c} : Lane.Holds X (ideal C R) x ((List.range L).map (((sameFn' L).eval F x).getD · 0)) (veiling L c) := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨⟨h1, h2⟩, ⟨⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have w : words ((List.range L).map (((sameFn' L).eval F x).getD · 0)) (List.range L) = words x (List.range L) := List.map_congr_left fun i hi => by
    have := List.mem_range.1 hi
    simp [sameFn', Fn.eval, Fn.nodes, Isa.Atom.eval, this, List.getD_eq_getElem?_getD]
  simp only [Out.Holds, veiling, w, Expr.value, List.map, ideal, gives, h2, List.getD_cons_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.headD_cons, ZMod.natCast_zmod_val]
  exact h1

theorem sub_lane {g : Fn} {P} (n : g.nIn = 18) (l : g.outs.length = 10) (h : SmallBase.Words.Modulus.diff.Holds (g.eval F) P) :
    Lane.Holds X (ideal C R) x ((List.range 10).map ((g.eval F x).getD · 0)) ⟨"sub", [.data 0 r9, .data 0 (List.range' 9 9)], [Text.number9], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x r9)] := h1
  have h2 : _ = [number (words x (List.range' 9 9))] := h2
  obtain ⟨a, e⟩ := SmallBase.Words.Modulus.diff_fact h x
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2]
  have e0 (y : List W) (s) : Cert.Inv.num 64 (Cert.Inv.uAt y) s 9 = number (words y (List.range' s 9)) := by
    rw [number_num, show (words y (List.range' s 9)).length = 9 by simp [words]]
    exact Cert.Inv.num_congr fun i hi => by simp [Cert.Inv.uAt, words, hi]
  have w : words ((List.range 10).map ((g.eval F x).getD · 0)) r9 = words (g.eval F x) (List.range' 0 9) := List.map_congr_left fun i hi => by
    have := List.mem_range.1 hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have lt (y : List W) (s) : number (words y (List.range' s 9)) < 2 ^ 576 := by simpa [words] using number_lt (words y (List.range' s 9))
  rw [e0, e0, e0] at e
  rw [w, show words x r9 = words x (List.range' 0 9) from rfl]
  have key (z a b : ℕ) (c : ℤ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (e : (z : ℤ) - 2 ^ 576 * c = a - b) (hz : z < 2 ^ 576) (hb : b < 2 ^ 576) : (a + (2 ^ 576 - b)) % 2 ^ 576 = z := by omega
  exact congrArg ([·]) (key _ _ _ _ (Int.natCast_nonneg _) a e (lt ..) (lt ..))

end NistP.Small.Extra
