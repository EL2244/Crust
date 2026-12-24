import NistP.Small.Words.Bridge
import Isa.Sym.Sound
/-! # Lanes of WADD, REDUCE, CHECK and END -/
namespace NistP.Small
variable [rt : Routines]
open Isa NistP.Arith
set_option exponentiation.threshold 600
variable {C : Curve} {R : C.S} {q : ℕ} {X : Format q} {I O : Side} {f : List W → List W} {P : List W → Prop} {k : ℕ} {x : List W}
local notation "y" => List.map (fun i => List.getD (f x) i 0) (List.range k)

omit rt in
theorem number_lt : ∀ l : List W, number l < 2 ^ (64 * l.length)
  | [] => by simp [number]
  | w :: l => by
    have := number_lt l; have := w.isLt
    rw [number, List.length_cons, mul_add, pow_add, mul_one]; generalize 2 ^ (64 * l.length) = B at *; omega

theorem add_lane {m g} (h : Refines m I O f P g) (hm : m = 2 ^ 576) (hg : ∀ a b, g [a, b] = [a + b]) {a b d} (la : a.length = 9) (lb : b.length = 9) (ld : d.length = 9)
    (i : linkIn I [.number a (2 ^ 576), .number b (2 ^ 576)]) (o : linkOut O k 1 [.result d none]) :
    Lane.Holds X (ideal C R) x y { name := "add", ins := [.data 0 a, .data 0 b], outs := [.data 0 d 0] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x a)] := h1
  have h2 : _ = [number (words x b)] := h2
  have lt {z : List W} {p : List ℕ} (l : p.length = 9) : number (words z p) < 2 ^ 576 := by simpa [words, l] using number_lt (words z p)
  obtain ⟨_, t, e⟩ := through1 h i o (.cons (number_holds (lt la)) (.cons (number_holds (lt lb)) .nil))
  obtain ⟨t1, -⟩ := result_holds t
  simp only [List.map, hg, List.cons.injEq, and_true, Int.cast_one, one_mul, ← t1] at e
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2]
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', hm, Nat.mod_eq_of_lt (lt ld)] at e
  rw [e]

theorem reduce_lane {m} (h : Refines m I O f P id) {a d} (i : linkIn I [.number a (2 * m)]) (o : linkOut O k 1 [.result d (some m)]) :
    Lane.Holds X (ideal C R) x y { name := "reduce", ins := [.const m, .data 0 a], outs := [.data 0 d 0] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [m] := h1
  have h2 : _ = [number (words x a)] := h2
  simp only [List.map, h1, h2, ideal, asks] at pre
  obtain ⟨_, t, e⟩ := through1 h i o (.cons (number_holds pre) .nil)
  obtain ⟨t1, t2⟩ := result_holds t
  simp only [List.map, id, List.cons.injEq, and_true, Int.cast_one, one_mul] at e
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, t1]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (t2 _ rfl)] at e
  rw [e]

theorem status_lane {F : Calls} {g : Fn} (n : g.nIn = 1) (h0 : g.eval F [0] = [1]) (h1 : g.eval F [-1] = [0]) :
    Lane.Holds X (ideal C R) x ((List.range 1).map ((g.eval F x).getD · 0)) { name := "status", ins := [.data 0 [0]], outs := [.data 0 (List.range 1) 0] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h : _ = [number (words x [0])] := h
  simp only [words, List.map, number, mul_zero, add_zero] at h
  simp only [List.map, h, ideal, asks] at pre
  have e : g.eval F x = g.eval F [x.getD 0 0] := by simp [Fn.eval, Fn.nodes, n]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h, e]
  rcases pre with z | z
  · rw [show x.getD 0 0 = 0 from BitVec.eq_of_toNat_eq z, h0]; rfl
  · rw [show x.getD 0 0 = -1 from BitVec.eq_of_toNat_eq z, h1]; rfl

/-- The borrow out of a − m − c. -/
def borrows : List W → List W → W → W
  | a :: r, m :: s, c => borrows r s (Op.eval (.borrow 64) a m c)
  | _, _, c => c

omit rt in
theorem borrows_eq : ∀ (a m : List W) (c : Bool), a.length = m.length → borrows a m (W.ofBool c) = W.ofBool (number a < number m + c.toNat)
  | [], [], c, _ => by cases c <;> rfl
  | a :: r, m :: s, c, l => by
    have hc : (W.ofBool c).toNat % 2 = c.toNat := by cases c <;> rfl
    have e : Op.eval (.borrow 64) a m (W.ofBool c) = W.ofBool (a.toNat < m.toNat + c.toNat) := by
      simp only [Op.eval, hc, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt m.isLt]
    rw [borrows, e, borrows_eq r s _ (by simpa using l), number, number]
    have := a.isLt; have := m.isLt; have := c.toNat_le
    refine congrArg W.ofBool (decide_eq_decide.2 ?_)
    by_cases h : a.toNat < m.toNat + c.toNat <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

omit rt in
theorem number_eq_zero : ∀ l : List W, number l = 0 ↔ ∀ w ∈ l, w = 0
  | [] => by simp [number]
  | w :: l => by
    rw [number, List.forall_mem_cons, ← number_eq_zero l, BitVec.toNat_eq]; simp

/-- If the result is ok under the mask that the borrow and a word z give, where z is zero exactly if all words are. -/
theorem check_lane {m : List W} (lm : m.length = 9) {z : W} (hz : z = 0 ↔ ∀ w ∈ words x (List.range' 1 9), w = 0)
    (h : (f x).getD 0 0 = x.getD 0 0 &&& if z = 0 then 0 else 0 - 0 - (borrows (words x (List.range' 1 9)) m 0 &&& 1)) :
    Lane.Holds X (ideal C R) x ((List.range 1).map ((f x).getD · 0))
      { name := "check", ins := [.data 0 [0], .data 0 (List.range' 1 9), .const (number m)], outs := [.data 0 (List.range 1) 0] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x [0])] := h1
  have h2 : _ = [number (words x (List.range' 1 9))] := h2
  have h3 : _ = [number m] := h3
  have b := borrows_eq (words x (List.range' 1 9)) m false (by simp [words, lm])
  rw [show W.ofBool false = 0 from rfl] at b
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, h3, List.headD_cons]
  rw [← number_eq_zero] at hz
  rw [b] at h
  generalize number (words x (List.range' 1 9)) = a at *
  simp only [words, List.range_succ, List.range_zero, List.nil_append, List.map, List.getD_cons_zero, number, mul_zero, add_zero, h, hz]
  by_cases z : a = 0
  · simp [z]
  · by_cases c : a < number m
    · simp only [z, c, Nat.pos_of_ne_zero z, if_false, and_self, if_true, Bool.toNat_false, add_zero, decide_true]
      rw [show (0 - 0 - (W.ofBool true &&& 1) : W) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    · simp only [z, c, and_false, if_false, Bool.toNat_false, add_zero, decide_false]
      rw [show (0 - 0 - (W.ofBool false &&& 1) : W) = 0#64 from rfl, BitVec.and_zero]; rfl

end NistP.Small
