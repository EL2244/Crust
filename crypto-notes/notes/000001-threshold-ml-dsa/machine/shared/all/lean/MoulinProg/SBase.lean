import MoulinProg.SRep
import MoulinProg.LFacts
import MoulinProg.SCode
import Prog.Proof.Arith
/-! Facts on bytes, places and the oracles that the outer layer of a call uses. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

theorem j_put64.spec (s : Vec) (x : Nat) (hs : s.size = 8) (hx : x < 2 ^ 64) :
    j_put64.Does O [x] [s] fun _ out => (out 0).toList = le 8 x := by
  vc_start
  vc_for Fill s s₀ (fun i => x / 256 ^ i % 256) i
  · exact Fill.start
  · vc
    exact inv.wr (by omega) (by rw [Nat.pow_mul])
  · vc
    exact (inv.is sz_s).toList
theorem j_lenp.spec (n : Nat) (h : n < 2 ^ 32) : j_lenp.Does O [n] [] fun r _ => r = lenP n := by
  vc_start; vc
  unfold lenP; omega
theorem num_le (n x : Nat) : num (Moulin.le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [Moulin.le, tab, num, Nat.mod_one]
  | succ n ih =>
    have e : Moulin.le (n + 1) x = x % 256 :: Moulin.le n (x / 256) := by
      simp only [Moulin.le, tab, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
      congr 1
      exact List.map_congr_left fun i _ => by simp only [Function.comp, Nat.succ_eq_add_one, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have := ih (x / 256)
    unfold num at this ⊢
    rw [e, List.foldr_cons, this, Nat.pow_succ, Nat.mul_comm (256 ^ n), Nat.mod_mul]
theorem le_inj {n x y : Nat} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : Moulin.le n x = Moulin.le n y) : x = y := by
  have := congrArg num h
  rwa [num_le, num_le, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem valP_lt (a : FP) : a.val < 16291530649 := Sig.ZP.val_lt a
theorem valQ_lt (a : Fq) : a.val < 8380417 := Sig.ZP.val_lt a
theorem length_encP (l : List FP) : (encP l).length = lenP l.length := by
  induction l using encP.induct with
  | case1 a b l ih => rw [encP, List.length_append, length_le, ih]; simp only [lenP, List.length_cons]; omega
  | case2 a => rw [encP, length_le]; simp [lenP]
  | case3 => rfl
theorem length_encQ (l : List Fq) : (encQ l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encQ, List.flatMap_cons, List.length_append, length_le, ← encQ, ih, List.length_cons]; omega
theorem length_body (v : E2E.Vec) : (body v).length = lenP v.p.length + 3 * v.q.length := by
  rw [body, List.length_append, length_encP, length_encQ]
theorem encP_inj : ∀ {l m : List FP}, l.length = m.length → encP l = encP m → l = m
  | [], [], _, _ => rfl
  | [a], [b], _, h => by
    have := valP_lt a; have := valP_lt b
    rw [encP, encP] at h
    have v := le_inj (by omega) (by omega) h
    rw [Sig.ZP.ext v]
  | a :: b :: l, c :: d :: m, e, h => by
    have := valP_lt a; have := valP_lt b; have := valP_lt c; have := valP_lt d
    rw [encP, encP] at h
    have s := List.append_inj h (by rw [length_le, length_le])
    have v := le_inj (by omega) (by omega) s.1
    rw [Sig.ZP.ext (show a.val = c.val by omega), Sig.ZP.ext (show b.val = d.val by omega), encP_inj (by simpa using e) s.2]
  | [], _ :: _, e, _ | _ :: _, [], e, _ | [_], _ :: _ :: _, e, _ | _ :: _ :: _, [_], e, _ => by simp at e
theorem encQ_inj : ∀ {l m : List Fq}, l.length = m.length → encQ l = encQ m → l = m
  | [], [], _, _ => rfl
  | a :: l, b :: m, e, h => by
    have := valQ_lt a; have := valQ_lt b
    rw [encQ, encQ, List.flatMap_cons, List.flatMap_cons] at h
    have s := List.append_inj h (by rw [length_le, length_le])
    have v := le_inj (by omega) (by omega) s.1
    rw [Sig.ZP.ext v, encQ_inj (by simpa using e) s.2]
  | [], _ :: _, e, _ | _ :: _, [], e, _ => by simp at e
/-- Equal bodies of vectors of equal lengths. -/
theorem body_inj {u v : E2E.Vec} {n : Nat × Nat} (hu : u.Len n) (hv : v.Len n) (h : body u = body v) : u = v := by
  have s := List.append_inj h (by rw [length_encP, length_encP, hu.1, hv.1])
  have a := encP_inj (hu.1.trans hv.1.symm) s.1
  have b := encQ_inj (hu.2.trans hv.2.symm) s.2
  cases u; cases v
  cases a; cases b; rfl
theorem has_iff {a : Vec} {x : Nat} {b : Bytes} : Has a x b ↔ x + b.length ≤ a.size ∧ ∀ k, k < b.length → rd a (x + k) = b.getD k 0 := by
  refine and_congr_right fun h => ?_
  rw [cut, ← toList_slice]
  exact ⟨fun e k hk => by rw [← rd_slice_lt hk, rd_of_toList e], fun e => toList_of_rd (size_slice h) fun i hi => by
    rw [size_slice h] at hi; rw [rd_slice_lt hi, e i hi]⟩
theorem has_append {a : Vec} {x : Nat} {b c : Bytes} : Has a x (b ++ c) ↔ Has a x b ∧ Has a (x + b.length) c := by
  simp only [has_iff, List.length_append]
  refine ⟨fun ⟨h, e⟩ => ⟨⟨by omega, fun k hk => ?_⟩, by omega, fun k hk => ?_⟩, fun ⟨⟨h, e⟩, h', e'⟩ => ⟨by omega, fun k hk => ?_⟩⟩
  · rw [e k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
  · rw [Nat.add_assoc, e _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
  · by_cases c : k < b.length
    · rw [e k c, List.getD_eq_getElem?_getD (l := b ++ _), List.getElem?_append_left c, ← List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, ← e' _ (by omega)]
      congr 1; omega
theorem HasV.body {a : Vec} {x : Nat} {v : E2E.Vec} (h : HasV a x v) : Has a x (body v) := by
  exact has_append.2 ⟨h.1, by rw [length_encP]; exact h.2⟩
theorem Has.of_slice' {a : Vec} {x n : Nat} {b : Bytes} (h : x + n ≤ a.size) (e : (Lang.slice a x n).toList = b) : Has a x b := by
  have l : b.length = n := by rw [← e, length_toList', size_slice h]
  exact ⟨by omega, by rw [cut, l, ← toList_slice, e]⟩
theorem Has.shift {a : Vec} {o n x : Nat} {b : Bytes} (h : o + n ≤ a.size) (hx : x + b.length ≤ n) : Has (Lang.slice a o n) x b ↔ Has a (o + x) b := by
  simp only [has_iff, size_slice h]
  exact ⟨fun ⟨_, e⟩ => ⟨by omega, fun k hk => by rw [← e k hk, rd_slice_lt (by omega), Nat.add_assoc]⟩,
    fun ⟨_, e⟩ => ⟨hx, fun k hk => by rw [rd_slice_lt (by omega), ← e k hk, Nat.add_assoc]⟩⟩
/-- Block number b of the answer to a call that reads bytes. -/
theorem Tied.block {O : Oracle} {o : Ops} (T : Tied O o) {c : Call K} (w : Wf c) (u : use c = .bytes) {b n : Nat} (hb : b < 2 ^ 13) (hn : n ≤ 4096) :
    stream O .cshake (input c b) n = tab n fun t => (o.ro c).byte (4096 * b + t) := by
  rw [stream_eq_map, tab]
  exact List.map_congr_left fun t ht => T.bytes c b t w u hb (Nat.lt_of_lt_of_le (List.mem_range.1 ht) hn)
theorem Tied.take {O : Oracle} {o : Ops} (T : Tied O o) {c : Call K} (w : Wf c) (u : use c = .bytes) {n : Nat} (hn : n ≤ 4096) :
    stream O .cshake (input c 0) n = (o.ro c).take n := by
  rw [Tied.block T w u (by decide) hn, Big.take]
  simp only [Nat.mul_zero, Nat.zero_add]
theorem Tied.y {O : Oracle} {o : Ops} (T : Tied O o) {c : Call K} (w : Wf c) (u : use c = .bytes) :
    stream O .cshake (input c 0) 64 = bytesOf (o.ro c).y := by
  rw [Tied.take T w u (by decide), Big.take]
  apply List.ext_getElem (by simp [tab, bytesOf])
  intro i h1 h2
  have hi : i < 64 := by simpa [tab] using h1
  simp only [tab, bytesOf, List.getElem_map, List.getElem_range, List.getElem_finRange, Big.byte, Big.y]
  rw [dif_pos (by omega)]; rfl
/-- The n places from position a on. -/
def span (R : Par) (a n : Nat) : List Place := (R.places.drop a).take n
theorem Params.at {R : Par} {i : Place} {hd : Vec} (h : Params R i hd) {k : Nat} (hk : k < R.places.length) :
    rd hd (16 + k) = (R.places[k]).val := by
  rw [(has_iff.1 h.places).2 k (by simpa using hk), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
end Threshold.JPf
