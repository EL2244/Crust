import ShortChild.CircuitArithmeticValues
import ShortChild.CompiledSideTests
import HiddenChildCommitment.PlainReplay
/-! Rounds, positions and points of the child's opening. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.ShortChildVerifier.ShortOpeningTests
open TowerField SignatureRow SignatureCalls TowerProofs Finset IndexedVerifierText CellExtract IP
open TowerProofs.HiddenFolds (ek ek_xor ek_mul ek_0 ek_1 ptE cbK chE)
open TowerProofs.CellExtract (Cell)
open HiddenVerifierText (On)
abbrev Tr := IOP (List K) Cell (List K)
variable {α β : Type} (t : Text) (s : ℕ → K) (μ : K)
/-- Rn on rounds -/
def RR (φ : α → Prop) : List Ro → Tr α → Prop
  | [], p => ∃ a, p = .ret a ∧ φ a
  | r :: l, p => ∃ k, Rd (r.1.map s) true (r.2.cm ≠ 0) p k ∧ ∀ c, Sees s r.2 c → IndexedVerifierText.Rq t s r.2.l (RR φ l) (pos r.2 (t.dp r.2.l) t.jm μ (sqw r.2 c)) (k c)
variable {t s μ} {φ : α → Prop}
theorem rq_map {l} {f : Tr α → Prop} {g : Tr β → Prop} (F : Tr α → Tr β) (e : ∀ l x k, F (.read l x k) = .read l x fun w => F (k w)) (h : ∀ p, f p → g (F p)) : ∀ q p, IndexedVerifierText.Rq t s l f q p → IndexedVerifierText.Rq t s l g q (F p)
  | [], _, x => h _ x
  | _ :: q, _, ⟨_, a, b⟩ => ⟨_, a ▸ e .., fun u w v => rq_map F e h q _ (b u w v)⟩
theorem rr_rn : ∀ (l : List IndexedVerifierText.Sp) b p, (∀ x ∈ l, x.b ≠ t.mb ∧ (x.hi = false → x.cm = 0 ∧ x.ix = [])) → RR t s μ φ (rounds l b) p → IndexedVerifierText.Rn t s φ l μ (b.map s) p
  | [], _, _, _, x => x
  | u :: l, b, p, h, x => by
    have a := h u (.head _); have i := fun b p => rr_rn l b p fun x m => h x (.tail _ m)
    rw [rounds] at x; rw [IndexedVerifierText.Rn, nx, if_neg a.1, ← List.map_append]; split at x
    · rw [if_pos ‹_›]; exact x.imp fun _ z => ⟨z.1, fun c y => rq_map id (fun _ _ _ => rfl) (i []) _ _ (z.2 c y)⟩
    · rw [if_neg ‹_›]; exact ⟨(a.2 (Bool.eq_false_iff.2 ‹_›)).1, (a.2 (Bool.eq_false_iff.2 ‹_›)).2, i _ _ x⟩
theorem rr_end {ψ : β → Prop} {a} (y : ψ a) : ∀ l p, RR t s μ φ l p → RR t s μ ψ l (p.bind fun _ => .ret a)
  | [], _, ⟨_, e, _⟩ => ⟨a, e ▸ rfl, y⟩
  | r :: l, p, ⟨k, e, h⟩ => ⟨fun c => (k c).bind fun _ => .ret a, by
      clear h; generalize true = u, decide (r.2.cm ≠ 0) = c at e; induction e with | coin => exact .coin | com _ ih => exact .com ih | snd _ ih => exact .snd ih,
      fun c v => rq_map (·.bind fun _ => .ret a) (fun _ _ _ => rfl) (rr_end y l) _ _ (h c v)⟩
noncomputable def dE3 (m : List K) (i : ℕ) : FF := iF ⟨m.getD (3 * i) 0, m.getD (3 * i + 1) 0, m.getD (3 * i + 2) 0⟩
variable {ρ : Env}
theorem ev_trip (c : List ℕ) (i) : ev ρ (trip (c.map wF))[i]! = dE3 (c.map ρ.v) i := by
  rw [trip, cut, map_R, List.length_map]
  by_cases h : i < (c.length + 3 - 1) / 3
  · have : ∀ j < 3, (((((c.map wF).drop (3 * i)).take 3).map (·.a)).getD j (cs 0)).v ρ = (c.map ρ.v).getD (3 * i + j) 0 := fun j u => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, List.getElem?_drop, u, if_true]; cases getElem? c (3 * i + j) <;> rfl
    rw [get_R _ h]; exact congrArg iF (T.ext (this 0 (by omega)) (this 1 (by omega)) (this 2 (by omega)))
  · rw [ev_big (by simpa using h), dE3, List.getD_eq_default, List.getD_eq_default, List.getD_eq_default]; exact iF_zero.symm; all_goals simp; omega
theorem ev_msg (c : List ℕ) {n i} (h : 3 * i + 2 < n) : ev ρ (trip ((c.take n).map wF))[i]! = dE3 (c.map ρ.v) i := by
  rw [ev_trip, dE3, dE3]; simp only [List.getD_eq_getElem?_getD, List.map_take, List.getElem?_take, h, show 3 * i < n by omega, show 3 * i + 1 < n by omega, if_true]
theorem coin_eq {x c} (h : Sees ρ.v x c) : iF ⟨HiddenFolds.wd c 4, HiddenFolds.wd c 5, HiddenFolds.wd c 6⟩ = ev ρ (coin x) := by
  have := h.2.1; injection this with a u; injection u with b u; injection u with d u; exact congrArg iF (T.ext a b d)
theorem ch_eq {x c} (h : Sees ρ.v x c) : chE c = some (ev ρ (coin x)) := (if_pos BitVec.and_zero).trans (congrArg _ (coin_eq h))
theorem chG_eq {x c g} (e : x.g = g) (h : Sees ρ.v x c) : HiddenFolds.chG g c = some (ev ρ (coin x)) := (if_pos (e ▸ h.1)).trans (congrArg _ (coin_eq h))
theorem rr_one {r : Ro} {l n g} {k : List K → FF → Tr α} (a : r.2.cm = 0) (b : r.2.ix = []) (e : r.2.g = g) (h : RR t ρ.v μ φ l (k (r.1.map ρ.v) (ev ρ (coin r.2)))) :
    RR t ρ.v μ φ (r :: l) (.send n fun m => (chal (HiddenFolds.chG g) .ret).andThen (k m)) := ⟨_, by rw [a]; exact .snd (.snd .coin), fun c y => by simpa only [IndexedVerifierText.pos, b, List.zipIdx_nil, List.flatMap_nil, IndexedVerifierText.Rq, chG_eq e y, if_true, andThen] using h⟩
theorem rr_com {r : Ro} {l} {k : FF → Tr α} (a : r.2.cm ≠ 0) (b : r.2.ix = []) (h : RR t ρ.v μ φ l (k (ev ρ (coin r.2)))) :
    RR t ρ.v μ φ (r :: l) (.commit 0 ((chal chE .ret).andThen k)) := ⟨_, by rw [decide_eq_true a]; exact .com (.snd .coin), fun c y => by simpa only [IndexedVerifierText.pos, b, List.zipIdx_nil, List.flatMap_nil, IndexedVerifierText.Rq, ch_eq y, if_true, andThen] using h⟩
theorem and_bind {γ} (p : IP (List K) Cell β) (f : β → IP _ _ γ) (g : γ → Tr α) : (p.bind f).andThen g = p.andThen fun a => (f a).andThen g := by induction p <;> simp [IP.bind, andThen, *]
theorem rr_sr {l g} : ∀ (r : List Ro) c (f : _ → Tr α), okR g r → RR t ρ.v μ φ l (f ((coins (r.map (rn 2))).map (ev ρ), ev ρ (srndT (r.map (rn 2)) c))) → RR t ρ.v μ φ (r ++ l) ((HiddenFolds.sr dE3 (HiddenFolds.chG g) r.length (ev ρ c)).andThen f)
  | [], _, _, _, h => h
  | x :: r, c, f, o, h => by
    simp only [okR, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at o
    have := rr_sr r (ml (coin x.2) (ml (coin x.2) (rn 2 x).1[1]! c) (rn 2 x).1[0]!) (fun o => f (ev ρ (coin x.2) :: o.1, o.2)) o.2 h
    refine ⟨_, by rw [o.1.1.1]; exact .snd (.snd .coin), fun y z => ?_⟩
    simp only [IndexedVerifierText.pos, o.1.1.2, List.zipIdx_nil, List.flatMap_nil, IndexedVerifierText.Rq, chG_eq o.1.2 z, and_bind, if_true]
    simp only [ev_ml, rn, ev_msg _ (show 3 * 0 + 2 < 3 * 2 by omega), ev_msg _ (show 3 * 1 + 2 < 3 * 2 by omega), add_comm _ (dE3 _ 0), add_comm _ (ev ρ c)] at this; exact this
theorem rq_read {l} {f : Tr α → Prop} : ∀ n (q : Fin n → Qr × ℕ × ℕ) (k : (Fin n → List K) → Tr α), (∀ c, (∀ j, On s (bd (q j)) ∧ On s ((q j).1.cols.zip (pad (t.nw l) (c j)))) → f (k c)) →
    IndexedVerifierText.Rq t s l f (List.ofFn q) (readF l n (fun j => (q j).2.1 + 2 ^ t.dp l * (q j).1.j) k)
  | 0, _, _, h => h _ (·.elim0)
  | n + 1, q, k, h => by rw [List.ofFn_succ]; exact ⟨_, rfl, fun a w b => rq_read n _ _ fun c y => h _ (Fin.cases ⟨a, b⟩ y)⟩
/-! positions -/
theorem rp_bit {d} {M : K} (h : M.toNat < 2 ^ d) : ∀ n, n * d ≤ 64 → ∀ i b, b < d → (kmul M (rp n d)).toNat.testBit (b + i * d) = (decide (i < n) && M.toNat.testBit b)
  | 0, _, _, _, _ => by simp [rp]
  | n + 1, l, i, b, u => by
    have f : ∀ (r : List ℕ) a, r.foldr (fun i a => a ^^^ BitVec.twoPow 64 (i * d)) a = r.foldr (fun i a => a ^^^ .twoPow 64 (i * d)) 0 ^^^ a := fun r a => by induction r <;> simp [*]; ac_rfl
    rw [Nat.succ_mul] at l
    rw [rp, List.range_succ, List.foldr_append, f, ← rp, kmul_xor, BitVec.toNat_xor, Nat.testBit_xor, rp_bit h n (by omega) i b u, List.foldr_cons, List.foldr_nil, show ∀ x : K, 0 ^^^ x = x from fun _ => BitVec.zero_xor, kmul_comm, HiddenVerifierText.shl _ d _ h l, Nat.testBit_two_pow_mul]
    rcases lt_trichotomy i n with c | rfl | c
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt c); rw [Nat.succ_mul] at this; simp [c, c.le, Nat.lt_succ_iff, show ¬ n * d ≤ b + i * d by omega]
    · simp
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt c); rw [Nat.succ_mul] at this
      simp [c.not_gt, c.not_ge, Nat.lt_succ_iff, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (show d ≤ b + i * d - n * d by omega)))]
theorem dig_eq {d n i} {M : K} (h : M.toNat < 2 ^ d) (l : n * d ≤ 64) (u : i < n) (c : K) : let x := c.toNat / 2 ^ (i * d) % 2 ^ d; let y := c &&& kmul M (rp n d)
    y.toNat / 2 ^ (i * d) % 2 ^ d = x &&& M.toNat ∧ ((c &&& .ofNat 64 (2 ^ (n * d) - 1)) ^^^ y).toNat / 2 ^ (i * d) % 2 ^ d = x ^^^ (x &&& M.toNat) := by
  have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt u); rw [Nat.succ_mul] at this
  constructor <;> refine Nat.eq_of_testBit_eq fun b => ?_ <;> by_cases v : b < d <;>
    simp only [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_self]
  all_goals simp [rp_bit h n l i b v, u, show b + i * d < n * d by omega, show b + i * d < 64 by omega]
theorem sqw_get (x : IndexedVerifierText.Sp) (c : Cell) {i} (h : i < 8 * x.sq.length) : (sqw x c).getD i 0 = HiddenFolds.wd c (8 + i) := by
  have : ∀ (l : List ℕ) k i, i < 8 * l.length → ((l.zipIdx k).flatMap fun q => let y := c (.ofNat _ (q.2 + 1)); y.lo.l ++ y.hi.l).getD i 0 = HiddenFolds.wd c (8 * (k + 1) + i) := fun l => by
    induction l with
    | nil => simp
    | cons _ l ih =>
      intro k i h; rw [List.zipIdx_cons, List.flatMap_cons]
      by_cases u : i < 8
      · rw [List.getD_append _ _ _ _ u, HiddenFolds.wd, show (8 * (k + 1) + i) / 8 = k + 1 by omega]; exact congrArg (List.getD _ · _) (by simp; omega)
      · rw [List.getD_append_right _ _ _ _ (not_lt.1 u), ih _ _ (by simp at h; show i - 8 < _; omega)]; exact congrArg _ (by show _ + (i - 8) = _; omega)
  exact this _ 0 i h
/-! points -/
theorem pt_xor (a b) : ptE (a ^^^ b) = ptE a + ptE b := by
  simp only [ptE, TowerProofs.om, ← sum_add_distrib, Nat.testBit_xor]; exact sum_congr rfl fun i _ => by cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]
theorem pt_sum {y n} (h : y < 2 ^ n) (l : y < 2 ^ 32) : ∑ i ∈ range n, (if y.testBit i then ek (cbK i) else 0) = ptE y := by
  have : ∀ a b, y < 2 ^ a → a ≤ b → ∑ i ∈ range a, (if y.testBit i then ek (cbK i) else 0) = ∑ i ∈ range b, if y.testBit i then ek (cbK i) else 0 := fun a b u v =>
    sum_subset (range_mono v) fun i _ m => by rw [Nat.testBit_lt_two_pow (u.trans_le (Nat.pow_le_pow_right two_pos (by simpa using m)))]; rfl
  exact (this n _ h (le_max_left _ 32)).trans (this 32 _ l (le_max_right _ _)).symm
variable (cb : ∀ i < 33, CB[i]! = cbK i)
include cb
theorem om_eq {y} (l : y < 2 ^ 32) : ek (ShortChildVerifier.om y) = ptE y := by
  have : ∀ n ≤ 33, ek ((List.range n).foldl (fun r i => if y.testBit i then r ^^^ CB[i]! else r) 0) = ∑ i ∈ range n, if y.testBit i then ek (cbK i) else 0 := fun n => by
    induction n with | zero => exact fun _ => ek_0 | succ n ih => intro u; rw [List.range_succ, List.foldl_append, sum_range_succ, ← ih (by omega), List.foldl_cons, List.foldl_nil, cb n u]; split; exacts [ek_xor .., (add_zero _).symm]
  exact (this 33 le_rfl).trans (pt_sum (by omega) l)
theorem pt_bits {b : List F} {y} (h : y < 2 ^ b.length) (l : b.length ≤ 32) (e : ∀ i < b.length, ev ρ b[i]! = if y.testBit i then 1 else 0) : ((b.zipIdx.map fun (b, h) => sk CB[h]! b).map (ev ρ)).sum = ptE y := by
  rw [← pt_sum h (h.trans_le (Nat.pow_le_pow_right two_pos l)), ← sum_R]; congr 1
  refine List.ext_getElem (by simp) fun i u _ => ?_
  simp only [List.length_map, List.length_zipIdx] at u; have := e i u; rw [getElem!_pos b i u] at this; simp [R, this, cb i (by omega)]
omit cb
theorem ek_bit (x i) : ek (.ofNat 64 (x / 2 ^ i % 2)) = if x.testBit i then 1 else 0 := by rw [Nat.testBit_eq_decide_div_mod_eq]; rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with e | e <;> simp [e, ek_0, ek_1]
theorem ev_bits (y) : ∀ g, On ρ.v (bits y g) → (bitsF g).length = ht g ∧ ∀ i < ht g, ev ρ (bitsF g)[i]! = if y.testBit i then 1 else 0
  | [], _ => ⟨rfl, nofun⟩
  | .cap c :: _, h => ⟨rfl, fun i u => by obtain rfl := Nat.lt_one_iff.1 u; exact (ev_kF _).trans ((congrArg ek (h _ (.head _))).trans (by simpa using ek_bit y 0))⟩
  | .one a :: g, h => by
    have i := ev_bits y g fun e m => h e (.tail _ m); have e : ρ.v _ = _ := h _ (.head _)
    refine ⟨by simp [bitsF, ht, i.1], fun j u => ?_⟩
    rw [bitsF, get_app i.1]; split; exact i.2 j ‹_›
    obtain rfl : j = ht g := by simp only [ht] at u; omega
    rw [Nat.sub_self, ← ek_bit]; refine (ev_kF _).trans (congrArg ek ?_)
    rw [v_sc, v_x2]; show kmul (ρ.v _ ^^^ HiddenVerifierText.v0) _ = _; rw [e]; rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ ht g) with e | e <;> simp only [e] <;> decide +kernel
  | .tri _ _ p q r :: g, h => by
    simp only [IndexedVerifierText.bits, On, List.forall_mem_cons] at h; have i := ev_bits y g h.2.2.2
    refine ⟨by simp [bitsF, ht, i.1], fun j u => ?_⟩
    rw [bitsF, get_app i.1]; split; exact i.2 j ‹_›
    obtain ⟨k, rfl⟩ : ∃ k, j = ht g + k := ⟨j - ht g, by omega⟩
    have : k < 3 := by simp only [ht] at u; omega
    rw [Nat.add_sub_cancel_left, ← ek_bit, pow_add, ← Nat.div_div_eq_div_mul]
    interval_cases k <;> refine (ev_kF _).trans (congrArg ek ?_); exacts [h.2.2.1.trans (by congr 1; omega), h.2.1.trans (by congr 1; omega), h.1.trans (by congr 1; omega)]
end CompiledCircuits.ShortChildVerifier.ShortOpeningTests
