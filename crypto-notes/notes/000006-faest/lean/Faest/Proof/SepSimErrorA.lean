import Faest.Proof.SepDefs
import Faest.Proof.IdealPrp
/-! The simulator of the oracle: cells, the invariant of its table, and the error of one answer. -/
namespace Faest.Sep.Sim
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {a : Nat}

theorem g_cases (hg : Good C) : (C.g = 1 ∨ C.g = 2 ∨ C.g = 3) ∧ nblk ((if C.P.em then 2 else 4) * C.P.lam) ≤ 2 ^ C.g := by
  unfold Ctx.g
  rcases hg.lam with h | h | h <;> rw [h] <;> cases C.P.em <;> decide

theorem mem_cell (hg : Good C) {x x' : Block} : x' ∈ C.cell x ↔ x'.toNat / 2 ^ C.g = x.toNat / 2 ^ C.g := by
  have h1 := x.isLt
  have h2 := x'.isLt
  simp only [Ctx.cell, List.mem_map, List.mem_range, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  have hc := (g_cases hg).1
  generalize C.g = g at *
  constructor
  · rintro ⟨j, hj, e⟩
    rcases hc with rfl | rfl | rfl <;> omega
  · intro e
    refine ⟨x'.toNat % 2 ^ g, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    rcases hc with rfl | rfl | rfl <;> omega

theorem toNat_ivAdd (iv : Block) (t : Nat) : ∃ hi, ∀ j, (ivAdd iv t j).toNat = hi * 2 ^ 32 + (iv.toNat % 2 ^ 32 + j) % 2 ^ 32 := by
  refine ⟨((iv.extractLsb' 96 32 + BitVec.ofNat 32 t) ++ iv.extractLsb' 32 64).toNat, fun j => ?_⟩
  unfold ivAdd
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
  simp [BitVec.toNat_add]

theorem same_cell (hg : Good C) {iv : Block} (h : C.aligned iv = true) (t : Nat) {j : Nat} (hj : j < 2 ^ C.g) :
    (ivAdd iv t j).toNat / 2 ^ C.g = (ivAdd iv t 0).toNat / 2 ^ C.g := by
  obtain ⟨hi, e⟩ := toNat_ivAdd iv t
  simp only [aligned, beq_iff_eq] at h
  rw [e, e]
  have hc := (g_cases hg).1
  generalize C.g = g at *
  rcases hc with rfl | rfl | rfl <;> omega

theorem leafIns_cell (hg : Good C) {iv : Block} (h : C.aligned iv = true) {i x} (hx : x ∈ leafIns C iv i) :
    x.toNat / 2 ^ C.g = (ivAdd iv (i + C.P.L - 1) 0).toNat / 2 ^ C.g := by
  simp only [leafIns, Tree.pts, prgSet, List.map_map, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact same_cell hg h _ (Nat.lt_of_lt_of_le hj (g_cases hg).2)

theorem commit_congr {e e' : C.Key → Block → Block} {uh : BitVec (3 * C.P.lam)} {iv i r}
    (h : ∀ x ∈ leafIns C iv i, e r x = e' r x) :
    ({ C with E := e } : Ctx).leafCommit uh iv i r = ({ C with E := e' } : Ctx).leafCommit uh iv i r := by
  have p (m : Nat) (hm : m = (if C.P.em then 2 else 4) * C.P.lam) :
      ({ C with E := e } : Ctx).prg r iv (i + C.P.L - 1) m = ({ C with E := e' } : Ctx).prg r iv (i + C.P.L - 1) m := by
    unfold prg joinBlocks
    refine congrArg _ (xorNat_congr fun j hj => ?_)
    show (e r _).toNat <<< _ = (e' r _).toNat <<< _
    rw [h]
    simp only [leafIns, Tree.pts, prgSet, List.map_map, List.mem_map, List.mem_range]
    exact ⟨j, hm ▸ hj, rfl⟩
  unfold leafCommit
  by_cases em : C.P.em = true
  · rw [ite_eq_left em, ite_eq_left em]
    exact congrArg _ (p _ (by simp [Params.ncom, em]))
  · rw [ite_eq_right em, ite_eq_right em]
    dsimp only
    rw [p _ (by simp [em])]
    rfl

def Has (t : C.Known) (k : C.Key) (x : Block) : Prop := (t.lookup (k, x)).isSome = true

/-- The table agrees with the cipher and holds every known value under a weak key. -/
structure Link (a : Nat) (T : Tab C.P.lam 128) (t : C.Known) : Prop where
  wf : WF T
  val : ∀ E, Agrees E T → ∀ k x y, t.lookup (k, x) = some y → E.enc k x = y
  all : ∀ e ∈ T, C.weak a e.k = true → Has t e.k e.x

/-- The known blocks of a key are whole cells, and at most half of all blocks or all. -/
structure Closed (t : C.Known) : Prop where
  cells : ∀ k x x', Has t k x → x'.toNat / 2 ^ C.g = x.toNat / 2 ^ C.g → Has t k x'
  few : ∀ k, (∀ x, Has t k x) ∨ ∃ l : List Block, l.length ≤ 2 ^ 127 ∧ ∀ x, Has t k x → x ∈ l

theorem cnt_le_of {T : Tab C.P.lam 128} (h : WF T) {k} {l : List Block} (hl : ∀ e ∈ T, e.k = k → e.x ∈ l) :
    cnt k T ≤ l.length := by
  rw [← used_length ⟨false, k, 0⟩]
  refine (used_nodup h _).length_le_of_subset fun x hx => ?_
  obtain ⟨e, he, h1, h2⟩ := mem_used.1 hx
  exact (show e.x = x from h2) ▸ hl e he h1

def weakKeys (C : Ctx) (a : Nat) : List C.Key := (List.range (2 ^ (C.P.lam - a))).map fun j => .ofNat _ (j * 2 ^ a)

theorem mem_weakKeys (ha : a < C.P.lam) {r : C.Key} (h : C.weak a r = true) : r ∈ weakKeys C a := by
  simp only [weak, beq_iff_eq] at h
  refine List.mem_map.2 ⟨r.toNat / 2 ^ a, List.mem_range.2 ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show C.P.lam - a + a = C.P.lam by omega]
    exact r.isLt
  · rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]; simp

/-- The simulator's answer. -/
def ans (a : Nat) (s : BitVec (C.P.lam - a)) (t : C.Known) (q : BrkQ C.P a) : Option (Option C.Key) :=
  ({ C with E k x := (t.lookup (k, x)).getD 0 } : Ctx).brk a s (fun r => (t.lookup (r, ivAdd q.iv (q.i + C.P.L - 1) 0)).isSome) q

theorem miss (hg : Good C) {T t} (hl : Link a T t) (hc : Closed t) {E : C.Ciph} (hE : Agrees E T) {s : BitVec (C.P.lam - a)} {q : BrkQ C.P a}
    (h : (C.withE E).brk a s (fun _ => true) q ≠ ans a s t q) : C.aligned q.iv = true ∧ ∃ r, C.weak a r = true ∧
      ¬Has t r (ivAdd q.iv (q.i + C.P.L - 1) 0) ∧ ((C.withE E).leafCommit q.uh q.iv q.i r).2 = q.y := by
  refine Classical.byContradiction fun hn => h ?_
  unfold ans brk
  split
  · refine congrArg some ?_
    by_cases al : C.aligned q.iv = true
    · refine (ite_eq_left al).trans (Eq.trans ?_ (ite_eq_left al).symm)
      refine congrArg (List.find? · _) (funext fun r => ?_)
      show (C.weak a r && true && ((C.withE E).leafCommit q.uh q.iv q.i r).2 == q.y) =
        (C.weak a r && (t.lookup (r, ivAdd q.iv (q.i + C.P.L - 1) 0)).isSome &&
          (({ C with E k x := (t.lookup (k, x)).getD 0 } : Ctx).leafCommit q.uh q.iv q.i r).2 == q.y)
      by_cases w : C.weak a r = true
      · by_cases k : Has t r (ivAdd q.iv (q.i + C.P.L - 1) 0)
        · rw [show (t.lookup (r, ivAdd q.iv (q.i + C.P.L - 1) 0)).isSome = true from k]
          rw [commit_congr (C := C) (e := E.enc) (e' := fun k x => (t.lookup (k, x)).getD 0) fun x hx => ?_]
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hc.cells r _ x k (leafIns_cell hg al hx))
          rw [hl.val E hE _ _ _ hy, hy]; rfl
        · have k' : (t.lookup (r, ivAdd q.iv (q.i + C.P.L - 1) 0)).isSome = false := Bool.eq_false_iff.2 k
          rw [k', w, beq_false_of_ne fun e => hn ⟨al, r, w, k, e⟩]; rfl
      · rw [Bool.eq_false_iff.2 w]; rfl
    · exact (ite_eq_right al).trans (ite_eq_right al).symm
  · rfl

theorem miss_le (hg : Good C) (hW : Window C) (ha : a < C.P.lam) {T t} (hl : Link a T t) (hc : Closed t)
    (s : BitVec (C.P.lam - a)) (q : BrkQ C.P a) :
    cexp T (fun E => ind ((C.withE E).brk a s (fun _ => true) q ≠ ans a s t q)) ≤ C.epsBrk a 1 := by
  have p0 (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have e0 : (0 : Rat) ≤ 2 ^ 8 / 2 ^ (2 * C.P.lam) := by
    have := div_le_div_right' (a := 0) (b := 2 ^ 8) (Rat.le_of_lt (p0 (2 * C.P.lam))) (by decide +kernel)
    rwa [Rat.div_def 0, Rat.zero_mul] at this
  let P (r : C.Key) (E : C.Ciph) : Prop := (C.aligned q.iv = true ∧ C.weak a r = true ∧
    ¬Has t r (ivAdd q.iv (q.i + C.P.L - 1) 0)) ∧ ((C.withE E).leafCommit q.uh q.iv q.i r).2 = q.y
  refine Rat.le_trans (cexp_mono (g := fun E => lsum (weakKeys C a) fun r => ind (P r E)) fun E _ hE =>
    Rat.le_trans (ind_mono fun h => ?_) (ind_exists_le _ _)) ?_
  · obtain ⟨al, r, w, k, e⟩ := miss hg hl hc hE h
    exact ⟨r, mem_weakKeys ha w, ⟨al, w, k⟩, e⟩
  rw [cexp_lsum]
  refine Rat.le_trans (lsum_le_length_mul (c := 2 ^ 8 / 2 ^ (2 * C.P.lam)) fun r _ => ?_) ?_
  · by_cases h : C.aligned q.iv = true ∧ C.weak a r = true ∧ ¬Has t r (ivAdd q.iv (q.i + C.P.L - 1) 0)
    · refine Rat.le_trans (cexp_mono fun E _ _ => ind_mono fun h => h.2) ((hW T r q.uh q.iv q.i q.y hl.wf ?_).1 ?_)
      · intro e he hk hx
        exact h.2.2 (hc.cells r e.x _ (hk ▸ hl.all e he (hk ▸ h.2.1)) (leafIns_cell hg h.1 hx).symm)
      · rcases hc.few r with f | ⟨l, h1, h2⟩
        · exact absurd (f _) h.2.2
        · exact Nat.le_trans (cnt_le_of hl.wf fun e he hk => h2 _ (hk ▸ hl.all e he (hk ▸ h.2.1))) h1
    · exact cexp_le hl.wf fun E _ _ => by rw [ind_false fun h' => h h'.1]; exact e0
  · simp only [weakKeys, List.length_map, List.length_range, epsBrk, Rat.natCast_pow]
    have e : (2 : Rat) ^ (2 * C.P.lam) = 2 ^ (C.P.lam - a) * 2 ^ (C.P.lam + a) := by
      rw [← Swap.pow_add']; congr 1; omega
    have h1 := p0 (C.P.lam - a)
    have h2 := p0 (C.P.lam + a)
    rw [e]
    show (2 : Rat) ^ (C.P.lam - a) * _ ≤ (1 : Rat) * _ / _
    generalize (2 : Rat) ^ (C.P.lam - a) = x at *
    generalize (2 : Rat) ^ (C.P.lam + a) = y at *
    refine Prp.le_of_eq' ?_
    grind

end Faest.Sep.Sim
