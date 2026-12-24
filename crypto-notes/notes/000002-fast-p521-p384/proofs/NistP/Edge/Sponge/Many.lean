import NistP.Edge.Sponge.Pieces
import NistP.Edge.Tactic
set_option linter.deprecated false
/-! # shake256_many -/
namespace NistP.Edge.Shake
open Sponge Words NistP.Hash
variable {P : Program} {X : Outside} {m : Mem} {v v' : Array Val} {J : Jump → Array Val → Mem → Prop}

/-! ## Variables -/

/-- Only the variables `xs` have changed. -/
def Same (xs : List Nat) (v v' : Array Val) : Prop := v'.size = v.size ∧ ∀ y, y ∉ xs → v'[y]? = v[y]?

theorem Same.refl {xs} : Same xs v v := ⟨rfl, fun _ _ => rfl⟩
theorem Same.set {xs x w} (h : Same xs v v') (hx : x ∈ xs) : Same xs v (v'.setIfInBounds x w) :=
  ⟨by simpa using h.1, fun y hy => by rw [Array.getElem?_setIfInBounds, if_neg (fun e : x = y => hy (e ▸ hx)), h.2 y hy]⟩
theorem Same.trans {xs ys} {v'' : Array Val} (h : Same xs v v') (k : Same ys v' v'') (s : ∀ y ∈ ys, y ∈ xs) : Same xs v v'' :=
  ⟨k.1.trans h.1, fun y hy => (k.2 y fun c => hy (s y c)).trans (h.2 y hy)⟩
theorem Same.get {xs y w} (h : Same xs v v') (hy : y ∉ xs) (e : v[y]? = some w) : v'[y]? = some w := (h.2 y hy).trans e
theorem Same.lt {xs x} (h : Same xs v v') (e : x < v.size) : x < v'.size := h.1 ▸ e
theorem get_same {x w} (h : x < v.size) : (v.setIfInBounds x w)[x]? = some w := by simp [h]
theorem get_other {x y u w} (h : x ≠ y) (e : v[y]? = some w) : (v.setIfInBounds x u)[y]? = some w := by
  rw [Array.getElem?_setIfInBounds, if_neg h, e]
theorem set_lt {x y w} (h : x < v.size) : x < (v.setIfInBounds y w).size := by simpa using h

theorem get_rule {x : Nat} {w : Val} {k : Val → Prop} (h : v[x]? = some w) (hw : w ≠ .unset) (hk : k w) :
    Opt (v[x]?.filter (· != .unset)) k := Opt.intro (Ly.get_some h hw) hk

theorem slice_parts (w : Val) : slice (parts w) 0 8 = parts w := rfl

macro "fits" : tactic => `(tactic| repeat (first | with_reducible assumption | (with_reducible apply set_lt) | (with_reducible apply Same.lt; (· with_reducible assumption)) | omega))
macro "look" : tactic => `(tactic| repeat (first | with_reducible assumption | (with_reducible apply get_same; fits; done) | (with_reducible apply get_other; (· decide)) |
  (with_reducible apply Same.get; (· with_reducible assumption); (· decide))))
macro "var" : tactic => `(tactic| first | refine Put.intro (by fits) rfl ?_ | (apply get_rule; (· look); (· nofun)))
macro "steps" " [" l:term,* "]" : tactic => `(tactic| (edge [$l,*]; repeat (var; edge [$l,*])))

theorem upTo_rule {x n : Nat} {b : Code} {Q} (ys : List Nat) (I : Nat → Mem → Prop) (hn : n < 1000) (hx : x < v.size) (hy : x ∉ ys)
    (h0 : I 0 m)
    (step : ∀ i v' m', i < n → Same (x :: ys) v v' → v'[x]? = some (.int i) → I i m' →
      Wp P X b v' m' (fun _ v'' m'' => Same ys v' v'' ∧ I (i + 1) m'') Never)
    (fin : ∀ v' m', Same (x :: ys) v v' → I n m' → Q .unset v' m') : Wp P X (upTo x n b) v m Q J := by
  refine Wp.seq (Wp.set (Wp.num ⟨hx, Wp.loop (fun i v' m' => i ≤ n ∧ Same (x :: ys) v v' ∧ v'[x]? = some (.int i) ∧ I i m') (n - ·)
    (a := 0) ⟨by omega, Same.refl.set (.head _), get_same hx, h0⟩ ?_⟩))
  rintro i v' m' ⟨hi, s, e, h⟩
  refine Wp.seq (Wp.ite (Wp.bin (Wp.get ?_)))
  rw [e]
  refine Wp.num ?_
  simp only [Nat'_int]
  rw [Op.lt_small (by simp; omega) (by simp; omega)]
  by_cases c : i < n
  case neg => simp only [c]; exact Wp.brk (fin _ _ s ((show i = n by omega) ▸ h))
  simp only [c, decide_true, Bool.toNat_true, Opt_some, Val.truth]
  refine Wp.unset ((step i v' m' c s e h).mono (fun _ v2 m2 ⟨s2, h2⟩ => ?_) fun _ _ _ => False.elim)
  refine Wp.set (Wp.bin (Wp.get ?_))
  rw [s2.get hy e]
  refine Wp.num ?_
  simp only [Nat'_int]
  rw [Op.add_small (by simp; omega) (by simp) (by simp; omega)]
  exact ⟨s2.lt (s.lt hx), i + 1, by omega, c, (s.trans s2 fun _ h => .tail _ h).set (.head _), get_same (s2.lt (s.lt hx)), h2⟩

theorem rename_many {N S S' A x y R ρ γ} : (many N S S' A x y R).rename ρ γ = many N S S' A x y (R.rename ρ γ) := rfl

attribute [local irreducible] upTo

/-! ## Writes to the buffers of the lanes -/

def lay (m : Mem) (p : Nat → Ptr) (d : Nat → Bytes) (i : Nat) : Mem := m.writes ((List.range i).map fun j => (p j, d j))

theorem writes_append : ∀ (m : Mem) (l k : List (Ptr × Bytes)), m.writes (l ++ k) = (m.writes l).writes k
  | _, [], _ => rfl
  | _, _ :: l, k => writes_append _ l k

variable {p : Nat → Ptr} {d : Nat → Bytes} {q : Ptr} {n al i : Nat}

theorem lay_succ : lay m p d (i + 1) = (lay m p d i).write (p i) (bytes (d i)) := by
  rw [lay, List.range_succ, List.map_append, writes_append]; rfl

theorem size_lay : (lay m p d i).size = m.size := by
  induction i with
  | zero => rfl
  | succ i ih => rw [lay_succ, Mem.size_write, ih]

theorem ok_lay (h : m.ok q n al = true) : (lay m p d i).ok q n al = true := by
  induction i with
  | zero => exact h
  | succ i ih => rw [lay_succ]; simpa [Mem.ok_iff] using ih

theorem room_lay (h : m.room q n al = true) : (lay m p d i).room q n al = true := by
  induction i with
  | zero => exact h
  | succ i ih => rw [lay_succ]; simpa [Mem.room_iff, Mem.ok_iff] using ih

theorem read_lay (h : ∀ j, j < i → q.apart n (p j) (d j).length = true) : (lay m p d i).read q n = m.read q n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [lay_succ]
    exact Ly.read_apart (by simpa using Ly.apart_iff.1 (h i (by omega))) (ih fun j hj => h j (by omega))

theorem read_lay_at {N : Nat} (hi : i < N) (hr : m.ok (p i) (d i).length 1 = true)
    (h : ∀ j, j < N → j ≠ i → (p i).apart (d i).length (p j) (d j).length = true) :
    (lay m p d N).read (p i) (d i).length = bytes (d i) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [lay_succ]
    by_cases e : i = N
    · subst e
      have := Ly.ok_facts (ok_lay (p := p) (d := d) (i := i) hr)
      rw [Ly.read_within ⟨rfl, Nat.le_refl _, by simp⟩ (by simp; omega), slice_all (by omega) (by simp)]
    · exact Ly.read_apart (by simpa using Ly.apart_iff.1 (h N (by omega) (Ne.symm e))) (ih (by omega) fun j hj => h j (by omega))

theorem data_lay {g : Nat} {l : List Cell} (h : m.Data g al l) (k : ∀ j, j < i → m.opened (p j).blk = true) : (lay m p d i).Data g al l := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have := ih fun j hj => k j (by omega)
    rw [lay_succ, Mem.Data, Mem.getElem?_write, show (lay m p d i)[g]? = _ from this, Option.map_some,
      if_neg (Mem.ne_of_opened (k i (by omega)) (Ly.data_opened h)).symm]

theorem slot {N : Nat} {t : Ptr} (h : m.read t (8 * N) = (List.range N).flatMap fun j => parts (.ptr (p j))) (hi : i < N) :
    m.read { t with off := t.off + 8 * i } 8 = parts (.ptr (p i)) := by
  rw [← slice_read m t (k := 8 * N) (by omega), h]
  clear h
  induction N with
  | zero => omega
  | succ N ih =>
    have l : ((List.range N).flatMap fun j => parts (.ptr (p j))).length = 8 * N := by
      clear ih hi; induction N <;> simp_all [List.range_succ, length_parts] <;> omega
    rw [List.range_succ, List.flatMap_append]
    by_cases e : i = N
    · rw [slice_right (by omega), slice_all (by omega) (by simp [length_parts])]; simp [e]
    · rw [slice_left (by omega), ih (by omega)]

/-! ## The pieces -/

theorem pad_tail {l : Bytes} {len E : Nat} (hl : l.length = len) (hE : E = len / 136 * 136 + 136) :
    Keccak.pad 136 31 l = l ++ Edge.splice ([31] ++ List.replicate (E - len - 1) 0) (E - 1 - len)
      [UInt8.ofNat ((([31] ++ List.replicate (E - len - 1) (0 : UInt8)).getD (E - 1 - len) 0).toNat ||| 128)] := by
  unfold Keccak.pad
  dsimp only
  rw [hl, show E - 1 - len = E - len - 1 by omega, show 136 - 1 - len % 136 = E - len - 1 by omega]
  generalize E - len - 1 = z
  cases z with
  | zero => rfl
  | succ z => simp [Edge.splice, zeros, List.replicate_succ', List.take_append, List.getD_eq_getElem?_getD, List.take_of_length_le]

theorem padding_ok {N len E : Nat} {pin : Ptr} {ins : Nat → Ptr} {msg : Nat → Bytes} {x1 x2 : Block} {Q} (hN : N ≤ 8) (hl : len < 2 ^ 32)
    (hE : E = len / 136 * 136 + 136) (h2 : v[2]? = some (.ptr pin)) (h3 : v[3]? = some (.int len)) (h5 : v[5]? = some (.int E))
    (h7 : 7 < v.size) (ok : m.ok pin (8 * N) 8 = true) (rd : m.read pin (8 * N) = (List.range N).flatMap fun j => parts (.ptr (ins j)))
    (hm : ∀ j, j < N → m.Holds (ins j) (msg j) ∧ (msg j).length = len ∧ m.room (ins j) E 1 = true ∧ pin.apart (8 * N) (ins j) E = true)
    (ha : ∀ i j, i < N → j < N → i ≠ j → (ins i).apart E (ins j) E = true)
    (K : ∀ v', Same [7] v v' → Q .unset v' (((lay m ins (fun j => Keccak.pad 136 0x1f (msg j)) N).push x1).push x2)) :
    Wp P X (padding N) v ((m.push x1).push x2) Q J := by
  have lp (j : Nat) (hj : j < N) : (Keccak.pad 136 0x1f (msg j)).length = E := by
    have := (hm j hj).2.1
    unfold Keccak.pad; dsimp only; split <;> simp <;> omega
  refine upTo_rule [] (fun i m' => m' = ((lay m ins (fun j => Keccak.pad 136 0x1f (msg j)) i).push x1).push x2) (by omega) h7 nofun rfl
    ?_ fun v' _ s e => e ▸ K v' s
  rintro i v' _ hi s e rfl
  obtain ⟨a1, a2, a3, a4⟩ := hm i hi
  have b1 := ok_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := i) ok
  have b2 := room_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := i) a3
  have b3 := slot ((read_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := i)
    fun j hj => by rw [lp j (by omega)]; exact (hm j (by omega)).2.2.2).trans rd) hi
  have b4 := (read_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := i) (q := ins i) fun j hj => by
    have := Ly.apart_iff.1 (ha i j hi (by omega) (by omega))
    rw [lp j (by omega)]; exact Ly.apart_of (by omega)).trans (Ly.holds_read a1)
  rw [lay_succ]
  generalize lay m ins _ i = m1 at b1 b2 b3 b4 ⊢
  generalize ins i = q at *
  clear ok rd hm ha a1 a3
  steps [slice_parts]
  · exact Same.refl
  · rw [pad_tail a2 hE, bytes_append, ← Ly.write_after (p := { q with off := q.off + len }) (q := q) (c := bytes (msg i)) ⟨rfl, by simp [a2]⟩, ← b4, Mem.write_read]

theorem weave_getD {N i j : Nat} (A : Nat → Keccak.State) (hi : i < N) (hj : j < 25) : (weave N A).getD (j * N + i) 0 = (A i).getD j 0 := by
  have : j * N + i < 25 * N := Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : _ < (j + 1) * N) (Nat.mul_le_mul_right N hj)
  have e : (j * N + i) / N = j := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  simp [weave, List.getD_eq_getElem?_getD, this, Nat.mul_add_mod_of_lt hi, e]

theorem weave_congr {N : Nat} {A B : Nat → Keccak.State} (h : ∀ i, i < N → A i = B i) : weave N A = weave N B :=
  List.map_congr_left fun n hn => by
    have : 0 < N := by rcases N with _ | N <;> simp at hn ⊢
    rw [h _ (Nat.mod_lt n this)]

theorem weave_set {N i j : Nat} {A : Nat → Keccak.State} (x : UInt64) (hi : i < N) (hj : j < (A i).length) :
    (weave N A).set (j * N + i) x = weave N fun l => if l = i then (A i).set j x else A l := by
  apply List.ext_getElem (by simp [weave])
  intro n h1 h2
  have e : (j * N + i) / N = j := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  simp only [weave, List.getElem_set, List.getElem_map, List.getElem_range]
  split
  · subst n; simp [Nat.mul_add_mod_of_lt hi, e, List.getD_eq_getElem?_getD, hj]
  · rename_i c
    split
    · rename_i c2
      have : j ≠ n / N := fun c3 => c (by rw [c3, ← c2, Nat.div_add_mod'])
      simp [List.getD_eq_getElem?_getD, this, c2]
    · rfl

/-- The first `j` words of the block are in. -/
def upto (a w : Keccak.State) (j : Nat) : Keccak.State := (List.range 25).map fun t => if t < j then a.getD t 0 ^^^ w.getD t 0 else a.getD t 0

theorem upto_zero {a w : Keccak.State} (h : a.length = 25) : upto a w 0 = a := by
  apply List.ext_getElem (by simp [upto, h]); intro i _ h2; simp [upto, List.getD_eq_getElem?_getD, h2]

theorem upto_succ {a w : Keccak.State} {j : Nat} (hj : j < 25) :
    (upto a w j).set j ((upto a w j).getD j 0 ^^^ w.getD j 0) = upto a w (j + 1) := by
  apply List.ext_getElem (by simp [upto]); intro i _ h2
  simp only [upto, List.getElem_set, List.getElem_map, List.getElem_range]
  split
  · subst i; simp [List.getD_eq_getElem?_getD, hj]
  · rename_i c; simp only [show i < j + 1 ↔ i < j by omega]

theorem upto_all {a : Keccak.State} {b : Bytes} (h : a.length = 25) (hb : b.length = 136) :
    upto a (Keccak.lanes b) 17 = List.zipWith (· ^^^ ·) a (Keccak.lanes b) := by
  apply List.ext_getElem (by simp [upto, h, length_lanes]); intro i h1 h2
  have hi : i < 25 := by simpa [upto] using h1
  have := lane_window b i hi
  simp only [upto, List.getElem_map, List.getElem_range, List.getElem_zipWith, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (h ▸ hi), List.getElem?_eq_getElem (show i < (Keccak.lanes b).length by rwa [length_lanes]), Option.getD_some] at this ⊢
  split
  · rfl
  · rw [this, window, List.drop_of_length_le (by omega)]; simp

theorem taking_ok {N S E pos : Nat} {pin : Ptr} {ins : Nat → Ptr} {pd : Nat → Bytes} {A : Nat → Keccak.State} {c : List Cell} {Q} {S' : Int}
    (hN : N = 4 ∧ S = 32 ∧ S' = 32 ∨ N = 8 ∧ S = 64 ∧ S' = 64) (hE : E < 2 ^ 33) (hp : pos + 136 ≤ E) (hc : c.length = 136)
    (hA : ∀ i, (A i).length = 25) (h2 : v[2]? = some (.ptr pin)) (h4 : v[4]? = some (.ptr ⟨m.size, 0, 200 * N, 0⟩))
    (h6 : v[6]? = some (.ptr ⟨m.size + 1, 0, 136, 0⟩)) (h9 : v[9]? = some (.int pos)) (h12 : 12 < v.size)
    (ok : m.ok pin (8 * N) 8 = true) (rd : m.read pin (8 * N) = (List.range N).flatMap fun j => parts (.ptr (ins j)))
    (hm : ∀ j, j < N → m.ok (ins j) E 1 = true ∧ m.read (ins j) E = bytes (pd j) ∧ (pd j).length = E)
    (K : ∀ v' (c : List Cell), Same [10, 12] v v' → c.length = 136 → Q .unset v' ((m.push ⟨(bytes (words (weave N fun i =>
      List.zipWith (· ^^^ ·) (A i) (Keccak.lanes (slice (pd i) pos 136))))).toArray, true, S, none⟩).push ⟨c.toArray, true, 8, none⟩)) :
    Wp P X (taking N S S') v ((m.push ⟨(bytes (words (weave N A))).toArray, true, S, none⟩).push ⟨c.toArray, true, 8, none⟩) Q J := by
  refine upTo_rule [12] (fun i m' => ∃ c : List Cell, c.length = 136 ∧ m' = (m.push ⟨(bytes (words (weave N fun l =>
    if l < i then List.zipWith (· ^^^ ·) (A l) (Keccak.lanes (slice (pd l) pos 136)) else A l))).toArray, true, S, none⟩).push
      ⟨c.toArray, true, 8, none⟩) (by omega) (by omega) (by decide) ⟨c, hc, rfl⟩ ?_ ?_
  case refine_2 =>
    rintro v' _ s ⟨c, hc, rfl⟩
    rw [weave_congr fun i hi => if_pos hi]
    exact K v' c s hc
  rintro i v' _ hi s e ⟨c, hc, rfl⟩
  obtain ⟨a1, a2, a3⟩ := hm i hi
  have b3 := slot rd hi
  have hb : (slice (pd i) pos 136).length = 136 := length_slice_le (by omega)
  generalize hB : (fun l => if l < i then List.zipWith (· ^^^ ·) (A l) (Keccak.lanes (slice (pd l) pos 136)) else A l) = B
  have hBi : B i = A i := by simp [← hB]
  generalize ins i = q at *
  clear rd hm K
  steps [slice_parts, length_weave]
  generalize hblk : slice (pd i) pos 136 = blk at hb ⊢
  refine upTo_rule [] (fun j m' => m' = (m.push ⟨(bytes (words (weave N fun l => if l = i then upto (A i) (Keccak.lanes blk) j else B l))).toArray,
    true, S, none⟩).push ⟨(bytes blk).toArray, true, 8, none⟩) (by omega) (by fits) nofun ?_ ?_ ?_
  · rw [weave_congr (A := fun l => if l = i then upto (A i) (Keccak.lanes blk) 0 else B l) (B := B) fun l _ => by
      split <;> simp_all [upto_zero]]
  · rintro j v2 _ hj s2 e2 rfl
    generalize hC : (fun l => if l = i then upto (A i) (Keccak.lanes blk) j else B l) = C
    have get := weave_getD C hi (show j < 25 by omega)
    have set := fun x => weave_set (A := C) (j := j) x hi (by simp [← hC, upto]; omega)
    have fin : (weave N C).set (j * N + i) (UInt64.ofNat (((weave N C).getD (j * N + i) 0).toNat ^^^ unle (slice blk (8 * j) 8))) =
        weave N fun l => if l = i then upto (A i) (Keccak.lanes blk) (j + 1) else B l := by
      rw [set, get, UInt64.ofNat_xor, UInt64.ofNat_toNat, ← le_eq_unle, ← window_eq, ← lane_window blk j (by omega), ← hC]
      refine weave_congr fun l _ => ?_
      simp only [ite_true, upto_succ (show j < 25 by omega)]
      split <;> rfl
    rcases hN with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals
      steps [length_weave]
      · exact Same.refl
      · first | rw [← fin, show (32 * j + 8 * i) / 8 = j * 4 + i by omega] | rw [← fin, show (64 * j + 8 * i) / 8 = j * 8 + i by omega]
  · rintro v2 _ s2 rfl
    refine ⟨s2, bytes blk, by simp [hb], ?_⟩
    rw [weave_congr (A := fun l => if l = i then upto (A i) (Keccak.lanes blk) 17 else B l) fun l _ => ?_]
    rw [upto_all (hA i) hb, ← hB, ← hblk]
    by_cases c : l = i
    · simp [c]
    · simp [c, show l < i + 1 ↔ l < i by omega]

theorem giving_ok {N S x y n : Nat} {pout : Ptr} {outs : Nat → Ptr} {A : Nat → Keccak.State} {c : List Cell} {Q} {S' : Int}
    (hN : N = 4 ∧ S = 32 ∧ S' = 32 ∧ x = 266 ∧ y = 268 ∨ N = 8 ∧ S = 64 ∧ S' = 64 ∧ x = 514 ∧ y = 516) (hn : n ≤ 136) (hc : c.length = 136)
    (hA : ∀ i, (A i).length = 25) (h0 : v[0]? = some (.ptr pout)) (h1 : v[1]? = some (.int n))
    (h4 : v[4]? = some (.ptr ⟨m.size, 0, 200 * N, 0⟩)) (h6 : v[6]? = some (.ptr ⟨m.size + 1, 0, 136, 0⟩)) (hy : y < v.size)
    (ok : m.ok pout (8 * N) 8 = true) (rd : m.read pout (8 * N) = (List.range N).flatMap fun j => parts (.ptr (outs j)))
    (hm : ∀ j, j < N → m.room (outs j) n 1 = true ∧ pout.apart (8 * N) (outs j) n = true)
    (K : ∀ v' (c : List Cell), Q .unset v' (((lay m outs (fun j => (words (A j)).take n) N).push
      ⟨(bytes (words (weave N A))).toArray, true, S, none⟩).push ⟨c.toArray, true, 8, none⟩)) :
    Wp P X (giving N S S' x y) v ((m.push ⟨(bytes (words (weave N A))).toArray, true, S, none⟩).push ⟨c.toArray, true, 8, none⟩) Q J := by
  refine upTo_rule [y] (fun i m' => ∃ c : List Cell, c.length = 136 ∧ m' = ((lay m outs (fun j => (words (A j)).take n) i).push
    ⟨(bytes (words (weave N A))).toArray, true, S, none⟩).push ⟨c.toArray, true, 8, none⟩) (by omega) (by omega) (by simp; omega) ⟨c, hc, rfl⟩ ?_
    fun v' _ _ ⟨c, _, e⟩ => e ▸ K v' c
  rintro i v' _ hi s e ⟨c, hc, rfl⟩
  have b1 := ok_lay (p := outs) (d := fun j => (words (A j)).take n) (i := i) ok
  have b2 := room_lay (p := outs) (d := fun j => (words (A j)).take n) (i := i) (hm i hi).1
  have b3 := slot ((read_lay (p := outs) (d := fun j => (words (A j)).take n) (i := i) fun j hj => by
    rw [List.length_take, length_words, hA, Nat.min_eq_left (by omega)]; exact (hm j (by omega)).2).trans rd) hi
  rw [← size_lay (p := outs) (d := fun j => (words (A j)).take n) (i := i)] at h4 h6
  rw [lay_succ]
  generalize lay m outs _ i = m1 at b1 b2 b3 h4 h6 ⊢
  generalize outs i = q at *
  clear ok rd hm K
  have lw := length_words (A i)
  rw [hA] at lw
  refine Wp.seq (upTo_rule [] (fun j m' => m' = (m1.push ⟨(bytes (words (weave N A))).toArray, true, S, none⟩).push
    ⟨(bytes (slice (words (A i)) 0 (8 * j)) ++ slice c (8 * j) (136 - 8 * j)).toArray, true, 8, none⟩) (by omega) (by fits) nofun ?_ ?_ ?_)
  · rw [slice_none rfl, slice_all rfl hc.symm]; rfl
  · rintro j v2 _ hj s2 e2 rfl
    have get := weave_getD A hi (show j < 25 by omega)
    have l1 : (slice (words (A i)) 0 (8 * j)).length = 8 * j := length_slice_le (by omega)
    have l2 : (slice c (8 * j) (136 - 8 * j)).length = 136 - 8 * j := length_slice_le (by omega)
    have fin : bytes (slice (words (A i)) 0 (8 * j)) ++
        Edge.splice (slice c (8 * j) (136 - 8 * j)) 0 (bytes (Edge.le 8 ((weave N A).getD (j * N + i) 0).toNat)) =
        bytes (slice (words (A i)) 0 (8 * (j + 1))) ++ slice c (8 * (j + 1)) (136 - 8 * (j + 1)) := by
      rw [get, Nat.mul_add, slice_add, Nat.zero_add, slice_words (by omega) (by rw [hA]; omega), Nat.mul_div_cancel_left _ (by decide),
        bytes_append, List.append_assoc, splice_open, slice_none rfl, List.nil_append, l2, length_bytes, length_le, slice_slice (by omega)]
      congr 3 <;> omega
    rcases hN with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      steps [length_weave]
      · exact Same.refl
      · first | rw [← fin, show (32 * j + 8 * i) / 8 = j * 4 + i by omega] | rw [← fin, show (64 * j + 8 * i) / 8 = j * 8 + i by omega]
  · rintro v2 _ s2 rfl
    rw [slice_none (c := c) rfl, List.append_nil]
    have l1 : (slice (words (A i)) 0 (8 * 17)).length = 136 := length_slice_le (by omega)
    rcases hN with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      steps [slice_parts]
      exact ⟨_, by rw [length_bytes, l1], rfl⟩

/-- The state of a lane after `b` blocks. -/
def soaked (p : Bytes) (b : Nat) : Keccak.State :=
  (pieces 136 b p).foldl (fun a block => Keccak.permute (List.zipWith (· ^^^ ·) a (Keccak.lanes block))) (.replicate 25 0)

theorem soaked_succ (p : Bytes) (b : Nat) :
    soaked p (b + 1) = Keccak.permute (List.zipWith (· ^^^ ·) (soaked p b) (Keccak.lanes (slice p (136 * b) 136))) := by
  rw [soaked, pieces_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

theorem length_soaked (p : Bytes) : ∀ b, (soaked p b).length = 25
  | 0 => rfl
  | b + 1 => by rw [soaked_succ, length_permute]

theorem shake_short (l : Bytes) {n : Nat} (hn : n ≤ 136) :
    shake256 l n = (words (soaked (Keccak.pad 136 0x1f l) ((Keccak.pad 136 0x1f l).length / 136))).take n := by
  rw [shake256, words_eq]
  cases n with
  | zero => rfl
  | succ n =>
    rw [show (n + 1 + 135) / 136 = 0 + 1 by omega, Keccak.squeeze, Keccak.squeeze, List.append_nil, List.take_take, Nat.min_eq_left hn]
    rfl

theorem weave_zero (N : Nat) : words (weave N fun _ => .replicate 25 0) = .replicate (200 * N) 0 := by
  rw [show 200 * N = 8 * (25 * N) by omega, ← words_replicate]
  congr 1
  apply List.ext_getElem (by simp [weave]); intro i _ _
  simp only [weave, List.getElem_map, List.getElem_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem local_state {c : List Cell} {S k n : Nat} {x : Block} (hS : S % 8 = 0) (hk : k = c.length) (hn : n = c.length) :
    Mem.room ((m.push ⟨c.toArray, true, S, none⟩).push x) ⟨m.size, 0, k, 0⟩ n 8 = true ∧
    Mem.read ((m.push ⟨c.toArray, true, S, none⟩).push x) ⟨m.size, 0, k, 0⟩ n = c := by
  subst hk hn
  refine ⟨Ly.room_intro (Ly.ok_intro (by simp; omega) (Nat.le_refl _) ⟨Nat.le_refl _, by simp, ?_⟩
    (Ly.aligned_ne (by simp) (Ly.aligned_eq rfl ⟨hS, rfl⟩))) (Ly.opened_ne (by simp) (Ly.opened_eq rfl)), ?_⟩
  · rw [Ly.extent_ne (by simp), Ly.extent_eq rfl]; exact Nat.le_refl _
  · exact Ly.read_ne (by simp) ((Ly.read_eq rfl (by simp)).trans (slice_all rfl rfl))

attribute [local irreducible] padding taking giving Keccak.permute

theorem many_ok {N S A x y nv n len E : Nat} {S' : Int} {B : Code} {f : String} {ρ γ} {pin pout : Ptr} {ins outs : Nat → Ptr} {msg : Nat → Bytes}
    (hN : N = 4 ∧ S = 32 ∧ S' = 32 ∧ x = 266 ∧ y = 268 ∨ N = 8 ∧ S = 64 ∧ S' = 64 ∧ x = 514 ∧ y = 516) (hA : A = 200 * N) (hnv : nv = y + 2)
    (hB : ∀ k, k < 12 → turn N nv 0 4 14 [0, 1, 2, 3, 5, 6, 9] B k = true)
    (hf : P.funcs.lookup f = some ⟨4, nv, many N S S' A x y ((looped 14 B).rename ρ γ)⟩)
    (data : m.Data (γ 0) 8 (bytes (words Keccak.roundConstants))) (hn : n ≤ 136) (hl : len < 2 ^ 32) (hE : E = len / 136 * 136 + 136)
    (oki : m.ok pin (8 * N) 8 = true) (rdi : m.read pin (8 * N) = (List.range N).flatMap fun j => parts (.ptr (ins j)))
    (oko : m.ok pout (8 * N) 8 = true) (rdo : m.read pout (8 * N) = (List.range N).flatMap fun j => parts (.ptr (outs j)))
    (hm : ∀ j, j < N → m.Holds (ins j) (msg j) ∧ (msg j).length = len ∧ m.room (ins j) E 1 = true ∧ m.room (outs j) n 1 = true ∧
      pin.apart (8 * N) (ins j) E = true ∧ pout.apart (8 * N) (ins j) E = true ∧ pout.apart (8 * N) (outs j) n = true)
    (ha : ∀ i j, i < N → j < N → i ≠ j → (ins i).apart E (ins j) E = true) :
    Ran P X f [.ptr pout, .int n, .ptr pin, .int len] m .unset
      (lay (lay m ins (fun j => Keccak.pad 136 0x1f (msg j)) N) outs (fun j => shake256 (msg j) n) N) := by
  subst hA
  have lp (j : Nat) (hj : j < N) : (Keccak.pad 136 0x1f (msg j)).length = E := by
    have := (hm j hj).2.1
    unfold Keccak.pad; dsimp only; split <;> simp <;> omega
  refine St.ran_of (St.enter hf rfl (by dsimp only; omega) rfl rfl (Eqn.intro rfl ?_))
  dsimp only
  generalize hv : [Val.ptr pout, .int n, .ptr pin, .int len].toArray ++ Array.replicate (nv - 4) .unset = v
  have hs : v.size = nv := by simp [← hv]; omega
  have h0 : v[0]? = some (.ptr pout) := by simp [← hv, Array.getElem?_append]
  have h1 : v[1]? = some (.int n) := by simp [← hv, Array.getElem?_append]
  have h2 : v[2]? = some (.ptr pin) := by simp [← hv, Array.getElem?_append]
  have h3 : v[3]? = some (.int len) := by simp [← hv, Array.getElem?_append]
  have hb : 20 < nv ∧ y < nv ∧ N ≤ 8 ∧ S % 8 = 0 := by omega
  clear hv
  unfold many
  steps []
  rw [← hE, ← weave_zero]
  refine padding_ok hb.2.2.1 hl hE (by look) (by look) (by look) (by fits) oki rdi
    (fun j hj => let ⟨a, b, c, _, d, _⟩ := hm j hj; ⟨a, b, c, d⟩) ha fun v1 s1 => ?_
  have oki := ok_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N) oki
  have oko := ok_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N) oko
  have rdi := (read_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N) fun j hj => by
    rw [lp j hj]; exact (hm j hj).2.2.2.2.1).trans rdi
  have rdo := (read_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N) fun j hj => by
    rw [lp j hj]; exact (hm j hj).2.2.2.2.2.1).trans rdo
  have data := data_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N) data fun j hj => Ly.room_opened (hm j hj).2.2.1
  have hi (j : Nat) (hj : j < N) := And.intro (ok_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N) (Ly.room_ok (hm j hj).2.2.1))
    (And.intro (lp j hj ▸ read_lay_at (m := m) (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) hj (lp j hj ▸ Ly.room_ok (hm j hj).2.2.1)
      fun k hk c => by rw [lp j hj, lp k hk]; exact ha j k hj hk c.symm :
        (lay m ins (fun j => Keccak.pad 136 0x1f (msg j)) N).read (ins j) E = bytes (Keccak.pad 136 0x1f (msg j))) (lp j hj))
  have ho (j : Nat) (hj : j < N) := And.intro (room_lay (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N) (hm j hj).2.2.2.1)
    (hm j hj).2.2.2.2.2.2
  have sz := size_lay (m := m) (p := ins) (d := fun j => Keccak.pad 136 0x1f (msg j)) (i := N)
  have out : ∀ j, j < N → shake256 (msg j) n = (words (soaked (Keccak.pad 136 0x1f (msg j)) (E / 136))).take n := fun j hj => by
    rw [shake_short _ hn, lp j hj]
  generalize lay m ins _ N = m1 at *
  rw [← sz] at s1 ⊢
  steps []
  refine Wp.loop (fun b v' m' => 136 * b ≤ E ∧ v'.size = nv ∧ v'[0]? = some (.ptr pout) ∧ v'[1]? = some (.int n) ∧ v'[2]? = some (.ptr pin) ∧
    v'[3]? = some (.int len) ∧ v'[4]? = some (.ptr ⟨m1.size, 0, 200 * N, 0⟩) ∧ v'[5]? = some (.int E) ∧
    v'[6]? = some (.ptr ⟨m1.size + 1, 0, 136, 0⟩) ∧ v'[9]? = some (.int (136 * b)) ∧ ∃ c : List Cell, c.length = 136 ∧
    m' = (m1.push ⟨(bytes (words (weave N fun j => soaked (Keccak.pad 136 0x1f (msg j)) b))).toArray, true, S, none⟩).push
      ⟨c.toArray, true, 8, none⟩) (E - 136 * ·) (a := 0)
    ⟨by omega, by simp [s1.1, hs], by look, by look, by look, by look, by look, by look, by look, by look, _, by simp, rfl⟩ ?_
  clear s1 v1 hs h0 h1 h2 h3 v
  rintro b v _ ⟨hbE, hs, h0, h1, h2, h3, h4, h5, h6, h9, c, hc, rfl⟩
  steps []
  edge_split h
  · steps []
    refine taking_ok (by omega) (by omega) (by omega) hc (fun _ => length_soaked _ _) h2 h4 h6 h9 (by omega) oki rdi hi fun v1 c s1 hc => ?_
    have f0 := (Ly.ok_facts oki).1
    have f1 := (Ly.ok_facts oko).1
    refine looped_sound hB ⟨by omega, by decide, by decide⟩ (p := ⟨m1.size, 0, 200 * N, 0⟩) (al := 8)
      (A := fun j => List.zipWith (· ^^^ ·) (soaked (Keccak.pad 136 0x1f (msg j)) b) (Keccak.lanes (slice (Keccak.pad 136 0x1f (msg j)) (136 * b) 136)))
      (fun _ => by simp [length_soaked, length_lanes]) (s1.1.trans hs) (by look) ?_ 
      (local_state hb.2.2.2 (by simp [length_words, length_weave]; omega) (by simp [length_words, length_weave])).1
      (local_state hb.2.2.2 (by simp [length_words, length_weave]; omega) (by simp [length_words, length_weave])).2
      ?_ rfl fun w v2 a1 a2 ⟨q, a3, q1, q2, q3, q4, q5⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨_, by look, ?_⟩, ⟨_, by look, ?_⟩, ⟨_, by look, ?_⟩, ⟨_, by look, ?_⟩, ⟨_, by look, ?_⟩, ⟨_, by look, ?_⟩, ⟨_, by look, ?_⟩⟩ <;>
        simp [Val.before] <;> omega
    · have := Ly.data_size data
      rw [Mem.Data, Array.getElem?_push, if_neg (by simp; omega), Array.getElem?_push, if_neg (by omega)]; exact data
    obtain rfl : q = ⟨m1.size, 0, 200 * N, 0⟩ := by
      obtain ⟨_, _, _, _⟩ := q
      rw [Ly.extent_ne (by simp), Ly.extent_eq rfl] at q5
      simp [length_words, length_weave] at q1 q2 q3 q4 q5 ⊢
      omega
    have k (y : Nat) (w : Val) (hy : y ∈ [0, 1, 2, 3, 5, 6, 9]) (e : v1[y]? = some w) : v2[y]? = some w := (a2 y hy).trans e
    have h0 := k 0 _ (by decide) (by look); have h1 := k 1 _ (by decide) (by look); have h2 := k 2 _ (by decide) (by look)
    have h3 := k 3 _ (by decide) (by look); have h5 := k 5 _ (by decide) (by look); have h6 := k 6 _ (by decide) (by look)
    have h9 := k 9 _ (by decide) (by look)
    rw [Ly.write_ne (by simp) (Ly.write_eq rfl (by simp [length_words, length_weave]) (splice_all rfl (by simp [length_words, length_weave])))]
    refine Wp.set (Wp.bin (Wp.get ?_))
    rw [h9]
    refine Wp.num ?_
    simp only [Nat'_int]
    rw [Op.add_lt rfl (by dsimp only; omega)]
    exact ⟨by omega, b + 1, by omega, by omega, by simpa using a1, by look, by look, by look, by look, by look, by look, by look,
      (get_same (by omega)).trans (by rw [Nat.mul_succ]), c, hc, by simp only [soaked_succ]⟩
  · refine Wp.brk ?_
    obtain rfl : b = E / 136 := by omega
    refine giving_ok hN hn hc (fun _ => length_soaked _ _) h0 h1 h4 h6 (by omega) oko rdo ho fun v1 c => ?_
    refine Eqn.intro rfl (Eqn.intro rfl (Eqn.intro (Ly.shrink_push (by simp [size_lay]) (Ly.shrink_none (by simp [size_lay]))) ?_))
    refine Eqn.intro rfl (Eqn.intro rfl (Eqn.intro (Ly.shrink_push (by simp [size_lay]) (Ly.shrink_none (by simp [size_lay]))) ?_))
    refine Eqn.intro (Ly.shrink_none (by simp [size_lay])) ⟨rfl, ?_⟩
    exact congrArg _ (List.map_congr_left fun j hj => congrArg _ (out j (List.mem_range.1 hj)).symm)

end NistP.Edge.Shake
