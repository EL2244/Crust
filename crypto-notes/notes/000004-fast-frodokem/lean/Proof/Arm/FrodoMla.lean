import Proof.Arm.Regions
import Proof.Arm.FrodoFused
import Proof.Arm.FrodoLeaf

/-!
# The product of `sa_mla` and `as_mla`

A body takes eight blocks of the matrix through their last round key, adds their products with
eight entries of the table to eight sums, and computes the blocks of the next body. `Inv` states
the registers as functions of the keys and of the table at the entry, whatever these hold, and
`sum_sa` and `sum_as` give the sums where the table is as the contracts require. The flag `sa`
is true for `sa_mla`.
-/

namespace FrodoAsm.Arm.Fused.Mla

open trace_event Term Frodo

/-! ## Terms -/

/-- The sum of two blocks. -/
def xor (a b : T) : T := .opq .eor 0 a b (.c 0)

/-- `AESE` and `AESMC`. -/
def rnd (a k : T) : T := .opq .aesmc 0 (.opq .aese 0 a k (.c 0)) (.c 0) (.c 0)

/-- The block of zeros. -/
def zero : T := .opq .movi 0 (.c 0) (.c 0) (.c 0)

/-- Rounds 3 to 10 on the sum of `f` and `g`, without the last round key. -/
def tail (k : Nat → T) (f g : T) : T :=
  .opq .aese 0 (rnd (rnd (rnd (rnd (rnd (rnd (rnd f g) (k 3)) (k 4)) (k 5)) (k 6)) (k 7)) (k 8))
    (k 9) (.c 0)

/-- Round key `r` in the setup. -/
def keyS (r : Nat) : T := .ld true 1 (16 * r)

/-- Where the frame has round key `r`, from byte 56. -/
def keyAt (r : Nat) : Nat := if r ≤ 5 then 16 * r - 24 else 16 * r - 72

/-- Round key `r` in a body. -/
def keyB (r : Nat) : T := if 6 ≤ r ∧ r ≤ 8 then .q (5 + (r - 6)) else .ld true 1 (keyAt r)

/-- The state after two rounds at the column of the call, or at its row `r`, in the setup. -/
def fixS (sa : Bool) (r : Nat) : T :=
  xor (rnd (rnd (.opq .insd 0 zero (if sa then .opx .lsl 16 (.x 4) (.c 0) else (T.x 4).plus r)
    (.c 0)) (keyS 0)) (keyS 1)) (keyS 2)

/-- The same in a body. -/
def fixB (sa : Bool) (r : Nat) : T := if sa then .q 2 else .ld true 1 (120 + 16 * r)

/-- Where block `t` of a body has its term. -/
def termAt (sa : Bool) (t : Nat) : Nat := if sa then 32 * t else 0

/-- Block `t` of the next body, whose terms are from byte `o` of region `i`. -/
def next (sa : Bool) (k fix : Nat → T) (i o t : Nat) : T :=
  if sa then tail k (.ld true i (o + termAt sa t)) (fix t)
  else tail k (fix t) (.ld true i (o + termAt sa t))

/-- Sum `k` after `t` entries of a body. -/
def acc (sa : Bool) (k : Nat) : Nat → T
  | 0 => .q (24 + k)
  | t + 1 =>
    if sa then .opq .mlah k (acc sa k t) (xor (.q (16 + t)) (.q 3)) (.ld true 3 (32 * t + 16))
    else .opq .mlah t (acc sa k t) (.ld true 3 (32 * t + 16)) (xor (.q (16 + k)) (.q 3))

/-- The vector registers that a block leaves. -/
def regs (g l : T) (res nxt sum : Nat → T) : List (Nat × T) :=
  (2, g) :: (3, l) :: ((List.range 3).map (fun i => (5 + i, res i)) ++
    ((List.range 8).map (fun t => (16 + t, nxt t)) ++ (List.range 8).map fun k => (24 + k, sum k)))

/-- What a body leaves. -/
def bodyW (sa : Bool) : Want where
  qs := regs (if sa then .q 2 else .ld true 3 256) (keyB 10) (fun i => .q (5 + i))
    (next sa keyB (fixB sa) 3 256) fun k => acc sa k 8

/-- What the setup leaves. -/
def setupW (sa : Bool) : Want where
  qs := regs (if sa then fixS sa 0 else .ld true 2 0) (keyS 10) (fun i => keyS (6 + i))
    (next sa keyS (fixS sa) 2 0) fun _ => zero
  cq := [3, 4, 5, 9, 10].map (fun r => (0, 56 + keyAt r, keyS r)) ++
    (List.range (if sa then 0 else 8)).map fun r => (0, 56 + (120 + 16 * r), fixS sa r)

/-- The shape of a routine from its code and its labels. -/
def shape (sa : Bool) (prog : List (BitVec 32)) (l1 l2 l3 l4 l5 l6 : Nat) : Shape :=
  ⟨prog, l1, l2, l3, l4, l5, l6, 128, false, 256, 1, fun _ => [(0, 512, false)], fun _ => bodyW sa,
    setupW sa⟩

/-! ## Values -/

/-- The round keys in a memory. -/
def key (a : Args) (m : Memory) : Nat → BitVec 128 := rkey (load_list a.rk 176 m)

/-- Sixteen bytes of the table. -/
def cell (a : Args) (m : Memory) (o : Nat) : BitVec 128 :=
  load128 (a.tab + BitVec.ofNat 64 o) m

/-- The state after two rounds at the column of the call, or at its row `r`. -/
def fixed (sa : Bool) (a : Args) (m : Memory) (r : Nat) : BitVec 128 :=
  aes_pre (key a m) (BitVec.ofNat 128 (if sa then 65536 * a.idx else a.idx + r)) ^^^ key a m 2

/-- Block `t` of body `u`. -/
def blk (sa : Bool) (a : Args) (m : Memory) (u t : Nat) : BitVec 128 :=
  aes_tail (key a m) (cell a m (256 * u + termAt sa t) ^^^ fixed sa a m t)

/-- What entry `t` of body `u` adds to lane `j` of sum `k`. -/
def prod (sa : Bool) (a : Args) (m : Memory) (k j u t : Nat) : BitVec 16 :=
  if sa then lane8 (blk sa a m u t) j * lane8 (cell a m (256 * u + (32 * t + 16))) k
  else lane8 (cell a m (256 * u + (32 * t + 16))) j * lane8 (blk sa a m u k) t

/-- Sixteen bytes of the frame, from byte 56. -/
abbrev held (a : Args) (s : St) (o : Nat) : BitVec 128 :=
  load128 (a.fr + BitVec.ofNat 64 (56 + o)) s.mem

/-- The registers and the frame after `u` bodies. -/
structure Inv (sa : Bool) (a : Args) (u : Nat) (s0 s : St) : Prop where
  tab : Same a.tab 0 (32 * a.n + 256) s0.mem s.mem
  keys : ∀ r, r ∈ [3, 4, 5, 9, 10] → held a s (keyAt r) = key a s0.mem r
  res : ∀ i, i < 3 → s.simd (BitVec.ofNat 5 (5 + i)) = key a s0.mem (6 + i)
  last : s.simd (BitVec.ofNat 5 3) = key a s0.mem 10
  col : sa = true → s.simd (BitVec.ofNat 5 2) = fixed sa a s0.mem 0
  rows : sa = false → ∀ r, r < 8 → held a s (120 + 16 * r) = fixed sa a s0.mem r
  nxt : ∀ t, t < 8 → s.simd (BitVec.ofNat 5 (16 + t)) ^^^ key a s0.mem 10 = blk sa a s0.mem u t
  sum : ∀ k j, k < 8 → j < 8 → lane8 (s.simd (BitVec.ofNat 5 (24 + k))) j =
    bsum u fun v => bsum 8 (prod sa a s0.mem k j v)

variable {sa : Bool} {a : Args} {e : Env} {m : Memory} {u : Nat} {s0 s s' : St}

private theorem regs_got {w : Want} {g l : T} {res nxt sum : Nat → T} (h : w.got e s')
    (hw : w.qs = regs g l res nxt sum) :
    s'.simd (BitVec.ofNat 5 2) = (g.eval e).q ∧ s'.simd (BitVec.ofNat 5 3) = (l.eval e).q ∧
      (∀ i, i < 3 → s'.simd (BitVec.ofNat 5 (5 + i)) = ((res i).eval e).q) ∧
      (∀ t, t < 8 → s'.simd (BitVec.ofNat 5 (16 + t)) = ((nxt t).eval e).q) ∧
      ∀ k, k < 8 → s'.simd (BitVec.ofNat 5 (24 + k)) = ((sum k).eval e).q := by
  have hq := h.q
  simp only [hw, regs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hq
  exact ⟨hq _ (.inl rfl), hq _ (.inr (.inl rfl)),
    fun i hi => hq _ (.inr (.inr (.inl ⟨i, hi, rfl⟩))),
    fun i hi => hq _ (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))),
    fun i hi => hq _ (.inr (.inr (.inr (.inr ⟨i, hi, rfl⟩))))⟩

private theorem next_eval {k fix : Nat → T} {i o t : Nat}
    (hk : ∀ r, 3 ≤ r → r ≤ 10 → ((k r).eval e).q = key a m r)
    (hf : ((fix t).eval e).q = fixed sa a m t)
    (hc : ((T.ld true i (o + termAt sa t)).eval e).q = cell a m (256 * u + termAt sa t)) :
    ((next sa k fix i o t).eval e).q ^^^ key a m 10 = blk sa a m u t := by
  have h : ∀ f g : T, ((tail k f g).eval e).q ^^^ key a m 10 =
      aes_tail (key a m) ((f.eval e).q ^^^ (g.eval e).q) := fun f g => by
    simp (disch := decide) only [tail, rnd, T.eval, FQ.eval, aes_tail_aese, hk]
  unfold next blk
  split
  · rw [h, hc, hf]
  · rw [h, hc, hf, BitVec.xor_comm]

private theorem acc_eval {k j : Nat} (hk : k < 8) (hj : j < 8)
    (hy : ∀ t, t < 8 → ((xor (.q (16 + t)) (.q 3)).eval e).q = blk sa a m u t)
    (hs : ∀ t, t < 8 → ((T.ld true 3 (32 * t + 16)).eval e).q = cell a m (256 * u + (32 * t + 16)))
    (t : Nat) (ht : t ≤ 8) :
    lane8 ((acc sa k t).eval e).q j =
      lane8 (e.simd (BitVec.ofNat 5 (24 + k))) j + bsum t (prod sa a m k j u) := by
  induction t with
  | zero => exact (BitVec.add_zero _).symm
  | succ t ih =>
    rw [bsum_succ, ← BitVec.add_assoc, ← ih (by omega), prod, acc, ← hs t ht, ← hy t ht, ← hy k hk]
    split <;> exact FQ.lane8_mlah _ _ _ _ j hj

private theorem insert_zero {x : Nat} (hx : x < 2 ^ 64) :
    put_bits (glue 0#64 0#64 : BitVec 128) 0 64 (BitVec.ofNat 64 x) =
      BitVec.ofNat 128 x := by
  refine laneD_ext fun j hj => (laneD_insert _ _ 0 j (by decide) hj).trans ?_
  rw [laneD_join_self _ j hj]
  apply BitVec.eq_of_toNat_eq
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp [laneD, Nat.shiftRight_eq_div_pow] <;> omega

/-- The invariant after the setup. -/
theorem Inv.setup (hi : a.idx + 8 ≤ 65536) (he : Entry a s0)
    (h : (setupW sa).got ⟨s0.regs, s0.simd, s0.mem, [a.fr + 0#64, a.rk + 0#64, a.tab + 0#64]⟩ s)
    (ht : Same a.tab 0 (32 * a.n + 256) s0.mem s.mem) : Inv sa a 0 s0 s := by
  generalize hE : (⟨s0.regs, s0.simd, s0.mem, [a.fr + 0#64, a.rk + 0#64, a.tab + 0#64]⟩ : Env) = E
    at h
  have hk : ∀ r, r ≤ 10 → ((keyS r).eval E).q = key a s0.mem r := fun r hr => by
    rw [key, rkey_read _ _ hr, ← hE, ← BitVec.add_zero a.rk]
    simp only [BitVec.add_zero]
    rfl
  have hf : ∀ r, r < 8 → ((fixS sa r).eval E).q = fixed sa a s0.mem r := fun r hr => by
    have hx : ((if sa then .opx .lsl 16 (.x 4) (.c 0) else (T.x 4).plus r : T).eval E).x =
        BitVec.ofNat 64 (if sa then 65536 * a.idx else a.idx + r) := by
      have h4 : (T.x 4).eval E = ⟨BitVec.ofNat 64 a.idx, 0#128⟩ := by rw [← hE, ← he.x4]; rfl
      split
      · show ((T.x 4).eval E).x <<< 16 = _
        rw [h4, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.mul_comm]
        rfl
      · rw [T.eval_plus E _ r h4, BitVec.ofNat_add]
    rw [fixed, aes_pre, ← hk 0, ← hk 1, ← hk 2, ← insert_zero (by split <;> omega), ← hx] <;>
      first | rfl | decide
  have hc : ∀ o t, (0, 56 + o, t) ∈ (setupW sa).cq → held a s o = (t.eval E).q := fun o t ho => by
    have := h.cq _ ho
    rw [← hE] at this ⊢
    simpa only [Term.place, List.getD_cons_zero, BitVec.add_zero] using this
  obtain ⟨h2, h3, h5, h16, h24⟩ := regs_got h rfl
  refine ⟨ht, fun r hr => ?_, fun i hi => (h5 i hi).trans (hk _ (by omega)),
    h3.trans (hk _ (by omega)), fun hs => ?_, fun hs r hr => ?_, fun t ht => ?_,
    fun k j hk hj => ?_⟩
  · exact (hc _ _ (List.mem_append_left _ (List.mem_map_of_mem hr))).trans
      (hk r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega))
  · rw [h2, ite_eq_left hs, hf 0 (by decide)]
  · subst hs
    exact (hc _ _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hr)))).trans
      (hf r hr)
  · rw [h16 t ht]
    refine next_eval (fun r _ hr => hk r hr) (hf t ht) ?_
    rw [← hE, cell, ← BitVec.add_zero a.tab]
    simp only [BitVec.add_zero]
    rfl
  · rw [h24 k hk]
    show lane8 (glue 0#64 0#64) j = 0#16
    revert j
    decide

/-- The invariant after a block that keeps the vector registers, the frame and the table. -/
theorem Inv.keep (h : Inv sa a u s0 s) (hq : s'.simd = s.simd)
    (hf : Same a.fr 56 464 s.mem s'.mem) (ht : Same a.tab 0 (32 * a.n + 256) s.mem s'.mem) :
    Inv sa a u s0 s' := by
  refine ⟨fun o l h1 h2 => (ht o l h1 h2).trans (h.tab o l h1 h2), fun r hr => ?_, hq ▸ h.res,
    hq ▸ h.last, hq ▸ h.col, fun hs r hr => (hf.q (by omega) (by omega)).trans (h.rows hs r hr),
    hq ▸ h.nxt, hq ▸ h.sum⟩
  refine (hf.q (by omega) ?_).trans (h.keys r hr)
  revert r
  decide

/-- The invariant after a body. -/
theorem Inv.step {prog : List (BitVec 32)} {l1 l2 l3 l4 l5 l6 : Nat} (h : Inv sa a u s0 s)
    (hu : 256 * (u + 1) ≤ 32 * a.n) (b : Body (shape sa prog l1 l2 l3 l4 l5 l6) a u 1 s e s') :
    Inv sa a (u + 1) s0 s' := by
  have hq : ∀ i, ((T.q i).eval e).q = s.simd (BitVec.ofNat 5 i) := fun i => by rw [← b.simd]; rfl
  have hf : ∀ o, ((T.ld true 1 o).eval e).q = held a s o := fun o => by
    rw [held, ← b.frame, ← b.mem]; rfl
  have hc : ∀ o, o + 16 ≤ 512 → ((T.ld true 3 o).eval e).q = cell a s0.mem (256 * u + o) :=
    fun o ho => by
      rw [cell, ← h.tab.q (by omega) (by omega), ← b.mem]
      exact congrArg (fun x => load128 x e.mem) (b.part 0 _ o rfl)
  have hk : ∀ r, 3 ≤ r → r ≤ 10 → ((keyB r).eval e).q = key a s0.mem r := fun r h1 h2 => by
    unfold keyB
    split
    · rw [hq, h.res _ (by omega), show 6 + (r - 6) = r by omega]
    · rw [hf, h.keys r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
  have hy : ∀ t, t < 8 → ((xor (.q (16 + t)) (.q 3)).eval e).q = blk sa a s0.mem u t :=
    fun t ht => by rw [← h.nxt t ht, ← h.last, ← hq, ← hq]; rfl
  have kept : Inv sa a u s0 ⟨s.regs, s.simd, s.fl, s'.mem⟩ :=
    h.keep rfl b.fr (b.tab 0 _ (Nat.le_refl _) fun p hp hw => by
      rw [List.mem_singleton.1 hp] at hw
      cases hw)
  obtain ⟨h2, h3, h5, h16, h24⟩ := regs_got b.got rfl
  refine ⟨kept.tab, kept.keys, fun i hi => (h5 i hi).trans ((hq _).trans (h.res i hi)),
    h3.trans (hk _ (by omega) (by omega)), fun hs => ?_, kept.rows, fun t ht => ?_,
    fun k j hk hj => ?_⟩
  · rw [h2, ite_eq_left hs, hq, h.col hs]
  · rw [h16 t ht]
    refine next_eval hk ?_ ?_
    · unfold fixB
      cases sa
      · exact (hf _).trans (h.rows rfl t ht)
      · exact (hq _).trans (h.col rfl)
    · rw [hc _ (by unfold termAt; split <;> omega), Nat.mul_add, Nat.add_assoc]
  · rw [h24 k hk, acc_eval hk hj hy (fun t ht => hc _ (by omega)) 8 (Nat.le_refl 8),
      b.simd, h.sum k j hk hj, bsum_succ u]

/-- The product of both routines. -/
theorem product {prog : List (BitVec 32)} {l1 l2 l3 l4 l5 l6 : Nat} (hn : valid_n a.n)
    (hp : a.p ≤ 2) (hi : a.idx ≤ a.n) :
    Product (shape sa prog l1 l2 l3 l4 l5 l6) a (a.n / 8) fun u (_ : Unit) => Inv sa a u := by
  have h8 : 256 * (a.n / 8) = 32 * a.n ∧ 1 * (24 * a.p) < a.n / 8 ∧ a.n ≤ 1344 := by
    unfold valid_n at hn
    omega
  refine ⟨h8.1, h8.2.1, by omega, ⟨Nat.succ_pos _, Nat.succ_pos _⟩, fun _ _ _ _ _ h => h.keep,
    fun _ _ _ => Inv.setup (by omega), fun u k _ _ _ _ _ hk hu _ h b => ?_⟩
  obtain rfl : k = 1 := hk.elim id id
  exact h.step (by omega) b

/-! ## The sums where the table is as the contracts require -/

private theorem lane_read (x : BitVec 64) (m : Memory) {len i l : Nat} (hl : l < 8)
    (hi : 2 * (i + l) + 2 ≤ len) :
    lane8 (load128 (x + BitVec.ofNat 64 (2 * i)) m) l =
      w16 (load_list x len m) (i + l) :=
  (BitVec.setWidth_eq _).trans (lane16_load (N := 128) (K := 16) x m rfl (by omega) hi)

private theorem operand {g : List (BitVec 8)} {v t k : Nat} (hv : 8 * v + t < a.n) (hk : k < 8)
    (hop : holds_operand .Mla (load_list a.tab (32 * a.n + 256) m) g a.n) :
    lane8 (cell a m (256 * v + (32 * t + 16))) k = w16 g (k * a.n + (8 * v + t)) := by
  rw [← holds_operand_mla.1 hop k _ hk hv, ← lane_read _ _ hk (by omega), cell,
    show 256 * v + (32 * t + 16) = 2 * (16 * (8 * v + t) + 8) by omega]

/-- The output of `sa_mla`, from the sums that it stores. -/
theorem sum_sa {g : List (BitVec 8)} {m' : Memory} (hn : valid_n a.n) (h8 : a.idx % 8 = 0)
    (hi : a.idx < a.n)
    (hop : holds_operand .Mla (load_list a.tab (32 * a.n + 256) m) g a.n)
    (hte : holds_terms .Mla (load_list a.tab (32 * a.n + 256) m)
      (load_list a.rk 176 m) false a.n)
    (h : ∀ k j, k < 8 → j < 8 → lane8 (load128 (a.out + BitVec.ofNat 64 (16 * k)) m') j =
      bsum (a.n / 8) fun v => bsum 8 (prod true a m k j v)) :
    is_sa_tile a.n (aes_entry (load_list a.rk 176 m)) a.idx g
      (load_list a.out 128 m') := by
  have hN : 8 * (a.n / 8) = a.n ∧ a.n ≤ 65536 := by
    unfold valid_n at hn
    omega
  refine is_sa_tile_of (ofInt_aes_entry _) fun k j hk hj => ?_
  rw [← lane_read _ _ hj (by omega), ← Nat.mul_assoc, h k j hk hj]
  conv => rhs; arg 1; rw [← hN.1]
  rw [bsum_blocks']
  refine bsum_congr fun v hv => bsum_congr fun t ht => ?_
  have hc := (holds_terms_read _ _ _ _ hN.2).1 hte (8 * v + t) (by omega)
  rw [term_at, show 32 * (8 * v + t) = 256 * v + 32 * t by omega] at hc
  rw [prod, ite_eq_left rfl, operand (by omega) hk hop, BitVec.mul_comm,
    show a.idx + j = 8 * (a.idx / 8) + j by omega, aes_entry16_block _ _ _ hj, blk,
    aes_tail_pre _ (k := key a m) (fun _ _ => rfl) (i := 8 * v + t) (j := 8 * (a.idx / 8))
      (by omega) (by omega)]
  · exact congrArg _ (BitVec.setWidth_eq _)
  · rw [show 8 * (a.idx / 8) = a.idx by omega, cell, termAt, ite_eq_left rfl, hc, fixed, term128]
    simp only [key, Bool.false_eq_true, ite_true, ite_false]
    ac_rfl

/-- The output of `as_mla`, from the sums that it stores. -/
theorem sum_as {g : List (BitVec 8)} {m' : Memory} (hn : valid_n a.n) (hi : a.idx + 8 ≤ a.n)
    (hop : holds_operand .Mla (load_list a.tab (32 * a.n + 256) m) g a.n)
    (hte : holds_terms .Mla (load_list a.tab (32 * a.n + 256) m)
      (load_list a.rk 176 m) true a.n)
    (h : ∀ k j, k < 8 → j < 8 → lane8 (load128 (a.out + BitVec.ofNat 64 (16 * k)) m') j =
      bsum (a.n / 8) fun v => bsum 8 (prod false a m k j v)) :
    is_as a.n (aes_entry (load_list a.rk 176 m)) a.idx 8 g
      (load_list a.out 128 m') := by
  have hN : 8 * (a.n / 8) = a.n ∧ a.n ≤ 65536 := by
    unfold valid_n at hn
    omega
  refine is_as_of (ofInt_aes_entry _) fun r k hr hk => ?_
  rw [← lane_read _ _ hk (by omega), ← Nat.mul_assoc, h r k hr hk]
  conv => rhs; arg 1; rw [← hN.1]
  rw [bsum_blocks']
  refine bsum_congr fun v hv => bsum_congr fun t ht => ?_
  have hc := (holds_terms_read _ _ _ _ hN.2).1 hte (8 * v) (by omega)
  rw [term_at, show 32 * (8 * v) = 256 * v + 0 by omega] at hc
  rw [prod, ite_eq_right Bool.false_ne_true, operand (by omega) hk hop, BitVec.mul_comm,
    aes_entry16_block _ _ _ ht, blk,
    aes_tail_pre _ (k := key a m) (fun _ _ => rfl) (i := a.idx + r) (j := 8 * v) (by omega)
      (by omega)]
  · exact congrArg (· * _) (BitVec.setWidth_eq _)
  · rw [cell, termAt, ite_eq_right Bool.false_ne_true, hc, fixed, term128]
    simp only [key, Bool.false_eq_true, ite_true, ite_false]
    ac_rfl

/-! ## The call -/

/-- The table and the output after a call. -/
structure Stored (sa : Bool) (a : Args) (s0 s : St) : Prop where
  tab : load_list a.tab (32 * a.n + 256) s.mem = load_list a.tab (32 * a.n + 256) s0.mem
  sums : ∀ k j, k < 8 → j < 8 →
    lane8 (load128 (a.out + BitVec.ofNat 64 (16 * k)) s.mem) j =
      bsum (a.n / 8) fun v => bsum 8 (prod sa a s0.mem k j v)

/-- What a call leaves. -/
def Done (sa : Bool) (a : Args) (s0 s : St) : Prop :=
  Stored sa a s0 s ∧ (consts a s0.mem →
    permuted (memory_words a.st (25 * a.p) s0.mem) (memory_words a.st (25 * a.p) s.mem))

variable {prog : List (BitVec 32)} {l1 l2 l3 l4 l5 l6 ret pc : Nat}

private theorem apart (hr : frodo_mla_regions a.out a.tab a.rk a.st a.rc a.fr a.n a.p pc
      (bytes_of_words prog).length) :
    Apart (tops (shape sa prog l1 l2 l3 l4 l5 l6) a) (BitVec.ofNat 64 pc) (4 * prog.length) := by
  have hn := hr.dim
  have hp := hr.count
  refine ⟨?_, ?_, ?_⟩
  · unfold valid_n at hn
    simp [tops, shape]
    omega
  · simp [tops, shape, hr.frame_out, hr.frame_table, hr.frame_keys, hr.frame_states,
      hr.frame_consts, hr.out_table, hr.out_keys, hr.out_states, hr.out_consts, hr.table_states,
      hr.keys_states, hr.states_consts]
  · rw [← length_bytes_of_words]
    simp [writable, tops, shape, hr.code_frame, hr.code_out, hr.code_states]

/-- What the last block stores. -/
def finW : Want where
  cq := tab 8 fun k => (1, 16 * k, .q (24 + k))

/-- The checks of a routine whose `RET` is at `ret`. -/
structure Passes (K : Shape) (ret : Nat) : Prop where
  main : Checked K
  last : passes (block dec (finL K (sl 64)) K.prog (K.toGroup + 1) ret)
    (fun σ => restoreW.ok (finL K (sl 64)) σ && finW.ok (finL K (sl 64)) σ) = true
  ret : K.prog[ret]? = some 0xd65f03c0#32

private theorem whole (h : Passes (shape sa prog l1 l2 l3 l4 l5 l6) ret) {pc : BitVec 64}
    (ha : Apart (tops (shape sa prog l1 l2 l3 l4 l5 l6) a) pc (4 * prog.length))
    (hal : aligned 16 a.fr) (hn : valid_n a.n) (hp : a.p ≤ 2) (hi : a.idx ≤ a.n) :
    Seg (fin := true) (tops (shape sa prog l1 l2 l3 l4 l5 l6) a) pc prog (ins pc 0)
      (fun (_ : Unit) s0 s => s = s0 ∧ Entry a s0) a.ra
      fun _ s0 s => Kept s0 s ∧ Done sa a s0 s := by
  refine ((main ha hal h.main (product hn hp hi)).trans (finish ha hal h.last h.ret
    (R := fun _ s0 s => Stored sa a s0 s) (fun _ _ _ hg => ⟨hg.1, hg.2.2.1, .inl rfl⟩)
    fun _ s0 s s' hg hw ht => ⟨?_, fun k j hk hj => ?_⟩)).post fun _ _ _ _ h => h
  · have h1 := (ht 0 _ (Nat.le_refl 0) (Nat.le_of_eq (Nat.zero_add _))).trans
      (hg.2.2.2.tab 0 _ (Nat.le_refl 0) (Nat.le_of_eq (Nat.zero_add _)))
    rw [BitVec.add_zero] at h1
    rw [load_list_def, load_list_def, h1]
  · rw [← hg.2.2.2.sum k j hk hj]
    have h1 := hw.cq _ (mem_tab _ hk)
    simp only [Term.place, List.getD_cons_succ, List.getD_cons_zero, BitVec.add_zero] at h1
    rw [h1]
    rfl

/-- A call of either routine, whose `RET` is at `ret`: one list of events for all memories. -/
theorem call (h : Passes (shape sa prog l1 l2 l3 l4 l5 l6) ret) (a : Args) (pc : Nat)
    (sp : BitVec 64) :
    ∃ E : List trace_event, a.fr = sp - 464#64 → aligned 16 sp →
      frodo_mla_regions a.out a.tab a.rk a.st a.rc a.fr a.n a.p pc (bytes_of_words prog).length →
      a.idx ≤ a.n → ∀ s : ArmState,
      aligned_holds_code s (BitVec.ofNat 64 pc) (bytes_of_words prog) →
      s.PC = BitVec.ofNat 64 pc → (s.registers 31#5) = sp → (s.registers 30#5) = a.ra →
      passes_args [a.out, a.tab, a.rk, BitVec.ofNat 64 a.n, BitVec.ofNat 64 a.idx, a.st,
        BitVec.ofNat 64 a.p, a.rc] s →
      returns_with arm Model.Arm.at_ret (fun s' => s'.PC = a.ra ∧ s'.events = E ++ s.events ∧
        trace_within E
          [(a.fr, 464), (a.out, 128), (a.tab, 32 * a.n + 256), (a.rk, 176), (a.st, 200 * a.p),
            (a.rc, 192)] [(a.fr, 464), (a.out, 128), (a.st, 200 * a.p)] ∧
        (frame [(a.fr, 464), (a.out, 128), (a.st, 200 * a.p)]) s s' ∧
        Done sa a ⟨s.registers, s.vregs, s.z, s.memory⟩
          ⟨s'.registers, s'.vregs, s'.z, s'.memory⟩) s := by
  refine events_of_imp fun hfr => events_of_imp fun hal => events_of_imp fun hr =>
    events_of_imp fun hi => ?_
  obtain ⟨E, hE⟩ := Seg.call (apart hr)
    (whole h (apart hr) (hfr ▸ aligned_16_sub hal 464 (by decide)) hr.dim hr.count hi)
  refine ⟨E, fun s hc hpc hsp h30 hargs => hE () s hc hpc ?_⟩
  simp only [arm_sim, passes_args] at hargs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hargs
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h30,
    hsp.trans (hfr ▸ (BitVec.sub_add_cancel sp 464#64).symm)⟩

end FrodoAsm.Arm.Fused.Mla
