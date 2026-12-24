import Rust.Proof.Machine
import Rust.Witness.Contracts

/-!
# The calls can be runs of the machine

From the `_CONTRACT` claims, `real` has routines whose calls are steps of the machine, for any variants of
the architecture.
-/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem.Witness

open Isa hiding Contract Slice
open Isa.Core Keccak

theorem pick_elim {α : Type} {P : α → Prop} {G : Prop} (w : Result α) (hw : w = pick P) (h : ∃ x, P x)
    (k : ∀ x, w = ok x → P x → G) : G :=
  k _ (hw.trans (dif_pos h)) (Classical.choose_spec h)

def slot (i : Nat) : W := BitVec.ofNat 64 (i * 2 ^ 20)

def of8 (l : List u8) (t : Nat) : u8 := l.getD t 0
def of64 (l : List u64) (t : Nat) : u8 := BitVec.ofNat 8 (byte_digit (l.getD (t / 8) 0).toNat (t % 8))

/-- The code in slot 0, the lists `L` from slot 1, the tables in slots 6 to 8, and at slot 15 the address of
slot 14. -/
def content (mc : List u8) (L : List (Nat → u8)) : Nat → Nat → u8
  | 0 => of8 mc
  | 6 => of64 round_constants
  | 7 => of64 X86.sponge2_table
  | 8 => of64 X86.keccak_pair_counts
  | 15 => of64 [slot 14]
  | i + 1 => L.getD i fun _ => 0

def mem (mc : List u8) (L : List (Nat → u8)) : Memory := fun a => content mc L (a.toNat / 2 ^ 20) (a.toNat % 2 ^ 20)

theorem mem_slot (mc L) {i t : Nat} (hi : i < 16) (ht : t < 2 ^ 20) :
    mem mc L (slot i + BitVec.ofNat 64 t) = content mc L i t := by
  have : (slot i + BitVec.ofNat 64 t).toNat = i * 2 ^ 20 + t := by
    rw [slot, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [mem, this, show (i * 2 ^ 20 + t) / 2 ^ 20 = i by omega, show (i * 2 ^ 20 + t) % 2 ^ 20 = t by omega]

theorem view8 (L) (i : Nat) {mc} {k : Nat} (l : List u8) (hl : Seq.len l = k) (hi : i < 16) (hk : k < 2 ^ 20)
    (h : content mc L i = of8 l) : u8.view ⟨slot i, k⟩ (mem mc L) = l := by
  subst hl
  refine (load_list_eq_iff (slot i) l _).2 fun t ht => ?_
  rw [mem_slot _ _ hi (ht.trans hk), h, of8, List.getD_eq_getElem _ _ ht]

theorem view64 (L) (i : Nat) {mc} {k : Nat} (l : List u64) (hl : Seq.len l = k) (hi : i < 16) (hk : 8 * k < 2 ^ 20)
    (h : content mc L i = of64 l) : u64.view ⟨slot i, k⟩ (mem mc L) = l := by
  subst hl
  refine List.ext_getElem (by simp [u64.view, memory_words, Seq.len]) fun t _ ht => ?_
  have := load_nat_of_limbs (slot i + BitVec.ofNat 64 (8 * t)) 8 l[t].toNat (mem mc L) fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, mem_slot _ _ hi (by simp only [Seq.len] at hk; omega), h, of64,
      show (8 * t + j) / 8 = t by omega, show (8 * t + j) % 8 = j by omega, List.getD_eq_getElem _ _ ht]
  simp only [u64.view, memory_words_def, List.getElem_map, List.getElem_range]
  show BitVec.ofNat 64 (load_nat _ 8 _) = _
  rw [this, Nat.mod_eq_of_lt l[t].isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem apart {a b : W} {k l : Nat} (h : a.toNat + k ≤ b.toNat ∧ b.toNat + l ≤ 2 ^ 64 ∨
    b.toNat + l ≤ a.toNat ∧ a.toNat + k ≤ 2 ^ 64) : no_overlap (a, k) (b, l) := by
  intro i hi j hj e
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hi hj e
  omega

def start (cv : Convention) (args : List W) (m : Memory) : State where
  rip := slot 0
  mem := m
  reg l := if l = cv.sp then slot 15 else if l = A64.link then slot 14
    else (((List.range args.length).map cv.arg).zip args).lookup l |>.getD 0

theorem more {α : Type} {a b x : α} {o r t : List α} (h : x ∈ [a, b] ++ r ++ t) : x ∈ a :: b :: o ++ r ++ t := by
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.nil_append] at h ⊢; tauto

theorem ran_of {cv mc frame tables c args} (hcv : cv = X86.convention ∨ cv = Arm.convention)
    (h : meets cv mc frame tables c args) (L : List (Nat → u8)) (other : List (W × Nat))
    (ha : args.length ≤ if cv.pop = 0 then 8 else 6) (hmc : mc.length < 2 ^ 20) (q : c.requires (mem mc L))
    (p : (∀ t ∈ tables, t ∈ [(slot 6, round_constants), (slot 7, X86.sponge2_table), (slot 8, X86.keccak_pair_counts)]) ∧
      (c.writes ++ [(slot 15 - BitVec.ofNat 64 frame, frame)]).Pairwise no_overlap ∧
      ∀ w ∈ c.writes ++ [(slot 15 - BitVec.ofNat 64 frame, frame)], ∀ r ∈ (slot 0, 2 ^ 20) :: (slot 15, 8) ::
        (slot 6, 3 * 2 ^ 20) :: (other ++ c.reads), no_overlap r w) :
    ∃ m', Ran cv mc frame tables c args other (mem mc L) m' := by
  have part {a : W} {k k' o : Nat} {w} (h : no_overlap (a, k) w) (hk : o + k' ≤ k) :
      no_overlap (a + BitVec.ofNat 64 o, k') w := fun i hi j hj e =>
    h (o + i) (by simp only at hi ⊢; omega) j hj (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact e)
  have pop : cv.pop ≤ 8 := by rcases hcv with e | e <;> simp [e, X86.convention, Arm.convention]
  have rd : FrodoAsm.ready { c with requires := fun _ => True } tables ((slot 0, mc.length) :: (slot 15, cv.pop) :: other)
      (c.writes ++ [(slot 15 - BitVec.ofNat 64 frame, frame)]) (mem mc L) := by
    refine ⟨trivial, fun t ht => ?_, p.2.1, fun w hw r hr => ?_⟩
    · have := p.1 t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> exact view64 L _ _ rfl (by omega) (by decide +kernel) rfl
    · have a := p.2.2 w hw
      have pre {a : W} {k k' : Nat} (h : no_overlap (a, k) w) (hk : k' ≤ k) : no_overlap (a, k') w := by
        simpa using part (o := 0) h (by omega)
      have t6 := a _ (.tail _ (.tail _ (.head _)))
      have t7 := part (o := 2 ^ 20) (k' := 2 ^ 20) t6 (by omega)
      have t8 := part (o := 2 * 2 ^ 20) (k' := 2 ^ 20) t6 (by omega)
      rw [show slot 6 + BitVec.ofNat 64 (2 ^ 20) = slot 7 by decide +kernel] at t7
      rw [show slot 6 + BitVec.ofNat 64 (2 * 2 ^ 20) = slot 8 by decide +kernel] at t8
      rcases List.mem_append.1 hr with hr | hr
      · rw [List.cons_append, List.cons_append] at hr
        cases hr with
        | head => exact pre (a _ (.head _)) hmc.le
        | tail _ hr => cases hr with
          | head => exact pre (a _ (.tail _ (.head _))) pop
          | tail _ hr => exact a _ (.tail _ (.tail _ (.tail _ hr)))
      · obtain ⟨t, ht, e⟩ := List.mem_map.1 hr
        have := p.1 t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        subst e
        rcases this with e | e | e <;> rw [e]
        exacts [pre t6 (by decide +kernel), pre t7 (by decide +kernel), pre t8 (by decide +kernel)]
  have code : Mem.bytes (mem mc L) (slot 0) mc.length = mc :=
    List.ext_getElem (by simp [Mem.bytes]) fun t _ ht => by
      simp only [Mem.bytes, List.getElem_map, List.getElem_range]
      rw [mem_slot _ _ (by omega) (by omega)]; exact List.getD_eq_getElem _ _ ht
  have sp : (start cv args (mem mc L)).reg cv.sp = slot 15 := if_pos rfl
  have link : cv.link (start cv args (mem mc L)) = slot 14 := by
    rcases hcv with rfl | rfl
    · show Mem.word (mem mc L) (slot 15) 8 0 = _
      have e : Mem.word (mem mc L) (slot 15) 8 0 = Mem.word (mem [] []) (slot 15) 8 0 := rfl
      rw [e]; decide +kernel
    · rfl
  have ar : (List.range args.length).map (fun i => (start cv args (mem mc L)).reg (cv.arg i)) = args := by
    rcases hcv with rfl | rfl <;>
    rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | rfl | exact absurd ha (by simp [X86.convention, Arm.convention])
  have al : (slot 0).toNat % cv.align = 0 ∧ (slot 15).toNat % cv.stack = 0 := by
    rcases hcv with e | e <;> simp [e, X86.convention, Arm.convention, slot]
  obtain ⟨n, t, es, run, inside, ret, -⟩ := (h (slot 0) (slot 15) (slot 14) _ ⟨q, rd.2.1, rd.2.2.1, fun w hw r hr =>
    rd.2.2.2 w hw r (more hr)⟩).1
    (start cv args (mem mc L)) (fun _ _ => 0) code al.1 al.2 rfl sp link ar rfl
  have far : (slot 14 - slot 0).toNat = 14 * 2 ^ 20 := by decide +kernel
  refine ⟨_, start cv args (mem mc L), t, _, n, es, sp ▸ rd, rfl, code, al.1, sp ▸ al.2, ar, ?_, run,
    fun e he h => ?_, link ▸ ret, rfl⟩
  · rw [link]; show _ ≤ (slot 14 - slot 0).toNat; omega
  · have := inside e he; rw [h, link] at this; omega

variable [Unspecified]

/-- Each routine returns what a step leaves in memory, if there is one. -/
@[reducible] noncomputable def real (step : Contract → Memory → Memory → Prop) (form : fastfrodo.kernels.frodo.Form)
    (permutation : keccak.Keccak) (address : Aeneas.Std.Slice U8 → Usize) (read : Nat → Bool) (drawn : Nat → Nat → U8) :
    Outside where
  form := form
  permutation := permutation
  address := address
  read := read
  drawn := drawn
  sample x table := pick fun r =>
    sample.requires (by8 x.val) (by8 table.val) →
    ∃ px ptable m m', step (Verus.sample px ptable) m m' ∧
      u8.view px m = by8 x.val ∧ u8.view ⟨ptable, 24⟩ m = by8 table.val ∧
      u8.view px m' = by8 r.val
  aes_as form out st rk stream scratch n blocks rate := pick fun r =>
    aes_as.requires (vAesForm form) (by8 out.val) (by8 st.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    ∃ pout pst prk pstream pscratch m m', step (aes_as (vAesForm form) pout pst prk pstream pscratch (usz n) (usz blocks) (usz rate)) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view pst m = by8 st.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧ u8.view pstream m = by8 stream.val ∧ u8.view pscratch m = by8 scratch.val ∧
      u8.view pout m' = by8 r.1.val ∧ u8.view pstream m' = by8 r.2.1.val ∧ u8.view pscratch m' = by8 r.2.2.val
  aes_sa form out s rk stream scratch n blocks rate := pick fun r =>
    aes_sa.requires (vAesForm form) (by8 out.val) (by8 s.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    ∃ pout ps prk pstream pscratch m m', step (aes_sa (vAesForm form) pout ps prk pstream pscratch (usz n) (usz blocks) (usz rate)) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view ps m = by8 s.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧ u8.view pstream m = by8 stream.val ∧ u8.view pscratch m = by8 scratch.val ∧
      u8.view pout m' = by8 r.1.val ∧ u8.view pstream m' = by8 r.2.1.val ∧ u8.view pscratch m' = by8 r.2.2.val
  sponge2 _ states input out blocks rate_in rate_out := pick fun r =>
    sponge2.requires (by64 states.val) (by8 input.val) (by8 out.val) (usz blocks) (usz rate_in)
      (usz rate_out) →
    ∃ pstates pinput pout m m', step (sponge2 pstates pinput pout (usz blocks) (usz rate_in) (usz rate_out)) m m' ∧
      u64.view ⟨pstates, 50⟩ m = by64 states.val ∧ u8.view pinput m = by8 input.val ∧ u8.view pout m = by8 out.val ∧
      u64.view ⟨pstates, 50⟩ m' = by64 r.1.val ∧ u8.view pout m' = by8 r.2.val
  shake_rows form out seed first blocks stride := pick fun r =>
    shake_rows.requires (vShakeRows form) (by8 out.val) (by8 seed.val) (usz first) (usz blocks)
      (usz stride) →
    ∃ pout pseed m m', step (shake_rows (vShakeRows form) pout pseed (usz first) (usz blocks) (usz stride)) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view ⟨pseed, 16⟩ m = by8 seed.val ∧
      u8.view pout m' = by8 r.val
  rows_as form out st rows n stride count := pick fun r =>
    rows_as.requires (vRowsForm form) (by8 out.val) (by8 st.val) (by8 rows.val) (usz n)
      (usz stride) (usz count) →
    ∃ pout pst prows m m', step (rows_as (vRowsForm form) pout pst prows (usz n) (usz stride) (usz count)) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view pst m = by8 st.val ∧ u8.view prows m = by8 rows.val ∧
      u8.view pout m' = by8 r.val
  rows_sa form out s first rows n stride := pick fun r =>
    rows_sa.requires (vRowsForm form) (by8 out.val) (by8 s.val) (usz first) (by8 rows.val) (usz n)
      (usz stride) →
    ∃ pout ps prows m m', step (rows_sa (vRowsForm form) pout ps (usz first) prows (usz n) (usz stride)) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view ps m = by8 s.val ∧ u8.view prows m = by8 rows.val ∧
      u8.view pout m' = by8 r.val
  prepare layout table s rk n by_column := pick fun r =>
    prepare.requires (vLayout layout) (by8 table.val) (by8 s.val) (by8 rk.val) (usz n) by_column →
    ∃ ptable ps prk m m', step (prepare (vLayout layout) ptable ps prk (usz n) by_column) m m' ∧
      u8.view ptable m = by8 table.val ∧ u8.view ps m = by8 s.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧
      u8.view ptable m' = by8 r.val
  sa_tile layout out table rk n first states := pick fun r => ∀ g,
    sa_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g →
    ∃ pout ptable prk pstates m m', step (sa_tile (vLayout layout) pout ptable prk (usz n) (usz first) pstates g) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view ptable m = by8 table.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧ u64.view pstates m = by64 states.val ∧
      u8.view pout m' = by8 r.1.val ∧ u8.view ptable m' = by8 r.2.1.val ∧ u64.view pstates m' = by64 r.2.2.val
  as_tile layout out table rk n first states := pick fun r => ∀ g,
    as_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g →
    ∃ pout ptable prk pstates m m', step (as_tile (vLayout layout) pout ptable prk (usz n) (usz first) pstates g) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view ptable m = by8 table.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧ u64.view pstates m = by64 states.val ∧
      u8.view pout m' = by8 r.1.val ∧ u64.view pstates m' = by64 r.2.val
  table_rows_as layout out rows stride table n := pick fun r => ∀ g,
    table_rows_as.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz n) g →
    ∃ pout prows ptable m m', step (table_rows_as (vLayout layout) pout prows (usz stride) ptable (usz n) g) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view prows m = by8 rows.val ∧ u8.view ptable m = by8 table.val ∧
      u8.view pout m' = by8 r.val
  table_rows_sa layout out rows stride table first n count := pick fun r => ∀ g,
    table_rows_sa.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz first) (usz n) (usz count) g →
    ∃ pout prows ptable m m', step (table_rows_sa (vLayout layout) pout prows (usz stride) ptable (usz first) (usz n) (usz count) g) m m' ∧
      u8.view pout m = by8 out.val ∧ u8.view prows m = by8 rows.val ∧ u8.view ptable m = by8 table.val ∧
      u8.view pout m' = by8 r.val
  squeeze_rows form out stride states blocks := pick fun r =>
    squeeze_rows.requires (vSqueeze form) (by8 out.val) (usz stride) (by64 states.val)
      (usz blocks) →
    ∃ pout pstates m m', step (squeeze_rows (vSqueeze form) pout (usz stride) pstates (usz blocks)) m m' ∧
      u8.view pout m = by8 out.val ∧ u64.view pstates m = by64 states.val ∧
      u8.view pout m' = by8 r.val
  kernel_permute _ a := pick fun r =>
    kernel_permute.requires (by64 a.val) →
    ∃ pa m m', step (kernel_permute pa) m m' ∧
      u64.view ⟨pa, 25⟩ m = by64 a.val ∧
      u64.view ⟨pa, 25⟩ m' = by64 r.val
  kernel_permute_pair _ a := pick fun r =>
    kernel_permute_pair.requires (by64 a.val) →
    ∃ pa m m', step (kernel_permute_pair pa) m m' ∧
      u64.view ⟨pa, 50⟩ m = by64 a.val ∧
      u64.view ⟨pa, 50⟩ m' = by64 r.val

theorem riding_le (n) : riding_blocks n ≤ 1024 := by unfold riding_blocks; split_ifs <;> omega
theorem shake_le (f) : shake_lanes f ≤ 8 := by cases f <;> decide
theorem rows_le (f) : rows_per_call f ≤ 8 := by cases f <;> decide
theorem tile_le (f) : tile_rows f ≤ 8 := by cases f <;> decide
theorem squeeze_le (f) : squeeze_lanes f ≤ 4 := by cases f <;> decide

theorem product_lt {c a b : Nat} (h : (c : Int) = a * b) (hb : a ≤ 1024 ∧ b ≤ 168 ∨ a ≤ 24 ∧ b ≤ 4096) :
    c < 2 ^ 19 := by
  have : c = a * b := by exact_mod_cast h
  rcases hb with ⟨x, y⟩ | ⟨x, y⟩ <;> have := Nat.mul_le_mul x y <;> omega

/-- A length is bounded by the `requires`. -/
local macro "sizes " h:ident : tactic => `(tactic| first
  | (simp; done)
  | (simp only [sample.requires, aes_as.requires, aes_sa.requires, sponge2.requires, shake_rows.requires, rows_as.requires, rows_sa.requires, prepare.requires, sa_tile.requires, as_tile.requires, table_rows_as.requires, table_rows_sa.requires, squeeze_rows.requires, kernel_permute.requires, kernel_permute_pair.requires, len_by8, len_by64, valid_n] at $h:ident
     casesm* _ ∧ _
     first | omega | exact product_lt ‹_› (by omega)))

/-- The regions at the slots are apart. -/
local macro "placed" : tactic => `(tactic| (
  refine ⟨by simp, ?_⟩
  simp only [Verus.sample, aes_as, aes_sa, sponge2, shake_rows, rows_as, rows_sa, prepare, sa_tile, as_tile, table_rows_as, table_rows_sa, squeeze_rows, kernel_permute, kernel_permute_pair, u8.region, u64.region, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.pairwise_cons, List.Pairwise.nil, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, true_and]
  repeat' apply And.intro
  all_goals
    apply apart
    simp only [slot, BitVec.reduceSub, BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMul, Nat.reduceMod]
    omega))

theorem x86_calls (h : X86.Claims) (a r s p b permutation address read drawn) :
    @Calls _ (real X86.Step (.X86 a r s p b) permutation address read drawn) X86.Step := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23⟩ := h
  let _ := real X86.Step (.X86 a r s p b) permutation address read drawn
  constructor
  · intro x table h
    refine pick_elim (frodo.kernel.sample x table) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, s, e, p⟩
    have lx : x.val.length < 2 ^ 19 := by sizes h
    have ltable : table.val.length < 2 ^ 19 := by sizes h
    have vx (mc) : u8.view ⟨slot 1, x.val.length⟩ (mem mc [of8 (by8 x.val), of8 (by8 table.val)]) = by8 x.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vtable (mc) : u8.view ⟨slot 2, 24⟩ (mem mc [of8 (by8 x.val), of8 (by8 table.val)]) = by8 table.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨m', s⟩ := ran_of (.inl rfl) (x0 ⟨slot 1, x.val.length⟩ (slot 2)) [of8 (by8 x.val), of8 (by8 table.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [Verus.sample, vx, vtable]; exact h) (by placed)
    obtain ⟨x', ex⟩ := slice8 x (l := u8.view ⟨slot 1, x.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨x', fun _ => ⟨⟨slot 1, x.val.length⟩, slot 2, _, m', .sample s, vx _, vtable _, ex⟩⟩
  · intro form out st rk stream scratch n blocks rate hc h
    have := riding_le (usz n).toNat
    refine pick_elim (frodo.kernel.aes_as form out st rk stream scratch n blocks rate) rfl ?_ fun ⟨_, _, _⟩ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have lst : st.val.length < 2 ^ 19 := by sizes h
    have lrk : rk.val.length < 2 ^ 19 := by sizes h
    have lstream : stream.val.length < 2 ^ 19 := by sizes h
    have lscratch : scratch.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vst (mc) : u8.view ⟨slot 2, st.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 st.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vrk (mc) : u8.view ⟨slot 3, 176⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 rk.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    have vstream (mc) : u8.view ⟨slot 4, stream.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 stream.val :=
      view8 _ 4 _ (by simp) (by omega) (by omega) rfl
    have vscratch (mc) : u8.view ⟨slot 5, scratch.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 scratch.val :=
      view8 _ 5 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, X86.Step (aes_as (vAesForm form) ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) m' := by
      cases form
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x4 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_as, vout, vst, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_as s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x5 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_as, vout, vst, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_as s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x3 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_as, vout, vst, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_as s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x2 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_as, vout, vst, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_as s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x1 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_as, vout, vst, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_as s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    obtain ⟨stream', estream⟩ := slice8 stream (l := u8.view ⟨slot 4, stream.val.length⟩ m') (by simp [len_words, len_bytes])
    obtain ⟨scratch', escratch⟩ := slice8 scratch (l := u8.view ⟨slot 5, scratch.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨(out', stream', scratch'), fun _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, st.val.length⟩, slot 3, ⟨slot 4, stream.val.length⟩, ⟨slot 5, scratch.val.length⟩, _, m', hs [], vout _, vst _, vrk _, vstream _, vscratch _, eout, estream, escratch⟩⟩
  · intro form out s rk stream scratch n blocks rate hc h
    have := riding_le (usz n).toNat
    refine pick_elim (frodo.kernel.aes_sa form out s rk stream scratch n blocks rate) rfl ?_ fun ⟨_, _, _⟩ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have ls : s.val.length < 2 ^ 19 := by sizes h
    have lrk : rk.val.length < 2 ^ 19 := by sizes h
    have lstream : stream.val.length < 2 ^ 19 := by sizes h
    have lscratch : scratch.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vs (mc) : u8.view ⟨slot 2, s.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 s.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vrk (mc) : u8.view ⟨slot 3, 176⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 rk.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    have vstream (mc) : u8.view ⟨slot 4, stream.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 stream.val :=
      view8 _ 4 _ (by simp) (by omega) (by omega) rfl
    have vscratch (mc) : u8.view ⟨slot 5, scratch.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) = by8 scratch.val :=
      view8 _ 5 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, X86.Step (aes_sa (vAesForm form) ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)]) m' := by
      cases form
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x9 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_sa, vout, vs, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_sa s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x10 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_sa, vout, vs, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_sa s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x8 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_sa, vout, vs, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_sa s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x7 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_sa, vout, vs, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_sa s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x6 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) ⟨slot 4, stream.val.length⟩ ⟨slot 5, scratch.val.length⟩ (usz n) (usz blocks) (usz rate)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rk.val), of8 (by8 stream.val), of8 (by8 scratch.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [aes_sa, vout, vs, vrk, vstream, vscratch]; exact h) (by placed)
        exact ⟨_, m', fun _ => .aes_sa s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    obtain ⟨stream', estream⟩ := slice8 stream (l := u8.view ⟨slot 4, stream.val.length⟩ m') (by simp [len_words, len_bytes])
    obtain ⟨scratch', escratch⟩ := slice8 scratch (l := u8.view ⟨slot 5, scratch.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨(out', stream', scratch'), fun _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, s.val.length⟩, slot 3, ⟨slot 4, stream.val.length⟩, ⟨slot 5, scratch.val.length⟩, _, m', hs [], vout _, vs _, vrk _, vstream _, vscratch _, eout, estream, escratch⟩⟩
  · intro runs states input out blocks rate_in rate_out hc h
    refine pick_elim (frodo.kernel.sponge2 runs states input out blocks rate_in rate_out) rfl ?_ fun ⟨_, _⟩ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, _, _, s, e, p⟩
    have lstates : 8 * states.val.length < 2 ^ 19 := by sizes h
    have linput : input.val.length < 2 ^ 19 := by sizes h
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have vstates (mc) : u64.view ⟨slot 1, 50⟩ (mem mc [of64 (by64 states.val), of8 (by8 input.val), of8 (by8 out.val)]) = by64 states.val :=
      view64 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vinput (mc) : u8.view ⟨slot 2, input.val.length⟩ (mem mc [of64 (by64 states.val), of8 (by8 input.val), of8 (by8 out.val)]) = by8 input.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vout (mc) : u8.view ⟨slot 3, out.val.length⟩ (mem mc [of64 (by64 states.val), of8 (by8 input.val), of8 (by8 out.val)]) = by8 out.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨m', s⟩ := ran_of (.inl rfl) (x20 (slot 1) ⟨slot 2, input.val.length⟩ ⟨slot 3, out.val.length⟩ (usz blocks) (usz rate_in) (usz rate_out) (slot 7)) [of64 (by64 states.val), of8 (by8 input.val), of8 (by8 out.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [sponge2, vstates, vinput, vout]; exact h) (by placed)
    obtain ⟨states', estates⟩ := array64 50#usize (len_words ⟨slot 1, 50⟩ m')
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 3, out.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨(states', out'), fun _ => ⟨slot 1, ⟨slot 2, input.val.length⟩, ⟨slot 3, out.val.length⟩, _, m', .sponge2 s, vstates _, vinput _, vout _, estates, eout⟩⟩
  · intro form out seed first blocks stride hc h
    have := shake_le (vShakeRows form)
    refine pick_elim (frodo.kernel.shake_rows form out seed first blocks stride) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have lseed : seed.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 seed.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vseed (mc) : u8.view ⟨slot 2, 16⟩ (mem mc [of8 (by8 out.val), of8 (by8 seed.val)]) = by8 seed.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, X86.Step (shake_rows (vShakeRows form) ⟨slot 1, out.val.length⟩ (slot 2) (usz first) (usz blocks) (usz stride)) (mem mc [of8 (by8 out.val), of8 (by8 seed.val)]) m' := by
      cases form
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x19 ⟨slot 1, out.val.length⟩ (slot 2) (usz first) (usz blocks) (usz stride) (slot 6)) [of8 (by8 out.val), of8 (by8 seed.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [shake_rows, vout, vseed]; exact h) (by placed)
        exact ⟨_, m', fun _ => .shake_rows s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x18 ⟨slot 1, out.val.length⟩ (slot 2) (usz first) (usz blocks) (usz stride) (slot 6)) [of8 (by8 out.val), of8 (by8 seed.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [shake_rows, vout, vseed]; exact h) (by placed)
        exact ⟨_, m', fun _ => .shake_rows s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x17 ⟨slot 1, out.val.length⟩ (slot 2) (usz first) (usz blocks) (usz stride) (slot 6)) [of8 (by8 out.val), of8 (by8 seed.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [shake_rows, vout, vseed]; exact h) (by placed)
        exact ⟨_, m', fun _ => .shake_rows s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨out', fun _ => ⟨⟨slot 1, out.val.length⟩, slot 2, _, m', hs [], vout _, vseed _, eout⟩⟩
  · intro form out st rows n stride count hc h
    refine pick_elim (frodo.kernel.rows_as form out st rows n stride count) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have lst : st.val.length < 2 ^ 19 := by sizes h
    have lrows : rows.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rows.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vst (mc) : u8.view ⟨slot 2, st.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rows.val)]) = by8 st.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vrows (mc) : u8.view ⟨slot 3, rows.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rows.val)]) = by8 rows.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, X86.Step (rows_as (vRowsForm form) ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ ⟨slot 3, rows.val.length⟩ (usz n) (usz stride) (usz count)) (mem mc [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rows.val)]) m' := by
      cases form
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x13 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ ⟨slot 3, rows.val.length⟩ (usz n) (usz stride) (usz count)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rows.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [rows_as, vout, vst, vrows]; exact h) (by placed)
        exact ⟨_, m', fun _ => .rows_as s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x12 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ ⟨slot 3, rows.val.length⟩ (usz n) (usz stride) (usz count)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rows.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [rows_as, vout, vst, vrows]; exact h) (by placed)
        exact ⟨_, m', fun _ => .rows_as s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x11 ⟨slot 1, out.val.length⟩ ⟨slot 2, st.val.length⟩ ⟨slot 3, rows.val.length⟩ (usz n) (usz stride) (usz count)) [of8 (by8 out.val), of8 (by8 st.val), of8 (by8 rows.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [rows_as, vout, vst, vrows]; exact h) (by placed)
        exact ⟨_, m', fun _ => .rows_as s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨out', fun _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, st.val.length⟩, ⟨slot 3, rows.val.length⟩, _, m', hs [], vout _, vst _, vrows _, eout⟩⟩
  · intro form out s first rows n stride hc h
    have := rows_le (vRowsForm form)
    refine pick_elim (frodo.kernel.rows_sa form out s first rows n stride) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have ls : s.val.length < 2 ^ 19 := by sizes h
    have lrows : rows.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rows.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vs (mc) : u8.view ⟨slot 2, s.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rows.val)]) = by8 s.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vrows (mc) : u8.view ⟨slot 3, rows.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rows.val)]) = by8 rows.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, X86.Step (rows_sa (vRowsForm form) ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (usz first) ⟨slot 3, rows.val.length⟩ (usz n) (usz stride)) (mem mc [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rows.val)]) m' := by
      cases form
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x16 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (usz first) ⟨slot 3, rows.val.length⟩ (usz n) (usz stride)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rows.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [rows_sa, vout, vs, vrows]; exact h) (by placed)
        exact ⟨_, m', fun _ => .rows_sa s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x15 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (usz first) ⟨slot 3, rows.val.length⟩ (usz n) (usz stride)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rows.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [rows_sa, vout, vs, vrows]; exact h) (by placed)
        exact ⟨_, m', fun _ => .rows_sa s⟩
      · obtain ⟨m', s⟩ := ran_of (.inl rfl) (x14 ⟨slot 1, out.val.length⟩ ⟨slot 2, s.val.length⟩ (usz first) ⟨slot 3, rows.val.length⟩ (usz n) (usz stride)) [of8 (by8 out.val), of8 (by8 s.val), of8 (by8 rows.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [rows_sa, vout, vs, vrows]; exact h) (by placed)
        exact ⟨_, m', fun _ => .rows_sa s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨out', fun _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, s.val.length⟩, ⟨slot 3, rows.val.length⟩, _, m', hs [], vout _, vs _, vrows _, eout⟩⟩
  · intro layout table s rk n by_column hc h
    simp [Chosen.layout, Outside.form] at hc
  · intro layout out table rk n first states g hc h
    simp [Chosen.layout, Outside.form] at hc
  · intro layout out table rk n first states g hc h
    simp [Chosen.layout, Outside.form] at hc
  · intro layout out rows stride table n g hc h
    simp [Chosen.layout, Outside.form] at hc
  · intro layout out rows stride table first n count g hc h
    simp [Chosen.layout, Outside.form] at hc
  · intro form out stride states blocks hc h
    simp [Chosen.squeeze, Outside.form] at hc
  · intro kc a hc h
    refine pick_elim (sha3.kernel_permute kc a) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, s, e, p⟩
    have la : 8 * a.val.length < 2 ^ 19 := by sizes h
    have va (mc) : u64.view ⟨slot 1, 25⟩ (mem mc [of64 (by64 a.val)]) = by64 a.val :=
      view64 _ 1 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨m', s⟩ := ran_of (.inl rfl) (x22 (slot 1) (slot 6)) [of64 (by64 a.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [kernel_permute, va]; exact h) (by placed)
    obtain ⟨a', ea⟩ := array64 25#usize (len_words ⟨slot 1, 25⟩ m')
    exact ⟨a', fun _ => ⟨slot 1, _, m', .permute_scalar s, va _, ea⟩⟩
  · intro kc a hc h
    refine pick_elim (sha3.kernel_permute_pair kc a) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, s, e, p⟩
    have la : 8 * a.val.length < 2 ^ 19 := by sizes h
    have va (mc) : u64.view ⟨slot 1, 50⟩ (mem mc [of64 (by64 a.val)]) = by64 a.val :=
      view64 _ 1 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨m', s⟩ := ran_of (.inl rfl) (x23 (slot 1) (slot 6) (slot 8)) [of64 (by64 a.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [kernel_permute_pair, va]; exact h) (by placed)
    obtain ⟨a', ea⟩ := array64 50#usize (len_words ⟨slot 1, 50⟩ m')
    exact ⟨a', fun _ => ⟨slot 1, _, m', .permute_pair s, va _, ea⟩⟩

theorem arm_calls (h : Arm.Claims) (l s permutation address read drawn) :
    @Calls _ (real Arm.Step (.Arm l s) permutation address read drawn) Arm.Step := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  let _ := real Arm.Step (.Arm l s) permutation address read drawn
  constructor
  · intro x table h
    refine pick_elim (frodo.kernel.sample x table) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, s, e, p⟩
    have lx : x.val.length < 2 ^ 19 := by sizes h
    have ltable : table.val.length < 2 ^ 19 := by sizes h
    have vx (mc) : u8.view ⟨slot 1, x.val.length⟩ (mem mc [of8 (by8 x.val), of8 (by8 table.val)]) = by8 x.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vtable (mc) : u8.view ⟨slot 2, 24⟩ (mem mc [of8 (by8 x.val), of8 (by8 table.val)]) = by8 table.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨m', s⟩ := ran_of (.inr rfl) (a0 ⟨slot 1, x.val.length⟩ (slot 2)) [of8 (by8 x.val), of8 (by8 table.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [Verus.sample, vx, vtable]; exact h) (by placed)
    obtain ⟨x', ex⟩ := slice8 x (l := u8.view ⟨slot 1, x.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨x', fun _ => ⟨⟨slot 1, x.val.length⟩, slot 2, _, m', .sample s, vx _, vtable _, ex⟩⟩
  · intro form out st rk stream scratch n blocks rate hc h
    simp [Chosen.aes, Outside.form] at hc
  · intro form out s rk stream scratch n blocks rate hc h
    simp [Chosen.aes, Outside.form] at hc
  · intro runs states input out blocks rate_in rate_out hc h
    simp [Chosen.sponge2, Outside.form] at hc
  · intro form out seed first blocks stride hc h
    simp [Chosen.shake, Outside.form] at hc
  · intro form out st rows n stride count hc h
    simp [Chosen.rows, Outside.form] at hc
  · intro form out s first rows n stride hc h
    simp [Chosen.rows, Outside.form] at hc
  · intro layout table s rk n by_column hc h
    refine pick_elim (frodo.kernel.prepare layout table s rk n by_column) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, _, s, e, p⟩
    have ltable : table.val.length < 2 ^ 19 := by sizes h
    have ls : s.val.length < 2 ^ 19 := by sizes h
    have lrk : rk.val.length < 2 ^ 19 := by sizes h
    have vtable (mc) : u8.view ⟨slot 1, table.val.length⟩ (mem mc [of8 (by8 table.val), of8 (by8 s.val), of8 (by8 rk.val)]) = by8 table.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vs (mc) : u8.view ⟨slot 2, s.val.length⟩ (mem mc [of8 (by8 table.val), of8 (by8 s.val), of8 (by8 rk.val)]) = by8 s.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vrk (mc) : u8.view ⟨slot 3, 176⟩ (mem mc [of8 (by8 table.val), of8 (by8 s.val), of8 (by8 rk.val)]) = by8 rk.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, Arm.Step (prepare (vLayout layout) ⟨slot 1, table.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) (usz n) by_column) (mem mc [of8 (by8 table.val), of8 (by8 s.val), of8 (by8 rk.val)]) m' := by
      cases layout
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a2 ⟨slot 1, table.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) (usz n) by_column) [of8 (by8 table.val), of8 (by8 s.val), of8 (by8 rk.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [prepare, vtable, vs, vrk]; exact h) (by placed)
        exact ⟨_, m', fun _ => .prepare s⟩
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a1 ⟨slot 1, table.val.length⟩ ⟨slot 2, s.val.length⟩ (slot 3) (usz n) by_column) [of8 (by8 table.val), of8 (by8 s.val), of8 (by8 rk.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [prepare, vtable, vs, vrk]; exact h) (by placed)
        exact ⟨_, m', fun _ => .prepare s⟩
    obtain ⟨table', etable⟩ := slice8 table (l := u8.view ⟨slot 1, table.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨table', fun _ => ⟨⟨slot 1, table.val.length⟩, ⟨slot 2, s.val.length⟩, slot 3, _, m', hs [], vtable _, vs _, vrk _, etable⟩⟩
  · intro layout out table rk n first states g hc h
    refine pick_elim (frodo.kernel.sa_tile layout out table rk n first states) rfl ?_ fun ⟨_, _, _⟩ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, _, s, p⟩ := p g h
      exact ⟨_, _, _, _, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have ltable : table.val.length < 2 ^ 19 := by sizes h
    have lrk : rk.val.length < 2 ^ 19 := by sizes h
    have lstates : 8 * states.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vtable (mc) : u8.view ⟨slot 2, table.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by8 table.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vrk (mc) : u8.view ⟨slot 3, 176⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by8 rk.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    have vstates (mc) : u64.view ⟨slot 4, states.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by64 states.val :=
      view64 _ 4 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, Arm.Step (sa_tile (vLayout layout) ⟨slot 1, out.val.length⟩ ⟨slot 2, table.val.length⟩ (slot 3) (usz n) (usz first) ⟨slot 4, states.val.length⟩ g) (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) m' := by
      cases layout
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a4 ⟨slot 1, out.val.length⟩ ⟨slot 2, table.val.length⟩ (slot 3) (usz n) (usz first) ⟨slot 4, states.val.length⟩ g (slot 6)) [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [sa_tile, vout, vtable, vrk, vstates]; exact h) (by placed)
        exact ⟨_, m', fun _ => .sa_tile s⟩
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a3 ⟨slot 1, out.val.length⟩ ⟨slot 2, table.val.length⟩ (slot 3) (usz n) (usz first) ⟨slot 4, states.val.length⟩ g (slot 6)) [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [sa_tile, vout, vtable, vrk, vstates]; exact h) (by placed)
        exact ⟨_, m', fun _ => .sa_tile s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    obtain ⟨table', etable⟩ := slice8 table (l := u8.view ⟨slot 2, table.val.length⟩ m') (by simp [len_words, len_bytes])
    obtain ⟨states', estates⟩ := slice64 states (l := u64.view ⟨slot 4, states.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨(out', table', states'), fun _ _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, table.val.length⟩, slot 3, ⟨slot 4, states.val.length⟩, _, m', hs _, vout _, vtable _, vrk _, vstates _, eout, etable, estates⟩⟩
  · intro layout out table rk n first states g hc h
    have := tile_le (vLayout layout)
    refine pick_elim (frodo.kernel.as_tile layout out table rk n first states) rfl ?_ fun ⟨_, _⟩ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, _, s, p⟩ := p g h
      exact ⟨_, _, _, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have ltable : table.val.length < 2 ^ 19 := by sizes h
    have lrk : rk.val.length < 2 ^ 19 := by sizes h
    have lstates : 8 * states.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vtable (mc) : u8.view ⟨slot 2, table.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by8 table.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vrk (mc) : u8.view ⟨slot 3, 176⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by8 rk.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    have vstates (mc) : u64.view ⟨slot 4, states.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) = by64 states.val :=
      view64 _ 4 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, Arm.Step (as_tile (vLayout layout) ⟨slot 1, out.val.length⟩ ⟨slot 2, table.val.length⟩ (slot 3) (usz n) (usz first) ⟨slot 4, states.val.length⟩ g) (mem mc [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)]) m' := by
      cases layout
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a6 ⟨slot 1, out.val.length⟩ ⟨slot 2, table.val.length⟩ (slot 3) (usz n) (usz first) ⟨slot 4, states.val.length⟩ g (slot 6)) [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [as_tile, vout, vtable, vrk, vstates]; exact h) (by placed)
        exact ⟨_, m', fun _ => .as_tile s⟩
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a5 ⟨slot 1, out.val.length⟩ ⟨slot 2, table.val.length⟩ (slot 3) (usz n) (usz first) ⟨slot 4, states.val.length⟩ g (slot 6)) [of8 (by8 out.val), of8 (by8 table.val), of8 (by8 rk.val), of64 (by64 states.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [as_tile, vout, vtable, vrk, vstates]; exact h) (by placed)
        exact ⟨_, m', fun _ => .as_tile s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    obtain ⟨states', estates⟩ := slice64 states (l := u64.view ⟨slot 4, states.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨(out', states'), fun _ _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, table.val.length⟩, slot 3, ⟨slot 4, states.val.length⟩, _, m', hs _, vout _, vtable _, vrk _, vstates _, eout, estates⟩⟩
  · intro layout out rows stride table n g hc h
    refine pick_elim (frodo.kernel.table_rows_as layout out rows stride table n) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, s, p⟩ := p g h
      exact ⟨_, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have lrows : rows.val.length < 2 ^ 19 := by sizes h
    have ltable : table.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vrows (mc) : u8.view ⟨slot 2, rows.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) = by8 rows.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vtable (mc) : u8.view ⟨slot 3, table.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) = by8 table.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, Arm.Step (table_rows_as (vLayout layout) ⟨slot 1, out.val.length⟩ ⟨slot 2, rows.val.length⟩ (usz stride) ⟨slot 3, table.val.length⟩ (usz n) g) (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) m' := by
      cases layout
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a8 ⟨slot 1, out.val.length⟩ ⟨slot 2, rows.val.length⟩ (usz stride) ⟨slot 3, table.val.length⟩ (usz n) g) [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [table_rows_as, vout, vrows, vtable]; exact h) (by placed)
        exact ⟨_, m', fun _ => .table_rows_as s⟩
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a7 ⟨slot 1, out.val.length⟩ ⟨slot 2, rows.val.length⟩ (usz stride) ⟨slot 3, table.val.length⟩ (usz n) g) [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [table_rows_as, vout, vrows, vtable]; exact h) (by placed)
        exact ⟨_, m', fun _ => .table_rows_as s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨out', fun _ _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, rows.val.length⟩, ⟨slot 3, table.val.length⟩, _, m', hs _, vout _, vrows _, vtable _, eout⟩⟩
  · intro layout out rows stride table first n count g hc h
    refine pick_elim (frodo.kernel.table_rows_sa layout out rows stride table first n count) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, _, s, p⟩ := p g h
      exact ⟨_, _, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have lrows : rows.val.length < 2 ^ 19 := by sizes h
    have ltable : table.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vrows (mc) : u8.view ⟨slot 2, rows.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) = by8 rows.val :=
      view8 _ 2 _ (by simp) (by omega) (by omega) rfl
    have vtable (mc) : u8.view ⟨slot 3, table.val.length⟩ (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) = by8 table.val :=
      view8 _ 3 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, Arm.Step (table_rows_sa (vLayout layout) ⟨slot 1, out.val.length⟩ ⟨slot 2, rows.val.length⟩ (usz stride) ⟨slot 3, table.val.length⟩ (usz first) (usz n) (usz count) g) (mem mc [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)]) m' := by
      cases layout
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a10 ⟨slot 1, out.val.length⟩ ⟨slot 2, rows.val.length⟩ (usz stride) ⟨slot 3, table.val.length⟩ (usz first) (usz n) (usz count) g) [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [table_rows_sa, vout, vrows, vtable]; exact h) (by placed)
        exact ⟨_, m', fun _ => .table_rows_sa s⟩
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a9 ⟨slot 1, out.val.length⟩ ⟨slot 2, rows.val.length⟩ (usz stride) ⟨slot 3, table.val.length⟩ (usz first) (usz n) (usz count) g) [of8 (by8 out.val), of8 (by8 rows.val), of8 (by8 table.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [table_rows_sa, vout, vrows, vtable]; exact h) (by placed)
        exact ⟨_, m', fun _ => .table_rows_sa s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨out', fun _ _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, rows.val.length⟩, ⟨slot 3, table.val.length⟩, _, m', hs _, vout _, vrows _, vtable _, eout⟩⟩
  · intro form out stride states blocks hc h
    have := squeeze_le (vSqueeze form)
    refine pick_elim (frodo.kernel.squeeze_rows form out stride states blocks) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, _, s, e, p⟩
    have lout : out.val.length < 2 ^ 19 := by sizes h
    have lstates : 8 * states.val.length < 2 ^ 19 := by sizes h
    have vout (mc) : u8.view ⟨slot 1, out.val.length⟩ (mem mc [of8 (by8 out.val), of64 (by64 states.val)]) = by8 out.val :=
      view8 _ 1 _ (by simp) (by omega) (by omega) rfl
    have vstates (mc) : u64.view ⟨slot 2, states.val.length⟩ (mem mc [of8 (by8 out.val), of64 (by64 states.val)]) = by64 states.val :=
      view64 _ 2 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨mc, m', hs⟩ : ∃ mc m', ∀ g : Seq u8, Arm.Step (squeeze_rows (vSqueeze form) ⟨slot 1, out.val.length⟩ (usz stride) ⟨slot 2, states.val.length⟩ (usz blocks)) (mem mc [of8 (by8 out.val), of64 (by64 states.val)]) m' := by
      cases form
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a11 ⟨slot 1, out.val.length⟩ (usz stride) ⟨slot 2, states.val.length⟩ (usz blocks) (slot 6)) [of8 (by8 out.val), of64 (by64 states.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [squeeze_rows, vout, vstates]; exact h) (by placed)
        exact ⟨_, m', fun _ => .squeeze_rows s⟩
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a12 ⟨slot 1, out.val.length⟩ (usz stride) ⟨slot 2, states.val.length⟩ (usz blocks) (slot 6)) [of8 (by8 out.val), of64 (by64 states.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [squeeze_rows, vout, vstates]; exact h) (by placed)
        exact ⟨_, m', fun _ => .squeeze_rows s⟩
      · obtain ⟨m', s⟩ := ran_of (.inr rfl) (a13 ⟨slot 1, out.val.length⟩ (usz stride) ⟨slot 2, states.val.length⟩ (usz blocks) (slot 6)) [of8 (by8 out.val), of64 (by64 states.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [squeeze_rows, vout, vstates]; exact h) (by placed)
        exact ⟨_, m', fun _ => .squeeze_rows s⟩
    obtain ⟨out', eout⟩ := slice8 out (l := u8.view ⟨slot 1, out.val.length⟩ m') (by simp [len_words, len_bytes])
    exact ⟨out', fun _ => ⟨⟨slot 1, out.val.length⟩, ⟨slot 2, states.val.length⟩, _, m', hs [], vout _, vstates _, eout⟩⟩
  · intro kc a hc h
    refine pick_elim (sha3.kernel_permute kc a) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, s, e, p⟩
    have la : 8 * a.val.length < 2 ^ 19 := by sizes h
    have va (mc) : u64.view ⟨slot 1, 25⟩ (mem mc [of64 (by64 a.val)]) = by64 a.val :=
      view64 _ 1 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨m', s⟩ := ran_of (.inr rfl) (a14 (slot 1) (slot 6)) [of64 (by64 a.val)] [] (by simp [X86.convention, Arm.convention]) (by decide +kernel) (by simp only [kernel_permute, va]; exact h) (by placed)
    obtain ⟨a', ea⟩ := array64 25#usize (len_words ⟨slot 1, 25⟩ m')
    exact ⟨a', fun _ => ⟨slot 1, _, m', .permute ⟨_, .inl s⟩, va _, ea⟩⟩
  · intro kc a hc h
    refine pick_elim (sha3.kernel_permute_pair kc a) rfl ?_ fun _ e p => ?_
    swap
    · obtain ⟨_, _, _, s, p⟩ := p h
      exact ⟨_, _, _, _, s, e, p⟩
    have la : 8 * a.val.length < 2 ^ 19 := by sizes h
    have va (mc) : u64.view ⟨slot 1, 50⟩ (mem mc [of64 (by64 a.val)]) = by64 a.val :=
      view64 _ 1 _ (by simp) (by omega) (by omega) rfl
    obtain ⟨m₁, s⟩ := ran_of (.inr rfl) (a14 (slot 1) (slot 6)) [of64 (by64 a.val)] [(slot 1 + 200, 200)] (by simp [X86.convention, Arm.convention])
      (by decide +kernel) (len_words ..) (by placed)
    obtain ⟨m', s'⟩ := ran_of (.inr rfl) (a14 (slot 1 + 200) (slot 6)) [of64 (u64.view ⟨slot 1, 50⟩ m₁)] [(slot 1, 200)]
      (by simp [Arm.convention]) (by decide +kernel) (len_words ..) (by placed)
    have e := view64 [of64 (u64.view ⟨slot 1, 50⟩ m₁)] 1 (k := 50) (mc := Arm.entry Arm.sha3_keccak_f1600_x1_scalar_mc) _ (len_words ..)
      (by omega) (by omega) rfl
    obtain ⟨a', ea⟩ := array64 50#usize (len_words ⟨slot 1, 50⟩ m')
    exact ⟨a', fun _ => ⟨slot 1, _, m', .permute_pair ⟨_, .inl s⟩ e ⟨_, .inl s'⟩, va _, ea⟩⟩

end FrodoAsm.Verus.Kem.Witness
