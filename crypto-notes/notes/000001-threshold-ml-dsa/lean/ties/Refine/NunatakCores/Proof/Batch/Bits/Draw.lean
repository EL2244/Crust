import Refine.NunatakCores.Proof.Batch.Bits.Words
import Refine.Mldsa.Proof.Wipe
/-! # The draw of a piece of a mask -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.Mldsa (Gives)

theorem byte_low (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem wipe_u8 {N : Usize} (a : Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
  rw [hb]; exact (spec_ok _).2 trivial
@[step] theorem stream_spec (sh : key.Share) (rid : Array U8 64#usize) (k side : Usize) :
    batch.stream sh rid k side ⦃ r => Gives r (pieceTape sh (bytes rid.val) k.val side.val) 0 ⦄ := by
  unfold batch.stream pieceTape
  simp only [lift, bind_tc_ok]
  rw [← byte_low k, ← byte_low side, ← byte_low sh.me]
  split <;> refine spec_mono (prf_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ?_ <;> simpa [joined, Rust.parts] using hr

theorem under_succ (t : Tape) (odd n : ℕ) : under t odd (n + 1) =
    under t odd n ++ if (t n).val % 2 ^ Nat.clog 2 odd < odd then [(t n).val % 2 ^ Nat.clog 2 odd] else [] := by
  rw [under, List.range_succ, List.map_append, List.filter_append, ← under]
  split <;> simp [*]
theorem under_prefix (t : Tape) (odd : ℕ) {m n : ℕ} (h : m ≤ n) : under t odd m <+: under t odd n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => rw [under_succ]; exact ih.trans (List.prefix_append ..)
theorem under_take (t : Tape) (odd : ℕ) {m n c : ℕ} (h : m ≤ n) (hc : c ≤ (under t odd m).length) :
    (under t odd n).take c = (under t odd m).take c := by
  obtain ⟨r, e⟩ := under_prefix t odd h
  rw [← e, List.take_append_of_le_length hc]
theorem smalls_at {t : Tape} {odd count : ℕ} {v : List ℕ} (hv : smalls t odd count = some v) :
    ∃ N, count ≤ (under t odd N).length ∧ ∀ n, count ≤ (under t odd n).length → v = (under t odd n).take count := by
  unfold smalls at hv
  split at hv
  · rename_i h
    refine ⟨_, Nat.find_spec h, fun n hn => ?_⟩
    rw [← Option.some.inj hv, under_take t odd (Nat.find_min' h hn) (Nat.find_spec h)]
  · cases hv
theorem smalls_lt {t : Tape} {odd count : ℕ} {v : List ℕ} (hv : smalls t odd count = some v) : v.length = count ∧ ∀ a ∈ v, a < odd := by
  obtain ⟨N, h1, h2⟩ := smalls_at hv
  rw [h2 N h1]
  exact ⟨by simp [h1], fun a ha => by simpa using (List.mem_filter.1 (List.mem_of_mem_take ha)).2⟩

/-- The number that the code enters, for the range r. -/
def coded (odd r v : ℕ) : ℕ :=
  let last := (2 ^ 32 - ((r / 2 - 1 + (2 ^ 32 - v)) % 2 ^ 32) >>> 31) % 2 ^ 32
  (v + (2 ^ 32 - (last &&& (odd - r / 2)))) % 2 ^ 32 ||| (last &&& r / 2)
theorem coded_eq : ∀ odd ∈ [9, 27, 45, 63], ∀ v < odd, coded odd (2 ^ Nat.clog 2 odd) v = entered odd v := by decide +kernel
theorem range_facts : ∀ odd ∈ [9, 27, 45, 63], (if odd ≤ 1 then 1 else 2 ^ ((odd - 1).log2 + 1)) = 2 ^ Nat.clog 2 odd ∧
    2 ≤ 2 ^ Nat.clog 2 odd ∧ 2 ^ Nat.clog 2 odd ≤ 64 ∧ 2 ^ Nat.clog 2 odd / 2 ≤ odd := by decide +kernel

/-- sum and bits hold the values of the first n bytes, up to count of them. -/
def Drawn (t : Tape) (odd count : ℕ) (S B : List ℕ) (n : ℕ) (sum bits : alloc.vec.Vec U32) : Prop :=
  nats sum.val = S ++ (under t odd n).take count ∧ nats bits.val = B ++ ((under t odd n).take count).map (entered odd)

theorem draw_block (W : Words64) (t : Tape) (odd range : U32) (e : Usize) (count n : ℕ) (S B : List ℕ) (sum bits : alloc.vec.Vec U32)
    (block : Array U8 136#usize) (ho : odd.val ∈ [9, 27, 45, 63]) (hr : range.val = 2 ^ Nat.clog 2 odd.val) (he : e.val = S.length + count)
    (hc : count ≤ 1536) (hB : B.length < 2 ^ 32) (hb : bytes block.val = Mldsa.read t n 136) (h : Drawn t odd.val count S B n sum bits) :
    batch.draw_loop0_loop0 ⟨0#usize, 136#usize⟩ odd sum bits block range e ⦃ a b => Drawn t odd.val count S B (n + 136) a b ⦄ := by
  have M := umax W
  obtain ⟨-, r1, r2, r3⟩ := range_facts _ ho
  unfold batch.draw_loop0_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec U32 × alloc.vec.Vec U32) => Drawn t odd.val count S B (n + i) x.1 x.2) _ _ _ _ (by simp) h ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi en ⟨h1, h2⟩
    have hi : i.val < 136 := hi
    dsimp only at h1 h2
    have l1 := congrArg List.length h1
    have l2 := congrArg List.length h2
    simp only [nats_length, List.length_append, List.length_map, List.length_take] at l1 l2
    have le := e.hBounds
    simp only [batch.draw_loop0_loop0.body, en, bind_tc_ok, lift]
    refine spec_bind (Mldsa.read_spec block i hi) fun x hx => ?_
    have ex : x.val = (t (n + i.val)).val := by
      have := congrArg (fun l => (l.getD i.val 0).val) hb
      rw [bytes_getD (by simpa using hi)] at this
      rw [hx, getElem!_pos block.val _ (by simpa using hi), this]
      simp only [Mldsa.read, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, _root_.dite_true, Option.getD_some]
    step as ⟨m, hm⟩
    generalize hv : (UScalar.cast .U32 x &&& m) = v
    have ev : v.val = (t (n + i.val)).val % 2 ^ Nat.clog 2 odd.val := by
      have := x.hBounds
      rw [← hv, UScalar.val_and, hm, hr, Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq, ← ex, Nat.mod_eq_of_lt (a := x.val) (by scalar_tac)]
    have next := under_succ t odd.val (n + i.val)
    rw [← ev] at next
    simp only [ct.open, bind_tc_ok]
    split
    · rename_i c
      have c : v.val < odd.val := by simpa using c
      rw [if_pos c] at next
      split
      · rename_i d
        have d : (under t odd.val (n + i.val)).length < count := by
          have : a.val.length < e.val := by simpa using d
          omega
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨i8, e8⟩
        step as ⟨last, el⟩
        step as ⟨a', ea⟩
        step as ⟨i9, e9⟩
        step as ⟨i10, e10⟩
        step as ⟨i13, e13⟩
        step as ⟨b', eb⟩
        have val : ((core.num.U32.wrapping_sub v (last &&& i10)) ||| (last &&& i13)).val = entered odd.val v.val := by
          rw [← coded_eq _ ho _ c, coded, ← hr]
          simp only [UScalar.val_or, UScalar.val_and, core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, el, e8, e6, e5, e10, e9, e13,
            Mldsa.size32, Nat.reducePow]
        have tk : (under t odd.val (n + (i.val + 1))).take count = (under t odd.val (n + i.val)).take count ++ [v.val] := by
          rw [← Nat.add_assoc, next, List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)]
        refine ⟨_, rfl, ?_, ?_⟩
        · dsimp only; rw [ea, nats_append, h1, tk]; simp [nats]
        · dsimp only; rw [eb, nats_append, h2, tk]; simp [nats, val]
      · rename_i d
        have d : count ≤ (under t odd.val (n + i.val)).length := by
          have : ¬ a.val.length < e.val := by simpa using d
          omega
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [Drawn, under_take t odd.val (show n + i.val ≤ n + (i.val + 1) by omega) d]
        exact ⟨h1, h2⟩
    · rename_i c
      have c : ¬ v.val < odd.val := by simpa using c
      rw [if_neg c, List.append_nil] at next
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Drawn, ← Nat.add_assoc, next]
      exact ⟨h1, h2⟩
  · rintro it it' ⟨a, b⟩ en h
    simp only [batch.draw_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem draw_spec (W : Words64) (s : mldsa.keccak.Stream) (t : Tape) (odd : U32) (count : Usize) (sum bits : alloc.vec.Vec U32) {v : List ℕ}
    (hs : Gives s t 0) (ho : odd.val ∈ [9, 27, 45, 63]) (hc : count.val ≤ 1536) (h1 : sum.val.length < 2 ^ 32) (h2 : bits.val.length < 2 ^ 32)
    (hv : smalls t odd.val count.val = some v) :
    batch.draw s odd count sum bits ⦃ a b => nats a.val = nats sum.val ++ v ∧ nats b.val = nats bits.val ++ v.map (entered odd.val) ⦄ := by
  have M := umax W
  obtain ⟨r0, r1, r2, r3⟩ := range_facts _ ho
  obtain ⟨N, hN, all⟩ := smalls_at hv
  have eo : (UScalar.cast .Usize odd).val = odd.val := by simp
  unfold batch.draw
  simp only [lift, bind_tc_ok]
  refine spec_bind (core.num.Usize.next_power_of_two_spec _ (by rw [eo, r0]; omega)) fun i hi => ?_
  rw [eo, r0] at hi
  have er : (UScalar.cast .U32 i).val = 2 ^ Nat.clog 2 odd.val := by
    rw [UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (r2.trans_lt (by decide))
  step as ⟨e, he⟩
  have he : e.val = (nats sum.val).length + count.val := by simpa using he
  unfold batch.draw_loop0
  refine spec_bind (ghost_loop _ (fun m (x : mldsa.keccak.Stream × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Array U8 136#usize) =>
    ∃ n, m = N - n ∧ Gives x.1 t n ∧ Drawn t odd.val count.val (nats sum.val) (nats bits.val) n x.2.1 x.2.2.1)
    (fun y => nats y.1.val = nats sum.val ++ v ∧ nats y.2.1.val = nats bits.val ++ v.map (entered odd.val)) ?_ N _
    ⟨0, rfl, hs, by simp [Drawn, under]⟩) ?_
  · rintro m ⟨st, a, b, block⟩ ⟨n, rfl, hg, hd⟩
    dsimp only at hg hd
    have l1 := congrArg List.length hd.1
    simp only [nats_length, List.length_append, List.length_take] at l1 he
    simp only [batch.draw_loop0.body]
    split
    · rename_i c
      have c : (under t odd.val n).length < count.val := by
        have : a.val.length < e.val := by simpa using c
        omega
      have lt : n < N := by
        by_contra z
        have := (under_prefix t odd.val (Nat.le_of_not_lt z)).length_le
        omega
      simp only [Array.to_slice_mut, lift, bind_tc_ok]
      refine spec_bind (squeeze_array st block hg) ?_
      rintro ⟨st', y⟩ ⟨e1, e2⟩
      refine spec_bind (draw_block W t odd _ e count.val n _ _ a b _ ho er (by simpa using he) hc (by simpa using h2) e1 hd) ?_
      rintro ⟨a', b'⟩ hd'
      exact (spec_ok _).2 (.inl ⟨_, N - (n + 136), rfl, by omega, n + 136, rfl, e2, hd'⟩)
    · rename_i c
      have c : count.val ≤ (under t odd.val n).length := by
        have : ¬ a.val.length < e.val := by simpa using c
        omega
      exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [all n c]; exact hd⟩)
  · rintro ⟨a, b, block⟩ h
    exact spec_bind (wipe_u8 block) fun _ _ => (spec_ok _).2 h

end Refine.NunatakCores.Prep
