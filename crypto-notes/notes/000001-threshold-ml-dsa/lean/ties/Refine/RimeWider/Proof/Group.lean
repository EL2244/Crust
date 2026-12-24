import Refine.RimeWider.Proof.Group.Parts
import Refine.RimeWider.Proof.Group.Padded
import Refine.RimeWider.Proof.Group.Steer
/-! # Reading a record, and the digest of a message -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (unpackAt_take unpackAt_drop slice_ne steer_table_spec pad_fits)

namespace Ports
/-- The tests of a record under the row ρ. -/
def Readable (φ : Fns) (ρ : Row) (b : Bytes) : Prop := part b 5 64 = ρ.digest φ ∧ b.length = (⟨ρ, b⟩ : Group).tail + 128 + 64 * ρ.N ∧
  φ.whole ((⟨ρ, b⟩ : Group).pk.take 32)
theorem read_named {φ : Fns} {b : Bytes} {ρ : Row} (h : Row.named (b.take 5) = some ρ) :
    Group.read φ b = if Readable φ ρ b then .ok ⟨ρ, b⟩ else .error .malformed := by
  by_cases c : Readable φ ρ b
  · rw [if_pos c]
    simp only [Group.read, h, must, need, Bind.bind, Except.bind]
    rw [if_pos (show _ ∧ _ from c)]; rfl
  · rw [if_neg c]
    simp only [Group.read, h, must, need, Bind.bind, Except.bind]
    rw [if_neg (show ¬ (_ ∧ _) from c)]
end Ports
open Ports
theorem read_ok {φ : Fns} {b : Bytes} {g : Group} (h : Group.read φ b = .ok g) : g.bytes = b ∧ g.ρ ∈ rows ∧ b.take 5 = g.ρ.title ∧
    part b 5 64 = g.ρ.digest φ ∧ b.length = g.tail + 128 + 64 * g.ρ.N ∧ φ.whole (g.pk.take 32) := by
  cases e : Row.named (b.take 5) with
  | none => simp [Group.read, e, must, Bind.bind, Except.bind] at h
  | some ρ =>
    rw [read_named e] at h
    split_ifs at h with c
    cases h
    exact ⟨rfl, (named_some e).1, (named_some e).2.symm, c⟩
theorem on_eq (φ : Fns) (ρ : Row) (b : Bytes) :
    Group.on φ ρ b = if b.take 5 = ρ.title ∧ Readable φ ρ b then .ok ⟨ρ, b⟩ else .error .malformed := by
  unfold Group.on need
  dsimp only
  split_ifs with c d d <;> first | rfl | exact absurd c d | exact absurd d c
theorem on_ok {φ : Fns} {ρ : Row} {b : Bytes} {g : Group} (h : Group.on φ ρ b = .ok g) : g = ⟨ρ, b⟩ ∧ b.take 5 = ρ.title ∧
    part b 5 64 = ρ.digest φ ∧ b.length = g.tail + 128 + 64 * ρ.N ∧ φ.whole (g.pk.take 32) := by
  rw [on_eq] at h
  split_ifs at h with c
  cases h
  exact ⟨rfl, c⟩
theorem read_is_on {φ : Fns} {b : Bytes} {ρ : Row} (h : Row.named (b.take 5) = some ρ) : Group.read φ b = Group.on φ ρ b := by
  rw [read_named h, on_eq]; simp only [(named_some h).2, true_and]
theorem read_on {φ : Fns} {b : Bytes} {g : Group} (h : Group.read φ b = .ok g) : Group.on φ g.ρ b = .ok g := by
  have ⟨e, _, c⟩ := read_ok h
  rw [on_eq, if_pos (by subst e; exact c), ← e]
namespace Ports
theorem slice_full (s : Slice U8) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) s () = ok s := rfl
theorem array_full {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem bytes_part (l : List U8) (a n : ℕ) : bytes (part l a n) = part (bytes l) a n := by rw [part, part, bytes_take, bytes_drop]
theorem part_length {α : Type} {l : List α} {a n : ℕ} (h : a + n ≤ l.length) : (part l a n).length = n := by
  simp only [part, List.length_take, List.length_drop]; omega
theorem unpackAt_in (b : Bytes) (a n w i : ℕ) (h : w * (i + 1) ≤ 8 * n) : unpackAt (part b a n) 0 w i = unpackAt b a w i := by
  rw [part, unpackAt_take _ _ _ _ _ (by omega), unpackAt_drop, add_zero]
/-- One read of the reader: it gives the part, or the call ends with the refusal. -/
theorem take_then {β : Type} {r : pack.Reader} {b : Slice U8} {n : Usize} {a : ℕ} (ha : r.at.val = a) (hb : a ≤ b.val.length)
    (hr : r.refusal = .Malformed) {k : Slice U8 → pack.Reader → Result (Res β)} {P : Res β → Prop}
    (bad : b.val.length < a + n.val → P (.Err .Malformed))
    (good : ∀ s r', a + n.val ≤ b.val.length → s.val = part b.val a n.val → r'.at.val = a + n.val → r'.refusal = .Malformed →
      k s r' ⦃ P ⦄) :
    (do let (y, r') ← pack.Reader.take r b n
        let cf ← core.result.Result.Insts.CoreOpsTry.branch y
        match cf with
        | core.ops.control_flow.ControlFlow.Continue s => k s r'
        | core.ops.control_flow.ControlFlow.Break e =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) e) ⦃ P ⦄ := by
  refine spec_bind (reader_take_spec r b n (by omega)) ?_
  rintro ⟨y, r'⟩ ⟨e, k⟩
  split_ifs at k with c
  · obtain ⟨k1, s, rfl, k2⟩ := k
    refine spec_bind (show core.result.Result.Insts.CoreOpsTry.branch (.Ok s) ⦃ cf => cf = .Continue s ⦄ from (spec_ok _).2 rfl) ?_
    rintro _ rfl
    exact good s r' (by omega) (ha ▸ k2) (ha ▸ k1) (e.trans hr)
  · have k : y = .Err .Malformed := hr ▸ k
    subst k
    refine spec_bind (show core.result.Result.Insts.CoreOpsTry.branch (.Err .Malformed : Res (Slice U8))
      ⦃ cf => cf = .Break (.Err .Malformed) ⦄ from (spec_ok _).2 rfl) ?_
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (spec_ok _).2 (bad (by omega))
end Ports

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem read_row_spec {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (b : Slice U8) (h : IsRow x ρ) : group.Group.read_row b x
    ⦃ (Gives (IsGroup φ) · (Group.on φ ρ (bytes b.val))) ⦄ := by
  have big := usize_big
  have tm := tame h.listed
  have grid : ρ.grid = 10 ∨ ρ.grid = 0 := tm.grid.imp (·.1) (·.1)
  have eg : x.grid.val = ρ.grid := h.sizes.2.2.2.2.2
  have hN := tm.sizes.2.2.1
  rw [on_eq]
  have no (k : ¬ ((bytes b.val).take 5 = ρ.title ∧ Readable φ ρ (bytes b.val))) : Gives (IsGroup φ) (.Err .Malformed)
      (if (bytes b.val).take 5 = ρ.title ∧ Readable φ ρ (bytes b.val) then .ok ⟨ρ, bytes b.val⟩ else .error .malformed) := by
    rw [if_neg k]; rfl
  have short (k : b.val.length ≠ 4517 + 352 * ρ.grid + 128 + 64 * ρ.N) := no fun c => k (by simpa [Group.tail] using c.2.2.1)
  unfold group.Group.read_row
  rw [key_val, K_val, L_val]
  refine spec_bind (reader_new_spec _) fun r0 ⟨a0, f0⟩ => ?_
  refine take_then a0 (by omega) f0 (fun k => short (by simp at k; omega)) fun v0 r1 c1 e0 a1 f1 => ?_
  rw [slice_full, bind_tc_ok]
  refine spec_bind (name_spec h) fun nm hnm => ?_
  rw [array_full, bind_tc_ok, slice_ne, bind_tc_ok]
  have t0 : bytes v0.val = (bytes b.val).take 5 := by rw [e0, bytes_part]; rfl
  split
  · rename_i c
    refine (spec_ok _).2 (no fun k => ?_)
    have : v0.val = nm.to_slice.val := bytes_injective (by rw [t0, k.1, ← hnm]; simp)
    simp [this] at c
  rename_i c
  have n0 : (bytes b.val).take 5 = ρ.title := by
    have : v0.val = nm.to_slice.val := by simpa using c
    rw [← t0, this, ← hnm]; simp
  refine take_then a1 c1 f1 (fun k => short (by simp at k; omega)) fun v1 r2 c2 e1 a2 f2 => ?_
  rw [slice_full, bind_tc_ok]
  refine spec_bind (digest_spec h hX) fun dg hdg => ?_
  rw [array_full, bind_tc_ok, slice_ne, bind_tc_ok]
  have t1 : bytes v1.val = part (bytes b.val) 5 64 := by rw [e1, bytes_part]; rfl
  split
  · rename_i c
    refine (spec_ok _).2 (no fun k => ?_)
    have : v1.val = dg.to_slice.val := bytes_injective (by rw [t1, k.2.1, ← hdg]; simp)
    simp [this] at c
  rename_i c
  have n1 : part (bytes b.val) 5 64 = ρ.digest φ := by
    have : v1.val = dg.to_slice.val := by simpa using c
    rw [← t1, this, ← hdg]; simp
  have a2 : r2.at.val = 69 := a2
  refine take_then a2 c2 f2 (fun k => short (by simp at k; omega)) fun v2 r3 c3 e2 a3 f3 => ?_
  have a3 : r3.at.val = 2021 := a3
  have c3 : 2021 ≤ b.val.length := c3
  step as ⟨pk, hpk⟩
  step as ⟨i, hi⟩
  refine take_then a3 c3 f3 (fun k => short (by omega)) fun v3 r4 c4 e3 a4 f4 => ?_
  refine spec_bind (fraction_len_spec h) fun i1 hi1 => ?_
  refine take_then a4 c4 f4 (fun k => short (by omega)) fun v4 r5 c5 e4 a5 f5 => ?_
  refine spec_bind (fraction_spec x.grid v4 (eg ▸ grid) (by rw [e4, part_length c5]; omega)) fun phi ⟨p1, p2, p3⟩ => ?_
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine take_then a5 c5 f5 (fun k => short (by simp at k; omega)) fun v5 r6 c6 e5 a6 f6 => ?_
  have l5 : v5.val.length = 64 := by rw [e5, part_length c6]; rfl
  step as ⟨s5, hs5⟩
  refine take_then a6 c6 f6 (fun k => short (by simp at k; omega)) fun v6 r7 c7 e6 a7 f7 => ?_
  have l6 : v6.val.length = 64 := by rw [e6, part_length c7]; rfl
  step as ⟨s7, hs7⟩
  refine spec_bind (parties_spec h) fun n hn => ?_
  step as ⟨i2, hi2⟩
  refine take_then a7 c7 f7 (fun k => short (by simp at k; omega)) fun v7 r8 c8 e7 a8 f8 => ?_
  step as ⟨digests, hd⟩
  refine spec_bind (reader_done_spec r8 b) fun y hy => ?_
  simp only [show (64#usize).val = 64 from rfl] at *
  split_ifs at hy with c9
  swap
  · rw [hy, f8]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 (short (by omega))
  have len : b.val.length = 4517 + 352 * ρ.grid + 128 + 64 * ρ.N := by omega
  subst hy
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  let g : Group := ⟨ρ, bytes b.val⟩
  have epk : bytes pk.val = g.pk := by rw [hpk, e2, bytes_part]; rfl
  have lpk : pk.val.length = 1952 := by rw [hpk, e2, part_length c3]; rfl
  refine spec_bind (expand_spec hX _ (by rw [deref_val, lpk])) fun o ⟨o1, o2⟩ => ?_
  rw [deref_val, epk] at o1 o2
  cases o with
  | none => exact (spec_ok _).2 (no fun k => absurd (o1.2 k.2.2.2) (by simp))
  | some key =>
  obtain ⟨k1, k2, k3⟩ := o2 key rfl
  have ok' : Readable φ ρ (bytes b.val) := ⟨n1, by simpa [Group.tail] using len, o1.1 rfl⟩
  rw [if_pos ⟨n0, ok'⟩]
  dsimp only
  refine spec_bind (low_part_spec v3 (by rw [e3, part_length c4]; omega)) fun lw ⟨w1, w2⟩ => ?_
  have w3 : flat 6 lw.val = g.t0 := by
    rw [w2]; funext p
    have := p.isLt
    rw [e3, bytes_part, unpackAt_in _ _ _ _ _ (by omega)]; rfl
  refine spec_bind (steer_table_spec _ _ k3 (by simpa using w1) (by rw [deref_val, w3, low_t0])) fun T hT => ?_
  have hV := h.session.1
  have := tm.session.2.1
  step as ⟨i3, hi3⟩
  refine spec_bind (Refine.Gauss.new_spec _ _ _ _ (by rw [hi3, hV]; exact tm.fits.2.2)) fun nonce hnonce => ?_
  refine spec_bind (show accept.PAD_DRAW ⦃ v => v.val = 2 ^ 31 ⦄ by
    unfold accept.PAD_DRAW; step as ⟨a, ha, _⟩; rw [ha]; simp [U64.size, U64.numBits]) fun i4 hi4 => ?_
  refine spec_bind (Refine.Gauss.new_spec _ _ _ _ (by rw [hi4]; exact pad_fits)) fun pad hpad => ?_
  refine spec_bind (holders_spec hX hF h) fun hol hhol => spec_bind (trials_spec h) fun tr htr =>
    spec_bind (hX.group b) fun gid hgid => ?_
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨s10, hs10, _⟩
  refine spec_bind (hX.head s10) fun hd' hhd => (spec_ok _).2 ?_
  dsimp only at hnonce hpad
  rw [hi3, hV] at hnonce
  rw [hi4] at hpad
  have tl : g.tail = 2021 + i.val + i1.val := by simp only [Group.tail, g]; omega
  refine ⟨h, by rw [on_eq, if_pos ⟨n0, ok'⟩], hF, hgid, epk, k1, k2, k3, ⟨p1, p2, ?_⟩, ?_, ?_, ?_, ?_, hhol, ⟨w1, w3⟩, hT,
    hnonce, hpad, htr⟩
  · rw [p3, eg, e4, bytes_part]
    refine congrArg _ (funext fun p => ?_)
    have := p.isLt
    have : ρ.grid * (p.val + 1) ≤ ρ.grid * 1280 := Nat.mul_le_mul_left _ (by omega)
    simp only [unpackQ]
    rw [unpackAt_in _ _ _ _ _ (by omega), hi]
  · show bytes (Array.from_slice _ s5).val = _
    rw [hs5, Array.from_slice_val _ _ (by simpa using l5), e5, bytes_part, ← tl]; rfl
  · show bytes hd'.val = _
    rw [hhd, hs10, Group.head, List.slice, List.drop_zero, bytes_take, show i7.val - 0 = g.tail + 128 by simp at hi7; omega]; rfl
  · show bytes (Array.from_slice _ s7).val = _
    rw [hs7, Array.from_slice_val _ _ (by simpa using l6), e6, bytes_part, ← tl]; rfl
  · show bytes digests.val = _
    rw [hd, e7, bytes_part, ← tl, part, List.take_of_length_le (by rw [List.length_drop, bytes_length]; omega)]
theorem comes_from_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) (b : Slice U8) (o : Array U8 64#usize) :
    group.comes_from x b o ⦃ (Gives (fun _ _ => True) · (Group.comesFrom φ ρ (bytes b.val) (bytes o.val))) ⦄ := by
  have big := usize_big
  have tm := tame h.listed
  have grid : ρ.grid = 10 ∨ ρ.grid = 0 := tm.grid.imp (·.1) (·.1)
  have hN := tm.sizes.2.2.1
  have no (k : ¬ (b.val.length = 4517 + 352 * ρ.grid + 128 + 64 * ρ.N ∧ (bytes b.val).take 5 = ρ.title ∧
      part (bytes b.val) 5 64 = ρ.digest φ)) :
      Gives (fun (_ _ : Unit) => True) (.Err .Malformed) (Group.comesFrom φ ρ (bytes b.val) (bytes o.val)) := by
    unfold Group.comesFrom need
    dsimp only
    rw [if_neg (by simpa [Group.tail] using k)]; rfl
  unfold group.comes_from
  rw [key_val]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (fraction_len_spec h) fun i4 e4 => ?_
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i5 e5 => spec_bind (Usize.add_spec (by scalar_tac)) fun a ea => ?_
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i7 e7 => ?_
  replace ea : a.val = i5.val + 64 := ea
  replace e7 : i7.val = a.val + 64 := e7
  refine spec_bind (parties_spec h) fun i8 e8 => ?_
  step as ⟨i9, e9⟩
  refine spec_bind (Usize.add_spec (by omega)) fun i10 e10 => ?_
  split
  · exact (spec_ok _).2 (no fun k => by have := k.1; scalar_tac)
  have len : b.val.length = 4517 + 352 * ρ.grid + 128 + 64 * ρ.N := by scalar_tac
  refine spec_bind (Pₘ := fun s : Slice U8 => s.val = b.val.take 5) (spec_mono
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨5#usize⟩ b (by simp; omega)) fun s hs => by
      rw [hs.1, List.slice]; simp) fun s hs => ?_
  refine spec_bind (name_spec h) fun nm hnm => ?_
  rw [array_full, bind_tc_ok, slice_ne, bind_tc_ok]
  have q1 : s.val = nm.to_slice.val ↔ (bytes b.val).take 5 = ρ.title := by rw [← bytes_inj, hs, bytes_take, to_slice_val, hnm]
  split
  · rename_i c
    exact (spec_ok _).2 (no fun k => by simp [q1.2 k.2.1] at c)
  rename_i c1
  step as ⟨i11, e11⟩
  refine spec_bind (AllLive.Tie.slice_range b _ i11 (by simp; omega) (by omega)) fun s2 hs2 => ?_
  refine spec_bind (digest_spec h hX) fun dg hdg => ?_
  rw [array_full, bind_tc_ok, slice_ne, bind_tc_ok]
  have q2 : s2.val = dg.to_slice.val ↔ part (bytes b.val) 5 64 = ρ.digest φ := by
    rw [← bytes_inj, hs2, bytes_take, bytes_drop, to_slice_val, hdg, show i11.val - (5#usize).val = 64 by simp; omega]; rfl
  split
  · rename_i c
    exact (spec_ok _).2 (no fun k => by simp [q2.2 k.2.2] at c)
  rename_i c2
  step as ⟨i12, e12⟩
  refine spec_bind (AllLive.Tie.slice_range b a i12 (by omega) (by omega)) fun s4 hs4 => ?_
  rw [array_full, bind_tc_ok, slice_eq, bind_tc_ok]
  have q3 : s4.val = o.to_slice.val ↔ (⟨ρ, bytes b.val⟩ : Group).origin = bytes o.val := by
    rw [← bytes_inj, hs4, bytes_take, bytes_drop, to_slice_val, show i12.val - a.val = 64 by omega,
      show a.val = 4517 + 352 * ρ.grid + 64 by omega]; rfl
  have yes : Group.comesFrom φ ρ (bytes b.val) (bytes o.val) = need ((⟨ρ, bytes b.val⟩ : Group).origin = bytes o.val) .refused := by
    unfold Group.comesFrom
    dsimp only
    rw [need, if_pos ⟨by simpa [Group.tail] using len, q1.1 (by simpa using c1), q2.1 (by simpa using c2)⟩]; rfl
  rw [yes, need]
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [if_pos (q3.1 (of_decide_eq_true c))]; trivial
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [if_neg fun k => c (decide_eq_true (q3.2 k))]; rfl
theorem read_spec (b : Slice U8) (hF : Served φ (bytes b.val)) :
    group.Group.read b ⦃ (Gives (IsGroup φ) · (Group.read φ (bytes b.val))) ⦄ := by
  unfold group.Group.read
  step as ⟨i, hi⟩
  step as ⟨s, hs, _⟩
  refine spec_bind (named_spec s) fun o ho => ?_
  have e : (bytes s.val).take 5 = (bytes b.val).take 5 := by
    rw [hs, List.slice, List.drop_zero, bytes_take, List.take_take, hi]
    simp [List.take_eq_take_iff, min_comm]
  rw [e] at ho
  cases ho' : Row.named ((bytes b.val).take 5) with
  | none =>
    rw [ho'] at ho; cases ho
    refine (spec_ok _).2 ?_
    simp only [Group.read, ho', must, Bind.bind, Except.bind]; rfl
  | some ρ =>
    rw [ho'] at ho
    cases ho with | some hr =>
    rw [read_is_on ho']
    exact read_row_spec hX (hF ρ ho') b hr
variable {x : group.Group} {g : Group} (hg : IsGroup φ x g)
include hg
theorem mu_spec (ctx msg : Slice U8) :
    group.Group.mu x ctx msg ⦃ (Gives (bytes ·.val = ·) · (g.mu φ (bytes ctx.val) (bytes msg.val))) ⦄ := by
  have big := usize_big
  unfold group.Group.mu Group.mu
  by_cases c : ctx.len > 255#usize
  · simp only [if_pos c]
    refine (spec_ok _).2 ?_
    rw [need, if_neg (by rw [bytes_length]; scalar_tac)]; rfl
  have hc : ctx.val.length < 256 := by scalar_tac
  simp only [if_neg c, lift, bind_tc_ok]
  rw [need, if_pos (by rwa [bytes_length])]
  step as ⟨h0, e0⟩
  have l0 : h0.val.length = 64 := by rw [e0]; simp
  step as ⟨h1, e1⟩
  have l1 : h1.val.length = 65 := by rw [e1]; simp [l0]
  step as ⟨h2, e2⟩
  have l2 : h2.val.length = 66 := by rw [e2]; simp [l1]
  step as ⟨h3, e3⟩
  refine spec_bind (hX.h _ _) fun a ha => (spec_ok _).2 ?_
  have n : byte (UScalar.cast .U8 ctx.len) = Fin.ofNat 256 (bytes ctx.val).length :=
    Fin.ext (by rw [byte_val, UScalar.cast_val_eq, bytes_length]; simp)
  show bytes a.val = take 64 _
  rw [ha, ← hg.key.2.2.2.2, deref_val, e3, e2, e1, e0]
  simp only [bytes_append, bytes_cons, bytes_nil, n, AllLive.format, List.append_assoc, Array.val_to_slice]
  rfl
end Refine.RimeWider
