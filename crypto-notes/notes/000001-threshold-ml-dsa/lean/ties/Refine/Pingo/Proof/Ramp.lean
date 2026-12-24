import Refine.Pingo.Proof.Ramp.Lanes
import Refine.Pingo.Proof.Bodies
/-! # Pieces, noises, shares and rests -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open Common (Pair)
variable {d : params.Derived} {ρ : Row} {g : ramp.Ramp}

/-- The set of parties without the holders H. -/
def lackers (ρ : Row) (H : ℕ) : Finset (Fin ρ.N) := {p | ¬ H.testBit p}
/-- l lists the groups with the party, each with its noise. -/
def NoisesAre (k : Keyed ρ) (l : List (U64 × alloc.vec.Vec (Std.Array I32 256#usize))) : Prop :=
  l.map (·.1.val) = (lex (List.range ρ.N) (rampOf ρ).s).filter (·.testBit k.i) ∧
  ∀ G : Sets ρ.N (rampOf ρ).s, ∀ y ∈ l, y.1.val = word G.1 → y.2.length = 11 ∧ (∀ p ∈ y.2.val, ∀ v ∈ p.val, |v.val| < 2 ^ 20) ∧
    ∀ x ∈ k.noise G, HoldsPair y.2.val x

namespace Rp
open Rime.Lemmas.Sampler (bound)
theorem short {v : ℕ × ℕ} {f gd out} (h : Draws v f gd out) {B : ℤ} (h1 : bound v.1 1 < B) (h2 : bound v.2 1 < B) : ∀ p ∈ out, ∀ y ∈ p.val, |y.val| < B :=
  fun p hp y hy => (h.2.2.1 p hp y hy).elim (lt_of_le_of_lt · h1) (lt_of_le_of_lt · h2)
theorem word_compl {n : ℕ} (U : Finset (Fin n)) : (2 ^ n - 1) ^^^ word Uᶜ = word U := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases c : i < n
  · have a := Sd.testBit_word U ⟨i, c⟩; have b := Sd.testBit_word Uᶜ ⟨i, c⟩
    rw [Finset.mem_compl, ← a] at b
    revert b; cases (word U).testBit i <;> cases (word Uᶜ).testBit i <;> simp [c]
  · rw [Nat.testBit_lt_two_pow ((Sd.word_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow ((Sd.word_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [c]
theorem root_self (k : Keyed ρ) {w : ℕ} (hw : w ∈ holderSets ρ) : k.root w = hashed "pingo/key-root" (k.sid ++ le 8 w ++ k.seed w) 64 := by
  have : (holderSets ρ).filter (fun H => H &&& w = w) = [w] := by
    rw [List.filter_congr (q := (· == w)) fun H hH => ?_, List.filter_beq, List.count_eq_one_of_mem (l := holderSets ρ) (lex_nodup _ _) hw]; · rfl
    obtain ⟨U, u1, rfl⟩ := (mem_lex _ _ _).1 hH
    obtain ⟨V, v1, rfl⟩ := (mem_lex _ _ _).1 hw
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    refine ⟨fun e => congrArg word (Finset.eq_of_subset_of_card_le (fun p hp => ?_) (by omega)).symm, fun e => by rw [e, Nat.and_self]⟩
    have := (Sd.testBit_word V p).2 hp
    rw [← e, Nat.testBit_and, Bool.and_eq_true] at this
    exact (Sd.testBit_word U p).1 this.1
  rw [Keyed.root, this]; simp
/-- The stream of the piece of the holders w. -/
def pieceFlow (k : Keyed ρ) (w : ℕ) : Flow := cshake "pingo/key-piece" (k.salt ++ le 8 ((2 ^ ρ.N - 1) ^^^ w) ++ k.root w)
def Fine (v : ℕ × ℕ) (f : Flow) : Prop := (Rime.gaussianSample (v.1, 1) (v.2, 1) fun n => fix 136 (read f (136 * n) 136)).isSome
abbrev Polys := Slice (Std.Array I32 256#usize)
theorem load_loop (k : Keyed ρ) (n : Usize) (hn : n.val = ρ.N) (h25 : ρ.N ≤ 25) (sid salt : Digest) (hs : bytes sid.val = k.sid) (ht : bytes salt.val = k.salt)
    (H : Slice U64) (seeds : Slice U8) (hH : ∀ x ∈ H.val, x.val ∈ k.held) (hb : bytes seeds.val = (nats H.val).flatMap k.seed)
    (hl : ∀ H ∈ k.held, (k.seed H).length = 32) (a u : Usize) (hu : u.val ≤ 4) (ha : a.val + u.val ≤ H.val.length) (x : zeroize.Zeroizing Input) :
    ramp.Ramp.pieces_loop0_loop0 ⟨0#usize, u⟩ n sid salt H seeds x a ⦃ y => ∀ l < u.val,
      cshake "pingo/key-piece" (column y.val l) = pieceFlow k (H.val[a.val + l]!).val ⦄ := by
  unfold ramp.Ramp.pieces_loop0_loop0
  refine index_loop _ (fun j (y : zeroize.Zeroizing Input) => ∀ l < j, cshake "pingo/key-piece" (column y.val l) = pieceFlow k (H.val[a.val + l]!).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' y hl' e q
    have hs' : ∀ w ∈ nats H.val, (k.seed w).length = 32 := fun w hw => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw; exact hl _ (hH x hx)
    have lh : (nats H.val).length = H.val.length := by simp [nats]
    have ls : seeds.val.length = 32 * H.val.length := by rw [← lh, ← (seed_at _ _ hs' (a.val + l.val) (by omega)).1, ← hb, bytes_length]
    have := seeds.property
    simp only [ramp.Ramp.pieces_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨m, em⟩
    step with Rn.slice_get H m (by omega) as ⟨w, ew⟩
    step with root_head sid w as ⟨x0, k0⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with seed_slice _ _ hs' seeds hb m i2 i4 (by omega) (by omega) (by omega) as ⟨s, es⟩
    step with Mldsa.with_spec x0 s k0 as ⟨x1, k1⟩
    step with Mldsa.digest64_spec x1 k1 as ⟨r, er⟩
    step as ⟨i5, e5⟩
    have p : 2 ^ ρ.N ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) h25
    have v5 : i5.val = 2 ^ ρ.N := by
      rw [e5, hn, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
    have : 0 < 2 ^ ρ.N := by positivity
    step as ⟨i6, e6⟩
    step with Rn.slice_get H m (by omega) as ⟨w', ew'⟩
    step with lay_spec y.val l (by omega) salt r (i6 ^^^ w') as ⟨y', c1, c2⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases c : j = l.val
    · have mem : w.val ∈ k.held := hH w (by rw [ew, getElem!_pos H.val _ (by omega)]; exact List.getElem_mem _)
      have nw : (nats H.val)[m.val]'(by omega) = w.val := by rw [ew, getElem!_pos H.val _ (by omega)]; simp [nats]
      rw [c, c1, pieceFlow, ← em, ← ew, root_self k (List.mem_filter.1 mem).1, er, es, nw, ht, UScalar.val_xor, e6, v5, ew', ← ew, hs, List.append_assoc (Mldsa.cshakeHead _ _),
        ← Four.cshake_eq _ (by decide)]
      rfl
    · rw [c2 j c]; exact q j (by omega)
  · rintro it it' y e q
    simp only [ramp.Ramp.pieces_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, q⟩
theorem draw_loop {s : gauss.Shape} {v : ℕ × ℕ} (h : Gauss.IsShape s (v.1, 1) (v.2, 1) 5 6) (F : ℕ → Flow) (n a u : Usize) (hn : n.val = 320) (hu : u.val ≤ 4)
    (b : Nc.Blocks) (lb : b.val.val.length = 1280) (hb : ∀ l < u.val, ∀ j < 320, bytes (b.val.val[320 * l + j]!).val = read (F (a.val + l)) (136 * j) 136)
    (out : Polys) (ho : 11 * (a.val + u.val) ≤ out.val.length) (good : Bool) (h1 : good = true ↔ ∀ m < a.val, Fine v (F m))
    (h2 : ∀ m < a.val, ∃ gd, Draws v (F m) gd ((out.val.drop (11 * m)).take 11)) :
    ramp.Ramp.pieces_loop0_loop1 ⟨0#usize, u⟩ s b out n good a ⦃ out' good' => out'.val.length = out.val.length ∧
      (good' = true ↔ ∀ m < a.val + u.val, Fine v (F m)) ∧ ∀ m < a.val + u.val, ∃ gd, Draws v (F m) gd ((out'.val.drop (11 * m)).take 11) ⦄ := by
  unfold ramp.Ramp.pieces_loop0_loop1
  refine index_loop _ (fun l (x : Polys × Bool) => x.1.val.length = out.val.length ∧ (x.2 = true ↔ ∀ m < a.val + l, Fine v (F m)) ∧
    ∀ m < a.val + l, ∃ gd, Draws v (F m) gd ((x.1.val.drop (11 * m)).take 11)) _ _ _ _ (by simp) ⟨rfl, h1, h2⟩ ?_ ?_
  · rintro l it it' ⟨o, gd⟩ hl e ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have := out.property
    simp only [ramp.Ramp.pieces_loop0_loop1.body, e, bind_tc_ok, Dr.L_eq, Dr.K_eq, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have v2 : i2.val = 11 := by simpa using e2
    step with Usize.mul_spec (x := i2) (y := i3) (by rw [v2]; omega) as ⟨i4, e4⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    have v7 : i7.val = 11 := by simpa using e7
    step with Usize.mul_spec (x := i7) (y := i9) (by rw [v7]; omega) as ⟨i10, e10⟩
    rw [v2] at e4; rw [v7] at e10
    step as ⟨t, back, t1, t2, t3⟩
    have big := @usize_big
    step with Usize.mul_spec (x := l) (y := n) (by rw [hn]; omega) as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step with Usize.mul_spec (x := i12) (y := n) (by rw [hn]; omega) as ⟨i13, e13⟩
    rw [hn] at e11 e13
    step as ⟨s1, s2, s3⟩
    step with drawn_spec h (F (a.val + l.val)) s1 (by simp at s3; omega) (fun j hj => by
      rw [s2, Dr.slice_get _ _ _ _ (by omega) (by omega), ← hb l hl j hj, e11, mul_comm]) t (by simp at t2; omega) as ⟨g1, t', d⟩
    have lt := d.1
    have eo : (back t').val = o.val.take (11 * (a.val + l.val)) ++ t'.val ++ o.val.drop (11 * (a.val + l.val) + 11) := by
      rw [t3]
      erw [Slice.setSlice!_val]
      rw [Four.setSlice_fit o.val t'.val i4.val (by omega), lt, e4, e3]
    refine ⟨_, rfl, by rw [eo]; simp; omega, ?_, fun m hm => ?_⟩
    · rw [Bool.and_eq_true, q2, d.2.1, ← add_assoc, Nat.forall_lt_succ_right]; rfl
    · dsimp only
      rw [eo]
      by_cases c : m = a.val + l.val
      · exact ⟨g1, by rw [c, List.append_assoc, List.drop_left' (by simp; omega), List.take_left' lt]; exact d⟩
      · rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega), List.drop_take,
          List.take_take, min_eq_left (by omega)]
        exact q3 m (by omega)
  · rintro it it' ⟨o, gd⟩ e q
    simp only [ramp.Ramp.pieces_loop0_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, q⟩
end Rp
open Rp
variable (h : OnRow d ρ) (hg : ramp.Ramp.new d.row = ok (some g))
include h hg
theorem lanes_spec : ramp.Ramp.lanes g ⦃ r => ∃ z, r = .Ok z ∧ z.val.val.length = 1280 ⦄ := by
  have r := is_ramp h hg
  have LA := Rn.LANES_val
  unfold ramp.Ramp.lanes
  step with Gauss.blocks_spec r.piece as ⟨n, hn⟩
  step as ⟨i, ei⟩
  refine spec_mono (Mem.room_spec (core.clone.CloneArray 136#usize core.clone.CloneU8) _ i _ (clone_array _ _ fun _ => rfl)) ?_
  rintro _ ⟨z, rfl, hz⟩
  exact ⟨z, rfl, by rw [hz, List.length_replicate, ei, hn, LA]⟩
variable (hw : Words64) (k : Keyed ρ) (sid salt : Digest) (hs : bytes sid.val = k.sid) (ht : bytes salt.val = k.salt)
include hw hs ht
set_option linter.unusedSectionVars false in
theorem noises_spec (names : Std.Array Digest 2#usize) (hn : names.val = [sid, salt]) (i : Usize) (hi : i.val = k.i) (held : Slice U64) (seeds : Slice U8)
    (hh : nats held.val = k.held) (hb : bytes seeds.val = k.held.flatMap k.seed) (hl : ∀ H ∈ k.held, (k.seed H).length = 32) :
    key.noises g names i held seeds ⦃ r => ∃ l good, r = .Ok (l, good) ∧ NoisesAre k l.val.val ∧ (good = true ↔ ∀ G, k.i ∈ G.1 → (k.noise G).isSome) ⦄ := by
  have r := is_ramp h hg
  obtain ⟨-, -, s3, -⟩ := sizes_of ρ h.2
  obtain ⟨-, -, b, -⟩ := draws_of ρ h.2
  have := k.i.isLt
  let F (w : ℕ) : Flow := cshake "pingo/key-noise" (k.salt ++ le 8 w ++ k.root w)
  unfold key.noises
  step as ⟨a0, e0⟩
  step as ⟨a1, e1⟩
  obtain rfl : a0 = sid := by simp [e0, hn]
  obtain rfl : a1 = salt := by simp [e1, hn]
  unfold key.noises_under key.noises_under_loop
  step with groups_spec h hg as ⟨G, _, eG, hG⟩
  simp only [eG, Mem.space_eq, branch_ok, zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun m (x : Bool × zeroize.Zeroizing (alloc.vec.Vec (U64 × alloc.vec.Vec (Std.Array I32 256#usize)))) =>
    x.2.val.val.map (·.1.val) = ((nats G.val).take m).filter (·.testBit k.i) ∧ x.2.val.val.length ≤ m ∧
    (∀ y ∈ x.2.val.val, ∃ gd, Draws (rampOf ρ).noise (F y.1.val) gd y.2.val) ∧ (x.1 = true ↔ ∀ y ∈ x.2.val.val, Fine (rampOf ρ).noise (F y.1.val)))
    _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro m it it' ⟨gd, out⟩ hm e ⟨q1, q2, q3, q4⟩
    dsimp only at q1 q2 q3 q4
    have hm : m.val < G.val.length := by simpa using hm
    have := G.property
    simp only [key.noises_under_loop.body, e, bind_tc_ok, lift, Dr.L_eq, Dr.K_eq, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.deref_mut]
    have ex := spec_imp_exists (alloc.vec.Vec.index_usize_spec G m hm)
    obtain ⟨x, ex, hx⟩ := ex
    simp only [ex, bind_tc_ok]
    step with bit_iff x i (by omega) as ⟨y, hy⟩
    have t : (nats G.val).take (m.val + 1) = (nats G.val).take m.val ++ [x.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa [nats] using hm)]; simp [nats, hx]
    rw [hi] at hy
    split_ifs with c
    · step as ⟨i6, e6⟩
      step with Mem.zeros_spec (core.clone.CloneArray 256#usize core.clone.CloneI32) i6 _ (clone_array _ _ fun _ => rfl) as ⟨z, _, eqz, hz⟩
      simp only [eqz, branch_ok, bind_tc_ok]
      step as ⟨v2, hv⟩
      have lv : v2.len.val = out.val.val.length + 1 := by simp [hv]
      step as ⟨last, el⟩
      step with key_root_spec k a0 x held seeds hs hh hb hl (hy.1 c) as ⟨rt, er⟩
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec v2 last (by simp [hv]; omega)) ?_
      rintro ⟨y', back⟩ ⟨ez, eb⟩
      obtain rfl : y' = (x, z) := by rw [ez]; simp [hv, el]
      unfold ramp.Ramp.impl.noise
      simp only [lift, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (sample_spec r.noise "pingo/key-noise" _ (by decide) (by decide) (by decide) a1 rt.val x _ (by
        show z.val.length = 11
        rw [hz, List.length_replicate]; simpa using e6)) ?_
      rintro ⟨g1, o⟩ dr
      rw [uncurry'_pair, ht, er] at dr
      have eo : (back (x, ⟨o⟩)).val = out.val.val ++ [(x, ⟨o⟩)] := by
        rw [eb, alloc.vec.Vec.set_val_eq, hv, el, lv]; simp
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> erw [eo]
      · rw [t, List.filter_append, ← q1]; simp [hy.1 c]
      · simp; omega
      · exact List.forall_mem_append.2 ⟨q3, List.forall_mem_singleton.2 ⟨g1, dr⟩⟩
      · rw [Bool.and_eq_true, q4, dr.2.1, List.forall_mem_append, List.forall_mem_singleton]; rfl
    · exact (spec_ok _).2 ⟨_, rfl, by rw [t, List.filter_append, ← q1]; simp [mt hy.2 c], by dsimp only; omega, q3, q4⟩
  · rintro it it' ⟨gd, out⟩ e ⟨q1, -, q3, q4⟩
    dsimp only at q1 q3 q4
    simp only [key.noises_under_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats]), hG] at q1
    refine ⟨_, rfl, _, _, rfl, ⟨q1, fun U y hy ey => ?_⟩, q4.trans ⟨fun a U hU => ?_, fun a y hy => ?_⟩⟩
    · obtain ⟨_, dr⟩ := q3 y hy
      exact ⟨dr.1, short dr (by exact_mod_cast b _ (by simp)) (by exact_mod_cast b _ (by simp)), by rw [ey] at dr; exact dr.2.2.2⟩
    · have : word U.1 ∈ out.val.val.map (·.1.val) := q1 ▸ List.mem_filter.2 ⟨(mem_lex _ _ _).2 ⟨U.1, U.2, rfl⟩, (Sd.testBit_word _ _).2 hU⟩
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 this
      have := a y hy
      rw [ey] at this; exact this
    · have mm : y.1.val ∈ out.val.val.map (·.1.val) := List.mem_map_of_mem hy
      rw [q1] at mm
      obtain ⟨m1, m2⟩ := List.mem_filter.1 mm
      obtain ⟨U, u1, u2⟩ := (mem_lex _ _ _).1 m1
      rw [← u2] at m2 ⊢
      exact a ⟨U, u1⟩ ((Sd.testBit_word _ _).1 m2)
/-- The pieces of a run of held sets. Failed draws are short too. -/
theorem pieces_spec (H : Slice U64) (seeds : Slice U8) (z : Nc.Blocks) (out : Slice (Std.Array I32 256#usize)) (lz : z.val.val.length = 1280)
    (hH : ∀ x ∈ H.val, x.val ∈ k.held)
    (hb : bytes seeds.val = (nats H.val).flatMap k.seed) (hl : ∀ H ∈ k.held, (k.seed H).length = 32) (ho : 11 * H.length ≤ out.length) :
    ramp.Ramp.pieces g sid salt H seeds z out ⦃ good z' out' => z'.val.val.length = 1280 ∧ out'.length = out.length ∧
      (good = true ↔ ∀ x ∈ H.val, ∀ V : Sets ρ.N (ρ.active - 1), word V.1ᶜ = x.val → (k.piece V).isSome) ∧
      ∀ m < H.length, (∀ p ∈ (out'.val.drop (11 * m)).take 11, ∀ v ∈ p.val, |v.val| < 2 ^ 20 ∧ ((rampOf ρ).piece.1 ≤ 2 ^ 20 → |v.val| < 2 ^ 15)) ∧
        ∀ V : Sets ρ.N (ρ.active - 1), word V.1ᶜ = (H.val[m]!).val → ∀ x ∈ k.piece V, HoldsPair ((out'.val.drop (11 * m)).take 11) x ⦄ := by
  have r := is_ramp h hg
  obtain ⟨s1, s2, s3, -⟩ := sizes_of ρ h.2
  obtain ⟨-, -, b, b'⟩ := draws_of ρ h.2
  have LA := Rn.LANES_val
  have nm : Named (Rust.toStr "pingo/key-piece") "pingo/key-piece" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  let F (m : ℕ) : Flow := pieceFlow k (H.val[m]!).val
  have pf (V : Sets ρ.N (ρ.active - 1)) : k.piece V = Rime.gaussianSample ((rampOf ρ).piece.1, 1) ((rampOf ρ).piece.2, 1)
      fun n => fix 136 (read (pieceFlow k (word V.1ᶜ)) (136 * n) 136) := by rw [pieceFlow, word_compl]; rfl
  unfold ramp.Ramp.pieces
  step with Four.new_spec nm as ⟨lab, hlab⟩
  step with Gauss.blocks_spec r.piece as ⟨n, hn⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
  rw [if_neg (by simp [stream.LANES]), bind_tc_ok]
  unfold ramp.Ramp.pieces_loop0
  refine Sq.step_loop _ (fun a (x : Nc.Blocks × Polys × Bool × zeroize.Zeroizing Input) => x.2.1.val.length = out.val.length ∧ x.1.val.val.length = 1280 ∧
    (x.2.2.1 = true ↔ ∀ m < a, Fine (rampOf ρ).piece (F m)) ∧ ∀ m < a, ∃ gd, Draws (rampOf ρ).piece (F m) gd ((x.2.1.val.drop (11 * m)).take 11))
    _ _ _ _ _ (by omega) (by simp) ⟨rfl, lz, by simp, by simp⟩ ?_ ?_
  · rintro a it it' ⟨bl, o, gd, x⟩ ha e ⟨q1, q2, q3, q4⟩
    dsimp only at q1 q2 q3 q4
    have ha : a.val < H.val.length := by simpa using ha
    simp only [ramp.Ramp.pieces_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
    step as ⟨i2, e2⟩
    step as ⟨u, eu⟩
    have vu : u.val = min 4 (H.val.length - a.val) := by rw [eu, core.cmp.impls.OrdUsize.min_val, LA, e2]; simp
    step with load_loop k g.n r.n s3 sid salt hs ht H seeds hH hb hl a u (by omega) (by omega) x as ⟨x', hx⟩
    step with Four.labelled_spec hlab nm.2.1 nm.2.2 x'.val as ⟨f, hf⟩
    refine spec_bind (squeeze_spec (laws hw) n hn _ q2 f _ hf) ?_
    rintro ⟨f', rows⟩ ⟨w1, w2⟩
    refine spec_bind (draw_loop r.piece F n a u hn (by omega) ⟨⟨rows⟩⟩ w1 (fun l hl' j hj => (w2 l (by omega) j hj).trans (congrArg (read · _ _) (hx l hl')))
      o (by simp at ho; omega) gd q3 q4) ?_
    rintro ⟨o', gd'⟩ ⟨p1, p2, p3⟩
    have : min (a.val + stream.LANES.val) H.len.val = a.val + u.val := by simp [LA]; omega
    exact (spec_ok _).2 ⟨_, rfl, p1.trans q1, w1, this ▸ p2, this ▸ p3⟩
  · rintro it it' ⟨bl, o, gd, x⟩ e ⟨q1, q2, q3, q4⟩
    dsimp only at q1 q2 q3 q4
    simp only [ramp.Ramp.pieces_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, q2, q1, q3.trans ⟨fun a x hx V hV => ?_, fun a m hm => ?_⟩, fun m hm => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
      rw [pf, hV, ← getElem!_pos H.val m hm]; exact a m (by simpa using hm)
    · have hm : m < H.val.length := by simpa using hm
      obtain ⟨U, u1, u2⟩ := (mem_lex _ _ _).1 (List.mem_filter.1 (hH _ (List.getElem_mem hm))).1
      have := a _ (List.getElem_mem hm) ⟨Uᶜ, by rw [Finset.card_compl, u1, Ramp.holders]; simp; omega⟩ (by simpa using u2)
      rw [pf, compl_compl, u2, ← getElem!_pos H.val m hm] at this; exact this
    · obtain ⟨_, dr⟩ := q4 m (by simpa using hm)
      refine ⟨fun p hp v hv => ⟨short dr (by exact_mod_cast b _ (by simp)) (by exact_mod_cast b _ (by simp)) p hp v hv, fun c =>
        short dr (by exact_mod_cast (b' c).1) (by exact_mod_cast (b' c).2) p hp v hv⟩, fun V hV x hx => ?_⟩
      rw [pf, hV] at hx; exact dr.2.2.2 x hx

end Refine.Pingo
