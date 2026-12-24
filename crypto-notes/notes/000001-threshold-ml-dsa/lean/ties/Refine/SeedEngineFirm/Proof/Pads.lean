import Refine.SeedEngineFirm.Proof.Pads.Values
/-! # Pads and covers under keys of sets -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256 pad)
open Refine.Mldsa (st read cshakeHead Gives)
open Start Reader
namespace Pads

theorem each_spec {body : Span × alloc.vec.Vec (alloc.vec.Vec U32) → Result (ControlFlow (Span × alloc.vec.Vec (alloc.vec.Vec U32)) (alloc.vec.Vec (alloc.vec.Vec U32)))}
    {g : ℕ → List ℕ} {n : Usize} (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ x'.val = x.val ++ [v] ∧ nats v.val = g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, .new _) ⦃ r => r.val.map (nats ·.val) = (List.range n.val).map g ⦄ :=
  spec_mono (list_loop body (nats ·.val) g (fun _ => True) n _ rfl (fun i it it' x h1 h2 h3 =>
    spec_mono (hs i it it' x h1 h2 h3) fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e, trivial⟩) hd) fun _ h => h.1
theorem shorten_spec (v : alloc.vec.Vec U8) (len : Usize) (h : len.val ≤ v.val.length) : firm.pads.shorten v len ⦃ r => r.val = v.val.take len.val ⦄ := by
  unfold firm.pads.shorten
  step as ⟨s, back, _, hs, hback⟩
  step with clear_slice U8.Insts.ZeroizeDefaultIsZeroes (fun _ => (spec_ok _).2 trivial) s as ⟨y, hy⟩
  step as ⟨w, hw⟩
  rw [hw, hback, put_eq _ _ _ (by simp at hs; omega), List.append_assoc, List.take_left' (by simp; omega)]
theorem shorten_all_spec (x : Slice (alloc.vec.Vec U8)) (count len : Usize) (hc : count.val = x.val.length) (h : ∀ l < count.val, len.val ≤ (x.val[l]!).val.length) :
    firm.pads.shorten_all x count len ⦃ r => r.val.length = count.val ∧ ∀ l < count.val, (r.val[l]!).val = (x.val[l]!).val.take len.val ⦄ := by
  unfold firm.pads.shorten_all firm.pads.shorten_all_loop
  refine spec_mono (set_loop (fun v : Slice (alloc.vec.Vec U8) => v.val) _ (fun j v => v.val = (x.val[j]!).val.take len.val) (fun _ => True) _ count x
    (by simp) hc.le trivial ?_ ?_) fun r k => ⟨k.1.trans hc.symm, fun j hj => k.2.2.1 j (by simp) hj⟩
  · intro i it it' v _ hi e hl _ hv
    have hi' := h _ hi
    rw [← hv, getElem!_pos _ _ (by omega)] at hi' ⊢
    simp only [firm.pads.shorten_all_loop.body, e, bind_tc_ok]
    step as ⟨u, back, hu, hback⟩
    step with shorten_spec u len (hu ▸ hi') as ⟨w, hw⟩
    exact ⟨_, w, rfl, by rw [hback, Slice.set_val_eq], hu ▸ hw⟩
  · intro it it' v e
    simp [firm.pads.shorten_all_loop.body, e]
theorem class_no (c : firm.pads.Class) : (IScalar.hcast .U8 (read_discriminant c : Isize)).val = classNo c ∧
    (IScalar.hcast .Usize (read_discriminant c : Isize)).val = classNo c := by
  cases c <;> simp [read_discriminant, firm.pads.Class.read_discriminant, classNo] <;>
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
theorem class_eq (a b : firm.pads.Class) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq, read_discriminant, firm.pads.Class.read_discriminant]
theorem input_spec (L : firm.pads.Label) : firm.pads.input L ⦃ b => Between (digest "seed-engine/firm-pad-name"
    (bytes L.setup.val ++ le 2 L.round.val ++ bytes L.view.val)) ((le 1 (classNo L.«class») ++ le 8 0) ++ closing 77) 4 b ⦄ := by
  unfold firm.pads.input
  have hw := words_val
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, back, _, hs, hback⟩
  step with digest_spec "seed-engine/firm-pad-name" _ ⟨by decide, by decide +kernel⟩ as ⟨d, hd⟩
  step as ⟨s6, hs6⟩
  step as ⟨o2, ho2⟩
  step as ⟨s7, back1, _, hs7, hback1⟩
  step as ⟨s9, hs9⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨r, hr⟩
  have e : bytes d.val = digest "seed-engine/firm-pad-name" (bytes L.setup.val ++ le 2 L.round.val ++ bytes L.view.val) := by
    rw [hd]
    simp only [joined, Rust.parts, to_slice_val, Array.make_val, List.map_cons, List.map_nil, u16_to_le, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
    rw [show (UScalar.cast .U16 L.round).val = L.round.val % 256 ^ 2 by simp [UScalar.cast_val_eq], Start.le_mod]
  refine ⟨List.replicate 4 0, by simp, ?_⟩
  rw [hr, Array.set_val_eq, bytes_set, hback1, bytes_setSlice, ho2, Array.set_val_eq, bytes_set, hback, bytes_setSlice, hs6, hs9, to_slice_val, to_slice_val, ← e,
    show i4.val = 135 by omega, ← (class_no L.«class»).1, le_one, show bytes (Array.repeat 136#usize 0#u8).val = List.replicate 64 0 ++ List.replicate 72 0 by decide +kernel,
    set_front _ _ _ (by simp)]
  generalize byte (IScalar.hcast .U8 _) = c
  have hl : (bytes d.val).length = 64 := by simp
  generalize bytes d.val = x at hl
  rw [List.set_append_right _ _ (by simp [hl]), List.setSlice!, List.set_append_right _ _ (by simp [hl])]
  simp [hl, List.take_append, List.drop_append, List.take_of_length_le hl.le, List.drop_of_length_le (hl.le.trans (by decide : 64 ≤ 80)), closing, le, byte,
    List.replicate, List.range_succ]
end Pads
open Pads

theorem padStreams_holds : PadStreams := by
  intro W L keys sets count hc h1 h2 h3
  unfold firm.pads.streams firm.pads.PAD
  have hw := words_val
  have hm := usize_max W
  have start := prefix_spec (Rust.toStr "KMAC") (Rust.toStr "seed-engine/firm-pad") (toStr_short (by decide)) (toStr_short (by decide))
  rw [text_kmac, text_toStr (by decide)] at start
  step with start as ⟨s0, hs0⟩
  step as ⟨states, _⟩
  step with input_spec L as ⟨blk, hb⟩
  simp only [class_eq, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  simp only [Std.lift, bind_tc_ok]
  have k := (class_no L.«class»).2
  step as ⟨len, hlen⟩
  · rw [k]; cases L.«class» <;> simp [classNo]
  step as ⟨i6, hi6⟩
  step as ⟨n, hn⟩
  have el : len.val = [count.val, 3 * count.val, 4 * ((count.val + 2) / 3), 2 * count.val, 0][classNo L.«class»]! := by
    rw [hlen, ← getElem!_pos _ _ _, k, Array.make_val]; cases L.«class» <;> simp [classNo] <;> omega
  have e6 : i6.val = 136 := by omega
  have lb : len.val < 2 ^ 43 := by rw [el]; cases L.«class» <;> simp [classNo] <;> omega
  have ln : len.val ≤ 136 * n.val := by rw [hn, e6]; omega
  set x := digest "seed-engine/firm-pad-name" (bytes L.setup.val ++ le 2 L.round.val ++ bytes L.view.val) with hx
  have lx : x.length = 64 := by simp [hx, digest]
  step with all_spec W ⟨s0, states, Array.repeat 136#usize 0#u8, blk⟩ keys sets n (label := text "seed-engine/firm-pad") (x := x) (y := le 1 (classNo L.«class») ++ le 8 0)
    ⟨hs0, by simpa using hb⟩ rfl lx (by simp) h1 h2 (by rw [hn, e6]; omega) as ⟨b, p, r1, r2, r3⟩
  have tape : ∀ l, tapeOf keys sets (text "seed-engine/firm-pad") x (le 1 (classNo L.«class») ++ le 8 0) l =
      padTape (bytes (keys.val[l]!).val) (x ++ le 4 (nats sets.val)[l]! ++ le 1 (classNo L.«class»)) 0 := fun l => by
    simp only [tapeOf, padTape, prf, List.append_assoc]
  have rows : padRows L keys.val sets.val count.val = (List.range keys.val.length).map fun l => (List.range count.val).map
      (padValue (bytes (keys.val[l]!).val) (x ++ le 4 (nats sets.val)[l]! ++ le 1 (classNo L.«class»)) L.«class») := by
    refine List.ext_getElem (by simp [padRows]; omega) fun l l1 l2 => ?_
    have : l < keys.val.length := by simpa using l2
    simp only [padRows, List.getElem_zipWith, List.getElem_map, List.getElem_range, padInput, hx]
    rw [getElem!_pos keys.val l this, getElem!_pos (nats sets.val) l (by simp; omega)]
  have lens : ∀ l < keys.val.length, (b.val[l]!).val.length = 136 * n.val := fun l hl => by rw [← bytes_length, r3 l hl, read_length]
  replace r3 := fun l hl => (r3 l hl).trans (congrArg (read · 0 _) (tape l))
  rw [rows]
  have wipe : ∀ v : alloc.vec.Vec (alloc.vec.Vec U8), alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v ⦃ r => r.val = [] ⦄ :=
    clear_vec _ fun y => spec_mono (clear_vec _ (fun _ => (spec_ok _).2 trivial) y) fun _ _ => trivial
  by_cases c : L.«class» = .Bits
  · simp only [c, decide_true, if_true, alloc.vec.Vec.deref_mut, bind_tc_ok, classNo] at *
    step with shorten_all_spec b.slice keys.len len (by simp; exact r2.symm) (fun l hl => ln.trans (lens l (by simpa using hl)).ge) as ⟨r, k1, k2⟩
    refine ⟨map_of_get (by simpa using k1) fun l hl => ?_, rfl⟩
    have := r3 l hl
    change nats (r.val[l]!).val = _
    rw [k2 l (by simpa), el]
    refine List.ext_getElem (by
      have := lens l hl
      rw [nats_length, List.length_take, show (b.slice.val[l]!).val.length = _ from this]; simp at el ⊢; omega) fun j j1 j2 => ?_
    simp only [nats, List.getElem_map, List.getElem_take, List.getElem_range, padValue]
    exact byte_at (b := (b.val[l]!).slice) this j _
  simp only [c, decide_false, Bool.false_eq_true, if_false]
  refine spec_bind (Pₘ := fun v => v.val.map (nats ·.val) = _) ?_ fun v hv => spec_bind (wipe b) fun w hw => (spec_ok _).2 ⟨hw, hv⟩
  have hm2 : 2 ^ 32 ≤ Usize.max := by omega
  by_cases d : L.«class» = .Wide
  · simp only [d, decide_true, if_true, classNo] at *
    unfold firm.pads.all_halves firm.pads.all_halves_loop
    refine each_spec (n := keys.len) (fun l it it' v hl e hv => ?_) fun it it' v e => by simp [firm.pads.all_halves_loop.body, e]
    have hl' : l.val < keys.val.length := by simpa using hl
    have hb' : l.val < b.deref.val.length := by rw [deref_val]; omega
    simp only [firm.pads.all_halves_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have eu : u = b.val[l.val]! := by rw [hu, ← getElem!_pos, deref_val]
    step with halves_spec W u.deref count (by rw [deref_val, eu]; exact r3 _ hl') (by rw [deref_val, eu, lens _ hl']; simp at el; omega) as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨_, y, rfl, hz, hy⟩
  simp only [d, decide_false, Bool.false_eq_true, if_false]
  unfold firm.pads.all_good firm.pads.all_good_loop
  refine each_spec (n := keys.len) (fun l it it' v hl e hv => ?_) fun it it' v e => by simp [firm.pads.all_good_loop.body, e]
  have hl' : l.val < keys.val.length := by simpa using hl
  have hb' : l.val < b.deref.val.length := by rw [deref_val]; omega
  simp only [firm.pads.all_good_loop.body, e, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨B, hB⟩
  step as ⟨u, hu⟩
  have eu : u = b.val[l.val]! := by rw [hu, ← getElem!_pos, deref_val]
  have ea : a = keys.val[l.val]! := by rw [ha, ← getElem!_pos]
  have eB : B.val = (nats sets.val)[l.val]! := by rw [hB]; exact (nats_get _ _ _).symm
  have one : le 1 (classNo L.«class») = [Fin.ofNat 256 (classNo L.«class»)] := by simp [le]
  step with good_spec W p.block a B u.deref count (decide (L.«class» = .Short)) (x := x) (c := Fin.ofNat 256 (classNo L.«class»)) lx
    (by have := r1.block; rwa [one, List.singleton_append, List.cons_append] at this) h3 (by rw [ea, eB, ← one, deref_val, eu]; exact r3 _ hl')
    (by simp only [deref_val, eu, lens _ hl']; revert el hc c d; cases L.«class» <;> simp [classNo] <;> omega) as ⟨y, hy⟩
  step as ⟨z, hz⟩
  refine ⟨_, y, rfl, hz, ?_⟩
  rw [hy, ea, eB, one]
  refine List.map_congr_left fun j _ => ?_
  revert hc c d
  generalize x ++ _ ++ _ = z
  cases L.«class» <;> simp [goodAt, stringAt, endOf, padValue]

theorem padUnits_holds : PadUnits := by
  refine ⟨fun n => by unfold firm.pads.units; step*, fun s n i gap => ?_⟩
  intro low high hs hh hi
  unfold firm.pads.value
  refine spec_bind (Pₘ := fun p : Usize × Usize => p.1.val = low ∧ p.2.val = high) ?_ fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
  · split
    · rename_i h
      have : gap.val = 0 := by simp [h]
      simp only [low, high, this, if_true] at *
      step*
    · rename_i h
      have : gap.val ≠ 0 := by scalar_tac
      simp only [low, high, this, if_false, show max gap.val 1 = gap.val by omega] at *
      step*
  dsimp only at ha hb ⊢
  have lh : low < high := by simp only [high]; omega
  split
  · rename_i h
    rw [if_pos (by scalar_tac)] at hi ⊢
    step*
    have l1 := hs _ (i1_post ▸ List.getElem_mem _)
    have l3 := hs _ (i3_post ▸ List.getElem_mem _)
    have e2 : i2.val = i1.val := by scalar_tac
    have e4 : i4.val = i3.val := by scalar_tac
    rw [Scalar.or_high (k := 16) (v := i4.val) (by omega) (by rw [i5_post, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega),
      ← ha, ← hb, nats_get _ _ (by omega), nats_get _ _ (by omega), ← i1_post, ← i3_post]
    omega
  · rename_i h
    rw [if_neg (by scalar_tac)] at hi ⊢
    step*
    rw [nats_get _ _ hi, ← i1_post]; scalar_tac

end Refine.SeedEngineFirm.Proof
