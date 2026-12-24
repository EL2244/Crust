import Refine.GlazeKeygen.Proof.Draws.Four
/-! # Roots, pieces and noises -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo.Rp (clone_array zeros_spec)
open Dw
variable [pingo.Keys]

theorem source_spec {x} {k : Held} (h : IsClass x k.c) (sid salt : Digest) (i : Usize) (h1 : bytes sid.val = k.sid) (h2 : bytes salt.val = k.salt)
    (h3 : i.val = k.i) (hi : k.i < k.c.N) : draws.Source.new x sid salt i ⦃ s => IsSource s k ∧ s.class = x ⦄ := by
  have F := h.facts
  have hm := F.sizes.2.2.2.1
  have big := usize_big
  have lv : x.levels.val.length = k.c.m := by simpa using congrArg List.length h.levels
  unfold draws.Source.new
  step with IsClass.m h as ⟨m, em⟩
  step with IsClass.m h as ⟨m', em'⟩
  have shapes : draws.Source.new_loop ⟨0#usize, m'⟩ x (alloc.vec.Vec.with_capacity gauss.Shape m) ⦃ y v => y = x ∧ v.length = k.c.m ∧ ∀ a < k.c.m, ∃ s ∈ v.val[a]?,
      Gauss.IsShape s ((k.c.level (a + 1)).1, 2 ^ 16) ((k.c.level (a + 1)).2, 2 ^ 16) k.c.par.l k.c.par.k ⦄ := by
    unfold draws.Source.new_loop
    refine index_loop _ (fun n (v : Vec gauss.Shape) => v.val.length = n ∧ ∀ a < n, ∃ s ∈ v.val[a]?,
      Gauss.IsShape s ((k.c.level (a + 1)).1, 2 ^ 16) ((k.c.level (a + 1)).2, 2 ^ 16) k.c.par.l k.c.par.k) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
    · rintro a it it' v ha e ⟨q1, q2⟩
      simp only [draws.Source.new_loop.body, e, bind_tc_ok]
      step as ⟨w, ew⟩
      have hv : nats w.val = [(k.c.level (a.val + 1)).1, (k.c.level (a.val + 1)).2] := by
        have := congrArg (·[a.val]?) h.levels
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show a.val < x.levels.val.length by omega), List.getElem?_range' (show a.val < k.c.m by omega),
          Option.map_some, Option.some.injEq] at this
        rw [ew, this, Nat.one_mul, Nat.add_comm]
      step with IsClass.shape h w _ _ hv (F.fits.1 _ (by simp; omega)).1 as ⟨s, hs⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, by simp [ev, q1], fun b hb => ?_⟩
      rw [ev]
      by_cases c : b = a.val
      · exact ⟨s, by simp [c, ← q1], c ▸ hs⟩
      · rw [List.getElem?_append_left (by omega)]; exact q2 b (by omega)
    · rintro it it' v e q
      simp only [draws.Source.new_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, em' ▸ q⟩
  step with shapes as ⟨y, v, ey, v1, v2⟩
  step with Pingo.Four.new_spec (labels "glaze/key-noise" (by simp)) as ⟨a, ha⟩
  step with Pingo.Four.new_spec (labels "glaze/key-piece" (by simp)) as ⟨b, hb⟩
  rw [ey, h.clone, bind_tc_ok]
  exact (spec_ok _).2 ⟨⟨h, ⟨h3, hi⟩, ⟨h1, h2⟩, ⟨v1, v2⟩, a, b, rfl, ha, hb⟩, rfl⟩
theorem scratch_spec {s k} (h : IsSource s k) : s.scratch ⦃ r => ∃ y, r = .Ok y ∧ IsRoom y k.c ⦄ := by
  have P := polys_le h.cls.facts
  have big := usize_big
  have m0 : 0 < k.c.m := Nat.succ_pos _
  obtain ⟨sh, e0, hs⟩ := h.shapes.2 0 m0
  have := h.shapes.1
  unfold draws.Source.scratch
  step as ⟨shape, es⟩
  obtain rfl : shape = sh := by rw [es]; exact (List.getElem?_eq_some_iff.1 e0).2
  step with Gauss.blocks_spec hs as ⟨n, hn⟩
  have nn : n.val = 64 * (k.c.polys / 2) := hn
  step with Usize.mul_spec (x := pingo.stream.LANES) (y := n) (by rw [lanes4]; omega) as ⟨i, ei⟩
  step with room_spec (core.clone.CloneArray 136#usize core.clone.CloneU8) _ i _ (clone_array _ _ fun _ => rfl) as ⟨r, v, er, hv⟩
  simp only [er, Pingo.branch_ok, zeroize.Zeroizing.new, bind_tc_ok, spec_ok]
  exact ⟨_, rfl, by rw [IsRoom, alloc.vec.Vec.length, hv, List.length_replicate, ei, lanes4, nn]⟩
theorem draw_spec (hw : Words64) {s k} (h : IsSource s k) (seeds : Slice U8) (hd : Seeded seeds.val k) (a : Usize) (ha : a.val < k.c.m)
    (others : Slice U32) (ho : ∀ w ∈ nats others.val, w ∈ k.level a.val) (hl : others.length ≤ 16) (room) (hr : IsRoom room k.c)
    (out : Slice Short) (hn : k.c.polys * others.length ≤ out.length) : s.draw seeds a others room out ⦃ good room' out' =>
      IsRoom room' k.c ∧ out'.length = out.length ∧ (good = true ↔ k.Fine (nats others.val)) ∧ (good = true → ∀ x < others.length,
        ∀ e < 256 * k.c.polys, (at' out'.val (256 * k.c.polys * x + e)).val = k.val (nats others.val)[x]! e) ⦄ := by
  have F := h.cls.facts
  have P := polys_le F
  have hN := F.sizes.2.2.1
  have big := usize_big
  have L4 := lanes4
  have lo : others.val.length ≤ 16 := hl
  have ln : (nats others.val).length = others.val.length := by simp [nats]
  have top : k.c.polys * others.val.length ≤ 15 * 16 := Nat.mul_le_mul P.2 lo
  unfold draws.Source.draw
  step with IsClass.polys h.cls as ⟨p, hp⟩
  step as ⟨c, hc⟩
  rw [L4] at hc
  have hc : c.val = (others.val.length + 3) / 4 := by simpa using hc
  have all : draws.Source.draw_loop ⟨0#usize, c⟩ s.class s.i s.sid s.salt s.shapes s.labels seeds a others room out p true ⦃ good room' out' =>
      IsRoom room' k.c ∧ out'.val.length = out.val.length ∧ Each k a.val (nats others.val) others.val.length good out'.val ⦄ := by
    unfold draws.Source.draw_loop
    refine index_loop _ (fun t (y : draws.Room × Slice Short × Bool) => IsRoom y.1 k.c ∧ y.2.1.val.length = out.val.length ∧
      Each k a.val (nats others.val) (min others.val.length (4 * t)) y.2.2 y.2.1.val) _ _ _ _ (by simp) ⟨hr, rfl, by simp, by simp⟩ ?_ ?_
    · rintro t it it' ⟨r, o, gd⟩ ht e ⟨q0, q1, q2, q3⟩
      dsimp only at q0 q1 q2 q3
      rw [min_eq_right (by omega)] at q2 q3
      simp only [draws.Source.draw_loop.body, e, bind_tc_ok]
      step with Usize.mul_spec (x := pingo.stream.LANES) (y := t) (by rw [L4]; omega) as ⟨fr, e0⟩
      step as ⟨i2, e2⟩
      step with Usize.mul_spec (x := pingo.stream.LANES) (y := i2) (by rw [L4]; omega) as ⟨i3, e3⟩
      step with min_spec others.len i3 as ⟨u, eu⟩
      rw [L4] at e0 e3
      have eu : u.val = min others.val.length (4 * (t.val + 1)) := by rw [eu, e3, e2]; simp
      step as ⟨b, b1, b2⟩
      have m1 : k.c.polys * u.val ≤ k.c.polys * others.val.length := Nat.mul_le_mul_left _ (by omega)
      have m2 : k.c.polys * u.val = k.c.polys * fr.val + k.c.polys * (u.val - fr.val) := by rw [← Nat.mul_add]; congr 1; omega
      step with Usize.mul_spec (x := p) (y := fr) (by rw [hp]; omega) as ⟨i4, e4⟩
      step with Usize.mul_spec (x := p) (y := u) (by rw [hp]; omega) as ⟨i5, e5⟩
      rw [hp] at e4 e5
      have hn : k.c.polys * others.val.length ≤ out.val.length := hn
      step as ⟨w, back, t1, t2, t3⟩
      have lb : b.val.length = u.val - fr.val := by simpa using b2
      have lw : w.val.length = k.c.polys * (u.val - fr.val) := by simp at t2; omega
      have get (m : ℕ) (hm : m < u.val - fr.val) : (nats b.val)[m]! = (nats others.val)[fr.val + m]! := by
        rw [Pingo.nats_get _ _ (by omega), Pingo.nats_get _ _ (by omega), ← getElem!_pos b.val m (by omega), b1,
          Pingo.Dr.slice_get _ _ _ _ (by omega) (by omega), getElem!_pos others.val _ (by omega)]
      step with four_spec hw h seeds hd a ha b (fun x hx => by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
        have hm' : m < u.val - fr.val := by simpa [nats, lb] using hm
        rw [← getElem!_pos _ m hm, get m hm']; exact ho _ (Pingo.Sto.bang_mem (by omega))) (by simp [lb]; omega) r q0 w (by simp [lb, lw])
        as ⟨g, r', w', f0, f1, f2⟩
      obtain ⟨f2, f3⟩ := f2
      have lw' : w'.val.length = k.c.polys * (u.val - fr.val) := lw ▸ f1
      rw [show b.length = u.val - fr.val from lb] at f2 f3
      have eo : (back w').val = o.val.take (k.c.polys * fr.val) ++ w'.val ++ o.val.drop (k.c.polys * fr.val + w'.val.length) := by
        rw [t3]
        erw [Slice.setSlice!_val]
        rw [Pingo.Four.setSlice_fit o.val _ i4.val (by omega), e4]
      refine ⟨_, rfl, f0, by dsimp only; rw [eo]; simp; omega, ?_, fun m hm => ?_⟩
      · rw [Bool.and_eq_true, q2, f2, ← eu, ← e0]
        refine ⟨fun ⟨x, y⟩ m hm => ?_, fun x => ⟨fun m hm => x m (by omega), fun m hm => get m hm ▸ x _ (by omega)⟩⟩
        by_cases c : m < fr.val
        · exact x m c
        · have := y (m - fr.val) (by omega)
          rwa [get _ (by omega), show fr.val + (m - fr.val) = m by omega] at this
      · dsimp only
        rw [eo]
        by_cases c : m < fr.val
        · have : k.c.polys * (m + 1) ≤ k.c.polys * fr.val := Nat.mul_le_mul_left _ c
          rw [run_before _ _ _ _ _ (by omega) (by rwa [Nat.mul_succ] at this)]
          exact q3 m (by omega)
        · obtain ⟨j, rfl⟩ : ∃ j, m = fr.val + j := ⟨m - fr.val, by omega⟩
          have : k.c.polys * (j + 1) ≤ k.c.polys * (u.val - fr.val) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add, run_at _ _ _ _ _ (by omega) (by rw [Nat.mul_succ] at this; omega), ← get j (by omega)]
          exact f3 j (by omega)
    · rintro it it' ⟨r, o, gd⟩ e ⟨q0, q1, q2⟩
      simp only [draws.Source.draw_loop.body, e, bind_tc_ok]
      rw [min_eq_left (by omega)] at q2
      exact ⟨_, rfl, q0, q1, q2⟩
  have same (w) (hw : w ∈ nats others.val) : k.draw (k.grp w) = k.c.sample (k.c.level (a.val + 1)) (flow k w) := by
    obtain ⟨w1, w2⟩ := (mem_lex_range (by omega)).1 (ho w hw)
    rw [Held.draw, flow, (grp_facts hN h.i.2 w1).2.1, w2]
  refine spec_mono all ?_
  rintro ⟨g, r, o⟩ ⟨q0, q1, q2, q3⟩
  refine ⟨q0, q1, q2.trans ⟨fun x w hw => ?_, fun x m hm => ?_⟩, fun gd x hx e he => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
    rw [same _ hw, ← getElem!_pos _ m hm]; exact x m (by omega)
  · have hw := Pingo.Sto.bang_mem (l := nats others.val) (i := m) (by omega)
    rw [← same _ hw]; exact x _ hw
  · have hx : x < others.val.length := hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (q2.1 gd x hx)
    obtain ⟨_, -, -, d⟩ := q3 x hx
    have : k.c.polys * (x + 1) ≤ k.c.polys * others.val.length := Nat.mul_le_mul_left _ hx
    have hn : k.c.polys * others.val.length ≤ out.val.length := hn
    have v := d y hy e he
    rw [at_drop _ _ _ _ he (by rw [Nat.mul_succ] at this; omega), ← Nat.mul_assoc] at v
    rw [Held.val, Held.value, same _ (Pingo.Sto.bang_mem (by omega)), hy]; exact v
theorem centre_spec (_ : Words64) {x c} (h : IsClass x c) (v : Std.Array U64 2#usize) (hv : nats v.val = [c.own.1, c.own.2]) (salt key : Digest) (i : Usize)
    (hi : i.val < c.N) : draws.centre x v salt i key ⦃ o =>
      match o, c.sample c.own (cshake "glaze/key-centre" (bytes salt.val ++ le 8 (word {i.val}) ++ bytes key.val)) with
      | some y, some f => Holds y.val.val c.polys f | none, none => True | _, _ => False ⦄ := by
  have F := h.facts
  have P := polys_le F
  have hN := F.sizes.2.2.1
  have pp : c.polys = c.par.l + c.par.k := rfl
  unfold draws.centre
  step with IsClass.shape h v _ _ hv F.fits.2.1 as ⟨s, hs⟩
  step with IsClass.polys h as ⟨p, hp⟩
  step with zeros_spec (core.clone.CloneArray 256#usize core.clone.CloneI32) _ p (clone_array _ _ fun _ => rfl) as ⟨z, hz⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  step as ⟨u, eu⟩
  have vu : u.val = word {i.val} := by
    have : 2 ^ i.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [eu, Nat.one_shiftLeft, word, Finset.sum_singleton]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  step with named_spec u as ⟨a, ea⟩
  step with hash_spec "glaze/key-centre" _ (labels _ (by simp)) _ as ⟨y, hy⟩
  step with Pingo.Kg.finish_spec hy as ⟨r, hr⟩
  have em : cshake "glaze/key-centre" (bytes salt.val ++ le 8 (word {i.val}) ++ bytes key.val) = cshake "glaze/key-centre"
      ((List.map (fun x : Slice U8 => bytes x.val) (Array.make 3#usize [salt.to_slice, a.to_slice, key.to_slice]).to_slice.val).flatten) := by
    simp [ea, vu]
  rw [← em] at hr
  generalize cshake _ _ = f at hr ⊢
  step with Gauss.blocks_spec hs as ⟨n, hn⟩
  have nn : n.val = 64 * (c.polys / 2) := hn
  step with zeros_spec (core.clone.CloneArray 136#usize core.clone.CloneU8) _ n (clone_array _ _ fun _ => rfl) as ⟨b, hb⟩
  have lb : b.val.length = n.val := by rw [hb, List.length_replicate]
  refine spec_bind (Pₘ := fun z : Blocks => z.val.val.length = n.val ∧ ∀ k < n.val, bytes (z.val.val[k]!).val = read f (136 * k) 136) ?_ fun w hw' => ?_
  · unfold draws.centre_loop
    refine index_loop _ (fun k (z : mldsa.keccak.Stream × Blocks) => Gives z.1 f (136 * k) ∧ z.2.val.val.length = n.val ∧
      ∀ j < k, bytes (z.2.val.val[j]!).val = read f (136 * j) 136) _ _ _ _ (by simp) ⟨hr, lb, by simp⟩ ?_ ?_
    · rintro j it it' ⟨t, z⟩ hj e ⟨m1, m2, m3⟩
      have hj : j.val < n.val := by simpa [lb] using hj
      simp only [draws.centre_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
        Array.to_slice_mut]
      step as ⟨a, back, ea, eb⟩
      step with Mldsa.squeeze_spec t _ m1 as ⟨t', y, g1, g2, g3⟩
      have la : a.to_slice.val.length = 136 := by simp
      rw [la] at g1 g2 g3
      refine ⟨_, rfl, g3, by simpa [eb] using m2, fun l hl => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq]
      by_cases c : l = j.val
      · rw [c, getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; dsimp only at m2; omega), List.getElem_set_self, Pingo.Four.back_val _ _ g1, g2]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]; exact m3 l (by omega)
    · rintro it it' ⟨t, z⟩ e ⟨-, m2, m3⟩
      simp only [draws.centre_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, m2, fun k hk => m3 k (by simpa [lb] using hk)⟩
  · step with IsClass.parts h as ⟨l, _, el, _⟩
    have lz : z.slice.val.length = c.polys := by show z.val.length = _; rw [hz, List.length_replicate, hp]
    step as ⟨one, two, back, s1, s2, s3, s4, s5⟩
    step with Gauss.sample_spec hs w.val.deref one two (by simpa [← hn] using hw'.1) (by simp at s1; omega) (by simp at s2; omega) as ⟨g, one1, two1, hd⟩
    step as ⟨g2, eg⟩
    obtain ⟨d1, d2, d3⟩ := drew (f := f) hd fun j hj => by simpa using hw'.2 j (by omega)
    have ej : (back (one1, two1)).val = one1.val ++ two1.val :=
      (s5 one1 two1 (by have := hd.lengths.1; simp at s1 ⊢; omega) (by have := hd.lengths.2; simp at s2 ⊢; omega)).1
    rw [← eg] at d2
    split_ifs with q
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (d2.1 q)
      rw [hy]
      rw [← ej] at d1 d3
      exact (spec_ok _).2 ⟨d1, d3 y hy⟩
    · rw [Option.not_isSome_iff_eq_none.1 fun a => q (d2.2 a)]
      exact (spec_ok _).2 trivial

end Refine.GlazeKeygen
