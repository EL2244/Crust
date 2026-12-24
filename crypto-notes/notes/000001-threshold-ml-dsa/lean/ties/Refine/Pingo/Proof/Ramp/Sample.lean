import Refine.Pingo.Proof.Ramp.New
/-! # Roots and single draws -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open Common (Pair)
open Rime.Lemmas.Sampler (bound)
open Mldsa (Took cshakeHead)
variable {d : params.Derived} {ρ : Row} {g : ramp.Ramp}

/-- Eleven polynomials hold the pair x. -/
def HoldsPair {ty} (v : List (Std.Array (IScalar ty) 256#usize)) (x : Pair) : Prop :=
  v.length = 11 ∧ ∀ j : Fin 11, IntsAre (v[j.val]!).val (Pieces.coeff x j)
namespace Rp
theorem ints_of {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : l.length = n) (e : ∀ t : Fin n, (l[t.val]!).val = x t) : IntsAre l x := by
  subst h
  refine List.ext_getElem (by simp [ints]) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h2
  simp only [ints, List.getElem_map, List.getElem_ofFn]
  rw [← e, getElem!_pos l i hi]
/-- The draw on the stream f at the variances v: its verdict, its values, and their bounds. -/
def Draws (v : ℕ × ℕ) (f : Flow) (good : Bool) (out : List (Std.Array I32 256#usize)) : Prop :=
  let x := Rime.gaussianSample (v.1, 1) (v.2, 1) fun n => fix 136 (read f (136 * n) 136)
  out.length = 11 ∧ (good = true ↔ x.isSome) ∧ (∀ p ∈ out, ∀ y ∈ p.val, |y.val| ≤ bound v.1 1 ∨ |y.val| ≤ bound v.2 1) ∧ ∀ y ∈ x, HoldsPair out y
theorem drawn_spec {s : gauss.Shape} {v : ℕ × ℕ} (h : Gauss.IsShape s (v.1, 1) (v.2, 1) 5 6) (f : Flow) (blocks : Slice (Std.Array U8 136#usize))
    (lb : blocks.val.length = 320) (hb : ∀ n < 320, bytes (blocks.val[n]!).val = read f (136 * n) 136) (out : Slice (Std.Array I32 256#usize))
    (lo : out.val.length = 11) : ramp.drawn s blocks out ⦃ good out' => Draws v f good out'.val ⦄ := by
  unfold ramp.drawn
  simp only [Dr.L_eq, bind_tc_ok]
  step as ⟨one, two, back, s1, s2, s3, s4, s5⟩
  step with Gauss.sample_spec h blocks one two lb (by simpa using s1) (by simp at s2; omega) as ⟨good, one1, two1, hd⟩
  step as ⟨b, hb'⟩
  have ag := Gauss.agrees _ _ _ _ _ _ hd
  have st : Gauss.strings blocks.val = fun n => fix 136 (read f (136 * n.val) 136) := funext fun n => by
    rw [← hb n n.isLt]; rfl
  obtain ⟨l1, l2⟩ := hd.lengths
  have e : (back (one1, two1)).val = one1.val ++ two1.val := (s5 one1 two1 (by simpa using l1)
    (by simp at s2 ⊢; omega)).1
  have get (j : ℕ) (hj : j < 11) : (one1.val ++ two1.val)[j]! = if j < 5 then one1.val[j]! else two1.val[j - 5]! := by
    split_ifs with c
    · rw [getElem!_pos (_ ++ _) j (by simp; omega), List.getElem_append_left (by omega), getElem!_pos one1.val j (by omega)]
    · rw [getElem!_pos (_ ++ _) j (by simp; omega), List.getElem_append_right (by omega), getElem!_pos two1.val _ (by omega)]; simp [l1]
  rw [st] at ag
  rw [e, hb']
  refine ⟨by simp; omega, by rw [ag]; cases good <;> simp, fun p hp y hy => ?_, fun y hy => ⟨by simp; omega, fun j => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
    have hc' : c < 256 := by simpa using hc
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    · have := hd.one_le.2 j (by omega) c hc'
      rw [Gauss.coeff, getElem!_pos one1.val j hj, getElem!_pos _ c hc] at this; exact .inl this
    · have := hd.two_le.2 j (by omega) c hc'
      rw [Gauss.coeff, getElem!_pos two1.val j hj, getElem!_pos _ c hc] at this; exact .inr this
  · rw [ag] at hy
    split_ifs at hy
    · cases hy
      refine ints_of (by simp) fun t => ?_
      have := t.isLt
      rw [get j j.isLt, Pieces.coeff]
      split_ifs with c <;> simp only [Gauss.flat, Gauss.coeff]
      · rw [show (256 * j.val + t.val) / 256 = j.val by omega, show (256 * j.val + t.val) % 256 = t.val by omega]
      · rw [show (256 * (j.val - 5) + t.val) / 256 = j.val - 5 by omega, show (256 * (j.val - 5) + t.val) % 256 = t.val by omega]
    · cases hy
theorem clone_array {T N} (c : core.clone.Clone T) (a : Std.Array T N) (h : ∀ x, c.clone x = ok x) : (core.clone.CloneArray N c).clone a = ok a := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec c a fun x _ => h x); exact e
theorem zeros_spec {T} (c : core.clone.Clone T) (a : T) (n : Usize) (h : c.clone a = ok a) : alloc.vec.from_elem c a n ⦃ v => v.val = List.replicate n.val a ⦄ := by
  step as ⟨v, hv, _⟩; exact hv
theorem head_of (l : String) (s : Slice U8) (e : bytes s.val = label l) (h0 : label l ≠ []) (h1 : (label l).length < 32) :
    mldsa.keccak.Xof.labelled s ⦃ x => Took x 136 24 0x04 (cshakeHead [] (label l)) ⦄ := by
  have hl : s.val.length = (label l).length := by rw [← e, bytes_length]
  exact e ▸ Mldsa.labelled_spec s (fun q => h0 (by rw [← e, q]; rfl)) (by omega)
theorem sample_spec {s : gauss.Shape} {v : ℕ × ℕ} (h : Gauss.IsShape s (v.1, 1) (v.2, 1) 5 6) (l : String) (lab : Slice U8) (e : bytes lab.val = label l)
    (h0 : label l ≠ []) (h1 : (label l).length < 32) (salt root : Digest) (set : U64) (out : Slice (Std.Array I32 256#usize)) (lo : out.val.length = 11) :
    ramp.sample s lab salt set root out ⦃ good out' => Draws v (cshake l (bytes salt.val ++ le 8 set.val ++ bytes root.val)) good out'.val ⦄ := by
  unfold ramp.sample
  step with head_of l lab e h0 h1 as ⟨x, k0⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with Mldsa.with_spec x _ k0 as ⟨y1, k1⟩
  step with Mldsa.with_spec y1 _ k1 as ⟨y2, k2⟩
  step with Mldsa.with_spec y2 _ k2 as ⟨y3, k3⟩
  step with Mldsa.finish_spec y3 k3 as ⟨r, hr⟩
  rw [to_slice_val, to_slice_val, to_slice_val, u64_to_le, List.append_assoc, List.append_assoc, ← List.append_assoc (bytes salt.val),
    ← Four.cshake_eq l h0] at hr
  generalize cshake l _ = f at hr ⊢
  step with Gauss.blocks_spec h as ⟨n, hn⟩
  step with zeros_spec (core.clone.CloneArray 136#usize core.clone.CloneU8) _ n (clone_array _ _ fun _ => rfl) as ⟨b, hb⟩
  have lb : b.val.length = 320 := by rw [hb, List.length_replicate, hn]
  refine spec_bind (Pₘ := fun z : Nc.Blocks => z.val.length = 320 ∧ ∀ k < 320, bytes (z.val.val[k]!).val = read f (136 * k) 136) ?_ fun z hz => ?_
  · unfold ramp.sample_loop
    refine index_loop _ (fun k (z : mldsa.keccak.Stream × Nc.Blocks) => Gives z.1 f (136 * k) ∧ z.2.val.length = 320 ∧
      ∀ j < k, bytes (z.2.val.val[j]!).val = read f (136 * j) 136) _ _ _ _ (by simp) ⟨hr, lb, by simp⟩ ?_ ?_
    · rintro i it it' ⟨t, z⟩ hi e ⟨m1, m2, m3⟩
      have hi : i.val < 320 := by simpa [lb] using hi
      simp only [ramp.sample_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
        Array.to_slice_mut]
      step as ⟨a, back, ea, eb⟩
      step with Mldsa.squeeze_spec t _ m1 as ⟨t', y, g1, g2, g3⟩
      have la : a.to_slice.val.length = 136 := by simp
      rw [la] at g1 g2 g3
      refine ⟨_, rfl, g3, by simpa [eb] using m2, fun j hj => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq]
      by_cases c : j = i.val
      · rw [c, getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; scalar_tac), List.getElem_set_self, Four.back_val _ _ g1, g2]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]; exact m3 j (by omega)
    · rintro it it' ⟨t, z⟩ e ⟨-, m2, m3⟩
      simp only [ramp.sample_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, m2, fun k hk => m3 k (by simpa [lb] using hk)⟩
  · exact drawn_spec h f _ (by simpa using hz.1) (by simpa using hz.2) out lo
theorem root_head (sid : Digest) (G : U64) :
    ramp.root sid G ⦃ x => Took x 136 24 0x04 (cshakeHead [] (label "pingo/key-root") ++ (bytes sid.val ++ le 8 G.val)) ⦄ := by
  unfold ramp.root
  simp only [lift, bind_tc_ok]
  refine spec_bind (head_of "pingo/key-root" _ (by decide) (by decide) (by decide)) fun x k0 => ?_
  step with Mldsa.with_spec x _ k0 as ⟨y1, k1⟩
  refine spec_mono (Mldsa.with_spec y1 _ k1) fun y k2 => ?_
  rwa [to_slice_val, to_slice_val, u64_to_le, List.append_assoc] at k2
/-- The seed at place m of a string of seeds. -/
theorem seed_at (l : List ℕ) (σ : ℕ → Bytes) (hl : ∀ H ∈ l, (σ H).length = 32) (m : ℕ) (hm : m < l.length) :
    (l.flatMap σ).length = 32 * l.length ∧ ((l.flatMap σ).drop (32 * m)).take 32 = σ l[m] := by
  induction l generalizing m with
  | nil => simp at hm
  | cons H l ih =>
    have a := hl H (by simp)
    have len : (l.flatMap σ).length = 32 * l.length := by
      rw [List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun x hx => hl x (by simp [hx])]; simp [mul_comm]
    refine ⟨by simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega, ?_⟩
    cases m with
    | zero => simp [← a]
    | succ m =>
      rw [List.flatMap_cons, List.drop_append, List.drop_of_length_le (by omega), a, show 32 * (m + 1) - 32 = 32 * m by omega]
      exact (ih (fun x hx => hl x (by simp [hx])) m (by simpa using hm)).2
theorem seed_slice (l : List ℕ) (σ : ℕ → Bytes) (hl : ∀ H ∈ l, (σ H).length = 32) (seeds : Slice U8) (hb : bytes seeds.val = l.flatMap σ) (m a b : Usize)
    (hm : m.val < l.length) (ha : a.val = 32 * m.val) (hb' : b.val = 32 * m.val + 32) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ seeds ⦃ s => bytes s.val = σ l[m.val] ⦄ := by
  obtain ⟨h1, h2⟩ := seed_at l σ hl m.val hm
  have : seeds.val.length = 32 * l.length := by rw [← h1, ← hb, bytes_length]
  step as ⟨s, hs, _⟩
  rw [← h2, ← hb, hs, ha, hb', List.slice]; simp [bytes, List.map_take, List.map_drop]
end Rp
open Rp

theorem key_root_spec (k : Keyed ρ) (sid : Digest) (G : U64) (held : Slice U64) (seeds : Slice U8) (hs : bytes sid.val = k.sid)
    (hh : nats held.val = k.held) (hb : bytes seeds.val = k.held.flatMap k.seed) (hl : ∀ H ∈ k.held, (k.seed H).length = 32) (hG : G.val.testBit k.i) :
    key.root sid G held seeds ⦃ r => bytes r.val.val = k.root G.val ⦄ := by
  unfold key.root key.root_loop
  step with root_head sid G as ⟨x, hx⟩
  have lh : held.val.length = k.held.length := by rw [← hh]; simp [nats]
  refine spec_bind (Pₘ := fun y => Took y 136 24 0x04 (cshakeHead [] (label "pingo/key-root") ++
    (k.sid ++ le 8 G.val ++ (k.held.filter fun H => H &&& G.val = G.val).flatMap k.seed))) ?_ fun y hy => ?_
  · refine index_loop _ (fun m y => Took y 136 24 0x04 (cshakeHead [] (label "pingo/key-root") ++
      (k.sid ++ le 8 G.val ++ ((k.held.take m).filter fun H => H &&& G.val = G.val).flatMap k.seed))) _ _ _ _ (by simp) (by simpa [hs] using hx) ?_ ?_
    · rintro m it it' y hm e q
      have hm : m.val < k.held.length := by simpa [lh] using hm
      have ls : seeds.val.length = 32 * k.held.length := by rw [← (seed_at _ _ hl _ hm).1, ← hb, bytes_length]
      have := seeds.property
      simp only [key.root_loop.body, e, bind_tc_ok, lift]
      step as ⟨H, hH⟩
      have eH : k.held[m.val] = H.val := by simp [← hh, nats, hH]
      rw [List.take_succ_eq_append_getElem hm, List.filter_append, eH]
      split_ifs with c
      · have c' : H.val &&& G.val = G.val := by rw [← UScalar.val_and, c]
        step as ⟨a, ha⟩
        step as ⟨a', ha'⟩
        step as ⟨b, hb'⟩
        step with seed_slice _ _ hl seeds hb m a b hm (by omega) (by omega) as ⟨s, es⟩
        step with Mldsa.absorb_spec y s q as ⟨y', q'⟩
        exact ⟨_, rfl, by simpa [c', es, eH] using q'⟩
      · have c' : H.val &&& G.val ≠ G.val := fun q => c (UScalar.eq_of_val_eq (by rw [UScalar.val_and, q]))
        exact (spec_ok _).2 ⟨_, rfl, by simpa [c'] using q⟩
    · rintro it it' y e q
      simp only [key.root_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lh])] at q⟩
  · step with Mldsa.digest64_spec y hy as ⟨a, ha⟩
    simp only [zeroize.Zeroizing.new, spec_ok]
    rw [ha, ← Four.cshake_eq _ (by decide), Keyed.root, Keyed.held, List.filter_filter, List.filter_congr (q := fun H => H &&& G.val = G.val) fun H _ => ?_]
    · rfl
    · by_cases c : H &&& G.val = G.val
      · rw [← c, Nat.testBit_and, Bool.and_eq_true] at hG; simp [c, hG.1]
      · simp [c]

end Refine.Pingo
