import Refine.SeedEngine.Proof.Setup.Echo.Sort
import Refine.SeedEngine.Proof.Setup.Encapsulate
/-! # The set-up: the digests and the MACs -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {s : setup.Setup} {h : Holder} {u : Entry}
namespace Echo
open Refine.Mldsa (absorb_spec squeeze_spec labelled_spec digest64_spec labelled_eq cshakeHead)

/-- The digest h_U. -/
def hashOf (g : Stock) (u : Entry) : Bytes :=
  digest (if u.cover then "seed-engine/cover-seed" else "seed-engine/setup-seed") (g.key u ++ g.sid ++ le 4 u.set)
abbrev Hashes := zeroize.Zeroizing (alloc.vec.Vec (Array U8 64#usize))
def Hashed (h : Holder) (k : ℕ) (z : Hashes) : Prop :=
  z.val.val.map (fun a => bytes a.val) = ((heldBy h.terms h.me).take k).map (hashOf h.toStock)

theorem hashes_spec (W : Words64) (H : Is s h) (e : Usize) (he : e.val = (heldBy h.terms h.me).length) (z : Hashes) (hz : z.val.val = []) :
    setup.Setup.echo_loop2 ⟨0#usize, e⟩ s z ⦃ s' z' => s' = s ∧ Hashed h e.val z' ⦄ := by
  have hl := heldBy_length H.keys.good h.me
  have M := max64 W
  unfold setup.Setup.echo_loop2
  refine index_loop _ (fun k x => x.1 = s ∧ Hashed h k x.2) _ _ _ _ (by simp) ⟨rfl, by simp [Hashed, hz]⟩ ?_ ?_
  · rintro i it it' ⟨s', z'⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1
    obtain ⟨u, hu⟩ : ∃ u, (heldBy h.terms h.me)[i.val]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have c := H.keys.cover hu
    have el : (if i < alloc.vec.Vec.len s'.keys.sets then ok (Rust.toStr "seed-engine/setup-seed") else ok (Rust.toStr "seed-engine/cover-seed") :
        Result Str) = ok (Rust.toStr (if u.cover then "seed-engine/cover-seed" else "seed-engine/setup-seed")) := by
      cases d : u.cover
      · rw [if_pos (by simpa [UScalar.lt_equiv] using c.2 d)]; rfl
      · rw [if_neg (by simpa [UScalar.lt_equiv, d] using c)]; rfl
    have L : Label (if u.cover then "seed-engine/cover-seed" else "seed-engine/setup-seed") := by
      split
      exacts [label_coverSeed, label_seed]
    have zl : z'.val.val.length ≤ i.val := by
      have := congrArg List.length h2
      simp only [List.length_map, List.length_take] at this
      omega
    simp only [setup.Setup.echo_loop2.body, e, bind_tc_ok, uncurry_apply_pair, el, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with lacking_spec H i hu as ⟨U, hU⟩
    step with key_spec H i hu as ⟨a, back, ha, hb, _⟩
    step with digest_spec _ _ L as ⟨d, hd⟩
    step as ⟨v, hv⟩
    refine ⟨(_, _), rfl, hb, ?_⟩
    rw [Hashed] at h2 ⊢
    rw [List.take_add_one, hu, List.map_append, ← h2]
    simp [hv, hd, hashOf, joined, parts, ha, u32_to_le, hU, H.keys.sid]
  · rintro it it' ⟨s', z'⟩ e hx
    simp only [setup.Setup.echo_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

theorem both_spec (H : Is s h) (e : Usize) (he : e.val = (heldBy h.terms h.me).length) (z : Hashes) {g : Holder}
    (ht : heldBy g.terms g.me = heldBy h.terms h.me) (hz : Hashed g e.val z) (l : Usize) (hl : l.val < 32) (x : mldsa.keccak.Xof) {M}
    (T : Took x 136 24 4 M) : setup.Setup.echo_loop3_loop0 ⟨0#usize, e⟩ s z l x ⦃ y => Took y 136 24 4
      (M ++ ((heldBy h.terms h.me).filter fun u => !u.set.testBit l.val).flatMap (hashOf g.toStock)) ⦄ := by
  rw [Hashed, ht, he, List.take_length] at hz
  have zl : z.val.val.length = (heldBy h.terms h.me).length := by simpa using congrArg List.length hz
  unfold setup.Setup.echo_loop3_loop0
  refine index_loop _ (fun k y => Took y 136 24 4
    (M ++ (((heldBy h.terms h.me).take k).filter fun u => !u.set.testBit l.val).flatMap (hashOf g.toStock))) _ _ _ _
    (by simp) (by simpa using T) ?_ ?_
  · rintro i it it' y hi e hy
    obtain ⟨u, hu⟩ : ∃ u, (heldBy h.terms h.me)[i.val]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    simp only [setup.Setup.echo_loop3_loop0.body, e, bind_tc_ok]
    step with lacking_spec H i hu as ⟨U, hU⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    have bt := bit_test hp hq
    rw [hU] at bt
    rw [List.take_add_one, hu, List.filter_append, List.flatMap_append]
    split
    · rename_i c
      have c : u.set.testBit l.val = false := by
        rw [c] at bt
        cases d : u.set.testBit l.val <;> simp_all
      step as ⟨v, hv⟩
      subst hv
      step as ⟨a, ha⟩
      step as ⟨t, ht⟩
      step with absorb_spec y t hy as ⟨y', hy'⟩
      refine ⟨_, rfl, ?_⟩
      have := congrArg (·[i.val]?) hz
      simp only [List.getElem?_map, hu, List.getElem?_eq_getElem (show i.val < z.val.val.length by omega), Option.map_some,
        Option.some.injEq] at this
      simpa [c, ht, ha, this] using hy'
    · rename_i c
      have c : u.set.testBit l.val = true := by
        cases d : u.set.testBit l.val
        · exact absurd (UScalar.eq_of_val_eq (by simpa [d] using bt)) c
        · rfl
      exact (spec_ok _).2 ⟨_, rfl, by simpa [c] using hy⟩
  · rintro it it' y e hy
    simp only [setup.Setup.echo_loop3_loop0.body, e, bind_tc_ok]
    rw [he, List.take_length] at hy
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

theorem whole (a : Array U8 64#usize) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
/-- The MACs that are due from the holders below k. -/
def dueTo (h : Holder) (k l : ℕ) : Bytes := if l < k ∧ l ≠ h.me then h.mac l l h.me else h.held l

theorem macs_spec (H : Is s h) (n me e : Usize) (hn : n.val = h.n) (hm : me.val = h.me) (he : e.val = (heldBy h.terms h.me).length)
    (z : Hashes) (hz : Hashed h e.val z) (out : alloc.vec.Vec U8) (ho : out.val.length = 32 * (h.n - 1)) :
    setup.Setup.echo_loop3 ⟨0#usize, n⟩ s me e z out ⦃ s' o =>
      Is s' { h with held := fun l => if l = h.me then h.held l else h.mac l l h.me, sealing := h.keeps h.both } ∧
      bytes o.val = (others h.n h.me).flatMap fun l => h.mac l h.me l ⦄ := by
  have hb := H.keys.n_le
  have ml := H.keys.me_lt
  have := usize_big
  unfold setup.Setup.echo_loop3
  refine index_loop _ (fun k x => Is x.1 { h with held := dueTo h k, sealing := keptAt h (fun l => l < k ∧ l ≠ h.me) h.both } ∧ x.2.val.length = 32 * (h.n - 1) ∧
    (bytes x.2.val).take (32 * (others k h.me).length) = (others k h.me).flatMap fun l => h.mac l h.me l) _ _ _ _
    (by simp) ⟨by
      rw [keptAt_none _ _ (by simp)]
      exact H.congr (fun _ _ => rfl) (fun _ _ => rfl) fun l _ => by simp [dueTo], ho, by simp⟩ ?_ ?_
  · rintro l it it' ⟨s', o⟩ hl e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [setup.Setup.echo_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i c
      have c : l.val ≠ h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c
      have hl : l.val < h.n := by omega
      simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole, uncurry_apply_pair, Array.to_slice_mut]
      step with labelled_spec as ⟨x, hx⟩
      have e2 : bytes (Array.make 22#usize [115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8,
        105#u8, 110#u8, 101#u8, 47#u8, 115#u8, 101#u8, 116#u8, 117#u8, 112#u8, 45#u8, 98#u8, 111#u8, 116#u8, 104#u8]).val =
        text "seed-engine/setup-both" := by decide +kernel
      rw [to_slice_val, e2] at hx
      step with both_spec h1 _ he z (g := h) rfl hz l (by omega) x hx as ⟨y, hy⟩
      step with digest64_spec y hy as ⟨d, hd⟩
      rw [labelled_eq _ _ (by decide +kernel)] at hd
      have hd : bytes d.val = h.both l.val := hd
      have cb : (UScalar.cast_fromBool .Usize (decide (l > me))).val = if h.me < l.val then 1 else 0 := by
        rw [← hm]
        by_cases q : me.val < l.val
        · rw [if_pos q, decide_eq_true (by simpa using q)]; simp
        · rw [if_neg q, decide_eq_false (by simpa using q)]; simp
      step as ⟨i1, hi1⟩
      · rw [cb]; split <;> omega
      have i1e : i1.val = (others l.val h.me).length := by rw [hi1, cb, others_length]; split <;> omega
      have i1l : i1.val + 1 ≤ h.n - 1 := by rw [hi1, cb]; split <;> omega
      step as ⟨a, ha⟩
      step with tape_spec h1.keys l hl c label_echo as ⟨st, G⟩
      step as ⟨a', ha'⟩
      step as ⟨t, back, t1, t2, t3⟩
      step with squeeze_spec st t G as ⟨_, w, w1, w2, _⟩
      step with tape_spec h1.keys l hl c label_echo as ⟨st', G'⟩
      have := h1.held_length
      step as ⟨k, back', k1, k2⟩
      step with squeeze_array st' k G' as ⟨_, r, r1, _⟩
      subst k2
      step with echoes_spec (setHeld h1 l (k.from_slice r)) (g := h) rfl l hl c d hd (p' := fun m => m < l.val + 1 ∧ m ≠ h.me)
        fun m _ => by omega as ⟨s2, I⟩
      have tl : t.val.length = 32 := by rw [show t.val.length = t.length from rfl, t2]; omega
      have j2 : ∀ p q : Usize, joined (Array.make 2#usize [(Array.make 2#usize [UScalar.cast .U8 p, UScalar.cast .U8 q]).to_slice,
          d.to_slice]).to_slice = le 1 p.val ++ le 1 q.val ++ h.both l.val := fun p q => by
        simp [joined, parts, ← byte_cast, hd]
      rw [j2, hm, tl] at w2
      rw [j2, hm] at r1
      have ov : (back w).val = o.val.setSlice! a.val w.val := by rw [t3]; simp [alloc.vec.Vec.setSlice!]; rfl
      refine ⟨(_, _), rfl, ?_, by dsimp only; rw [ov, List.length_setSlice!, h2], ?_⟩
      · refine I.congr (fun _ _ => rfl) (fun _ _ => rfl) fun m _ => ?_
        dsimp only
        by_cases q : m = l.val
        · subst q
          rw [Function.update_self, dueTo, if_pos ⟨by omega, c⟩, r1]; rfl
        · rw [Function.update_of_ne q, dueTo, dueTo]
          have : m < l.val + 1 ↔ m < l.val := by omega
          simp only [this]
      · dsimp only
        have wl : w.val.length = 32 := w1.trans tl
        rw [others_succ, if_neg c, List.flatMap_append, ← h3, ov, List.setSlice!, List.length_append, ← i1e, ← bytes_take, ← bytes_take,
          min_eq_left (by omega), List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega),
          List.take_length, bytes_append, w2, ha]
        simp [Stock.mac]
    · rename_i c
      have c : l.val = h.me := by rw [← hm]; simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 ⟨_, rfl, (h1.rekept (g := h) rfl fun m _ => ⟨by omega, fun _ => rfl⟩).congr (fun _ _ => rfl) (fun _ _ => rfl)
        fun m _ => ?_, h2, ?_⟩
      · have : (m < l.val + 1 ∧ m ≠ h.me) ↔ (m < l.val ∧ m ≠ h.me) := by omega
        simp only [dueTo, this]
      · rwa [others_succ, if_pos c, List.append_nil]
  · rintro it it' ⟨s', o⟩ e ⟨h1, h2, h3⟩
    simp only [setup.Setup.echo_loop3.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3
    rw [hn] at h1 h3
    rw [List.take_of_length_le (by rw [bytes_length, h2, others_length, if_pos ml])] at h3
    rw [keeps_eq]
    refine (spec_ok _).2 ⟨_, rfl, (h1.rekept (g := h) rfl fun m hm => ⟨and_iff_right hm, fun _ => rfl⟩).congr (fun _ _ => rfl)
      (fun _ _ => rfl) fun m hm => ?_, h3⟩
    have hm : m < h.n := hm
    by_cases q : m = h.me <;> simp [dueTo, q, hm]

end Echo
end Refine.SeedEngine.Proof.Setup
