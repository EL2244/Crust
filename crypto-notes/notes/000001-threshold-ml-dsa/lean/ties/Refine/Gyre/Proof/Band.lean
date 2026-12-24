import Refine.Gyre.Proof.BandScalar
import Refine.Gyre.Proof.Apply
/-! # The band, its masks and the verdict, on flat vectors -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre.Band (Inside verdict)

/-- The first 1,536 words are the high bits `W`. -/
def Highs (l : List U32) (W : ℕ → ZMod 16) : Prop := 1536 ≤ l.length ∧ ∀ k < 1536, (l[k]!).val = (W k).val
/-- The first 1,536 words are the small whole numbers `e`. -/
def Ints (l : List I64) (e : ℕ → ℤ) : Prop := 1536 ≤ l.length ∧ ∀ k < 1536, (l[k]!).val = e k ∧ |e k| ≤ 2 ^ 40
/-- `z` lists the places below `n` that meet `p`, in rising order. -/
def Lists (z : List Usize) (n : ℕ) (p : ℕ → Prop) : Prop := z.map (·.val) = (List.range n).filter fun i => decide (p i)
variable {z : List Usize} {n : ℕ} {p : ℕ → Prop}
theorem Lists.length_le (h : Lists z n p) : z.length ≤ n := by
  have := congrArg List.length h
  rw [List.length_map] at this
  exact this.trans_le ((List.length_filter_le _ _).trans (List.length_range).le)
theorem Lists.skip (h : Lists z n p) (hp : ¬ p n) : Lists z (n + 1) p := by
  unfold Lists at *; rw [List.range_succ, List.filter_append, ← h]; simp [hp]
theorem Lists.add (h : Lists z n p) {i : Usize} (e : i.val = n) (hp : p n) : Lists (z ++ [i]) (n + 1) p := by
  unfold Lists at *; rw [List.range_succ, List.filter_append, ← h]; simp [hp, e]
theorem Lists.lt (h : Lists z n p) {i : ℕ} (hi : i < z.length) : (z[i]!).val < n := by
  have : (z[i]!).val ∈ z.map (·.val) := List.mem_map.2 ⟨_, getElem!_pos z i hi ▸ List.getElem_mem hi, rfl⟩
  rw [h] at this
  exact List.mem_range.1 (List.mem_of_mem_filter this)
theorem Lists.nodup (h : Lists z n p) : (z.map (·.val)).Nodup := h ▸ List.nodup_range.filter _
theorem read_any {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem read_place (s : alloc.vec.Vec Usize) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) s i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem push_place {s : alloc.vec.Vec Usize} (h : Lists s.val n p) {i : Usize} (e : i.val = n) (hp : p n) (hn : n < 2 ^ 20) :
    alloc.vec.Vec.push s i ⦃ r => Lists r.val (n + 1) p ⦄ := by
  have := h.length_le
  step as ⟨r, hr⟩
  rw [hr]; exact h.add e hp
theorem Is.wide {x : U32} {v : Fq} (h : Is x v) : (UScalar.hcast .I64 x).val = v.val ∧ v.val < 8380417 :=
  ⟨by rw [hcast_val, h.val], ZMod.val_lt v⟩

variable {d w1 psi : Slice U32} {e : Slice I64} {D P : ℕ → Fq} {W : ℕ → ZMod 16} {E : ℕ → ℤ}
/-- The places in doubt. -/
def DoubtZ (P : ℕ → Fq) (i : ℕ) : Prop := ¬ (Inside ((P i).val - 8 * 32767) ∧ Inside (P i).val)
def DoubtR (D P : ℕ → Fq) (W : ℕ → ZMod 16) (E : ℕ → ℤ) (k : ℕ) : Prop :=
  ¬ ∃ b, verdict (D k) (W k) (E k) ((P (1280 + k)).val - 16 * 8191) = some b ∧ verdict (D k) (W k) (E k) (P (1280 + k)).val = some b
theorem read_verdict (hd : Reads d.val 1536 D) (hw : Highs w1.val W) (he : Ints e.val E) {k : Usize} (hk : k.val < 1536)
    {β : Type} (f : U32 → U32 → I64 → Result β) {Q : β → Prop}
    (h : ∀ a b c, (∀ x : I64, |x.val| ≤ 2 ^ 40 → band.verdict a b c x ⦃ o => o = verdict (D k.val) (W k.val) (E k.val) x.val ⦄) →
      f a b c ⦃ Q ⦄) :
    (do let a ← Slice.index_usize d k; let b ← Slice.index_usize w1 k; let c ← Slice.index_usize e k; f a b c) ⦃ Q ⦄ := by
  refine spec_bind (read_slice hd rfl hk) fun a ha => spec_bind (read_any w1 k (by have := hw.1; omega)) fun b hb =>
    spec_bind (read_any e k (by have := he.1; omega)) fun c hc => h a b c fun x hx => ?_
  have h1 := he.2 _ hk
  rw [← hc] at h1
  rw [← h1.1]
  exact verdict_spec ha (hb ▸ hw.2 _ hk) c x (h1.1 ▸ h1.2) hx
theorem of_spec (hd : Reads d.val 1536 D) (hw : Highs w1.val W) (he : Ints e.val E) (hp : Reads psi.val 2816 P) :
    band.Band.of d w1 e psi ⦃ b => Lists b.z.val 1280 (DoubtZ P) ∧ Lists b.r.val 1536 (DoubtR D P W E) ⦄ := by
  unfold band.Band.of band.Band.of_loop0 band.Band.of_loop1
  have h1 := N1_val; have h2 := N2_val
  have m1 : band.MASK_BITS.val = 15 := by unfold band.MASK_BITS; rfl
  have m2 : band.MASK2_BITS.val = 13 := by unfold band.MASK2_BITS; rfl
  step as ⟨i, ei⟩
  have ei : i.val = 32768 := by rw [ei, m1]; simp [I64.size, I64.numBits, Int.bmod_def, Int.shiftLeft_eq]
  step as ⟨top, et⟩
  step as ⟨i', ei'⟩
  have ei' : i'.val = 8192 := by rw [ei', m2]; simp [I64.size, I64.numBits, Int.bmod_def, Int.shiftLeft_eq]
  step as ⟨top2, et2⟩
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec Usize) => Lists z.val k (DoubtZ P))
    (fun z => Lists z.val 1280 (DoubtZ P)) _ _ _ (by simp) rfl ?_ ?_) fun z hz => ?_
  · intro k it it' z hk en h
    simp only [band.Band.of_loop0.body, en, bind_tc_ok, lift]
    refine spec_bind (read_slice hp rfl (by omega)) fun y hy => ?_
    obtain ⟨y1, y2⟩ := hy.wide
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e3 : i3.val = (P k.val).val - 8 * 32767 := by omega
    refine spec_bind (inside_spec i3) fun b hb => ?_
    rw [e3] at hb
    split
    · refine spec_bind (inside_spec _) fun b1 hb1 => ?_
      rw [y1] at hb1
      split
      · exact (spec_ok _).2 ⟨_, rfl, h.skip (not_not.2 ⟨hb.1 ‹_›, hb1.1 ‹_›⟩)⟩
      · exact spec_bind (push_place h rfl (fun c => ‹¬ b1 = true› (hb1.2 c.2)) (by omega)) fun z' hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    · exact spec_bind (push_place h rfl (fun c => ‹¬ b = true› (hb.2 c.1)) (by omega)) fun z' hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' z en h
    simp only [band.Band.of_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1 ▸ h⟩
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec Usize) => Lists z.val k (DoubtR D P W E))
    (fun z => Lists z.val 1536 (DoubtR D P W E)) _ _ _ (by simp) rfl ?_ ?_) fun r hr => (spec_ok _).2 ⟨hz, hr⟩
  · intro k it it' z hk en h
    simp only [band.Band.of_loop1.body, en, bind_tc_ok, lift]
    step as ⟨j, ej⟩
    refine spec_bind (read_slice hp (k := 1280 + k.val) (by omega) (by omega)) fun y hy => ?_
    obtain ⟨y1, y2⟩ := hy.wide
    refine read_verdict hd hw he (by omega) _ fun a b c hv => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have e6 : i6.val = (P (1280 + k.val)).val - 16 * 8191 := by omega
    refine spec_bind (hv i6 (abs_le.2 (by omega))) fun least hl => read_verdict hd hw he (by omega) _ fun a b c hv => ?_
    refine spec_bind (hv _ (abs_le.2 (by omega))) fun great hg => ?_
    rw [e6] at hl; rw [y1] at hg
    have hD : DoubtR D P W E k.val ↔ ¬ ∃ b, least = some b ∧ great = some b := by rw [hl, hg]; rfl
    clear hl hg
    cases least with
    | none =>
      refine spec_bind (push_place h rfl (hD.2 ?_) (by omega)) fun z' hz => (spec_ok _).2 ⟨_, rfl, hz⟩
      rintro ⟨b, hb, -⟩; cases hb
    | some l =>
      have hne : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqBool)
          (some l) great ⦃ b => b = true ↔ some l ≠ great ⦄ := by
        unfold core.cmp.PartialEq.ne.trait_default
        cases great <;> 
          simp [core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqBool.eq]
      refine spec_bind hne fun b1 hb1 => ?_
      split
      · refine spec_bind (push_place h rfl (hD.2 ?_) (by omega)) fun z' hz => (spec_ok _).2 ⟨_, rfl, hz⟩
        rintro ⟨b, e1, e2⟩; exact hb1.1 ‹_› (e1.trans e2.symm)
      · exact (spec_ok _).2 ⟨_, rfl, h.skip fun c => hD.1 c ⟨l, rfl, (not_not.1 (mt hb1.2 ‹_›)).symm⟩⟩
  · intro it it' z en h
    simp only [band.Band.of_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2 ▸ h⟩
end Refine.Gyre
