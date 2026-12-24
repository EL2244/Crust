import Refine.MoulinHelped.Core.Proof.Gauss.DrawBase
import Refine.MoulinHelped.Proof.Rounding.Base
import Refine.MoulinHelped.Proof.Rounding.Math
open Common MoulinHelped
/-! # Commitments and dithers -/
noncomputable section
namespace Refine.Helped.Audit
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {t : MoulinHelped.Task G}

theorem le_two (c : U16) : bytes (core.num.U16.to_le_bytes c).to_slice.val = le 2 c.val := by simpa using u16_to_le c
theorem cast_two (c : Usize) (hc : c.val < 2 ^ 16) : (UScalar.cast .U16 c).val = c.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hc
theorem seed_commitment_spec (seed nonce : Slice U8) (number : Array U8 2#usize) (c : Usize) (hc : c.val < 2 ^ 16) :
    rounding.seed_commitment (X := X.ext) seed nonce number c ⦃ r =>
      bytes r.val = (X.gOf "seed" [bytes seed.val, bytes nonce.val, bytes number.val, le 2 c.val]).read 0 192 ⦄ := by
  unfold rounding.seed_commitment
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.g_under_spec seed label_seed _) fun s hs => spec_bind (hs.at.bytes 192#usize (by simp)) ?_
  rintro ⟨a, _⟩ ⟨e, -⟩
  refine (spec_ok _).2 (e.trans ?_)
  rw [← cast_two c hc, ← le_two]; simp [parts, Array.make]
/-- What the dithers of the task t read beside their seed. -/
structure DithersAre (d : rounding.Dithers) (t : MoulinHelped.Task G) (sid nu : Bytes) : Prop where
  (session : bytes d.session.val = sid) (salt : bytes d.salt.val = nu) (widths : d.widths.val.map Draw.chainOf = [t.roundingRow.d1, t.roundingRow.d2])
theorem new_spec (s : Sound t) (c : committee.Task) (hp : ClassReads c.params (G.params t.committee)) (hf : c.group.f.val = t.f) (session) :
    rounding.Dithers.new c session ⦃ d => d.session = session ∧ d.salt.val = [] ∧ d.widths.val.map Draw.chainOf = [t.roundingRow.d1, t.roundingRow.d2] ⦄ := by
  unfold rounding.Dithers.new
  have k : G.params t.committee = .c32 := ((s.setup.2 t.committee).2.2.resolve_left fun e => (s.task.2.1.mono s.task.1).ne_empty e).2.2
  have r := Draw.f_range s.setup s.task
  rw [k] at hp
  step as ⟨g, eg⟩
  step with (Draw.narrowed_thin g _ hf r).1 (by rw [← hp.2.2.2.2.2.2.2.2.2.1, eg]; simp [Draw.chainOf, at2]) as ⟨a, ea⟩
  step as ⟨g', eg'⟩
  step with (Draw.narrowed_thin g' _ hf r).2 (by rw [← hp.2.2.2.2.2.2.2.2.2.2, eg']; simp [Draw.chainOf, at2]) as ⟨b, eb⟩
  simp [Array.make, ea, eb, Draw.thin_narrow s.setup s.task]
variable {d : rounding.Dithers} {sid nu : Bytes}
theorem stream_spec (hd : DithersAre d t sid nu) (seed : Slice U8) (number : Array U8 2#usize) (c : Usize) (hc : c.val < 2 ^ 16) (j : U16) :
    rounding.Dithers.stream (X := X.ext) d seed number c j ⦃ s =>
      Opens s (X.gOf "dither" [bytes seed.val, sid, nu, bytes number.val, le 2 c.val, le 2 j.val]) ⦄ := by
  unfold rounding.Dithers.stream
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (X.g_under_spec seed label_dither _) fun s hs => ?_
  rw [← cast_two c hc, ← le_two, ← le_two, ← hd.session, ← hd.salt]
  simpa [parts, Array.make, deref_val] using hs
theorem part_spec (s : Sound t) (hd : DithersAre d t sid nu) (seed : Slice U8) (number : Array U8 2#usize) (c : Usize) (hc : c.val < 2 ^ 16)
    (part : U16) (hp : part.val ≤ 1) : rounding.Dithers.part (X := X.ext) d seed number c part ⦃ v =>
      let g (j : ℕ) := X.gOf "dither" [bytes seed.val, sid, nu, bytes number.val, le 2 c.val, le 2 j]
      ints (show alloc.vec.Vec I64 from v).val = if part.val = 0 then (List.range 1280).map (drawGa g t.roundingRow.d1)
        else (List.range 1536).map (drawGa (after 4 g) t.roundingRow.d2) ⦄ := by
  unfold rounding.Dithers.part
  step as ⟨j0, e0⟩
  refine spec_bind (stream_spec X hd seed number c hc j0) fun s0 h0 => ?_
  step as ⟨i1, e1⟩
  step as ⟨j1, f1⟩
  refine spec_bind (stream_spec X hd seed number c hc j1) fun s1 h1 => ?_
  step as ⟨i2, e2⟩
  step as ⟨j2, f2⟩
  refine spec_bind (stream_spec X hd seed number c hc j2) fun s2 h2 => ?_
  step as ⟨i3, e3⟩
  step as ⟨j3, f3⟩
  refine spec_bind (stream_spec X hd seed number c hc j3) fun s3 h3 => ?_
  have cp : (UScalar.cast .Usize part).val = part.val := by
    simpa only [Std.lift, spec_ok] using UScalar.cast_inBounds_spec .Usize part (by scalar_tac)
  simp only [Std.lift, bind_tc_ok]
  generalize UScalar.cast .Usize part = p at cp ⊢
  step as ⟨g, eg⟩
  have w : Draw.chainOf g = if part.val = 0 then t.roundingRow.d1 else t.roundingRow.d2 := by
    have := congrArg (·[p.val]?) hd.widths
    rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← eg, cp] at this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hp with c | c <;> simpa [c] using this
  have n : (if part = 0#u16 then fips.LEN_L else fips.LEN_K : Result Usize) ⦃ r => r.val = if part.val = 0 then 1280 else 1536 ⦄ := by
    split
    · subst_vars; unfold fips.LEN_L fips.L fips.N; step as ⟨r, e⟩; simp [e]
    · rw [if_neg (by scalar_tac)]; unfold fips.LEN_K fips.K fips.N; step as ⟨r, e⟩; simp [e]
  step with n as ⟨k, ek⟩
  refine spec_mono (Draw.sample_thin (X := X.core) _ g k (f := t.f) (g := fun j => X.gOf "dither"
    [bytes seed.val, sid, nu, bytes number.val, le 2 c.val, le 2 (4 * part.val + j)]) (fun j hj => ?_) (Draw.f_range s.setup s.task)
    (by rw [Draw.thin_narrow s.setup s.task, w]; split <;> simp) (by rw [ek]; split <;> omega)) fun v hv => ?_
  · have : j < 4 := by simpa using hj
    rw [e0] at h0; rw [f1, e1] at h1; rw [f2, e2] at h2; rw [f3, e3] at h3
    interval_cases j
    exacts [h0, h1, h2, h3]
  · rw [hv, ek, w]
    split
    · simp [*]
    · rw [show part.val = 1 by omega]; rfl
/-- The dithers of a candidate, on both parts. -/
theorem of_spec (s : Sound t) (hd : DithersAre d t sid nu) (seed : Slice U8) (number : Array U8 2#usize) {no : ℕ}
    (hn : bytes number.val = le 2 no) (c : Usize) (hc : c.val < 2 ^ 16) : rounding.Dithers.of (X := X.ext) d seed number c ⦃ v =>
      Tab IsZ (show alloc.vec.Vec I64 from v).val 2816 (flat (dithersOf X t.roundingRow sid nu (bytes seed.val) no c.val)) ⦄ := by
  unfold rounding.Dithers.of
  step with part_spec X s hd seed number c hc 0#u16 (by simp) as ⟨a, ha⟩
  step with part_spec X s hd seed number c hc 1#u16 (by simp) as ⟨b, hb⟩
  simp only [hn, if_true] at ha
  simp only [hn, one_ne_zero, if_false] at hb
  have la : a.val.length = 1280 := by simpa using congrArg List.length ha
  have lb : b.val.length = 1536 := by simpa using congrArg List.length hb
  erw [Moulin.secret_deref, bind_tc_ok]
  refine spec_mono (secret_extend _ (fun _ => rfl) a b.deref (by rw [deref_val]; scalar_tac)) fun v e => ?_
  show Tab IsZ v.val (1280 + 1536) _
  rw [e, deref_val]
  refine ((tab_ints ha).congr fun i hi => ?_).append ((tab_ints hb).congr fun i hi => ?_)
  · simp [flat, dithersOf, ditherOf, nth, hi]
  · simp only [flat, dithersOf, ditherOf, nth, Nat.add_sub_cancel_left, if_neg (show ¬ 1280 + i < 1280 by omega),
      dif_pos (show i < 6 * 256 from hi)]
theorem dithers_lt (s : Sound t) (sid nu seed no c) {g : ℕ} (hg : g < 2816) : |flat (dithersOf X t.roundingRow sid nu seed no c) g| < 2 ^ 62 := by
  have hf := Draw.f_range s.setup s.task
  rw [← Draw.thin_narrow s.setup s.task]
  unfold dithersOf
  generalize (fun j => X.gOf "dither" [seed, sid, nu, le 2 no, le 2 c, le 2 j]) = u
  by_cases h : g < 1280
  · simp only [flat, ditherOf, nth, if_pos h, dif_pos (show g < 5 * 256 from h)]
    exact Draw.dither_lt hf u (d := (Draw.thin t.f).d1) (i := g) (by simp) (by omega)
  · simp only [flat, ditherOf, nth, if_neg h, dif_pos (show g - 1280 < 6 * 256 by omega)]
    exact Draw.dither_lt hf (after 4 u) (d := (Draw.thin t.f).d2) (i := g - 1280) (by simp) (by omega)

end Refine.Helped.Audit
