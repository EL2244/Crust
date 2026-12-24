import Refine.LargeEngine.Proof.Supply.Sizes
import Refine.LargeEngine.Proof.Supply.Gather
import Refine.LargeEngine.Proof.Weighs
/-! Deal on pair keys. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {p : Pool} [L : HeldLaws H p.ρ] (hp : p.Ok)

theorem held {ρ : Ring} [L : HeldLaws H ρ] {x : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ x g) : H.hold x ⦃ d => IsData d (some (ρ, g)) ⦄ :=
  spec_mono (L.hold x) fun _ hd => (hd.2 g).2 h
theorem block_iff {a w j c : ℕ} (hc : c < w) : a = j * w + c ↔ a / w = j ∧ a % w = c := by
  refine ⟨fun e => ?_, fun ⟨e, e'⟩ => by rw [← e, ← e', Nat.div_add_mod']⟩
  rw [e, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]; simp
/-- x with the first k planes of holder j taken from y. -/
def swapped (w : ℕ) (x : Grid) (j k : ℕ) (y : ℕ → ℕ → ℤ) : Grid := ⟨x.planes, x.count, fun a => if a / w = j ∧ a % w < k then y a else x.val a⟩
theorem swapped_succ {w j k : ℕ} (hk : k < w) (x : Grid) (y : ℕ → ℕ → ℤ) (a i : ℕ) :
    ((swapped w x j k y).setPlane (j * w + k) (y (j * w + k))).val a i = (swapped w x j (k + 1) y).val a i := by
  have := block_iff (a := a) (j := j) hk
  rw [setPlane_val]
  split
  · rename_i e; simp [swapped, this.1 e, ← e]
  · exact congrFun (if_congr (by omega) rfl rfl) i
theorem swapped_at {w j k : ℕ} (hk : k < w) (x : Grid) (y : ℕ → ℕ → ℤ) : (swapped w x j k y).val (j * w + k) = x.val (j * w + k) := by
  simp [swapped, (block_iff hk).1 rfl]
include hp
/-- The values that the points of the others give. -/
theorem covered_spec (ne : p.ρ ≠ .Huge) {x : Planes Self (UScalar ty)} {c : Grid} {me : ℕ} (hx : Holds p.ρ x (c.without p.ρ me))
    (e : c.planes = p.t.n.val * coords p.ρ) {α : Type} (f : Planes Self (UScalar ty) → Result α) (P : α → Prop)
    (hf : ∀ v, Holds p.ρ v (p.covered me c) → f v ⦃ P ⦄) :
    (do let v ← supply.all_weights H.BaseInst p.t
        let m ← supply.reader H.BaseInst p.t v.deref
        let values ← base.Matrix.times H.BaseInst m x
        f values) ⦃ P ⦄ := by
  have := L.toLaws
  have t := sizes hp.1
  have w := (weighs_holds H.BaseInst p.ρ p.t hp.1).2.2 ne
  refine spec_bind w.2.1 fun v hv => spec_bind (w.2.2 v.deref _ p.t.n.val (by simpa using hv) (allWeights_length _ _) (by omega) (by omega)) fun m hm =>
    spec_bind (Matrix.times_spec _ m _ hm.1 x _ hx ?_) hf
  simp only [reader, expand_cols, allWeights_length, Nat.mul_div_cancel_left _ t.2.1]
  exact e
/-- The first k planes of x as columns of dealer j. -/
theorem columns_loop (body) {d : supply.Dealt Self (UScalar ty)} {g h : Grid} (j k : Usize) (x : Planes Self (UScalar ty)) (hx : Holds p.ρ x h)
    (hd : IsDealt d p (coords p.ρ) g) (hj : j.val < p.t.n.val) (hk : k.val ≤ coords p.ρ) (hk' : k.val ≤ h.planes) (hj' : 0 < k.val → p.Deals j.val)
    (hw : h.count = p.words) (hb : ∀ it s, body (it, s) = do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (done s)
      | some c => do
        let y ← Planes.plane H.BaseInst x c
        let s' ← supply.Dealt.add H.BaseInst s p.t j c y
        ok (cont (it', s'))) :
    loop body (⟨0#usize, k⟩, d) ⦃ r => IsDealt r p (coords p.ρ) (p.add g j.val (h.rows 0 k.val)) ⦄ := by
  have := L.toLaws
  refine index_loop _ (fun c (s : supply.Dealt _ _) => IsDealt s p (coords p.ρ) (p.add g j.val (h.rows 0 c))) _ _ _ _ (by simp)
    (dealt_congr hd rfl rfl fun a l _ => add_zero_planes p g _ h a l) ?_ ?_
  · rintro c it it' s hc nx hs
    simp only [hb, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (Planes.plane_spec _ x h hx c (by omega)) fun y hy =>
      spec_bind (add_next _ hp j c hs hj (hj' (by omega)) (by omega) y (hw ▸ hy)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' s nx hs
    simp only [hb, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem swap_spec {x y : Planes Self (UScalar ty)} {g c : Grid} (d : supply.Dealt Self (UScalar ty)) (hx : Holds p.ρ x g) (hy : Holds p.ρ y c)
    (e₁ : g.planes = p.t.n.val * coords p.ρ) (e₂ : c.planes = g.planes) (e₃ : c.count = g.count) (me w : Usize) (hme : me.val < p.t.n.val)
    (hw : w.val = coords p.ρ) : supply.on_pairs_loop0 H ⟨0#usize, w⟩ me w (x, d) y ⦃ (x', d') y' => d' = d ∧
      Holds p.ρ x' ⟨g.planes, g.count, fun k => if k / coords p.ρ = me.val then c.val k else g.val k⟩ ∧ Holds p.ρ y' (c.without p.ρ me.val) ⦄ := by
  have := L.toLaws
  have := Calls.wide
  have := hx.caps.1
  unfold supply.on_pairs_loop0
  refine index_loop _ (fun k (s : (Planes _ _ × supply.Dealt _ _) × Planes _ _) => s.1.2 = d ∧ Holds p.ρ s.1.1 (swapped (coords p.ρ) g me.val k c.val) ∧
    Holds p.ρ s.2 (swapped (coords p.ρ) c me.val k fun _ _ => 0)) _ _ _ _ (by simp)
    ⟨rfl, holds_eq hx rfl rfl fun _ _ _ _ => by simp [swapped], holds_eq hy rfl rfl fun _ _ _ _ => by simp [swapped]⟩ ?_ ?_
  · rintro k it it' ⟨⟨u, e⟩, v⟩ hk nx ⟨rfl, a1, a2⟩
    rw [hw] at hk
    have lt : me.val * coords p.ρ + k.val < g.planes := e₁ ▸ index_lt hme hk
    have : me.val * w.val < 2 ^ 16 := by rw [hw]; omega
    simp only [supply.on_pairs_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    rw [hw] at hi
    step as ⟨i1, h1⟩
    refine spec_bind (Planes.plane_mut_spec _ _ _ a1 i1 (by simp only [swapped]; omega)) fun ⟨s, back⟩ ⟨hs, hb⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨i2, h2⟩
    rw [hw] at h2
    step as ⟨i3, h3⟩
    refine spec_bind (Planes.plane_spec _ _ _ a2 i3 (by simp only [swapped]; omega)) fun s1 hs1 =>
      spec_bind (copy_plane _ s s1 hs (e₃ ▸ hs1)) fun s2 hs2 => ?_
    step as ⟨i4, h4⟩
    rw [hw] at h4
    step as ⟨i5, h5⟩
    refine spec_bind (Planes.plane_mut_spec _ _ _ a2 i5 (by simp only [swapped]; omega)) fun ⟨s3, back'⟩ ⟨hs3, hb'⟩ =>
      spec_bind L.zero fun z hz => spec_bind (clear_plane _ s3 hz hs3.length) fun s4 hs4 =>
      (spec_ok _).2 ⟨((_, _), _), rfl, rfl, holds_eq (hb _ _ hs2) rfl rfl fun a _ l _ => ?_, holds_eq (hb' _ _ hs4) rfl rfl fun a _ l _ => ?_⟩
    · rw [h1, hi, h3, h2, swapped_at hk]; exact swapped_succ hk g _ a l
    · rw [h5, h4]; exact swapped_succ hk c (fun _ _ => 0) a l
  · rintro it it' ⟨⟨u, e⟩, v⟩ nx ⟨rfl, a1, a2⟩
    have m (a : ℕ) := Nat.mod_lt a (coords_pos p.ρ)
    simp only [supply.on_pairs_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, holds_eq a1 rfl rfl fun a _ l _ => by simp [swapped, hw, m], holds_eq a2 rfl rfl fun a _ l _ => ?_⟩
    simp only [swapped, Grid.without, hw, m, and_true]
    split <;> rfl
omit L in
/-- The zero cover of lifted bits. -/
theorem zeroCover_spec [Fact Words64] (ne : p.ρ ≠ .Q) (fr : Framing p.t) (count first me : Usize) (hc : count.val = p.count) (hf : first.val = p.first)
    (hme : me.val < p.t.n.val) {a : Planes base.Bit U64} {d : supply.Dealt base.Bit U64} {x : Grid × Grid × Taps} {s : Taps} (fit : s.Fit p.t)
    (hx : Pool.read { p with ρ := .Bit } me.val s = some x) (ha : Holds .Bit a x.1) (hd : IsDealt d { p with ρ := .Bit } (coords .Bit) x.2.1)
    {v : Planes base.Bit U64} {values : Grid} (hv : Holds .Bit v (parity p.ρ values)) (e₁ : values.planes = p.t.slots.val * lanes p.ρ)
    (e₂ : values.count = p.words) {out : text.Text} {l : Bits} (ho : Wrote out l) (hl : l.length < 2 ^ 59 + 2 ^ 58) (without : U64) :
    supply.list base.Bit.Insts.Large_engineBaseBaseU64 p.t me (a, d) (.Zero false, some v) out without ⦃ (c, _) out' =>
      let y := Pool.list { p with ρ := .Bit } me.val x.1 x.2.1 (.Zero false) (some (parity p.ρ values))
      Holds .Bit c y.1 ∧ Wrote out' (l ++ y.2.2) ⦄ := by
  have r := read_shape (p := { p with ρ := .Bit }) fit hx
  have : Laws base.Bit.Insts.Large_engineBaseBaseU64 ({ p with ρ := .Bit } : Pool).ρ := lawsBit
  refine spec_mono (list_spec (p := { p with ρ := .Bit }) _ (bits_ok hp) me hme (values := some (parity p.ρ values)) without fr (by simp [InUse]) ha hd hv
    r.2.1 (fun _ => ⟨(sized (bits_ok hp)).words.trans (by norm_num), ?_, ?_⟩) ho hl) fun ⟨⟨c, u⟩, o⟩ h => ⟨h.1, h.2.2⟩
  · rintro _ ⟨⟩; exact ⟨r.1, r.2.1⟩
  · rintro _ ⟨⟩
    refine ⟨e₁.trans ?_, e₂.trans (bits_words ne).symm⟩
    rw [show Frame.given _ _ = unknowns p.t .Bit (.Wire .Lanes) [] from rfl, lanes_length]
    cases hρ : p.ρ <;> first | rfl | exact absurd hρ ne
theorem pairs_spec (code : Code) (hc : CodeOk p.t.slots.val code) (hρ : ringOf code = p.ρ) (fr : Framing p.t) (count first me : Usize)
    (ec : count.val = p.count) (ef : first.val = p.first) (hme : me.val < p.t.n.val) {st : supply.Streams} {s : Taps} (hs : IsStreams st s)
    (fit : s.Fit p.t) {out : text.Text} {l : Bits} (ho : Wrote out l) (hl : l.length < 2 ^ 59) (without : U64) {y} (hy : p.onPairs me.val code s = some y) :
    supply.on_pairs H (p.t, me) st (code, count, first) out without ⦃ r st' out' =>
      AreData r.val y.1 ∧ Wrote out' (l ++ y.2.1) ∧ IsStreams st' y.2.2 ⦄ := by
  have := L.toLaws
  have W : Fact Words64 := ⟨L.words64⟩
  have use := hρ ▸ kind_in_use hc
  have cap : p.words < 2 ^ 44 := (sized hp).words.trans (by norm_num)
  have := hp.2.2.1
  simp only [Pool.onPairs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
  obtain ⟨x, hx, hy⟩ := hy
  have r := read_shape fit hx
  have plain (κ) : Frame.Feeds ⟨p.t, κ, (me.val + 1) % p.t.n.val⟩ p.ρ (some x.1) none p.words :=
    ⟨cap, by rintro _ ⟨⟩; exact ⟨r.1, r.2.1⟩, by simp⟩
  unfold supply.on_pairs
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  refine spec_bind (read_spec _ hp count first me ec ef hme hs fit hx) fun ⟨⟨a, d⟩, st1⟩ ⟨ha, hd, hs1⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  rcases code with ⟨ρ, sh⟩ | ρ | ⟨ρ, b⟩ | ρ <;>
    simp only [Option.pure_def, Option.some.injEq, Option.bind_eq_some_iff, kindOf] at hy use ⊢
  · subst hy
    exact spec_bind (list_spec _ hp me hme (values := none) (v := none) without fr use ha hd trivial r.2.1 (fun _ => plain _) ho (by omega))
      fun ⟨⟨u, _⟩, o⟩ ⟨h1, _, h3⟩ => spec_bind (held H h1) fun e he => by
        simpa [lift, Array.to_slice, Array.make, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, AreData, he] using ⟨h3, hs1⟩
  · obtain ⟨c, hc', rfl⟩ := hy
    have r' := read_shape r.2.2.2.1 hc'
    refine spec_bind (read_spec _ hp count first me ec ef hme hs1 r.2.2.2.1 hc') fun ⟨⟨a', d'⟩, st2⟩ ⟨ha', hd', hs2⟩ =>
      spec_bind (swap_spec H hp d ha ha' r.1 (r'.1.trans r.1.symm) (r'.2.1.trans r.2.1.symm) me w hme hw) fun ⟨⟨a1, d1⟩, c1⟩ ⟨e, h1, h2⟩ => ?_
    subst e
    simp only [Std.uncurry_apply_pair]
    refine covered_spec H hp use h2 r'.1 _ _ fun v hv => spec_bind (list_spec _ hp me hme (values := some (p.covered me.val c.1)) (v := some v) without fr use
      h1 hd hv r.2.1 (fun _ => ⟨cap, fun _ h => Option.some.inj h ▸ ⟨r.1, r.2.1⟩, fun _ h => Option.some.inj h ▸ ⟨(lanes_length _ _ []).symm, r'.2.1⟩⟩) ho (by omega))
      fun ⟨⟨u, own⟩, o⟩ ⟨h3, h4, h5⟩ => spec_bind (deals_spec _ hp hd'.sizes.2.1 hd'.sizes.2.2 me hme) fun b hb => ?_
    have ls := list_shape (me := me.val) hp ⟨x.1.planes, x.1.count, fun k => if k / coords p.ρ = me.val then c.1.val k else x.1.val k⟩ .Gate
      (some (p.covered me.val c.1)) r.2.2.1
    dsimp only at ls
    rw [list_planes hp fr use, gate_length] at ls
    generalize p.list me.val _ x.2.1 .Gate _ = y at h3 h4 h5 ls ⊢
    refine spec_bind (Pₘ := fun k : Usize => k.val = if p.Deals me.val then coords p.ρ else 0) (by split <;> simp [← hb, *]) fun k hk => ?_
    refine spec_bind (columns_loop H hp _ me k own h4 hd' hme (by rw [hk]; split <;> omega) (by rw [hk, ls.2.2.2.2]; split <;> omega)
      (fun h => by rw [hk] at h; split at h <;> [assumption; omega]) ls.2.2.1 fun _ _ => rfl) fun d2 hd2 => ?_
    have hd2 : IsDealt d2 p (coords p.ρ) (if p.Deals me.val then p.add c.2.1 me.val y.2.1 else c.2.1) := by
      split
      · rename_i h
        rwa [hk, if_pos h, ← (ls.2.2.2.2.trans (if_pos h)), add_rows, ls.2.2.2.2.trans (if_pos h)] at hd2
      · rename_i h
        rw [hk, if_neg h] at hd2
        exact dealt_congr hd2 rfl rfl fun a l _ => (add_zero_planes ..).symm
    exact spec_bind (held H h3) fun e he => spec_bind (mix_spec _ hp hd2 without) fun m hm => spec_bind (held H hm) fun e' he' => by
      simpa [lift, Array.to_slice, Array.make, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, AreData, he, he'] using ⟨h5, hs2⟩
  · subst hy
    exact spec_bind (list_spec _ hp me hme (values := none) (v := none) without fr use ha hd trivial r.2.1 (fun _ => plain _) ho (by omega))
      fun ⟨⟨u, _⟩, o⟩ ⟨h1, _, h3⟩ => spec_bind (held H h1) fun e he => by
        simpa [lift, Array.to_slice, Array.make, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, AreData, he] using ⟨h3, hs1⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    have ne : p.ρ ≠ .Q := by rw [← hρ]; rcases hc with rfl | rfl <;> simp [ringOf]
    simp only [Pool.zeroCover, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hz
    obtain ⟨x', hx', rfl⟩ := hz
    have ls := list_shape (me := me.val) hp x.1 (.Wire .Lanes) none r.2.2.1
    dsimp only at ls
    rw [list_planes hp fr use, lanes_length, ite_self] at ls
    have : Laws base.Bit.Insts.Large_engineBaseBaseU64 ({ p with ρ := .Bit } : Pool).ρ := lawsBit
    exact spec_bind (list_spec _ hp me hme (values := none) (v := none) without fr use ha hd trivial r.2.1 (fun _ => plain _) ho (by omega))
      fun ⟨⟨u, v⟩, o⟩ ⟨h1, h2, h3⟩ => spec_bind (read_spec (p := { p with ρ := .Bit }) _ (bits_ok hp) count first me ec ef hme hs1 r.2.2.2.1 hx')
      fun ⟨⟨a', d'⟩, st2⟩ ⟨ha', hd', hs2⟩ => spec_bind (parity_spec _ v _ h2) fun q hq =>
      spec_bind (zeroCover_spec hp ne fr count first me ec ef hme r.2.2.2.1 hx' ha' hd' hq ls.2.2.2.2 ls.2.2.1 h3
        (by have := ls.2.2.2.1; rw [List.length_append]; omega) without) fun ⟨⟨c, _⟩, o'⟩ ⟨h4, h5⟩ => spec_bind (held H h1) fun e he => by
        simpa [lift, Array.to_slice, Array.make, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, AreData, he, show IsData (.Bit c) (some (.Bit, _)) from h4]
          using ⟨by simpa using h5, hs2⟩

end Refine.LargeEngine.Proof.Supply
