import Refine.LargeEngine.Proof.Side.Small
import Refine.LargeEngine.Proof.Rows.Kit
import Refine.LargeEngine.Proof.Program.Kit
/-! # The calls of rows.rs that keep no state -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

theorem read_eq (a b : Read) : check.rows.Read.Insts.CoreCmpPartialEqRead.eq a b = ok (decide (a = b)) := by
  unfold check.rows.Read.Insts.CoreCmpPartialEqRead.eq
  rcases a with _ | a | ⟨a, _ | a'⟩ | a | a | _ <;> rcases b with _ | b | ⟨b, _ | b'⟩ | b | b | _ <;>
    simp [read_discriminant, Read.read_discriminant, Std.lift, core.cmp.impls.PartialEqUsize.eq, Build.shapeEq,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  all_goals by_cases e : a = b <;> simp [e]
theorem place_of_spec [Fact Words64] (reads : Slice Read) (r : Read) :
    check.rows.place_of reads r ⦃ k => (k.val = reads.val.length ∧ r ∉ reads.val) ∨ reads.val[k.val]? = some r ⦄ := by
  unfold check.rows.place_of check.rows.place_of_loop
  refine loop.spec_decr_nat (fun k => reads.val.length - k.val) (fun k => k.val ≤ reads.val.length ∧ r ∉ reads.val.take k.val) _ _ _ ?_ (by simp)
  rintro k ⟨h1, h2⟩
  unfold check.rows.place_of_loop.body
  dsimp only
  split
  · have lt : k.val < reads.val.length := by scalar_tac
    step as ⟨x, hx⟩
    rw [ne_of_eq check.rows.Read.Insts.CoreCmpPartialEqRead (read_eq x r)]
    by_cases e : x = r
    · simp [e, ← hx, lt]
    · simp only [e, decide_false, Bool.not_false, bind_tc_ok, if_true]
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj, List.take_succ_eq_append_getElem lt]
      simp [h2, ← hx, Ne.symm e]
  · have : k.val = reads.val.length := by scalar_tac
    exact (spec_ok _).2 (.inl ⟨this, by simpa [this] using h2⟩)
theorem wide_eq (t : To) : To.wide t = ok (decide (Widens t)) := by
  cases t <;> simp [To.wide, Widens]
theorem seat_eq (t : To) (first : Bool) (b i : Usize) :
    check.rows.seat t first b i = ok (if first then .First i else .Seat b (if Widens t then some i else none)) := by
  cases first <;> simp [check.rows.seat, wide_eq, core.bool.Bool.then_some]
theorem bound_spec (n : Node) (ρ : Ring) : check.rows.bound n ρ ⦃ r => (r = true ↔ Bound ρ n) ⦄ := by
  obtain ⟨σ, count, shape, op, ready⟩ := n
  by_cases e : σ = ρ
  · by_cases q : ρ = .Q <;> cases shape <;> cases op <;>
      simp [check.rows.bound, Bound, Calls.Ring.eq_eq, Build.shapeEq, check.rows.sliced, Sliced, e, q]
  · cases shape <;> cases op <;> simp [check.rows.bound, Bound, Calls.Ring.eq_eq, Build.shapeEq, check.rows.sliced, e]
theorem sizes_spec [Fact Words64] (s : Step) (ρ : Ring) : check.rows.sizes s ρ ⦃ chunk wide =>
    chunk.val = (s.form.star.map (·.period.val)).getD (degreeOf ρ) ∧ (wide = true ↔ ∃ t x, s.kind = .Values t x ∧ Widens t) ⦄ := by
  have : (match s.form.star with | none => base.Ring.degree ρ | some star => ok star.period : Result Usize) ⦃ chunk =>
      chunk.val = (s.form.star.map (·.period.val)).getD (degreeOf ρ) ⦄ := by
    cases s.form.star
    · exact Calls.Ring.degree_spec ρ
    · simp
  unfold check.rows.sizes
  refine spec_bind this fun chunk h => ?_
  cases s.kind with
  | Values t x => by_cases w : Widens t <;> simp [wide_eq, w, h]
  | _ => simp [h]

/-! ## Points modulo 2, and sums of two vectors -/
section
variable {A : Type} {ty : UScalarTy} (B : base.Base A (UScalar ty)) {σ : Ring} [Laws B σ]
theorem add_low_spec (h : σ = .Small ∨ σ = .Wide) (out : Slice U64) (x : Slice (UScalar ty)) (count : Usize) (f : ℕ → ℤ)
    (ho : Plane .Bit count.val out.val fun _ => 0) (hx : Plane σ count.val x.val f) :
    check.rows.add_low B out x count ⦃ r => Plane .Bit count.val r.val f ⦄ := by
  have W := words64 B
  unfold check.rows.add_low check.rows.add_low_loop
  refine index_loop _ (fun k (o : Slice U64) => Plane .Bit count.val o.val fun i => if i < k then f i else 0) _ _ _ _ (by simp)
    (by simpa using ho) ?_ ?_
  · rintro i it it' o hi e p
    simp only [check.rows.add_low_loop.body, e, bind_tc_ok]
    step with Calls.Base.get_spec B x i (hi.trans_le hx.room) as ⟨v, hv⟩
    refine spec_bind (Calls.Base.put_spec base.Bit.Insts.Large_engineBaseBaseU64 o i v (hi.trans_le p.room)) fun o' ⟨_, ho'⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, p.add (ho' p.reduced nofun) (fun j hj => ?_) fun j hj _ => if_neg (by omega)⟩
    by_cases ej : j = i.val
    · subst ej
      rw [if_neg (by omega), if_pos rfl, if_pos (by omega), Int.cast_zero, zero_add, hv, hx.lane hi, ← Int.cast_natCast,
        ZMod.intCast_eq_intCast_iff']
      rcases h with rfl | rfl <;> simp only [size] <;> omega
    · rw [if_neg ej, add_zero, if_congr (show j < i.val ↔ j < i.val + 1 by omega) rfl rfl]
  · rintro it it' o e p
    simp only [check.rows.add_low_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, p.congr fun i hi => by rw [if_pos hi]⟩
theorem low_spec (h : σ = .Small ∨ σ = .Wide) (x : Planes A (UScalar ty)) (g : Grid) (hx : Holds σ x g) (hp : g.planes = 8) :
    check.rows.low B x ⦃ r => Holds .Bit r g ⦄ := by
  have W := words64 B
  have := hx.caps
  have hc := hx.count
  unfold check.rows.low check.rows.low_loop
  step with Calls.Planes.new_spec base.Bit.Insts.Large_engineBaseBaseU64 8#usize x.count (by simp) (by omega) as ⟨o, ho⟩
  refine index_loop _ (fun k o => Holds .Bit o ⟨8, g.count, fun c i => if c < k then g.val c i else 0⟩) _ _ _ _ (by simp)
    (ho.congr_int rfl hc.symm fun _ _ _ _ => by simp) ?_ ?_
  · rintro c it it' o hi e p
    have c8 : c.val < 8 := hi
    simp only [check.rows.low_loop.body, e, bind_tc_ok]
    step with Calls.Planes.plane_mut_spec base.Bit.Insts.Large_engineBaseBaseU64 o _ p c c8 as ⟨s, back, hs, hb⟩
    step with Calls.Planes.plane_spec B x g hx c (by omega) as ⟨s1, hs1⟩
    step with add_low_spec B h s s1 x.count (g.val c.val) (by rw [hc]; simpa using hs) (hc ▸ hs1) as ⟨s2, hs2⟩
    refine ⟨_, rfl, (hb s2 _ (hc ▸ hs2)).congr_int rfl rfl fun d _ i _ => ?_⟩
    rw [setPlane_val]
    split
    · subst d; simp
    · exact if_congr (by omega) rfl rfl
  · rintro it it' o e p
    simp only [check.rows.low_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, p.congr_int hp rfl fun c hc _ _ => if_pos hc⟩
theorem combine_spec (a b k : U64) (s t v : ℤ) (x y : Planes A (UScalar ty)) (g h : Grid) (ha : IsScalar σ a s) (hb : IsScalar σ b t)
    (hk : IsValue σ k v) (hx : Holds σ x g) (hy : Holds σ y h) (hc : h.count = g.count) (hp : h.planes = g.planes) (pos : 0 < g.planes) :
    check.rows.combine B (a, x) (b, y) k ⦃ r => Holds σ r (combined s g t h v) ⦄ := by
  have W := words64 B
  have := hx.caps
  have c := hx.count
  have p := hx.planes
  unfold check.rows.combine check.rows.combine_loop
  step with Calls.Planes.new_spec B x.planes x.count (by omega) (by omega) as ⟨o, ho⟩
  step with Calls.Planes.add_scaled_spec B o _ ho x g hx a s ha (by simp [c]) (by simp [p]) as ⟨o1, ho1⟩
  step with Calls.Planes.add_scaled_spec B o1 _ ho1 y h hy b t hb (by simp [c, hc]) (by simp [p, hp]) as ⟨o2, ho2⟩
  refine index_loop _ (fun m o => Holds σ o { g with val := fun c i => s * g.val c i + t * h.val c i + if c = 0 ∧ i < m then v else 0 }) _ _ _ _
    (by simp) (ho2.congr_int p.symm c.symm fun _ _ _ _ => by simp) ?_ ?_
  · rintro i it it' o hi e q
    simp only [check.rows.combine_loop.body, e, bind_tc_ok]
    step with Calls.Planes.plane_mut_spec B o _ q 0#usize pos as ⟨u, back, hu, hb⟩
    step with Calls.Base.put_spec B u i k ((c ▸ hi).trans_le hu.room) as ⟨u', _, hu'⟩
    have := hu.add (g := fun j => s * g.val 0 j + t * h.val 0 j + if j < i.val + 1 then v else 0) (hu' hu.reduced hk.1) (fun j hj => by
      by_cases ej : j = i.val
      · subst ej; simp [hk.2]
      · simp [ej, show j < i.val + 1 ↔ j < i.val by omega]) fun j hj _ => if_neg (by omega)
    refine ⟨_, rfl, (hb u' _ this).congr_int rfl rfl fun d _ j _ => ?_⟩
    rw [setPlane_val]
    split
    · subst d; simp
    · simp [show d ≠ 0 by simpa using ‹¬ d = _›]
  · rintro it it' o e q
    simp only [check.rows.combine_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, q.congr_int rfl rfl fun d _ j hj => by simp [combined, c, show j < g.count from hj]⟩
end
theorem parity_spec [Fact Words64] (d : base.Data) {σ : Ring} (g : Grid) (h : σ = .Small ∨ σ = .Wide) (hd : IsData d (some (σ, g)))
    (hp : g.planes = 8) : check.rows.parity d ⦃ r => Holds .Bit r g ⦄ := by
  rcases h with rfl | rfl <;> cases d <;> simp only [IsData] at hd
  · exact low_spec base.Small.Insts.Large_engineBaseBaseU32 (.inl rfl) _ g hd hp
  · exact low_spec base.Wide.Insts.Large_engineBaseBaseU64 (.inr rfl) _ g hd hp
/-- The points of a vector that stands. -/
theorem data_spec {P : Plan} {d : Slice base.Data} {pts : List Vector} (hd : AreData d.val pts) (hs : Stands P pts) (w : Usize)
    (hw : w.val < P.nodes.val.length) : Slice.index_usize d w ⦃ r => IsData r (some ((nodeAt P w.val).ring, gridAt pts w.val)) ∧
      (gridAt pts w.val).planes = coords (nodeAt P w.val).ring ∧ (gridAt pts w.val).count = countAt P w ⦄ := by
  obtain ⟨g, e, hp, hc⟩ := hs.2 w.val (hs.1 ▸ hw)
  have : gridAt pts w.val = g := by rw [gridAt, e]; rfl
  refine spec_mono ((Are.of_forall hd none).index (hs.1 ▸ hw)) fun r hr => ?_
  rw [this]
  exact ⟨e ▸ hr, hp, hc⟩

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K

/-- A run of lanes as a group. -/
theorem lanes_spec (x : Planes Self (UScalar ty)) (g : Grid) (a len : Usize) (hx : Holds ρ x g) (hp : g.planes = coords ρ)
    (ha : a.val + len.val ≤ g.count) (hl : len.val ≤ degreeOf ρ) :
    C.group x a len 0#usize 1#usize len ⦃ r => I.group r (g.part a.val len.val) ⦄ :=
  spec_mono (Check.group_spec C x g a len 0#usize 1#usize len hx hp ha (by simp) hl (by simp)) fun _ h =>
    Check.group_congr C h ⟨rfl, fun c _ t (ht : t < len.val) => by simp [spaced, ht]⟩
theorem kept_spec (t : To) (x : Planes Self (UScalar ty)) (g : Grid) (count v b a len : Usize) {slots : ℕ} (hx : Holds ρ x g)
    (hp : g.planes = coords ρ) (hg : g.count = (gives t slots ρ count.val).2) (ht : Takes t ρ count.val) (hw : ¬ (t = .Packed ∨ Widens t))
    (hv : v.val < (if t = .Load then 1 else slots) * lanes ρ) (ha : a.val + len.val ≤ count.val) (hl : len.val ≤ degreeOf ρ)
    (hb : b.val < if t = .Rows then 4 else 1) : check.rows.kept C t x (count, v, b) a len ⦃ lane y => lane.val < lanes ρ ∧
      ∃ k, (keptParts t g count.val v.val a.val len.val)[b.val]? = some (lane.val, k) ∧ I.group y k ⦄ := by
  have W := w64 C
  have cap := hx.caps.2
  have key := Nat.mul_le_mul_right count.val hv
  have pos : 0 < lanes ρ := by cases ρ <;> simp [lanes]
  have four : ρ ≠ .Q → lanes ρ = 4 := fun q => by cases ρ <;> first | rfl | exact absurd rfl q
  rw [Nat.succ_mul] at key
  have plain : g.count = (if t = .Load then 1 else slots) * lanes ρ * count.val → b.val = 0 → (do
      let i ← v * count
      let i1 ← i + a
      let t1 ← C.group x i1 len 0#usize 1#usize len
      ok (0#usize, t1)) ⦃ lane y => lane.val < lanes ρ ∧
        ∃ k, [(0, g.part (v.val * count.val + a.val) len.val)][b.val]? = some (lane.val, k) ∧ I.group y k ⦄ := fun e b0 => by
    step with mul64 v count (by omega) as ⟨i, hi⟩
    step with add64 i a (by omega) as ⟨j, hj⟩
    step with lanes_spec C x g j len hx hp (by omega) hl as ⟨y, hy⟩
    exact ⟨pos, _, by simp [b0, hj, hi], hy⟩
  cases t <;> simp only [gives, Takes, reduceCtorEq, if_true, if_false] at hg ht hv hb key <;> simp only [check.rows.kept, keptParts]
  case Rows =>
    step with mul64 v count (by omega) as ⟨i, hi⟩
    step with add64 i a (by omega) as ⟨j, hj⟩
    step as ⟨m, hm⟩
    step as ⟨l, hl'⟩
    step with Check.group_spec C x g m l b 4#usize len hx hp (by omega) (by simp) hl (by simp; omega) as ⟨y, hy⟩
    exact ⟨four ht.1 ▸ hb, _, by simp [hb, hm, hj, hi, hl'], hy⟩
  case Plain => exact plain (by simpa using hg) (by omega)
  case Equal => exact plain (by simpa using hg) (by omega)
  case Load => exact plain (by simpa using hg) (by omega)
  case Same =>
    step with lanes_spec C x g a len hx hp (by omega) hl as ⟨y, hy⟩
    exact ⟨pos, _, by simp [show b.val = 0 by omega], hy⟩
  case Slots =>
    rw [four ht] at hv ⊢
    have key := Nat.mul_le_mul_right count.val (show v.val / 4 + 1 ≤ slots by omega)
    rw [Nat.succ_mul] at key
    step as ⟨l, hl'⟩
    step as ⟨m, hm⟩
    step with mul64 m count (by rw [hm]; omega) as ⟨i, hi⟩
    rw [hm] at hi
    step with add64 i a (by omega) as ⟨j, hj⟩
    step with lanes_spec C x g j len hx hp (by omega) hl as ⟨y, hy⟩
    exact ⟨by omega, _, by simp [show b.val = 0 by omega, hl', hj, hi], hy⟩
  all_goals simp [Widens] at hw

end Refine.LargeEngine.Sides
