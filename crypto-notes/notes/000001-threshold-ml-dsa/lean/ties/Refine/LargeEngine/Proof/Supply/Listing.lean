import Refine.LargeEngine.Proof.Supply.Read
import Refine.LargeEngine.Proof.Fitted
import Refine.LargeEngine.Proof.Framed.Steps
/-! All draws of a part, and the list of a dealer. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {p : Pool} [L : Laws B p.ρ] (hp : p.Ok)

theorem mod_two {a n : ℕ} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
include hp
omit L in
theorem rank_iff {r l : ℕ} (hr : r < p.t.n.val) (hl : l < p.t.n.val) : (p.first + r) % p.t.n.val = l ↔ r = p.rank l := by
  have := hp.2.2.2
  rw [Pool.rank, mod_two (by omega), mod_two (by omega)]
  split <;> split <;> omega
omit L in
theorem dealt_congr_lt {d : supply.Dealt Self (UScalar ty)} {columns : ℕ} {g h : Grid} (hd : IsDealt d p columns g) (e₁ : h.planes = g.planes)
    (e₂ : h.count = g.count) (e : ∀ a < coords p.ρ * p.dealers, ∀ l < g.count, g.val a l = h.val a l) : IsDealt d p columns h := by
  have z := sized hp
  have : coords p.ρ * p.dealers = coords p.ρ * p.rows + p.t.f.val * coords p.ρ := by rw [← z.rows.2.1]; ring
  have := z.head.1
  exact ⟨hd.sizes, e₁ ▸ e₂ ▸ hd.shape, holds_eq hd.head rfl e₂ fun c hc l hl => e _ (by simp at hc; omega) l hl,
    holds_eq hd.tail rfl e₂ fun c hc l hl => e _ (by simp at hc; omega) l hl⟩
theorem read_spec (count first me : Usize) (hc : count.val = p.count) (hf : first.val = p.first) (hme : me.val < p.t.n.val) {st : supply.Streams}
    {s : Taps} {y : Grid × Grid × Taps} (hs : IsStreams st s) (fit : s.Fit p.t) (hy : p.read me.val s = some y) :
    supply.Streams.read B st p.t me (count, first) ⦃ (a, d) st' => Holds p.ρ a y.1 ∧ IsDealt d p (coords p.ρ) y.2.1 ∧ IsStreams st' y.2.2 ⦄ := by
  have := Calls.wide
  have z := sized hp
  have := z.words
  have t := sizes hp.1
  have cw := coords_pos p.ρ
  have cap : p.t.n.val * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (coords_le _)
  simp only [Pool.read, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
  obtain ⟨out, ho, inn, hi, rfl⟩ := hy
  obtain ⟨lo, ho⟩ := drawEach_at ho
  obtain ⟨li, hi⟩ := drawEach_at hi
  rw [fit.1] at lo ho
  rw [fit.2] at li hi
  unfold supply.Streams.read
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨w', hw'⟩
  refine spec_bind (new_spec B hp count first w' hc hf (by rw [hw']; exact Nat.le_mul_of_pos_left _ (by omega))) fun d hd => ?_
  rw [hw'] at hd
  have G := hd.sizes.1
  have : p.t.n.val * w.val ≤ 256 * 8 := hw ▸ cap
  have e : w.val * d.groups.val = p.words := by rw [hw, G]; rfl
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨sent, hsent⟩
  step as ⟨i3, h3⟩
  step as ⟨one, hone⟩
  rw [h1, h2, hw, G] at hsent
  let I (l : ℕ) (x : supply.Streams × supply.Dealt Self (UScalar ty) × Planes Self (UScalar ty)) : Prop := x.1.groups = st.groups ∧
    Taped x.1.to.val p.t.n.val (fun j => if j < l then (out.map (·.2)).getD j default else s.out.getD j default) ∧
    Taped x.1.from.val p.t.n.val (fun j => if j < l then (inn.map (·.2)).getD j default else s.inn.getD j default) ∧
    IsDealt x.2.1 p (coords p.ρ) ⟨coords p.ρ * p.dealers, coords p.ρ * p.groups, fun a i =>
      if (p.first + a / coords p.ρ) % p.t.n.val < l then (drawnAt inn ((p.first + a / coords p.ρ) % p.t.n.val)).val (a % coords p.ρ) i else 0⟩ ∧
    Holds p.ρ x.2.2 ⟨p.t.n.val * coords p.ρ, p.words, fun a i => if a / coords p.ρ < l then
      (drawnAt out (a / coords p.ρ)).val (i / p.groups) (a % coords p.ρ * p.groups + i % p.groups) else 0⟩
  refine spec_bind (Pₘ := I p.t.n.val) ?_ ?_
  · unfold supply.Streams.read_loop0
    refine index_loop _ (fun l (x : supply.Streams × supply.Dealt _ _ × Planes _ _ × Planes _ _) => I l (x.1, x.2.1, x.2.2.1) ∧ Scratch p x.2.2.2)
      _ _ _ _ (by simp) ⟨⟨rfl, by simpa [fit.1] using taped_iff.1 hs.1, by simpa [fit.2] using taped_iff.1 hs.2.1,
        dealt_congr hd rfl rfl fun _ _ _ => by simp [Pool.empty], holds_eq hsent rfl rfl fun _ _ _ _ => by simp⟩,
        by have := hone.length; simpa [Scratch, h3, e] using this⟩ ?_ ?_
    · rintro l it it' ⟨u, v, x, o⟩ hl nx ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩
      simp only [supply.Streams.read_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (deals_spec B hp a4.sizes.2.1 a4.sizes.2.2 me hme) fun b hb => ?_
      refine spec_bind (Pₘ := fun k : Usize => k.val = if p.Deals me.val then coords p.ρ else 0) (by split <;> simp [← hb, *]) fun k hk => ?_
      refine spec_bind (out_spec B hp a2 a5 rfl rfl a6 w _ l k hw G hl (by rw [hk]; split <;> omega)
        (y := (drawnAt out l.val, (out.map (·.2)).getD l.val default)) (by simpa [hk] using ho l.val hl))
        fun ⟨u1, x1, o1⟩ ⟨b1, b2, b3, b4, b5⟩ => ?_
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (Pₘ := fun k : Usize => k.val = if l.val ≠ me.val ∧ p.Deals l.val then coords p.ρ else 0) ?_ fun k' hk' => ?_
      · split
        · rename_i c
          have c : l.val ≠ me.val := by simpa [bne_iff_ne, UScalar.eq_equiv] using c
          exact spec_bind (deals_spec B hp a4.sizes.2.1 a4.sizes.2.2 l hl) fun b hb => by split <;> simp [← hb, *]
        · rename_i c
          have c : l.val = me.val := by simpa [bne_iff_ne, UScalar.eq_equiv] using c
          simp [c]
      have hi' := hi l.val hl
      rw [← hk'] at hi'
      refine spec_bind (inn_spec B hp (b1 ▸ a3) a4 b4 w _ l k' hw G hl (by rw [hk']; split <;> omega)
        (fun h => by rw [hk'] at h; split at h <;> [tauto; omega]) (y := (drawnAt inn l.val, (inn.map (·.2)).getD l.val default)) (by simpa using hi')) fun ⟨u2, v2, o2⟩ ⟨c1, c2, c3, c4, c5⟩ =>
        (spec_ok _).2 ⟨(_, _, _, _), rfl, ⟨c2.trans (b2.trans a1), (c1 ▸ b3).congr fun j _ => ?_, c3.congr fun j _ => ?_,
          dealt_congr_lt hp c5 rfl rfl fun a ha i _ => ?_, holds_eq b5 rfl rfl fun a _ i _ => ?_⟩, c4⟩
      · rw [Function.update_apply]; split
        · subst_vars; simp
        · exact if_congr (by omega) rfl rfl
      · rw [Function.update_apply]; split
        · subst_vars; simp
        · exact if_congr (by omega) rfl rfl
      · have r := rank_iff hp (r := a / coords p.ρ) (by have := Nat.div_lt_of_lt_mul ha; have := z.rows; omega) hl
        have m := Nat.mod_lt a cw
        by_cases c : a / coords p.ρ = p.rank l.val
        · have past := (drawGrid_steps hi').2.2.1 (a % coords p.ρ)
          have r' := r.2 c
          simp only [r', Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true]
          split
          · rfl
          · rename_i h
            exact (past (by have := mt (And.intro c) h; omega) i).symm
        · simp only [c, false_and, if_false]
          exact if_congr (by have := mt r.1 c; omega) rfl rfl
      · rcases Nat.lt_trichotomy (a / coords p.ρ) l.val with k | k | k
        · simp [k, k.ne, k.le, Nat.lt_succ_iff]
        · simp [k]
        · simp [k.ne', Nat.lt_succ_iff, k.not_ge, k.le.not_gt]
    · rintro it it' ⟨u, v, x, o⟩ nx ⟨h, -⟩
      simp only [supply.Streams.read_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨u, v, x⟩ ⟨a1, a2, a3, a4, a5⟩
    refine (spec_ok _).2 ⟨holds_eq a5 rfl rfl fun a ha i _ => if_pos (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])),
      dealt_congr a4 rfl rfl fun a i _ => if_pos (Nat.mod_lt _ (by omega)), taped_iff.2 ?_, taped_iff.2 ?_, a1 ▸ hs.2.2⟩
    · rw [List.length_map, lo]; exact a2.congr fun j hj => if_pos hj
    · rw [List.length_map, li]; exact a3.congr fun j hj => if_pos hj
omit L hp in
/-- The test of a left column. -/
theorem left_spec {ρ : Ring} {x : supply.Frame} {F : Frame} (h : IsFrame ρ x F) (k w : Usize) (hw : w.val = coords ρ) (hk : k.val < F.others * coords ρ)
    {α : Type} (f : U8 → Result α) (P : α → Prop) (hf : ∀ b : U8, (b = 1#u8 ↔ F.Left ρ k.val) → f b ⦃ P ⦄) :
    (do let a ← k / w
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) x.left a
        let c ← k % w
        let u ← v >>> c
        let b ← lift (u &&& 1#u8)
        f b) ⦃ P ⦄ := by
  have cw := coords_pos ρ
  have m := Nat.mod_lt k.val cw
  have := coords_le ρ
  have d : k.val / coords ρ < F.others := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have := h.length
  step as ⟨a, ha⟩
  rw [hw] at ha
  step as ⟨v, hv⟩
  step as ⟨c, hc⟩
  rw [hw] at hc
  step as ⟨u, hu⟩
  simp only [lift, bind_tc_ok]
  refine hf _ ?_
  have e := h.left _ d _ (show k.val % coords ρ < 8 by omega)
  rw [Nat.div_add_mod', ← ha, ← hc, show (nats x.left.val)[a.val]! = v.val by simp [hv, nats, getElem!_pos, show a.val < x.left.val.length by omega]] at e
  rw [and_iff_right (hc ▸ m : c.val < coords ρ)] at e
  rw [UScalar.eq_equiv, UScalar.val_and, hu, ← e, Nat.testBit, bne_iff_ne, Nat.and_comm]
  have := Nat.and_le_left (n := 1) (m := v.val >>> c.val)
  simp only [show (1#u8 : U8).val = 1 from rfl]
  omega
theorem lines_spec {fr : supply.Frame} {F : Frame} (h : IsFrame p.ρ fr F) (ok : F.Ok p.ρ) (e : F.t = p.t) {x y : Planes Self (UScalar ty)} {sent word : Grid}
    (hx : Holds p.ρ x sent) (hy : Holds p.ρ y word) (e₁ : sent.planes = p.t.n.val * coords p.ρ) (e₂ : sent.count = p.words)
    (e₃ : word.planes = F.others * coords p.ρ) (e₄ : word.count = p.words) (w n : Usize) (hw : w.val = coords p.ρ)
    (hn : n.val = (F.others - 1) * coords p.ρ) {out : text.Text} {l : Bits} (ho : Wrote out l) (hl : l.length < 2 ^ 59 + 2 ^ 58) :
    supply.list_loop1 B ⟨0#usize, n⟩ p.t.n p.t.f p.t.slots p.t.base p.t.numbers out x.planes x.count x.data w fr.kind fr.start fr.free fr.extra
      fr.left y ⦃ r => Wrote r (l ++ (F.listed p.ρ).flatMap fun k => planeText p.ρ p.words fun i => sent.val (F.plane p.ρ k) i - word.val k i) ⦄ := by
  have := Calls.wide
  have z := sized hp
  have := z.words
  have t := sizes hp.1
  have cw := coords_pos p.ρ
  have fl := Frames.free_lt ok.1
  have lo : F.others ≤ p.t.n.val := e ▸ Nat.sub_le _ _
  have le : n.val ≤ F.others * coords p.ρ := hn ▸ Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have big : n.val * (p.words * bitsOf p.ρ) ≤ 2 ^ 50 := by
    have a := z.all; have := hp.2.2.1
    calc _ ≤ p.t.n.val * coords p.ρ * (coords p.ρ * p.groups * 104) := Nat.mul_le_mul (le.trans (Nat.mul_le_mul_right _ lo)) (Nat.mul_le_mul_left _ (bits_le _).2)
      _ = p.t.n.val * coords p.ρ * p.groups * (coords p.ρ * 104) := by ring
      _ ≤ (2 * p.count + 4096) * (8 * 104) := Nat.mul_le_mul a (Nat.mul_le_mul_right _ (coords_le _))
      _ ≤ _ := by omega
  let T (k : ℕ) : Bits := ((List.range k).filter fun k => F.Left p.ρ k).flatMap fun k =>
    planeText p.ρ p.words fun i => sent.val (F.plane p.ρ k) i - word.val k i
  unfold supply.list_loop1
  refine index_loop _ (fun k (s : text.Text × Planes _ _) => Wrote s.1 (l ++ T k) ∧ (T k).length ≤ k * (p.words * bitsOf p.ρ) ∧
    ∃ g, Holds p.ρ s.2 g ∧ g.planes = word.planes ∧ g.count = p.words ∧ ∀ c, k ≤ c → g.val c = word.val c) _ _ _ _ (by simp)
    ⟨by simpa [T] using ho, by simp [T], _, hy, rfl, e₄, fun _ _ => rfl⟩ ?_ ?_
  · rintro k it it' ⟨o, u⟩ hk nx ⟨a1, a2, g, a3, a4, a5, a6⟩
    have step : (k.val + 1) * (p.words * bitsOf p.ρ) ≤ 2 ^ 50 := (Nat.mul_le_mul_right _ hk).trans big
    rw [Nat.succ_mul] at step
    have d : k.val / coords p.ρ < F.others := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have m := Nat.mod_lt k.val cw
    simp only [supply.list_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine left_spec h k w hw (by omega) _ _ fun b hb => ?_
    split
    · rename_i c
      have f := h.head.2.2
      step as ⟨i, hi⟩
      rw [hw] at hi
      step as ⟨i', hi'⟩
      refine spec_bind (e ▸ Frames.holder_of h ok i' (by rw [e] at fl; omega)) fun j hj => ?_
      have jl : j.val < p.t.n.val := hj ▸ e ▸ Frames.holder_lt ok.1 _
      refine spec_bind (Planes.plane_mut_spec B _ _ a3 k (by omega)) fun ⟨s, back⟩ ⟨hs, hb'⟩ => ?_
      simp only [Std.uncurry_apply_pair]
      have lt : j.val * coords p.ρ + k.val % coords p.ρ < sent.planes := e₁ ▸ index_lt jl m
      have := hx.caps.1
      have : j.val * w.val < 2 ^ 16 := by rw [hw]; omega
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      rw [hw] at ha ha'
      step as ⟨a'', ha''⟩
      have pl : a''.val = F.plane p.ρ k.val := by rw [ha'', ha, ha', hj, hi', hi, f]; rfl
      refine spec_bind (Planes.plane_spec B x _ hx a'' (by omega)) fun v hv => spec_bind L.minus fun m1 h1 =>
        spec_bind (add_scaled_plane B s v hs (a5 ▸ e₂ ▸ hv) h1) fun s1 hs1 =>
        spec_bind (Planes.new_spec B 1#usize x.count (by simp) (hx.count ▸ hx.caps.2)) fun mi hm => ?_
      rw [hx.count, e₂] at hm
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair, L.ring]
      refine spec_bind L.minus fun m2 h2 => spec_bind (add_scaled_plane B _ s1 (one_plane hm rfl) (a5 ▸ hs1) h2) fun s2 hs2 => ?_
      step as ⟨bits, hbits⟩
      refine spec_bind (Text.put_all_spec B o _ a1 _ _ (of_one_plane hm rfl (v := ⟨s2⟩) hs2) bits (by rw [List.length_append]; omega)
        (hbits ▸ width _) (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨(_, _), rfl, ?_, ?_, _, hb' _ _ hs1, a4, a5, fun c hc => ?_⟩
      · simp only [T, List.range_succ, List.filter_append, List.flatMap_append, List.filter_singleton, decide_eq_true (hb.1 c), cond_true,
          List.flatMap_singleton, ← List.append_assoc]
        convert ho' using 2
        rw [hbits, planeText, a6 _ le_rfl, pl]
        congr 2
        funext _ i
        simp only [zero_val]; ring
      · simp only [T, List.range_succ, List.filter_append, List.flatMap_append, List.filter_singleton, decide_eq_true (hb.1 c), cond_true,
          List.flatMap_singleton, List.length_append, planeText_length, Nat.succ_mul] at a2 ⊢
        omega
      · rw [setPlane_val, if_neg (by omega), a6 c (by omega)]
    · rename_i c
      have e : T (k.val + 1) = T k.val := by simp [T, List.range_succ, List.filter_append, mt hb.2 c]
      exact (spec_ok _).2 ⟨(_, _), rfl, e ▸ a1, by rw [e, Nat.succ_mul]; omega, g, a3, a4, a5, fun c hc => a6 c (by omega)⟩
  · rintro it it' ⟨o, u⟩ nx ⟨a1, -⟩
    simp only [supply.list_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at a1⟩
theorem list_spec (me : Usize) (hme : me.val < p.t.n.val) {a : Planes Self (UScalar ty)} {sent pile : Grid} {d : supply.Dealt Self (UScalar ty)} {κ : Kind}
    {v values} {out : text.Text} {l : Bits} (without : U64) (fr : Framing p.t) (use : InUse p.t p.ρ κ) (ha : Holds p.ρ a sent)
    (hd : IsDealt d p (coords p.ρ) pile) (hv : MayHold p.ρ v values) (e : sent.count = p.words)
    (feeds : p.Deals me.val → Frame.Feeds ⟨p.t, κ, (me.val + 1) % p.t.n.val⟩ p.ρ (some sent) values p.words) (ho : Wrote out l)
    (hl : l.length < 2 ^ 59 + 2 ^ 58) : supply.list B p.t me (a, d) (κ, v) out without ⦃ (x, u) out' =>
      let y := p.list me.val sent pile κ values; Holds p.ρ x y.1 ∧ Holds p.ρ u y.2.1 ∧ Wrote out' (l ++ y.2.2) ⦄ := by
  have := Calls.wide
  have t := sizes hp.1
  have cnt : a.count.val = p.words := ha.count.trans e
  unfold supply.list
  refine spec_bind (deals_spec B hp hd.sizes.2.1 hd.sizes.2.2 me hme) fun b hb => ?_
  simp only [L.ring, bind_tc_ok, Pool.list]
  split
  · rename_i c
    have c := hb.1 c
    rw [if_pos c]
    step as ⟨w, hw⟩
    step as ⟨i, hi⟩
    step as ⟨s, hs⟩
    rw [hi] at hs
    generalize hF : (⟨p.t, κ, (me.val + 1) % p.t.n.val⟩ : Frame) = F at feeds ⊢
    have eF : F.t = p.t ∧ F.κ = κ ∧ F.start = s.val := by subst hF; exact ⟨rfl, rfl, hs.symm⟩
    have ok : F.Ok p.ρ := by subst hF; exact ⟨hp.1, use, Nat.mod_lt _ (by omega)⟩
    have fits := fitted_holds B p.ρ F ok (by subst hF; exact fr _ _ _ ok)
    rw [eF.1, eF.2.1] at fits
    refine spec_bind (fits.1 s eF.2.2.symm) fun fit hfit =>
      spec_bind (fits.2 fit (some a) v (some sent) values a.count hfit ha hv (cnt ▸ feeds c)) fun ⟨x, u⟩ ⟨hx, hu⟩ => ?_
    rw [cnt] at hx hu
    have fl := Frames.free_lt ok.1
    have len := hfit.frame.length
    have o : 1 ≤ F.others ∧ F.others ≤ 256 := by unfold Frame.others; rw [eF.1] at *; omega
    simp only [Std.uncurry_apply_pair]
    step as ⟨last, hlast⟩
    have hlast : last.val = F.others - 1 := by rw [hlast, ← len]; simp
    have cap : (F.others - 1) * coords p.ρ + coords p.ρ = F.others * coords p.ρ := by rw [← Nat.succ_mul]; congr 1; omega
    have cap' : F.others * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul o.2 (coords_le _)
    have : last.val * w.val ≤ 256 * 8 := by rw [hlast, hw]; omega
    have sh : (F.complete p.ρ (some sent) values p.words).1.planes = F.others * coords p.ρ ∧
        (F.complete p.ρ (some sent) values p.words).1.count = p.words := by cases values <;> exact ⟨rfl, rfl⟩
    generalize F.complete p.ρ (some sent) values p.words = y at hx hu sh ⊢
    refine spec_bind (Pₘ := fun r => IsDealt r p (coords p.ρ) (p.add pile me.val (y.1.rows ((F.others - 1) * coords p.ρ) (coords p.ρ)))) ?_ fun d1 h1 => ?_
    · unfold supply.list_loop0
      refine index_loop _ (fun k (r : supply.Dealt _ _) => IsDealt r p (coords p.ρ)
        (p.add pile me.val ((y.1.rows ((F.others - 1) * coords p.ρ) (coords p.ρ)).rows 0 k))) _ _ _ _ (by simp)
        (dealt_congr hd rfl rfl fun a l _ => add_zero_planes p pile _ _ a l) ?_ ?_
      · rintro k it it' r hk nx hr
        simp only [supply.list_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
        step as ⟨i4, h4⟩
        rw [hlast, hw] at h4
        step as ⟨i5, h5⟩
        exact spec_bind (Planes.plane_spec B x _ hx i5 (by omega)) fun z hz =>
          spec_bind (add_next B hp me k hr hme c (by omega) z (by rwa [sh.2, h5, h4] at hz)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, hr'⟩
      · rintro it it' r nx hr
        simp only [supply.list_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, by rw [hw] at hr; exact (add_rows p pile _ _) ▸ hr⟩
    step as ⟨n, hn⟩
    exact spec_bind (lines_spec B hp hfit.frame ok eF.1 ha hx (eF.1 ▸ ((feeds c).2.1 _ rfl).1) e sh.1 sh.2 w n hw (by rw [hn, hlast, hw]) ho hl)
      fun o ho' => spec_bind (mix_spec B hp h1 without) fun r hr => (spec_ok _).2 ⟨hr, hu, ho'⟩
  · rename_i c
    rw [if_neg (mt hb.2 c)]
    step as ⟨n, hn⟩
    have : p.t.slots.val * lanes p.ρ ≤ 256 * 4 := Nat.mul_le_mul (by omega) (by cases p.ρ <;> simp [lanes])
    refine spec_bind (Planes.new_spec B n a.count (by omega) (ha.count ▸ ha.caps.2)) fun z hz => spec_bind (mix_spec B hp hd without) fun r hr =>
      (spec_ok _).2 ⟨hr, by rwa [hn, cnt] at hz, by simpa using ho⟩

end Refine.LargeEngine.Proof.Supply
