import Refine.Yedoma.Proof.Keygen.FollowFourth
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Sets
import Refine.Yedoma.Proof.Lines.Codes
/-! # The code of the program of key generation follows it -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Deal
open yedoma.seed_engine.program
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Form View Dot Family Factors Parties)
open Builder (on)
open Refine.SeedEngine (Words64 Matches)
variable [X : Engine] (W : Words64) (B : Below) {c : gates.Builder} {b : Builder}
abbrev Folded := alloc.vec.Vec Wire × alloc.vec.Vec Public
def foldedOf (l : List Folded) : List (List Wire × List Public) := l.map fun x => (x.1.val, x.2.val)

omit W B in
theorem folds_short {D x y b'} (run : folds D x b = some (y, b')) : y.2.length ≤ 32 := by
  simp only [folds, Gates.digit, run_bind, run_need, run_pure, Prod.mk.injEq, Option.some.injEq] at run
  obtain ⟨_, _, -, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, all, _, -, _, _, ⟨h, -⟩, t, _, e, rfl, -⟩ := run
  have := mapM_length e
  simp at this ⊢; omega
omit W B in
theorem latest_same {l r b'} (run : Pieces.latest l b = some (r, b')) : b' = b := by
  refine foldlM_keeps (fun _ _ s => s = b) run rfl fun i h a s a' t hp e => ?_
  obtain ⟨x, _, e, e'⟩ := run_map.1 e
  cases e'; subst hp
  simp only [on, Build.readyPublic, reads, Option.map_map, Option.map_eq_some_iff] at e
  obtain ⟨_, -, e⟩ := e
  cases e; rfl

omit W B in
theorem lines_code {D : Dealing} {s long pools late a b'} (run : D.lines s long pools late b = some (a, b')) : a.2.code = D.code := by
  have add : ∀ {D D' : Dealing} {j U e dr s s'}, D.add j U e dr s = some (D', s') → D'.code = D.code := by
    intro D D' j U e dr s s' h
    cases dr <;> simp only [Dealing.add, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, if_true,
      if_false] at h <;> obtain ⟨_, _, -, _, _, -, _, _, -, rfl, -⟩ := h <;> rfl
  have one : ∀ {D : Dealing} {a1 a2 a3 a4 a5 a6 r s s'}, D.run a1 a2 a3 a4 a5 a6 s = some (r, s') → r.2.code = D.code := by
    intro D a1 a2 a3 a4 a5 a6 r s s' h
    obtain ⟨_, _, -, h⟩ := run_bind.1 h
    refine foldlM_keeps (fun _ a _ => a.2.code = D.code) h rfl fun i _ a s a' t hp e => ?_
    obtain ⟨D', _, e, e'⟩ := run_bind.1 e
    cases e'; exact (add e).trans hp
  have pool : ∀ {D : Dealing} {a1 a2 a3 a4 r s s'}, D.pool a1 a2 a3 a4 s = some (r, s') → r.2.code = D.code := by
    intro D a1 a2 a3 a4 r s s' h
    obtain ⟨_, _, -, h⟩ := run_bind.1 h
    refine foldlM_keeps (fun _ a _ => a.2.code = D.code) h rfl fun i _ a s a' t hp e => ?_
    obtain ⟨D', _, e, e'⟩ := run_bind.1 e
    cases e'
    refine (one e).trans (.trans ?_ hp)
    generalize a4.turn = o
    cases o with
    | some _ => rfl
    | none => dsimp only [Dealing.nextTurn]; split <;> rfl
  obtain ⟨r, _, h, e⟩ := run_bind.1 run
  cases e
  refine foldlM_keeps (fun _ a _ => a.2.2.2.code = D.code) h rfl fun i _ a s a' t hp e => ?_
  simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨x, _, e, _, _, -, rfl, -⟩ := e
  exact (pool e).trans hp
omit W B in
theorem firsts_code {p : Profile} {n D made D' b'} (run : ((List.range n).foldlM (init := (([] : List First), D)) fun (made, D) s => do
      let (x, D) ← first p s D
      pure (made ++ [x], D)) b = some ((made, D'), b')) : D'.code = D.code := by
  refine foldlM_keeps (fun _ a _ => a.2.code = D.code) run rfl fun i _ a s a' t hp e => ?_
  obtain ⟨x, _, e, e'⟩ := run_bind.1 e
  cases e'
  simp only [first, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, _, -, _, _, e1, _, _, -, _, _, e2, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, rfl, -⟩ := e
  exact ((lines_code e2).trans (lines_code e1)).trans hp

include W B
theorem all_folds_follows {d D} (hd : IsDealing d D) {code} (hc : IsCode code D.code) (all : Slice keygen.First) (hl : all.val.length ≤ 32)
    {y tops} (run : ((all.val.map firstOf).zipIdx.foldlM (init := (([] : List (List Wire × List Public)), 0)) fun (folded, tops) (x : First × ℕ) => do
      Builder.turnTo x.2
      let y ← folds D x.1
      pure (folded ++ [y], max tops (← Pieces.latest y.2))) (.of c) = some ((y, tops), b)) :
    keygen.all_folds c d code all ⦃ r c' => foldedOf r.1.val = y ∧ r.2.val = tops ∧ Builder.of c' = b ∧
      r.1.val.length = all.val.length ∧ ∀ x ∈ r.1.val, x.2.val.length ≤ 32 ⦄ := by
  have loop : keygen.all_folds_loop ⟨0#usize, all.len⟩ c d code all (alloc.vec.Vec.new _) 0#usize ⦃ c' m t =>
      foldedOf m.val = y ∧ t.val = tops ∧ Builder.of c' = b ∧ m.val.length = all.val.length ∧ ∀ x ∈ m.val, x.2.val.length ≤ 32 ⦄ := by
    unfold keygen.all_folds_loop
    refine list_follows _ _ _ (fun k x y t => foldedOf x.2.1.val = y.1 ∧ x.2.2.val = y.2 ∧ Builder.of x.1 = t ∧ x.2.1.val.length = k ∧
      ∀ z ∈ x.2.1.val, z.2.val.length ≤ 32) _ _ _ _ (by simp) run ⟨rfl, rfl, rfl, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨c, m, t⟩ ⟨y, k⟩ s z u - hi e ⟨rfl, rfl, rfl, hm, hs⟩ h run
      simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at run
      obtain ⟨_, b1, e1, f, b2, e2, r, b3, e3, rfl, rfl⟩ := run
      have hi : i.val < all.val.length := by simpa using hi
      have big := usize_big
      simp only [keygen.all_folds_loop.body, e, bind_tc_ok]
      step with turn_call W B i (by simpa using e1) as ⟨c1, ec⟩
      cases ec
      step as ⟨x, hx⟩
      step as ⟨l, el⟩
      step as ⟨x', hx'⟩
      step as ⟨l', el'⟩
      step with folds_follows W B hd hc l l' (x := firstOf all.val[i.val]) (by simp [firstOf, First.of, el, hx])
        (by simp [firstOf, First.of, el', hx']) (by simpa using e2) as ⟨dg, top, c2, ed, et, ec⟩
      cases ec
      step with (B.pieces W).1 c2 top.deref (r, b3) (by simpa [et] using e3) as ⟨ready, er, _, eb⟩
      have short := folds_short e2
      have : (if ready > t then ok ready else ok t : Result Usize) ⦃ v => v.val = max t.val r ⦄ := by
        split <;> simp only [spec_ok] <;> scalar_tac
      step with this as ⟨t1, ht1⟩
      step as ⟨m1, hm1⟩
      refine ⟨_, rfl, by simp [foldedOf, hm1, ed, et], ht1, eb.symm, by simp [hm1, hm], fun z hz => ?_⟩
      rcases List.mem_append.1 (hm1 ▸ hz) with h | h
      · exact hs z h
      · cases List.mem_singleton.1 h; exact et ▸ short
    · rintro it it' ⟨c, m, t⟩ e h
      simpa [keygen.all_folds_loop.body, e] using h
  unfold keygen.all_folds
  step with loop as ⟨c1, m, t, h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

theorem steady_follows (slots : Slice keygen.Slot) (tops : Usize) (ht : tops.val + 2 < late) {last b'}
    (run : (slots.val.map Slot.of).mapM (Pieces.latest ·.digits) (.of c) = some (last, b')) :
    keygen.steady c slots tops ⦃ r => (r = true ↔ 3 < tops.val ∧ ∀ k ∈ last, k ≤ tops.val + 1) ∧ b' = .of c ⦄ := by
  unfold keygen.steady keygen.steady_loop
  refine map_follows _ _ _ (fun x y t => (x = true ↔ 3 < tops.val ∧ ∀ k ∈ y, k ≤ tops.val + 1) ∧ t = .of c) _ _ _ (by simp) run
    ⟨by simp, rfl⟩ ?_ ?_
  · rintro i it it' x y t z u hi e hy ⟨hx, rfl⟩ run
    have hi : i.val < slots.val.length := by simpa using hi
    have big := usize_big
    simp only [late] at ht
    simp only [keygen.steady_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step with (B.pieces W).1 c s.digits.deref (z, u) (by simpa [hs, Slot.of] using run) as ⟨r, er, _, eb⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, rfl, ?_, eb⟩
    simp only [Bool.and_eq_true, hx, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_singleton, and_assoc]
    have : r ≤ i1 ↔ z ≤ tops.val + 1 := by rw [← hi1, ← show r.val = z from er]; rfl
    rw [this]
  · rintro it it' x e h
    simp only [keygen.steady_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem firsts_follows (p : profile.Profile) (h0 : 0 < p.slots.val) (hp : p.slots.val < 32) {d D made D'} (hd : IsDealing d D)
    (run : ((List.range p.slots.val).foldlM (init := (([] : List First), D)) fun (made, D) s => do
      let (x, D) ← first (.of p) s D
      pure (made ++ [x], D)) (.of c) = some ((made, D'), b)) :
    keygen.calls_loop0 ⟨0#usize, p.slots⟩ p.n p.f p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals c d (alloc.vec.Vec.new _)
      ⦃ c' d' m => m.val.map firstOf = made ∧ Builder.of c' = b ∧ IsDealing d' D' ∧ m.val.length = p.slots.val ⦄ := by
  unfold keygen.calls_loop0
  refine range_follows _ _ (fun k x y t => x.2.2.val.map firstOf = y.1 ∧ Builder.of x.1 = t ∧ IsDealing x.2.1 y.2 ∧ x.2.2.val.length = k)
    _ _ _ rfl run ⟨rfl, rfl, hd, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c, d, m⟩ ⟨y, D⟩ s z u hi e ⟨rfl, rfl, hd, hm⟩ run
    simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨x, D1⟩, b1, e1, rfl, rfl⟩ := run
    have big := usize_big
    simp only [keygen.calls_loop0.body, e, bind_tc_ok]
    step with first_follows W B hd p i h0 (by omega) e1 as ⟨f, c1, d1, ef, ec, hd1⟩
    step as ⟨m1, hm1⟩
    exact ⟨_, rfl, by simp [hm1, ef], ec, hd1, by simp [hm1, hm]⟩
  · rintro it it' ⟨c, d, m⟩ e h
    simpa [keygen.calls_loop0.body, e] using h

theorem fourths_follows (p : profile.Profile) (hp : p.slots.val < 32) (made : alloc.vec.Vec keygen.First) (folded : alloc.vec.Vec Folded)
    (tops : Usize) (ht : tops.val + 2 < late) (hm : made.val.length = p.slots.val) (hf : folded.val.length = p.slots.val)
    (hs : ∀ x ∈ folded.val, x.2.val.length ≤ 32) {slots}
    (run : (((made.val.map firstOf).zip (foldedOf folded.val)).zipIdx.mapM fun x =>
      fourth (.of p) tops.val x.2 x.1.1 x.1.2.1 x.1.2.2) (.of c) = some (slots, b)) :
    keygen.calls_loop1 ⟨0#usize, p.slots⟩ p.n p.f p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals c made folded tops
      (alloc.vec.Vec.new _) ⦃ c' v => v.val.map Slot.of = slots ∧ Builder.of c' = b ⦄ := by
  unfold keygen.calls_loop1
  refine map_follows _ _ _ (fun x y t => x.2.2.val.map Slot.of = y ∧ Builder.of x.1 = t ∧ x.2.1.val = made.val.drop y.length)
    _ _ _ (by simp [foldedOf, hm, hf]) run ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c, m, v⟩ y t z u hi e hy ⟨rfl, rfl, em⟩ run
    have hi : i.val < p.slots.val := by simpa [foldedOf, hm, hf] using hi
    have big := usize_big
    simp only [List.length_map] at hy em
    simp only [keygen.calls_loop1.body, e, bind_tc_ok]
    step with remove_spec Global m 0#usize (by simp [em, hy]; omega) as ⟨f, m1, ef, em1⟩
    step as ⟨q, hq⟩
    step with fourth_follows W B (c := c) p i tops f q hp (by omega) ht (hs q (hq ▸ List.getElem_mem _))
      (by simpa [foldedOf, ef, hq, em, hy] using run) as ⟨s, c1, es, ec⟩
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, by simp [hv1, es], ec, by simp [em1, em, hy]⟩
  · rintro it it' ⟨c, m, v⟩ e h
    simpa [keygen.calls_loop1.body, e] using ⟨h.1, h.2.1⟩

theorem calls_follows (p : profile.Profile) (t) (hv : (Profile.of p).Valid) (ht : (Profile.of p).Fits t) {code k} (hc : IsCode code k)
    (hk : k.Known) {o} (run : (do
      let all := word32 (2 ^ p.n.val - 1)
      let (L, c) ← steps (.of p) k all (← Builder.begin (.of p) t all all)
      L.elim (some (.error .Order)) fun L => (·.map (·, L)) <$> Build.finish c.program) = some o) :
    keygen.calls p t code ⦃ r => Matches (fun a b => a.1 = b.1 ∧ IsLayout a.2 b.2) r o ⦄ := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨b0, e0, ⟨L, b9⟩, run, fin⟩ := run
  simp only [steps, run_bind, run_need, Prod.mk.injEq] at run
  obtain ⟨⟨made, D1⟩, b1, e1, D2, b2, e2, D3, b3, e3, ⟨folded, tops⟩, b4, e4, _, b4, ⟨h2, -, rfl⟩, slots, b5, e5, last, b6, e6, run⟩ := run
  dsimp only at *
  have sizes := hv.sizes
  have sl := hv.slots
  have ft := ht.2.2.1
  simp only [Profile.of] at sizes sl ft
  have big := usize_big
  unfold keygen.calls
  step as ⟨i, hi, _⟩
  have pi : i.val = 2 ^ p.n.val := by
    rw [hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U32.size, U32.numBits]
    exact Nat.pow_lt_pow_right (by omega) (show p.n.val < 32 by omega) |>.trans_le (by norm_num)
  have two : 2 ≤ 2 ^ p.n.val := by simpa using Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ p.n.val by omega)
  step as ⟨all, hall, _⟩
  have ea : word32 (2 ^ p.n.val - 1) = all := by rw [← pi, show i.val - 1 = all.val by simp [hall], word32_of_val]
  rw [ea] at e0 e1 run
  have card0 : 0 < card all := List.length_pos_of_mem (a := 0) (mem_listed.2 ⟨by omega, by
    rw [hall, pi]; simp; omega⟩)
  step as ⟨i1, hi1⟩
  step with panel_spec W all 0#usize i1 (.inr card0) (by simp; omega) as ⟨narrow, hn⟩
  rw [show narrow = panel all 0 (p.f.val + 1) by rw [hn, hi1], guarded_eq, bind_tc_ok]
  obtain ⟨b, e00, e0⟩ := Option.bind_eq_some_iff.1 e0
  obtain ⟨⟨⟨⟩, _⟩, e1', rfl⟩ := Option.map_eq_some_iff.1 e0
  step with (B.builder W).2.1 t _ (by omega) b e00 as ⟨c, ec⟩
  cases ec
  step with (B.lanes W).2.2.2.2.1 code k all hc hk as ⟨d0, hd0⟩
  step with ((B.builder W).2.2 c).1 p all _ e1' as ⟨c0, ec⟩
  cases ec
  step with firsts_follows W B p (by omega) (by omega) hd0 e1 as ⟨c1, d1, m, em, ec, hd1, lm⟩
  cases ec; cases em
  step with (B.builds W d1 D1 hd1 c1).2.1 false 1#usize D2 b2 e2 as ⟨d2, c2, hd2, ec⟩
  cases ec
  step with (B.builds W d2 D2 hd2 c2).2.1 true 4#usize D3 b3 e3 as ⟨d3, c3, hd3, ec⟩
  cases ec
  have code3 : D3.code = k := by
    have a : ∀ {D D' late r s s'}, Dealing.open D late r s = some (D', s') → D'.code = D.code := by
      intro D D' late r s s' h
      simp only [Dealing.open, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, -, _, _, -, _, _, -, rfl, -⟩ := h
      rfl
    rw [a e3, a e2]
    exact firsts_code e1
  step with all_folds_follows W B hd3 (code3 ▸ hc) m.deref (by simp; omega) (by simpa using e4) as ⟨fo, tp, c4, ef, et, ec, lf, sf⟩
  cases ec; cases ef; cases et
  step with fourths_follows W B p (by omega) m fo tp h2 lm (by simpa [lm] using lf) sf e5 as ⟨c5, sv, es, ec⟩
  cases ec; cases es
  have ls : sv.val.length ≤ 32 := by have := mapM_length e5; simp [lm] at this; omega
  step with steady_follows W B sv.deref tp h2 (by simpa using e6) as ⟨st, hst, eb⟩
  cases eb
  simp only [late] at h2
  by_cases h : 3 < tp.val ∧ ∀ r ∈ last, r ≤ tp.val + 1
  · rw [if_pos (hst.2 h)]
    rw [if_pos h] at run
    simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, b6, e7, bits, b7, e8, rho, b8, e9, tt, b9, e10, rfl, rfl⟩ := run
    step with turn_call W B 0#usize e7 as ⟨c6, ec⟩
    cases ec
    step with source_call e8 256#usize rfl as ⟨a', p1, ea, eb⟩
    cases ea; cases eb
    rw [linear_eq, bind_tc_ok]
    step as ⟨i2, hi2⟩
    have k9 := open_call (c := { c6 with program := p1 }) e9 i2 hi2
    dsimp only [Profile.of] at k9
    step with k9 as ⟨a', p2, ea, eb⟩
    cases ea; cases eb
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with (B.pieces W).2.1 { c6 with program := p2 } p.n i3 profile.LOW i4 tt b9 (by rw [hi3, hi4, low_val]; exact e10)
      as ⟨v, c7, ev, ec⟩
    cases ec; cases ev
    simp only [Option.elim_some, Build.finish, Option.map_eq_map, Option.map_map, Option.map_eq_some_iff] at fin
    obtain ⟨r, er, rfl⟩ := fin
    have er : Program.finish c7.program = ok r := returns_eq_some.1 er
    rw [er, bind_tc_ok]
    cases r with
    | Ok P => simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches, outcome, Except.map, IsLayout, late] using ⟨hc, hk, hd3, ls, h2⟩
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, Matches, outcome, Except.map,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · rw [if_neg (mt hst.1 h)]
    rw [if_neg h] at run
    cases run; cases fin
    simp [Matches]

theorem program_follows (c : profile.Profile) (t) :
    Tells (keygen.program c t) (program (.of c) t) (Matches fun a b => a.1 = b.1 ∧ IsLayout a.2 b.2) := by
  intro o run
  unfold keygen.program
  unfold program at run
  step with valid_spec c as ⟨v, hv⟩
  by_cases h1 : (Profile.of c).Valid
  · rw [if_pos (hv.2 h1)]
    step with profile_fits_spec W c t as ⟨f, hf⟩
    by_cases h2 : (Profile.of c).Fits t
    · rw [if_pos (hf.2 h2)]
      rw [if_pos ⟨h1, h2⟩] at run
      step with of_spec c.f c.n as ⟨k, hk⟩
      generalize e : Code.of c.f.val c.n.val = k' at hk
      rw [show Code.of (Profile.of c).f (Profile.of c).n = k' from e] at run
      cases hk with
      | none => cases run; simp [Matches]
      | some hc => exact calls_follows W B c t h1 h2 hc (.inl ⟨_, _, e⟩) run
    · rw [if_neg (mt hf.1 h2)]
      rw [if_neg (fun h => h2 h.2)] at run
      cases run; simp [Matches]
  · rw [if_neg (mt hv.1 h1)]
    rw [if_neg (fun h => h1 h.1)] at run
    cases run; simp [Matches]

omit W B in
/-- A plan comes on valid terms only. -/
theorem program_valid {p : Profile} {t a} (run : program p t = some (.ok a)) : p.Valid ∧ p.Fits t := by
  by_contra h
  simp [program, h] at run

end Refine.Yedoma.Keygen
