import Refine.MoulinMajorityFull.Proof.PackedRunBlockMade
import Refine.MoulinMajorityFull.Proof.PackedRunBlockSend
import Refine.MoulinMajorityFull.Proof.PackedRunBlockSix
open Refine.MoulinMajorityFull.Packed MoulinMajority.Packed
open Rust moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical Aeneas.Std.WP Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

omit X in
theorem five_built (ht : Ok C.t) {x s γ fl mw ms} (h : Stage C 5 x s γ fl mw ms) {sums} (hs : SumsAt C.t (C.V s) mw sums)
    {p ly mw₁} (i1 : Packed.Is p C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ 5 mw₁ ms)
    (d1 : Did (ptsW C.t (C.V s)) fl.packed.wide mw p.wide mw₁ (2 ^ 23) ((leading C.t (γ 3) 5).map (evalP (C.V s))) 0 0)
    (k1 : mw₁.kept = mw.kept) (L1 : Leads C.t (γ 3) 5 .Mixed 0 (C.t.attempts / 4) p) (l1 : ly.length = C.t.attempts / 4)
    (w1 : ∀ b (hb : b < ly.length), (wv ly[b]).listed = 0 ∧ mw₁.Has (wv ly[b]) (44 * polysPerUnit C.t)
      fun ys j => C.V s false (mixAt C.t (44 * polysPerUnit C.t * b + j)) + ys (placesTo C.t 5 + 44 * polysPerUnit C.t * b + j))
    {q mw₂ coins} (b : Boarded C (C.V s) 5 p.wide mw₁ q mw₂ coins) (k2 : mw₂.kept = mw₁.kept) :
    Built C.t 5 mw ms mw₂ ms ∧ (Boardable { p with wide := q } C.t C.party (C.V s) γ 5 mw₂ ∧
      ∀ e ∈ p.named.val.drop p.next.val, e.2.1.covers.val.length = 44 * polysPerUnit C.t ∧
        ∃ b < C.t.attempts / 4, e.1.val = placesTo C.t 5 + 44 * polysPerUnit C.t * b) ∧
    ∀ V', Agrees C.t 5 (C.V s) V' → SumsAt C.t V' (nextW C V' (γ 3) 5 mw₂) sums ∧ MixedAt C.t V' (nextW C V' (γ 3) 5 mw₂) ly := by
  have F := ht.facts
  have := F.T_le
  obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := joined ht h (by omega) (by omega) d1 (by omega) b
  refine ⟨⟨⟨j4, j5, j6, j7 (by simp; omega), fun _ => by rw [k2, k1, h.rests.room.2.2.2.2.1 (by omega)]⟩, h.still (by omega)⟩,
    (L1.went i1 b.went).boardable ht (.inl ⟨rfl, rfl⟩) j1 j2, fun V' hV => ⟨hs.next ht le_rfl hV j4 _, l1, fun c hc => ?_⟩⟩
  have hc' : c < C.t.attempts / 4 := l1 ▸ hc
  refine holds_next (by omega) j3 (w1 c hc).1 (j0 := 44 * polysPerUnit C.t * c) ((w1 c hc).2.grows b.went.grows) (by
    have := block_lt ht hc' (x := 44 * polysPerUnit C.t - 1) (by have := F.c_pos; omega); simp; omega) fun i hi => ?_
  have lt := block_lt ht hc' hi
  rw [← agrees_plain hV (by omega) ((F.mixAt_lt lt).trans_le (by rw [plain_count]; omega)), landedAt,
    show kindAt C.t (γ 3) 5 (44 * polysPerUnit C.t * c + i) = .Mixed by simp [kindAt, lt]]
  simp only [show ¬ (5 = 6) by omega, if_false, Nat.sub_zero]
  rfl

theorem blocks_meets (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {drawn sums bits}
    (h : After4 C (drawn, sums, bits) (x, fl) γ s) :
    Meets X.toTables (line2 C) endKind (block_rounds C.I x fl drawn (alloc.vec.Vec.deref sums) bits)
      ((earlyP C.p (staged C.t C.i γ 4 2)).run s) (C.line x)
      fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 4 γ γ' ∧ After6 C d z γ' v.2 := by
  obtain ⟨mw, ms, st, hd, hs, hb⟩ := h
  dsimp only at st hd hs hb
  have ht := hC.task
  have F := ht.facts
  have := F.B_le; have := F.T_le; have := F.c_le; have := F.k2; have := F.K32; have hB := F.B_blocks; have := F.cands_le
  have := F.width_le; have := mixing_le ht
  obtain ⟨-, -, e5, e6, -⟩ := further_eq ht.packed
  have hs' : SumsAt C.t (C.V s) mw (alloc.vec.Vec.deref sums).val := by rwa [Audit.deref_val]
  have err (z : Self × packed.program.Packed) : line2 C (z.1, { fl with packed := z.2 }) = C.line z.1 := rfl
  unfold block_rounds
  refine meets_pre (sizes_spec ht st) ?_
  rintro ⟨kk, cc, cnt⟩ ⟨hk, hc, hn⟩
  dsimp only at hk hc hn
  refine meets_pre (st.signs ht (by omega)).2 fun a ha => ?_
  refine meets_pre (mixing_spec ht st hs' cc hc ha rfl) ?_
  rintro ⟨p, ly⟩ ⟨m1, i1, d1, k1, L1, s1, r1, l1, w1⟩
  dsimp only at i1 d1 L1 s1 r1 l1 w1
  rw [← hB, Nat.mul_assoc 64, ← hB] at d1
  have d1' := d1.cast (k' := 2 ^ 23) (L' := (leading C.t (γ 3) 5).map (evalP (C.V s))) (by omega)
    (by rw [leading_eq, List.map_map]; rfl) rfl rfl
  refine meets_pre (Check.div_ceil_spec fl.attempts kk (by omega)) fun gr hg => ?_
  refine meets_pre (pairs_spec ht (opens_of ht st (by omega) (by omega) d1' (by omega) (by simp [leading_len]))
    ⟨hb.1, hb.2.grows d1.went.grows⟩ (by rw [hg, st.attempts, hk]; rfl) rfl) ?_
  rintro ⟨p1, cs⟩ ⟨ep, m2, b2, k2⟩
  obtain ⟨q, rfl⟩ : ∃ q, p1 = { p with wide := q } := ⟨_, ep⟩
  dsimp only at b2
  obtain ⟨B5, ⟨Bd, N5⟩, nx5⟩ := five_built ht st hs i1 d1' k1 L1 l1 w1 b2 k2
  refine meets_staged (Q := Next C 5 s γ fl { p with wide := q } m2 ms) (send_next hC le_rfl (by omega) st B5 (is_went i1 b2.went) Bd r1 N5
    (fun _ => st.rests.ready.2) nofun (by rw [e5]; exact .nil) (by simp) (by rw [e5]; rfl) rfl) ?_
    fun e z => ⟨_, by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok], err z⟩
  rintro d ⟨x5, p2⟩ r5 s5 ⟨ms5, st6, f5, -⟩
  rw [if_pos (test_other (by omega))]
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  set γ5 := update γ 5 r5 with hγ5
  have g3 : γ5 3 = γ 3 := update_of_ne (by omega) ..
  obtain ⟨hs6, hy6⟩ := nx5 _ f5.agrees
  have c6 := b2.next _ (γ 3) f5.agrees
  have hd6 : Drawn C γ5 drawn := by unfold Drawn; rwa [g3]
  refine meets_pre (naming_spec ht st6 (by rwa [Audit.deref_val]) cc hc hy6 hd6 rfl) ?_
  rintro ⟨p3, dr, md⟩ ⟨rfl, m3, i3, d3, k3, L3, s3, r3, o3, l3⟩
  dsimp only at i3 d3 L3 s3 r3 o3 l3
  rw [← hB, Nat.mul_assoc 47, ← hB] at d3
  have d3' := d3.cast (k' := 2 ^ 23) (L' := (leading C.t (γ5 3) 6).map (evalP (C.V s5))) (by omega)
    (by rw [leading_eq, List.map_map]; rfl) rfl rfl
  have t3 := (st6.r3 (by omega)).2
  refine meets_pre (not_live_spec _ cnt) fun v hv => ?_
  have aud : ∀ a ∈ nats (alloc.vec.Vec.deref v).val, a ∈ (γ5 3).audited ∧ a < C.t.candidates := by
    have lv : nats dr.live.val = (List.range C.t.candidates).filter (· ∉ (γ5 3).audited) := hd6.live
    rw [Audit.deref_val, hv, Audit.deref_val, lv, hn]
    intro a ha
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, not_and, not_not] at ha
    exact ⟨ha.2 ha.1, ha.1⟩
  refine meets_pre (cx_covers_spec p3.layout cc _ (by rw [i3.layout.width, i3.layout.mixing])
    (lt_of_le_of_lt (Nat.mul_le_mul (by omega : _ ≤ 128) (by omega : _ ≤ 128 * 352)) (by omega)) (by omega)
    (by rw [← nats_length, Audit.deref_val, hv]; exact (List.length_filter_le ..).trans (by simp; omega))
    fun z hz => (aud _ (List.mem_map_of_mem hz)).2.trans_le (by omega)) fun au hau => ?_
  refine meets_pre (unserved_spec i3 au fun z hz => L3.unserved ht t3 (fun a ha => (aud a ha).1)
    (by rw [← hc, ← hau]; exact List.mem_map_of_mem hz)) fun _ _ => ?_
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry]
  refine meets_pre (round_spec ht le_rfl (by omega) (opens_of ht st6 (by omega) (by omega) d3' (by omega) (by simp [leading_len]))
    (coins := cs.slice) (c6.grows d3.went.grows) (by simp)) ?_
  rintro ⟨q4, cs4⟩ ⟨m4, b4⟩
  dsimp only at b4
  obtain ⟨j1, j2, -, j4, j5, j6, j7⟩ := joined ht st6 (by omega) (by omega) d3' (by omega) b4
  obtain ⟨Bd6, N6⟩ := (L3.went i3 b4.went).boardable (seat := C.party) ht (.inr ⟨rfl, rfl⟩) j1 j2
  refine meets_staged (Q := Next C 6 s5 γ5 { fl with packed := p2 } { p3 with wide := q4 } m4 ms5.settle)
    (send_next hC (by omega) (by omega) st6 ⟨⟨j4, j5, j6, j7 (by simp; omega), by omega⟩, st6.still (by omega)⟩ (is_went i3 b4.went) Bd6 r3 N6
    (fun _ => st6.rests.ready.2) nofun (by rw [e6]; exact .nil) (by simp) (by rw [e6]; rfl) rfl) ?_
    fun e z => ⟨_, by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok], err z⟩
  rintro d6 ⟨x6, p5⟩ r6 s6 ⟨ms6, st7, f6, fit, -⟩
  rw [if_pos (test_other (by omega))]
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  have lm : md.val.length = C.t.attempts / 4 := by simpa using congrArg List.length l3
  refine meets_pre (made_spec ht st7.pk st7.rests.ready.2 (fit.mono (by omega)) kk cc _ hk hc (by simpa using hs'.1) (member := C.party)
    (ρ := C.R.read s6) lm (fun b hb => ?_) rfl) ?_
  · have hb' : b < (p3.named.val.drop p3.next.val).length := by rw [L3.count.1]; omega
    obtain ⟨N, o⟩ := L3.each b hb'
    have e := congrArg (·[b]?) l3
    simp only [List.getElem?_map, List.getElem?_eq_getElem hb, List.getElem?_range (lm ▸ hb), Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at e
    have mem : (p3.named.val.drop p3.next.val)[b] ∈ p5.named.val := by
      rw [show p5.named = p3.named from f6.named.1]; exact List.mem_of_mem_drop (List.getElem_mem hb')
    refine ⟨⟨_, mem, N.1, N.2.1, N.len, e.1 ▸ o rfl⟩, ?_⟩
    have := f6.six rfl _ (List.getElem_mem hb')
    rwa [N.len, N.1, Nat.add_sub_cancel_left, ← UScalar.eq_of_val_eq (e.2.trans N.1.symm)] at this
  rintro ⟨p6, made⟩ ⟨ep, ms7, a7, k7, w7, M7⟩
  obtain ⟨sm, rfl⟩ : ∃ sm, p6 = { p5 with summed := sm } := ⟨_, ep⟩
  refine meets_done ⟨_, _, rfl, rfl, fun e he => by rw [update_of_ne (by omega), hγ5, update_of_ne (by omega)], _, _,
    st7.summed a7 (fit.mono (by omega)) k7 w7, b4.next _ _ f6.agrees, M7⟩
end Refine.MoulinMajorityFull.PackedRun
