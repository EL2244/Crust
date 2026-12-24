import Refine.Pingo.Proof.LateSteps.Stands
import Refine.Pingo.Proof.LateSteps.Commit.Loop
/-! # Commit -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open Refine.Pingo.Bound (Kind Wait Free State)
attribute [local instance] kind
variable {Γ : Family} [Keys] [Wait] {key : key.Key} {K : Signer Γ} {O : Outside} {D : Draws} {live} (c : Ctx key K O live) (d : Meets key O D)
  {p s} (h : Bound.Stands K O live key p s)
set_option linter.unusedSectionVars false
include c d h
open Refine.Pingo.Bound (ready_of view_eq label_spec) in
theorem commit_step (x : Slice U8) (u0) : Runs (session.bound.Pool.commit p x u0)
    (Bound.blocking (fun y tr _ b => commit K O D y tr b (bytes u0.val)) (bytes x.val) s) (Bound.Gave (Bound.Stands K O live key)) := by
  unfold session.bound.Pool.commit
  rw [Cm.arc, bind_tc_ok, h.1.1]
  obtain ⟨pool, ready, e⟩ | e : (∃ a b, p.plain.stage = .Ready a b) ∨ ∀ a b, p.plain.stage ≠ .Ready a b := by
    cases p.plain.stage <;> simp
  swap
  · have := Bound.unready h e (fun y tr _ b => commit K O D y tr b (bytes u0.val)) (bytes x.val)
    cases e' : p.plain.stage <;> first | exact this | exact (e _ _ e').elim
  obtain ⟨y, tr, m, hh, rfl⟩ := ready_of h e
  obtain ⟨hk, hl, -, rfl, -, late, -, -⟩ := Bound.parts h e
  replace late : p.late = true := late
  rw [e]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine Bound.block_frame c h e x _ _ rfl _ (fun a q s1 r => ⟨⟨s1⟩, rfl, by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]⟩) (fun _ _ _ => by simp [commit, run_throw]) ?_
  intro b u q s1 r s l tk
  have hu := tk.held
  have hq := tk.pid
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize hh[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok ⟨_, rfl, rfl⟩ | skip
  rename_i early leaves
  have he : Bound.EarlyIs K O y.pid b.val early leaves none := hu
  have hw := c.words
  have mx := hw.max
  have row := (seats Γ K.j _ c.isKey.row.1)
  simp only [commit, run_bind, run_done]
  refine Runs.step (spec_mono (done_spec l) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  subst hs0
  simp only [branch_ok, bind_tc_ok, Cm.arc, Option.bind_eq_bind, Option.bind_some, run_bind, run_orElse]
  have ls : key.set.val.length = Γ.row.T := by simpa [nats] using congrArg List.length c.isKey.set.1
  have lj : key.place.val < key.set.val.length := by rw [ls, c.isKey.set.2]; exact K.j.2
  refine Runs.step ?_
  step as ⟨party, ep⟩
  have hp : party.val = K.party K.j := by
    have := congrArg (·[key.place.val]?) c.isKey.set.1
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem lj, List.getElem?_ofFn, Option.map_some] at this
    rw [dif_pos (ls ▸ lj)] at this
    rw [ep, Option.some.inj this]; congr 1; exact Fin.ext c.isKey.set.2
  refine Runs.step (spec_mono (turn_of_spec c b) fun r4 h4 => ?_)
  rcases hp4 : K.part (b.val % Γ.turns) with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | a <;> first | exact h4.elim | skip
  · cases h4
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 he.1)
  simp only [branch_ok, bind_tc_ok, Option.elim_some, Option.bind_some, run_bind, run_orElse, hsl, run_ends, Option.bind_eq_bind]
  refine Runs.step (spec_mono row.1 fun i hi => ?_)
  have pos : 0 < Γ.turns := by unfold Family.turns; split <;> [omega; exact K.j.pos]
  refine Runs.step ?_
  step as ⟨i1, hi1⟩
  refine Runs.step (spec_mono (c.own_slot b.val i1 (by rw [hi1, hi])) fun o ho => ?_)
  rw [hsl] at ho
  obtain ⟨so, rfl, hso⟩ := Option.map_eq_some_iff.1 ho
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  rw [Option.bind_map]
  have fr := fix_runs c q.pid b p.plain.layout.attempts hl.2
  rw [hq] at fr
  refine Runs.bind ((congrArg (session.bound.fix key q.pid b p.plain.layout.attempts) late).symm ▸ fr) ?_
  rintro ⟨fixed, radii, salts⟩ l hfx ⟨f1, f5, f2, f3, f4⟩
  dsimp only at f1 f2 f5
  simp only [Function.comp, run_bind, run_ends, Option.bind_eq_bind, Option.bind_map]
  simp only [zeroize.Zeroizing.new, Cm.deref_mut, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
  refine Runs.step ?_; step as ⟨tb, g1, g2, g3⟩
  obtain ⟨t2, back⟩ := tb
  dsimp only at g1 g2 g3; simp only [uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨t4, g4⟩
  refine Runs.step ?_; step as ⟨tc, g5, g6, g7⟩
  obtain ⟨t5, back1⟩ := tc
  dsimp only at g5 g6 g7; simp only [uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨t7, g8⟩
  have hvw : bytes (back1 t7).to_slice.val = bytes ready.tr.val ++ bytes u0.val := by
    rw [to_slice_val, g7, g3, g4, g8, Array.repeat_val]
    exact (congrArg bytes (view_eq _ _ (by simp) (by simp))).trans (by simp)
  refine Runs.step (spec_mono (Bound.draws_spec c q.pid b 5#u8 _ (by simp)) fun d0 hd => ?_)
  clear g1 g2 g3
  rw [hq, hvw, show byte 5#u8 = 5 from rfl] at hd
  simp only [zeroize.Zeroizing.new, Cm.deref_mut, bind_tc_ok, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, ct.open]
  refine Runs.step (spec_mono (Glaze.fill_spec d0 _ hd) ?_)
  rintro ⟨d1, s1⟩ ⟨g1, g2, g3⟩
  have l48 : (Array.repeat 48#usize 0#u8).to_slice.length = 48 := by simp
  rw [l48] at g1 g2 g3
  simp only [uncurry_apply_pair]
  have lp : y.pid.length = 64 := by rw [← hq]; simp
  have na : p.plain.layout.attempts.val = l.length := hl.2.trans f3.symm
  have ll : l.length < 2 ^ 16 := f3 ▸ c.size
  refine Runs.step (spec_mono (Bound.commit_spec hw q.pid ready.tr b party _ p.plain.layout.attempts (by omega)) ?_)
  rintro ⟨cm, cells⟩ ⟨c1, c2⟩
  have sd : bytes ((Array.repeat 48#usize 0#u8).from_slice s1).val = read (K.draws y.pid b.val 5 (bytes ready.tr.val ++ bytes u0.val)) 0 48 := by
    rw [Glaze.back_val _ _ g1, g2]
  simp only [uncurry_apply_pair]
  rw [hq, hp, sd] at c1 c2
  generalize read (K.draws y.pid b.val 5 (bytes ready.tr.val ++ bytes u0.val)) 0 48 = sdv at *
  unfold Bound.named
  generalize hnm : input y.pid [b.val, K.party K.j] ++ bytes ready.tr.val = nm at c1 c2 ⊢
  have lc : cells.val.length = l.length * 1536 := by simpa [nats, na] using congrArg List.length c2
  obtain ⟨lab, hlab, -⟩ := spec_imp_exists label_spec
  rw [hlab, bind_tc_ok]
  refine Runs.step (spec_mono row.1 fun i2 hi2 => ?_)
  refine Runs.step ?_
  step as ⟨i3, hi3⟩
  refine Runs.step (spec_mono (row.2.1 i3 (by rw [hi3, hi2]; exact Nat.mod_lt _ pos)).1 fun acts hacts => ?_)
  simp only [alloc.vec.Vec.reserve_exact, bind_tc_ok, late]
  have ml := main_loop c d q.pid ready.tr b party _ hp t _ h4 l na ll fixed f1 radii f5 (fun z hz => ⟨(f4 z hz).2.1, (f4 z hz).2.2.2⟩) _ d1 g3 (cellPad nm sdv)
    (fun i => Nat.mod_lt _ (by norm_num)) ⟨cells⟩ (alloc.vec.Vec.with_capacity _ p.plain.layout.attempts) ⟨early.radii.val⟩ (he.2.2.2.2 rfl) lab hlab acts
    ((List.finRange _).map (Γ.seat K.j b.val)) (by
      rw [hacts, hi3, hi2, List.map_map, List.ofFn_eq_map]
      exact List.map_congr_left fun a _ => by simp only [Function.comp, Family.seat, Nat.mod_mod])
    ⟨rfl, rfl, rfl, rfl, .nil, by simpa using lc, rfl, fun i hi => by
      rw [List.length_map] at hi
      have := congrArg (·[i]?) c2
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (lc ▸ hi), List.getElem?_range (na ▸ hi), Option.map_some] at this
      rw [if_neg (by omega), getElem!_pos cells.val i (lc ▸ hi)]
      exact Option.some.inj this, by simp⟩
  rw [hq] at ml
  refine Runs.bind ml ?_
  rintro ⟨z2, cells2, void, nonces, latents⟩ ⟨z, iz⟩ - ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, r1, r2⟩
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 r1 r2 ⊢
  rw [List.length_map] at a6 a8
  rw [List.take_of_length_le (by simp)] at a2
  refine Runs.some ?_
  step with input_spec hw q.pid as ⟨w, hw1⟩
  have hw1 : bytes (alloc.vec.Vec.deref w).val = input y.pid [b.val] := by simpa [nats, hq] using hw1
  have lw : (alloc.vec.Vec.deref w).length = 66 := by simpa [input, lp, two] using congrArg List.length hw1
  have act := c.isKey.row.1.1.active
  have a17 : Γ.row.active ≤ 17 := Nat.le_trans (by simpa using Fintype.card_le_of_injective _ (c.seat_inj 0)) c.isKey.seeds.2.2.2.2.1
  step with ((locks c.laws hw _ _ _ _ _ _ _ c.isKey.row.2 c.isKey.seeds).2 (alloc.vec.Vec.deref w) (by omega)).1 key.group.val.d.row.active so p.plain.layout.attempts
    (by rw [act, hso]; exact sl.2) (by omega) (by omega) as ⟨sums, hsums⟩
  step with Nm.cell_bytes_val as ⟨j2, hj2⟩
  step as ⟨j3, hj3⟩
  step as ⟨i4, hi4⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i4) cm.to_slice (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨out1, ho1⟩
  have cs : nats cells2.val.val = (z.flatMap (·.2)).mapIdx fun i c => (cellPad nm sdv i + c) % 1024 := by
    refine List.ext_getElem (by simpa [nats, a7] using a6) fun i h1 h2 => ?_
    have hi : i < l.length * 1536 := by simpa [a7] using h2
    have := a8 i hi
    rw [if_pos hi, getElem!_pos cells2.val.val i (by simpa [nats] using h1), getElem!_pos _ i (by omega)] at this
    simpa [nats] using this
  have l2 : (alloc.vec.Vec.deref cells2.val).length = l.length * 1536 := by simpa using a6
  have sm : ∀ u ∈ (alloc.vec.Vec.deref cells2.val).val, u.val < 2 ^ (10#u32 : U32).val := fun u hu => by
    have : u.val ∈ nats cells2.val.val := List.mem_map_of_mem (by simpa using hu)
    rw [cs, List.mem_mapIdx] at this
    obtain ⟨i, _, e⟩ := this
    rw [← e]; exact Nat.mod_lt _ (by norm_num)
  step with pack_spec hw 10#u32 (by simp) (alloc.vec.Vec.deref cells2.val) out1 sm
    (by rw [l2]; simp [ho1, alloc.vec.Vec.with_capacity]; omega) as ⟨out2, ho2⟩
  refine spec_bind (Bound.put_spec tk _) ?_
  rintro ⟨_, s2⟩ ⟨⟨w2, rfl, hw2⟩, hs2⟩
  refine (spec_ok _).2 ⟨out2, _, w2, ⟨s2⟩, by rw [← late], ?_, hw2, hs2, ?_, by simp⟩
  · rw [ho2, ho1, l2, List.length_mapIdx, a7, ← cs]; simp [c1, alloc.vec.Vec.with_capacity]
  refine ⟨⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, fun _ => ⟨l, hfx, r1, ?_⟩⟩, ⟨by simp [a1, f3], ?_, ?_, by simp [a3], by simp [a4], ?_, ?_, ?_⟩, sd, c1⟩
  · refine List.forall₂_iff_get.2 ⟨by simp [a1], fun j h1 h2 => ?_⟩
    have hj : j < z.length := by simpa using h2
    have := congrArg (·[j]?) a2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ⟨this.1, (f4 _ (List.getElem_mem h1)).2.1, r2 j _ _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem h1)⟩
  · rw [f1]; simpa [Function.comp_def] using (congrArg (List.map Prod.fst) a2).symm
  · rw [f2]; simpa [Function.comp_def] using (congrArg (List.map Prod.snd) a2).symm
  · exact List.forall₂_map_right_iff.2 a5
  · intro s' hs'
    obtain rfl : sl = s' := Option.some.inj (hsl.symm.trans hs')
    rw [hsums, hw1, act, hso, na, f3]; rfl
  · intro k u hu
    rw [List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    have := List.mem_map_of_mem (f := fun z : Attempt × List ℕ => (z.1.fixed, z.1.salt)) (List.mem_of_getElem? hu)
    rw [a2, List.mem_map] at this
    obtain ⟨v, hv, e⟩ := this
    exact ⟨(Prod.mk.inj e).1 ▸ (f4 v hv).1, a9 k u hu⟩

end Late
end Refine.Pingo
