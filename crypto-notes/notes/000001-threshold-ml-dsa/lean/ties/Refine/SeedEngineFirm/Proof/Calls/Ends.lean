import Refine.SeedEngineFirm.Proof.Party.Prepare
import Refine.SeedEngineFirm.Proof.Party.Lists
import Refine.SeedEngine.Proof.Run.Finish
/-! # Firm parties: settle, stop, close and finish -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {P : Plan}

/-- The note of the preparer with rank i is a public vector of 512 bits. -/
theorem lock_at (F : FirmOk P) (b : P.run = false) {i : ℕ} (hi : i < (listed (preparers P)).length) :
    i < (locks P).length ∧ (locks P)[i]! < P.steps.val.length ∧ ∃ u, (step P (locks P)[i]!).public = some u ∧ IsShown P u.val .Bit 512 := by
  have L := (F.batch b).locks.1
  have li : i < (locks P).length := L.length_eq ▸ hi
  obtain ⟨⟨lt, k, ring, count⟩, -⟩ := (List.forall₂_iff_get.1 L).2 i li hi
  simp only [List.get_eq_getElem] at lt k ring count
  rw [getElem!_pos (locks P) i li]
  have rule := (F.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [k] at rule
  obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 rule.2.2.2.2.2.2.2.2.2.2
  exact ⟨li, lt, u, eu, ring ▸ count ▸ (rule.1 u eu).1⟩

theorem unlocks_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (b : x.plan.run = false) (R : Acts r x) (all : Slice Usize) (reply : Slice U8)
    (ha : nats all.val = listed (preparers x.plan)) (hl : reply.val.length = 32 * ((listed (preparers x.plan)).length - 1))
    (th : ∀ j ∈ besides (preparers x.plan) x.me, (x.noteOf j).There) : run.firm.Run.unlocks r all reply ⦃ o => (o = true ↔
      ∀ j ∈ besides (preparers x.plan) x.me, encode (deg x.plan) .Bit (x.noteOf j) =
        lockOf x.rid j (piece (bytes reply.val) (32 * (besides (preparers x.plan) x.me).idxOf j) 32)) ⦄ := by
  have um := umax W
  have nd := listed_nodup (preparers x.plan)
  have la : all.val.length = (listed (preparers x.plan)).length := by rw [← ha, nats_length]
  have l32 := listed_le (preparers x.plan)
  have whole : ((listed (preparers x.plan)).erase x.me).length = (listed (preparers x.plan)).length - 1 := List.length_erase_of_mem R.bounds.1
  have mem {j} : j ∈ besides (preparers x.plan) x.me ↔ j ≠ x.me ∧ j ∈ listed (preparers x.plan) := nd.mem_erase_iff
  unfold run.firm.Run.unlocks run.firm.Run.unlocks_loop
  refine index_loop _ (fun k (a : Usize × Bool) => a.1.val = 32 * (((listed (preparers x.plan)).take k).erase x.me).length ∧
    (a.2 = true ↔ ∀ j ∈ (listed (preparers x.plan)).take k, j ≠ x.me → encode (deg x.plan) .Bit (x.noteOf j) =
      lockOf x.rid j (piece (bytes reply.val) (32 * (besides (preparers x.plan) x.me).idxOf j) 32))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, g⟩ hi e ⟨h1, h2⟩
    have hi : i.val < all.val.length := by simpa using hi
    have hi' : i.val < (listed (preparers x.plan)).length := la ▸ hi
    have nx := erase_take_succ nd (j := x.me) hi'
    have le : (((listed (preparers x.plan)).take (i.val + 1)).erase x.me).length ≤ (listed (preparers x.plan)).length - 1 :=
      whole ▸ ((List.take_sublist _ _).erase _).length_le
    obtain ⟨li, lt, u, eu, a1, a2, a3, a4⟩ := lock_at F b hi'
    simp only at h1 h2
    simp only [run.firm.Run.unlocks_loop.body, e, bind_tc_ok, R.fixed.1]
    step with (B.reads x.plan).2.2.2.1 as ⟨s, hs⟩
    have ls : i.val < s.val.length := by rw [← nats_length, hs]; exact li
    step as ⟨p, hp⟩
    have ep : (locks x.plan)[i.val]! = p.val := by rw [← hs, getElem!_pos _ i.val (by simpa using ls)]; simp [nats, hp]
    rw [ep] at lt eu
    refine spec_bind (step_at p lt) ?_
    rintro _ rfl
    step as ⟨j, hj⟩
    have q : j.val = (listed (preparers x.plan))[i.val] := by simp [← ha, nats, hj]
    simp only [eu, List.take_succ_eq_append_getElem hi', ← q, List.forall_mem_append, List.forall_mem_singleton, ← h2] at nx le ⊢
    split <;> rename_i c
    · have c : j.val ≠ x.me := by simpa [nums, R.fixed.2.1] using c
      have note : x.noteOf j.val = x.mem.publics u.val := by
        rw [Member.noteOf, q, nd.idxOf_getElem, ep, Check.shownAt, eu]; rfl
      rw [if_neg c] at nx
      refine spec_bind (public_is R.store u a1 a4) fun d hd => spec_bind (words_spec d) fun ws hw => ?_
      rw [a2, a3] at hd
      obtain ⟨w, e1, e2, pl⟩ := hd.bit (note ▸ th _ (mem.2 ⟨c, q ▸ List.getElem_mem hi'⟩))
      rw [e1] at hw
      refine spec_bind (put_bits_spec W _ ws 512#usize (by simp) (by rw [hw]; exact (congrArg (64 * ·) pl.1).ge) (by simp)) fun y hy => ?_
      step as ⟨j', hj'⟩
      obtain rfl : j' = j := hj'.trans hj.symm
      step as ⟨a', ha'⟩
      step as ⟨v, hv, hv'⟩
      refine spec_bind ((B.commits W).2 r.rid r.rid j' j' v).2.2.1 fun z hz => ?_
      have ey : bytes y.val = encode (deg x.plan) .Bit (x.noteOf j'.val) := by
        rw [hy, note, e2, pl.encode F.toFramed.degree le_rfl (by have := F.toFramed.deg_bounds; omega), hw]; rfl
      have eq : alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq Global core.cmp.PartialEqU8 y z = ok (decide (y.val = z.val)) := by
        unfold alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq core.cmp.sameList
        split
        · exact core.cmp.listEq_lawful _ (fun _ _ => rfl) _ _
        · rename_i n
          rw [decide_eq_false fun e => n (by rw [e])]
      rw [eq, bind_tc_ok]
      step as ⟨a'', ha''⟩
      refine ⟨_, rfl, by simp only [ha'', nx, h1]; ring, ?_⟩
      have ev : bytes v.val = piece (bytes reply.val) (32 * (besides (preparers x.plan) x.me).idxOf j'.val) 32 := by
        rw [q, idx_besides hi' (q ▸ c), ← h1, hv, piece]
        simp [List.slice, ha', bytes_take, bytes_drop]
      simp [← ey, ← ev, ← R.fixed.2.2.2.1, ← hz, bytes_inj, c]
    · have c : j.val = x.me := by simpa [nums, R.fixed.2.1] using c
      exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_pos c]; exact h1, by simp [c]⟩
  · rintro it it' ⟨a, g⟩ e ⟨-, h⟩
    simp only [run.firm.Run.unlocks_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans ?_⟩
    rw [List.take_of_length_le (by simp [la])]
    exact forall_congr' fun j => by rw [mem, and_comm, and_imp]

theorem release_spec (R : Acts r x) : let erase (v : ℕ → Vec) (w : ℕ) : Vec := if x.plan.own_wires.val ≤ w then .none else v w
    run.firm.Run.release r ⦃ r' => bytes r'.g.val = x.g ∧ Acts r' { x with
      phase := .Ready, stage := .Passed, link := none, crew := none, mem.points := erase x.mem.points, mem.values := erase x.mem.values } ⦄ := by
  obtain ⟨⟨s, e, T⟩, d⟩ := R.firm
  obtain ⟨l1, l2, l3, l4, l5, -, l7⟩ := R.logs
  unfold run.firm.Run.release
  refine spec_bind (Finish.erase_spec R.store r.plan.own_wires (alloc.vec.Vec.len r.plan.nodes) (by simp [R.fixed.1])) fun u S => ?_
  simp only [run.firm.Run.state_mut, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  rw [R.fixed.1] at S
  exact ⟨R.view.1, R.fixed, ⟨R.view.1, rfl, R.view.2.2⟩, S, ⟨.none, nofun⟩, R.waiting, R.tables, R.panels, ⟨R.bounds.1, R.bounds.2.1, nofun⟩,
    R.unused, R.names, R.seals, ⟨⟨_, rfl, ⟨rfl, rfl, T.fixed.2.2⟩, T.logs, T.tally, T.works⟩, d⟩, nofun, ⟨l1, l2, l3, l4, l5, nofun, l7⟩, nofun⟩

theorem finish_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) (reply : Slice U8) {a} (g : x.finish (bytes reply.val) = .ok a) :
    run.Run.finish r reply ⦃ o r' => Matches (fun d b => bytes d.val = b) o a.1 ∧ Acts r' a.2 ⦄ := by
  obtain ⟨⟨s, e, -⟩, -⟩ := R.firm
  have um := umax W
  have l1 := List.length_pos_of_mem R.bounds.1
  have l32 := listed_le (preparers x.plan)
  have whole : (besides (preparers x.plan) x.me).length = (listed (preparers x.plan)).length - 1 := List.length_erase_of_mem R.bounds.1
  unfold run.Run.finish run.firm.Run.finish_firm firm.rule.LOCK
  rw [if_pos (by simp [e])]
  step as ⟨all, ha⟩
  rw [R.fixed.1] at ha
  have la : all.val.length = (listed (preparers x.plan)).length := by rw [← nats_length, ha]; rfl
  simp only [phase_eq R, phaseNe_eq, stageNe_eq, bind_tc_ok, R.view.2.1]
  simp only [Member.finish, bytes_length, whole] at g
  have no {c : Prop} {i : Decidable c} {u v} (h : c) (g : @ite _ c i (pure (.error u, x)) v = (.ok a : Halts (Member.Move Bytes))) :
      (ok (.Err u, r) : Result (core.result.Result (Array U8 64#usize) Abort × run.Run)) ⦃ o r' =>
        Matches (fun d b => bytes d.val = b) o a.1 ∧ Acts r' a.2 ⦄ := by
    rw [if_pos h, halts_pure] at g
    subst g; exact (spec_ok _).2 ⟨rfl, R⟩
  split <;> rename_i c1
  · exact no (.inl (by simpa using c1)) g
  split <;> rename_i c2
  · exact no (.inr (by simpa using c2)) g
  rw [if_neg (by simp_all)] at g
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hn : n.val = 32 * ((listed (preparers x.plan)).length - 1) := by simp [hn, hi, la]
  split <;> rename_i c3
  · exact no (by simpa [nums, hn] using c3) g
  have c3 : reply.val.length = 32 * ((listed (preparers x.plan)).length - 1) := by simpa [nums, hn] using c3
  rw [if_neg (not_not.2 c3)] at g
  obtain ⟨⟨b, th⟩, g⟩ := need_bind.1 g
  step with unlocks_spec B W F b R all.deref reply (by rw [deref_val, ha]; rfl) c3 th as ⟨o, ho⟩
  split <;> rename_i c4
  · rw [if_pos (ho.1 c4), halts_pure] at g
    subst g
    exact spec_bind (release_spec R) fun r' h => (spec_ok _).2 h
  · rw [if_neg (ho.not.1 c4), halts_pure] at g
    subst g
    step as ⟨u, hu⟩
    simp only [holds_eq, bind_tc_ok, if_true]
    exact (spec_ok _).2 ⟨rfl, R⟩

theorem endsFirm (B : Below) : EndsFirm := fun W _ _ F R =>
  ⟨settle_spec W F R, stop_spec R.remains, close_spec R, fun reply _ => finish_spec B W F R reply⟩

end Refine.SeedEngineFirm.Proof
