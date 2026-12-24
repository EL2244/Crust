import Refine.GraupelReshare.Proof.Greet
import Refine.Graupel.Proof.Open
/-! # Steps of a participant -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
namespace Start
open RunProof Decode NewRun Greet
theorem public_spec (host : Str 64#usize) (h : Are host.val g.dk) :
    @graupel_reshare.kem_public_key C.X host ⦃ v => Are v.val (C.M.ek g.dk) ⦄ := by
  unfold graupel_reshare.kem_public_key graupel_reshare.ext.public_key
  step with C.kems.public_key host as ⟨v, hv⟩
  rw [fixed_of_are h] at hv
  step*
theorem place_loop (k : graupel.key.KeyShare) (y : graupel_reshare.Task) (S : Finset Party) (j : Party)
    (hS : bytes y.signers.val = numbers S) (hi : Names k.party j) : graupel_reshare.start_old_loop k y 0#usize ⦃ z =>
      z.1 = y.id ∧ z.2.1 = y.old ∧ z.2.2.1 = y.new ∧ z.2.2.2.1 = y.signers ∧ z.2.2.2.2.val = if j ∈ S then place S j else #S ⦄ := by
  have hl : y.signers.val.length = #S := by rw [← bytes_length, hS, numbers_length]
  have hc := card_le S
  have := usize_big
  unfold graupel_reshare.start_old_loop
  refine loop.spec_decr_nat (fun n => #S - n.val) (fun n => n.val ≤ #S ∧ ∀ l ∈ S, place S l < n.val → l ≠ j) _ _ _ ?_ (by simp)
  rintro n ⟨hn, hne⟩
  unfold graupel_reshare.start_old_loop.body
  simp only [graupel.key.KeyShare.impl.party, bind_tc_ok]
  split
  · obtain ⟨l, hl', e⟩ := exists_place (S := S) (k := n.val) (by scalar_tac)
    obtain ⟨h1, h2⟩ := signer_at hS hl'
    simp only [e] at h1 h2
    step as ⟨a, ha⟩
    split
    · step as ⟨n', hn'⟩
      refine ⟨by scalar_tac, fun l' h' hlt => ?_, by scalar_tac⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show place S l' < n.val + 1 by omega) with h | h
      · exact hne l' h' h
      · obtain rfl : l' = l := Coord.place_inj h' hl' (h.trans e.symm)
        rintro rfl; scalar_tac
    · obtain rfl : l = j := Fin.ext (by scalar_tac)
      simp [hl', e]
  · have : j ∉ S := fun h => hne j h (by have := place_lt h; scalar_tac) rfl
    simp only [this, if_false, spec_ok, true_and]; scalar_tac
/-- What a run holds after its first message. -/
theorem greeted (x : graupel_reshare.Run) (q : Request C.L) (me : Number) (s : Seed) (host : Str 64#usize)
    (hx : C.HoldsRun c g x ⟨q, me, s⟩) (hid : dig x.task.id = C.F.hash (.inr (q.task c.names))) (hh : Are host.val g.dk) :
    let y := C.run c g (greet c r q me) s
    @graupel_reshare.Run.greet C.X x ⦃ m sent secrets => said y.1.1 = some (bytes m.val) ∧ y.1.2.held = c.held ∧
      ∃ tid nonce, y.1.2.runs r = .greeted ⟨q, me, s⟩ tid nonce ∧
        C.Greeted y.1.2 y.2 r x host sent.val secrets.val.val ⟨q, me, s⟩ tid nonce ⦄ := by
  intro y
  have e : y = _ := run_greet C c g r q me s
  refine spec_mono (greet_spec C c g x _ hx ({j | q.Keyed me j} : Finset Number) (fun j => by simp) _ rfl) ?_
  rintro ⟨m, sent, secrets⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  rw [hid] at h1 h2 h3
  set tid := C.F.hash (.inr (q.task c.names))
  have ent : ∀ {β : Type} (f : Number → β), entries (fun k => if q.Keyed me k then some (f k) else none) =
      ({j | q.Keyed me j} : Finset Number).sort.map f := fun f => by
    refine List.map_injective_iff.2 (Option.some_injective _) ?_
    rw [entries_map_some (S := {j | q.Keyed me j}) fun k => by by_cases h : q.Keyed me k <;> simp [h], List.map_map]
    exact List.map_congr_left fun k hk => by
      have : q.Keyed me k := by simpa using hk
      simp [this]
  have mine : (fun k => if q.Keyed me k then (after C c g r q me s tid).sent r k else none) =
      fun k => if q.Keyed me k then some (sealed C c g q me s tid k) else none := by
    funext k; by_cases h : q.Keyed me k <;> simp [after, h]
  rw [e]
  refine ⟨?_, rfl, tid, _, Function.update_self .., hx, hid, rfl, hh, ?_, ?_, ?_⟩
  · simp only [said]; rw [h1, ent, List.map_map]; rfl
  · dsimp only; rw [mine]; exact fun k => by by_cases h : q.Keyed me k <;> simp [h]
  · dsimp only; rw [mine, ent, h2]
  · dsimp only; rw [mine, ent, h3]
theorem task_inj {a b : C.L.Place} {h h' : Digest} {S S' : Finset Party}
    (e : taskOf C.named ⟨a, h, S, b⟩ = taskOf C.named ⟨a, h', S', b⟩) : h = h' ∧ S = S' := by
  obtain ⟨-, t2, -, -, t5⟩ := taskOf_parts C ⟨a, h, S, b⟩
  obtain ⟨-, u2, -, -, u5⟩ := taskOf_parts C ⟨a, h', S', b⟩
  rw [e] at t2 t5
  exact ⟨List.ofFn_injective (t2.symm.trans u2), numbers_inj (t5.symm.trans u5)⟩
end Start
open Start RunProof Decode NewRun Greet Coord

theorem startsOld (h : c.table = C.table) : C.StartsOld c g r := by
  intro hnames k host old new x seed b s ⟨s', hs', ok, named, hi, limbs, pairs, coin⟩ hs hh ho hn
  obtain rfl : s' = s := Option.mem_unique hs' hs
  have := usize_big
  have dec := task_decode_spec C k.group s'.secrets.handle old new x c.seat.1 b named ho hn
  refine ⟨fun h' S => ?_, fun no => ?_⟩
  swap
  · unfold graupel_reshare.start_old
    simp only [graupel.key.KeyShare.impl.group, bind_tc_ok]
    step with dec as ⟨y, hy⟩
    rcases y with y | e
    · obtain ⟨S, e, -⟩ := hy; exact absurd e (no _ S)
    · simp [hy.1]
  intro q Fits y ex
  unfold graupel_reshare.start_old
  simp only [graupel.key.KeyShare.impl.group, graupel.key.KeyShare.impl.committee, graupel.key.KeyShare.impl.order,
    graupel.key.KeyShare.impl.party, graupel.key.KeyShare.impl.coin_key, graupel.key.KeyShare.impl.pair_keys,
    graupel.key.KeyShare.impl.share, bind_tc_ok, Residues.zz_get, Residues.zz_new, held_eq, full_index, lift, vec_ne, array_ne]
  step with dec as ⟨z, hz⟩
  rcases z with z | e
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact spec_ok_of ⟨hz.1, fun f => hz.2 h' S ex f.1⟩
  obtain ⟨S', e', ad, eo, en, es, eid⟩ := hz
  obtain ⟨rfl, rfl⟩ := task_inj C (ex.symm.trans e')
  simp only [branch_ok, bind_tc_ok]
  step with committee_hash_spec C old _ ho as ⟨d, hd⟩
  split
  · rename_i p; refine spec_ok_of ⟨rfl, fun f => ?_⟩
    have : d = k.committee := dig_inj.1 (hd.trans f.2.2.1.symm)
    simp [this] at p
  rename_i p1
  have p1' : dig k.committee = C.named c.seat.1 := by
    have : d = k.committee := by simpa using p1
    rw [← this, hd]
  split
  · rename_i p; refine spec_ok_of ⟨rfl, fun f => ?_⟩
    have := ho.2.1; have := f.2.2.2.1; scalar_tac
  rename_i p2
  have p2' : k.order.val = c.seat.1.val := by have := ho.2.1; scalar_tac
  apply WP.spec_bind (place_loop k z S c.seat.2 es hi)
  rintro ⟨a2, c0, c1, v, pl⟩ ⟨q1, q2, q3, q4, hpl⟩
  dsimp only at q1 q2 q3 q4 hpl
  subst q1 q2 q3 q4
  show (if pl = z.signers.len then _ else _ : Result _) ⦃ _ ⦄
  have hl : z.signers.val.length = #S := by rw [← bytes_length, es, numbers_length]
  by_cases hj : c.seat.2 ∈ S
  swap
  · rw [if_neg hj] at hpl
    rw [if_pos (by scalar_tac)]
    refine spec_ok_of ⟨rfl, fun f => ?_⟩
    have := f.2.1
    simp only [Core.role, q, hj, false_and, and_false, if_false] at this
    split at this
    · exact old_ne_new _ _ (Option.some.inj this).symm
    · simp at this
  rw [if_pos hj] at hpl
  have hlt := place_lt hj
  rw [if_neg (by scalar_tac)]
  have hjn : c.seat.2.val < C.L.n c.seat.1 := ad.1.1 _ hj
  obtain ⟨k1, k2⟩ := key_of_seats C ho hjn
  step with public_spec C g host hh as ⟨v1, hv1⟩
  step as ⟨i4, e4⟩
  have e4' : i4.val = c.seat.2.val := by scalar_tac
  step as ⟨v2, hv2⟩
  simp only [e4'] at hv2
  split
  · rename_i p; refine spec_ok_of ⟨rfl, fun f => ?_⟩
    have : v1.val = v2.val := bytes_inj.1 (by rw [hv1, hv2, k2, ← f.2.2.2.2])
    simp [this] at p
  rename_i p3
  have p3' : C.ek c.seat = C.M.ek g.dk := by
    have : v1.val = v2.val := by simpa using p3
    exact List.ofFn_injective (by rw [← hv1, this, hv2, k2])
  have hpar : k.group.parties.val = C.L.n c.seat.1 := ad.2.2.2
  have hpk : k.pair_keys.val.val.length = 32 * k.group.parties.val := ok.2.2.2.2
  step with new_run_spec C z pl k.coin_key.val.to_slice k.pair_keys.val.deref seed q (en ▸ hn) es (fun _ j hj => by
    have := ad.1.1 j hj; simp only [alloc.vec.Vec.deref, Slice.from_val, hpk, hpar]; dsimp only at this; omega)
    as ⟨run, r1, r2, r3, r4, r5, r6, r7⟩
  have role : c.role q = some (oldNo c.seat.2) := by
    have : c.held = some s' := hs
    simp [Core.role, q, hj, this]
  have hx : C.HoldsRun c g run ⟨q, oldNo c.seat.2, fixed 48 seed.val⟩ := by
    refine ⟨by rw [r1, eo]; exact ho, by rw [r1, en]; exact hn, by rw [r1]; exact es, ad.1, old_mem.2 hj, old_party _,
      by rw [r2, hpl]; exact (place_old (q := q) hj).symm, r3, ?_, by rw [r5]; exact (ofFn_fixed 48 _ (by simp)).symm, r6, fun m hm hne hK => ?_⟩
    · rw [r4, Setting.coin, if_pos (by rw [old_val]; exact c.seat.2.2)]; simpa using coin
    · rcases number_cases m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj' := old_mem.1 hm
        have := r7 (by
          intro e; have := congrArg List.length e
          simp only [alloc.vec.Vec.deref, Slice.from_val, hpk, List.length_nil] at this; omega) j hj'
        rw [Setting.keyAt, old_party]
        show Are ((run.keys.val.val.drop (32 * place (members q) (oldNo j))).take 32) _
        rw [place_old hj', this]
        simpa [alloc.vec.Vec.deref] using pairs j (by have := ad.1.1 j hj'; dsimp only at this; omega) fun e => hne (by rw [e])
      · exact absurd ⟨hne, .inl ⟨by rw [new_val]; omega, by rw [new_party]; exact new_mem.1 hm⟩⟩ hK
  step with greeted C c g r run q _ _ host hx (by rw [r1, hnames]; exact eid) hh as ⟨msg, sent, secrets, g1, g2, tid, nonce, g3, g4⟩
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU32 _ (fun _ _ => rfl) as ⟨v3, hv3⟩
  refine ⟨⟨ad, role, p1', p2', p3'⟩, g1, _, tid, nonce, g3, g4, by rw [old_val]; exact c.seat.2.2, ?_⟩
  have : c.held = some s' := hs
  rw [g2, this]
  have e3 : v3.val = k.share.val.val := by
    have : v3.val = v3.slice.val := rfl
    rw [this, ← hv3]; simp [alloc.vec.Vec.deref]
  simpa [e3] using limbs
theorem startsNew (h : c.table = C.table) : C.StartsNew c g r := by
  intro hnames host lasting index names k old new x seed a id hh hl named pk stands ho hn call
  have := usize_big
  have dec := task_decode_spec C k id old new x a c.seat.1 named ho hn
  have hkl : new.keys.val.length = C.L.n c.seat.1 := (seats_keys C hn).1
  have hN := (C.sizes c.seat.1).2.2
  refine ⟨fun ne => ?_, fun eq => ⟨fun h' S => ?_, fun no => ?_⟩⟩
  · simp [call, graupel_reshare.start_new, graupel.table.Table.impl.hash, array_ne, Ne.symm ne]
  swap
  · simp only [call, graupel_reshare.start_new, graupel.table.Table.impl.hash, array_ne, eq, bind_tc_ok, ne_eq, not_true,
      decide_false, Bool.false_eq_true, if_false, lift]
    step with dec as ⟨y, hy⟩
    rcases y with y | e
    · obtain ⟨S, e, -⟩ := hy
      simp only [branch_ok, bind_tc_ok]
      split
      · simp
      split
      · simp
      rcases no with no | no | no
      · exact absurd e (no _ S)
      · scalar_tac
      · scalar_tac
    · simp [hy.1]
  intro q Fits y hi ex
  simp only [call, graupel_reshare.start_new, graupel.table.Table.impl.hash, array_ne, eq, bind_tc_ok, ne_eq, not_true,
    decide_false, Bool.false_eq_true, if_false, lift, Residues.zz_new, held_eq, full_index, vec_ne,
    graupel.key.GroupKey.Insts.CoreCloneClone.clone, array_clone, core.clone.impls.CloneU8.clone]
  step with dec as ⟨z, hz⟩
  rcases z with z | e
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact spec_ok_of ⟨hz.1, fun f => hz.2 h' S ex f.1⟩
  obtain ⟨S', e', ad, eo, en, es, eid⟩ := hz
  obtain ⟨rfl, rfl⟩ := task_inj C (ex.symm.trans e')
  simp only [branch_ok, bind_tc_ok]
  have hab : a < c.seat.1 := ad.1.2.2
  rw [if_neg (by scalar_tac)]
  split
  · refine spec_ok_of ⟨rfl, fun f => ?_⟩
    have := f.2.1
    have big : ¬ c.seat.2.val < C.L.n c.seat.1 := by scalar_tac
    simp [Core.role, q, hab.ne', big] at this
  have hjn : c.seat.2.val < C.L.n c.seat.1 := by scalar_tac
  obtain ⟨k1, k2⟩ := key_of_seats C hn hjn
  step with public_spec C g host hh as ⟨v1, hv1⟩
  step as ⟨i3, e3⟩
  have e3' : i3.val = c.seat.2.val := by scalar_tac
  step as ⟨v2, hv2⟩
  simp only [e3'] at hv2
  split
  · rename_i p; refine spec_ok_of ⟨rfl, fun f => ?_⟩
    have : v1.val = v2.val := bytes_inj.1 (by rw [hv1, hv2, k2, ← f.2.2])
    simp [this] at p
  rename_i p3
  have p3' : C.ek c.seat = C.M.ek g.dk := by
    have : v1.val = v2.val := by simpa using p3
    exact List.ofFn_injective (by rw [← hv1, this, hv2, k2])
  step with committee_hash_spec C new _ hn as ⟨com, hcom⟩
  step with taken_spec names com index _ hi as ⟨tk, htk⟩
  rw [hcom] at htk
  split
  · rename_i p; refine spec_ok_of ⟨rfl, fun f => ?_⟩
    have := f.2.1
    have held : ¬ c.held.isNone := by rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, not_not]; exact stands.1 (htk.1 p)
    simp [Core.role, q, hab.ne', held] at this
  rename_i p4
  have none : c.held = none := Option.not_isSome_iff_eq_none.1 fun z => p4 (htk.2 (stands.2 z))
  have hsl : z.signers.val.length = #S := by rw [← bytes_length, es, numbers_length]
  have hc := card_le S
  step as ⟨i6, e6⟩
  step as ⟨pl, hpl⟩
  have hpl' : pl.val = #S + c.seat.2.val := by scalar_tac
  step with new_run_spec C z pl lasting.to_slice (Std.Array.empty U8).to_slice seed q (en ▸ hn) es
    (fun h => absurd (by rw [to_slice_val]; exact List.eq_nil_of_length_eq_zero (by simp)) h)
    as ⟨run, r1, r2, r3, r4, r5, r6, r7⟩
  have role : c.role q = some (newNo c.seat.2) := by simp [Core.role, q, hab.ne', hjn, none]
  have hx : C.HoldsRun c g run ⟨q, newNo c.seat.2, fixed 48 seed.val⟩ := by
    refine ⟨by rw [r1, eo]; exact ho, by rw [r1, en]; exact hn, by rw [r1]; exact es, ad.1, new_mem.2 hjn, new_party _,
      by rw [r2, hpl']; exact (place_new (q := q) hjn).symm, r3, ?_, by rw [r5]; exact (ofFn_fixed 48 _ (by simp)).symm, r6, fun m hm hne hK => ?_⟩
    · rw [r4, Setting.coin, if_neg (by rw [new_val]; omega)]; simpa using hl
    · exact absurd ⟨hne, (mem_members.1 hm).symm.imp_right fun o => ⟨o, by rw [new_val]; omega⟩⟩ hK
  step with greeted C c g r run q _ _ host hx (by rw [r1, hnames]; exact eid) hh as ⟨msg, sent, secrets, g1, g2, tid, nonce, g3, g4⟩
  exact ⟨⟨ad, role, p3'⟩, g1, ⟨_, tid, nonce, g3, g4, by rw [new_val]; omega, pk, rfl⟩, by rw [← eq]⟩
theorem refusesCommittees : C.RefusesCommittees := by
  intro old new x host seed small bad
  have dec' : ∀ (x : Slice U8) k id, Named C.X.toExt k id →
      @graupel_reshare.Task.decode C.X k old new x ⦃ out => out = .Err .BadTask ⦄ := by
    intro x k id hk
    obtain ⟨d₁, d₂, -, -, main⟩ := decode_cases C k id old new x hk (small old (by simp)) (small new (by simp))
    refine main _ (fun g => (bad ⟨g.2.2.2.2.1, g.2.2.2.2.2.1, ?_, g.2.2.2.2.2.2.2.2.2.1⟩).elim) fun _ => rfl
    have := g.2.2.2.2.2.2.2.2.2.2
    rw [← List.map_append] at this
    exact this.of_map _
  have dec := dec' x
  refine ⟨fun k id hk => ?_, fun lasting index names k id hk eq => ?_, fun k id hk hx => ?_⟩
  · unfold graupel_reshare.start_old
    simp only [graupel.key.KeyShare.impl.group, bind_tc_ok]
    step with dec _ _ hk as ⟨y, hy⟩
    simp [hy]
  · simp only [graupel_reshare.start_new, graupel.table.Table.impl.hash, array_ne, eq, bind_tc_ok, ne_eq, not_true,
      decide_false, Bool.false_eq_true, if_false]
    step with dec _ _ hk as ⟨y, hy⟩
    simp [hy]
  · have := usize_big
    have hash (y) (h : y ∈ [old, new]) : @graupel_reshare.Committee.hash C.X y ⦃ _ => True ⦄ :=
      spec_mono (committee_named C y (small y h).1 (small y h).2) fun _ _ => trivial
    have made : @graupel_reshare.request C.X k old new x ⦃ _ => True ⦄ := by
      unfold graupel_reshare.request graupel.key.GroupKey.id
      simp only [bind_assoc_eq]
      step as ⟨v, hv⟩
      refine spec_bind (hk v.deref (by simpa [alloc.vec.Vec.deref] using hv)) fun d hd => ?_
      step as ⟨s, e⟩
      step as ⟨o, eo⟩
      step with hash old (by simp) as ⟨d1⟩
      step as ⟨s1, e1⟩
      step as ⟨o1, eo1⟩
      step with hash new (by simp) as ⟨d2⟩
      step as ⟨s2, e2⟩
      step as ⟨o2, eo2⟩
      have : o2.val.length = 192 := by simp [*]
      step as ⟨o3, eo3⟩
    unfold graupel_reshare.Coordinator.start
    refine spec_bind made fun v _ => ?_
    step with dec' _ _ _ hk as ⟨y, hy⟩
    simp [hy]
end Refine.GraupelReshare
