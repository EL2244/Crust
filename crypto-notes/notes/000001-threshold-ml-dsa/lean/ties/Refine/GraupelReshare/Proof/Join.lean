import Refine.GraupelReshare.Proof.Link
/-! # Round 2 -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord Relay Lead
namespace Link
variable {C : Setting} {c : Core C.E C.L} {g : Reshare.Ring C.M.kem} {r : ℕ} {o : Role C.L}
theorem on_peers' {α : Type} {q : Request C.L} {k : Number} {t : Number → Option α} : On (q.Keyed k) t ↔ On (· ∈ peers q k) t := by
  simp only [On, mem_peers]
theorem cut_bytes {T : Finset Number} {m : ℕ} {t : Number → Option (Fin m → Fin 256)} (h : On (· ∈ T) t) {x : List U8}
    (hx : bytes x = row (entries t)) {k : Number} {v} (hv : t k = some v) : Are ((x.drop (m * place T k)).take m) v := by
  have := cut_row h ((h k).1 (by rw [hv]; rfl))
  rw [hv, ← hx] at this
  rw [Are, bytes_take, bytes_drop]; exact this
theorem keying_loop_spec (x : graupel_reshare.Run) (host : Str 64#usize) (sent secrets capsules : Slice U8) (keyed : alloc.vec.Vec Usize)
    (caps : Number → Option Capsule) (hx : C.HoldsRun c g x o) (hh : Are host.val g.dk)
    (mine : Number → Option (Capsule × Key)) (hm : On (o.q.Keyed o.me) mine) (hc : On (o.q.Keyed o.me) caps)
    (h1 : bytes sent.val = row ((entries mine).map (·.1))) (h2 : bytes secrets.val = row ((entries mine).map (·.2)))
    (h3 : bytes capsules.val = row (entries caps)) (hk : nats keyed.val = (peers o.q o.me).sort.map (place (members o.q))) :
    @graupel_reshare.Run.keying_loop C.X ⟨0#usize, keyed.len⟩ x host sent secrets keyed capsules true ⦃ y b =>
      b = true ∧ C.HoldsRun c g y o ∧ y.id = x.id ∧ ∀ k, ∀ s ∈ mine k, ∀ got ∈ caps k,
        Are (C.keyAt y o.q k) (linked C g.dk o.me k (dig x.task.id) s got) ⦄ := by
  have := usize_big
  obtain ⟨l1, l2⟩ := (map_sort_iff (S := peers o.q o.me) (g := fun n : Usize => n.val) (f := place (members o.q))).1 hk
  have h256 : #(peers o.q o.me) ≤ 256 := by simpa using (peers o.q o.me).card_le_univ
  have hm' := on_peers'.1 hm; have hc' := on_peers'.1 hc
  have on1 : On (· ∈ peers o.q o.me) fun k => (mine k).map (·.1) := fun k => by simpa using hm' k
  have on2 : On (· ∈ peers o.q o.me) fun k => (mine k).map (·.2) := fun k => by simpa using hm' k
  rw [← entries_map] at h1 h2
  have n1 := congrArg List.length h1; have n2 := congrArg List.length h2; have n3 := congrArg List.length h3
  rw [bytes_length, row_on_length on1] at n1; rw [bytes_length, row_on_length on2] at n2; rw [bytes_length, row_on_length hc'] at n3
  unfold graupel_reshare.Run.keying_loop
  refine index_loop _ (fun n (s : graupel_reshare.Run × Bool) => s.2 = true ∧ C.HoldsRun c g s.1 o ∧ s.1.id = x.id ∧ s.1.task = x.task ∧
    ∀ k, place (peers o.q o.me) k < n → ∀ p ∈ mine k, ∀ got ∈ caps k,
      Are (C.keyAt s.1 o.q k) (linked C g.dk o.me k (dig x.task.id) p got)) _ _ _ _ (by simp) ⟨rfl, hx, rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, b⟩ hi hn ⟨rfl, hy, e1, e2, hk⟩
    dsimp only at hy e1 e2 hk
    have hi' : i.val < #(peers o.q o.me) := by scalar_tac
    obtain ⟨k, hkm, e⟩ := exists_place hi'
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((hm' k).2 hkm)
    obtain ⟨got, hg⟩ := Option.isSome_iff_exists.1 ((hc' k).2 hkm)
    have a1 := cut_bytes on1 h1 (k := k) (by rw [hp]; rfl)
    have a2 := cut_bytes on2 h2 (k := k) (by rw [hp]; rfl)
    have a3 := cut_bytes hc' h3 hg
    have a4 := l2 k hkm
    rw [e] at a1 a2 a3 a4
    simp only [graupel_reshare.Run.keying_loop.body, hn, bind_tc_ok, graupel_reshare.CAPSULE, if_true]
    step with piece_spec sent 1568#usize i (by simp only [Slice.length, n1]; exact Nat.mul_le_mul_left _ hi') (by omega) as ⟨u, hu⟩
    step with piece_spec capsules 1568#usize i (by simp only [Slice.length, n3]; exact Nat.mul_le_mul_left _ hi') (by omega) as ⟨v, hv⟩
    step as ⟨j, hj⟩
    step with piece_spec secrets 32#usize i (by simp only [Slice.length, n2]; exact Nat.mul_le_mul_left _ hi') (by omega) as ⟨s, hs⟩
    refine spec_bind (link_spec y host j u v s k p got hy hh (mem_peers.1 hkm) (by rw [hj, ← a4, getElem!_pos _ _ (by omega)])
      (hu ▸ a1) (hv ▸ a3) (hs ▸ a2)) ?_
    rintro ⟨_, _⟩ ⟨rfl, z, rfl, hz, b1, b2⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hy
    refine ok_of ⟨_, rfl, rfl, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hz.trans c11, fun l hl hne hnk => ?_⟩, e1, e2,
      fun l hl q hq w hw => ?_⟩
    · rw [b2 l hl fun c => hnk (c ▸ mem_peers.1 hkm)]; exact c12 l hl hne hnk
    · have hl' := (hm' l).1 (by rw [hq]; rfl)
      by_cases c : l = k
      · subst c
        obtain rfl : q = p := Option.some.inj (hq.symm.trans hp)
        obtain rfl : w = got := Option.some.inj (hw.symm.trans hg)
        rw [← e2]; exact b1
      · rw [b2 l (peers_sub (mem_peers.1 hl')) c]
        exact hk l (by have : place _ l ≠ place _ k := fun d => c (place_inj hl' hkm d); omega) q hq w hw
  · rintro it it' ⟨y, b⟩ hn ⟨rfl, hy, e1, -, hk⟩
    simp only [graupel_reshare.Run.keying_loop.body, hn, bind_tc_ok]
    exact ok_of ⟨_, rfl, rfl, hy, e1, fun k p hp => hk k (by have := place_lt ((hm' k).1 (by rw [hp]; rfl)); scalar_tac) p hp⟩

/-- The key store after the links of round 2. -/
def after (C : Setting) (c : Core C.E C.L) (g) (r : ℕ) (o : Role C.L) (tid : Digest) (caps : Number → Option Capsule) :=
  (C.run c g (each 256 fun k => (caps k).elim (pure ()) fun got => keys (.link r o.me k tid got))).2
theorem keying_spec (x : graupel_reshare.Run) (host : Str 64#usize) (reply sent secrets : Slice U8) (tid nonce : Digest)
    (h : C.Greeted c g r x host sent.val secrets.val o tid nonce) : @graupel_reshare.Run.keying C.X x host reply sent secrets ⦃ out y =>
      (reply.length ≠ 64 * #(members o.q) + 1568 * #(peers o.q o.me) → out = .Err .Malformed) ∧
      ∀ u caps, On (· ∈ members o.q) u → On (o.q.Keyed o.me) caps → bytes reply.val = row (entries u) ++ row (entries caps) →
        if u o.me = some nonce then out = .Ok () ∧ C.Joined c (after C c g r o tid caps) r y o (C.F.hash (.inr (.run tid u)))
        else out = .Err .OwnEntryChanged ⦄ := by
  obtain ⟨hx, rfl, hnonce, hh, hm, h1, h2⟩ := h
  have := usize_big
  have h256 : ∀ S : Finset Number, #S ≤ 256 := fun S => by simpa using S.card_le_univ
  have := h256 (members o.q); have := h256 (peers o.q o.me)
  have hme := me_mem C c g x o hx
  have pm := place_me C c g x o hx
  have hp := place_lt hme
  have ln : x.numbers.val.length = #(members o.q) := by simpa using congrArg List.length hx.2.2.2.2.2.2.2.1
  have len : ∀ u caps, On (· ∈ members o.q) u → On (o.q.Keyed o.me) caps → bytes reply.val = row (entries u) ++ row (entries caps) →
      reply.val.length = 64 * #(members o.q) + 1568 * #(peers o.q o.me) := fun (u : Number → Option Digest) (caps : Number → Option Capsule) a b e => by
    rw [← bytes_length, e, List.length_append, row_on_length a, row_on_length (on_peers'.1 b)]
  unfold graupel_reshare.Run.keying graupel_reshare.NONCE graupel_reshare.CAPSULE
  refine spec_bind (keyed_spec C x.task x.place o.q o.me hx.2.1 hx.2.2.1 hme pm) fun keyed hk => ?_
  have lk : keyed.val.length = #(peers o.q o.me) := by
    have := congrArg List.length hk; rwa [nats_length, List.length_map, length_sort] at this
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4' : i4.val = 64 * #(members o.q) + 1568 * #(peers o.q o.me) := by scalar_tac
  split
  · exact ok_of ⟨fun _ => rfl, fun u caps a b e => absurd (len u caps a b e) (by scalar_tac)⟩
  have hl : reply.val.length = 64 * #(members o.q) + 1568 * #(peers o.q o.me) := by scalar_tac
  obtain ⟨u, hu, eu⟩ := exists_on (m := 64) (members o.q) ((bytes reply.val).take (64 * #(members o.q))) (by simp; omega)
  obtain ⟨caps, hc, ec⟩ := exists_on (m := 1568) (peers o.q o.me) ((bytes reply.val).drop (64 * #(members o.q))) (by simp; omega)
  have same : ∀ u' caps', On (· ∈ members o.q) u' → On (o.q.Keyed o.me) caps' → bytes reply.val = row (entries u') ++ row (entries caps') →
      u' = u ∧ caps' = caps := fun (u' : Number → Option Digest) (caps' : Number → Option Capsule) a b e => by
    rw [e, List.take_left' (row_on_length a)] at eu
    rw [e, List.drop_left' (row_on_length a)] at ec
    exact ⟨entries_inj a hu (row_inj (by decide) eu.symm), entries_inj (on_peers'.1 b) hc (row_inj (by decide) ec.symm)⟩
  step as ⟨i5, e5⟩
  have e5' : i5.val = 64 * #(members o.q) := by scalar_tac
  step as ⟨nonces, hn, hn'⟩
  have bn : bytes nonces.val = row (entries u) := by rw [eu, hn, ← e5', ← bytes_take]; simp [List.slice]
  step with piece_spec nonces 64#usize x.place (by simp only [Slice.length] at hn' ⊢; rw [hn', e5', pm]; exact Nat.mul_le_mul_left _ hp)
    (by omega) as ⟨s, hs⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hu o.me).2 hme)
  have own : Are s.val v := by rw [hs, pm]; exact cut_bytes hu bn hv
  step as ⟨w, hw⟩
  refine spec_bind (Weigh.sent_coins_spec C c g x o w x.task.id 64#usize .nonce hx (by rw [hw]; decide) (by simp [drawBytes])) fun z hz => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, vec_full]
  rw [ne_of_eq _ (slice_eq _ _)]
  simp only [bind_tc_ok]
  have key : s.val = z.val.slice.val ↔ u o.me = some nonce := by
    change s.val = z.val.val ↔ _
    rw [← bytes_inj, own, hz, hv, hnonce, drawBytes, List.ofFn_inj, Option.some.injEq]
  split
  · rename_i c'
    refine ok_of ⟨fun d => absurd hl d, fun u' caps' a b e => ?_⟩
    obtain ⟨rfl, rfl⟩ := same u' caps' a b e
    rw [if_neg fun d => by simpa [key.2 d] using c']
  rename_i c'
  have hown : u o.me = some nonce := key.1 (by simpa using c')
  have olds : ({j | (u (oldNo j)).isSome} : Finset Party) = o.q.signers :=
    Finset.ext fun j => by rw [mem_filter, and_iff_right (mem_univ _)]; exact (hu _).trans old_mem
  refine spec_bind (C.hashes.run x.task.id x.task.signers.deref nonces u (C.L.n o.q.new) (fun i => (hu _).trans new_mem)
    (by rw [olds]; simpa [alloc.vec.Vec.deref] using hx.2.2.1) bn) fun d hd => ?_
  step as ⟨i6, e6⟩
  step as ⟨cs, hcs, _⟩
  refine spec_bind (keying_loop_spec { x with id := d } host sent secrets cs keyed caps hx hh _ hm (on_peers'.2 hc) h1 h2
    (by rw [hcs, bytes_drop, ec]; congr 1; scalar_tac) hk) ?_
  rintro ⟨y, _⟩ ⟨rfl, hy, e7, hkeys⟩
  refine ok_of ⟨fun d => absurd hl d, fun u' caps' a b e => ?_⟩
  obtain ⟨rfl, rfl⟩ := same u' caps' a b e
  obtain ⟨b1, b2, b3, -, b5⟩ := links_run C c r o.me (dig x.task.id) 256 id caps' g Function.injective_id
  rw [if_pos hown]
  refine ⟨rfl, ?_, e7 ▸ hd, fun k hk => ?_⟩
  · unfold Setting.HoldsRun Setting.coin at hy ⊢
    erw [b2, b3]; exact hy
  · obtain ⟨got, hg⟩ := Option.isSome_iff_exists.1 ((b k).2 hk)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((hm k).2 hk)
    erw [b5 k got hg p ((if_pos hk).symm.trans hp)]
    exact hkeys k p hp got hg

theorem join_spec {σ : Type} (x : graupel_reshare.Run) (host : Str 64#usize) (reply sent secrets : Slice U8) (tid nonce : Digest)
    (hr : c.runs r = .greeted o tid nonce) (h : C.Greeted c g r x host sent.val secrets.val o tid nonce)
    (make : graupel_reshare.Run → σ) (Next : Core C.E C.L → Reshare.Ring C.M.kem → σ × alloc.vec.Vec U8 → Prop)
    (hN : ∀ g' y rid m, C.Joined c g' r y o rid → Next (c.put r (.joined o rid)) g' (make y, m))
    (k) (k1 : ∀ y, k (.Ok (), y) = @graupel_reshare.Run.joined_tags C.X y >>= fun tags => .ok (.Ok (make y, tags)))
    (k2 : ∀ e y, k (.Err e, y) = .ok (.Err e)) :
    C.Advances c g r (@graupel_reshare.Run.keying C.X x host reply sent secrets >>= k)
      (fun m => (∃ u caps, m = .greetings u caps) ∧ C.Encodes c r (bytes reply.val) m) (·.2.val) Next fun _ => .OwnEntryChanged := by
  have role : C.role c r = some o := by rw [Setting.role, hr]
  refine ⟨?_, fun no => spec_bind (keying_spec x host reply sent secrets tid nonce h) ?_⟩
  · rintro m ⟨⟨u, caps, rfl⟩, o', ho', a, b, e⟩
    obtain rfl : o = o' := Option.some.inj (role.symm.trans ho')
    refine spec_bind (keying_spec x host reply sent secrets tid nonce h) ?_
    rintro ⟨out, y⟩ ⟨-, h2⟩
    have h3 := h2 u caps a b e
    unfold advance
    simp only [hr]
    split at h3
    · obtain ⟨rfl, hj⟩ := h3
      rw [if_pos ⟨fun k => (a k).trans mem_members, ‹_›, b⟩]
      rw [k1]
      simp only [run_bind, run_digest, run_map, run_tags]
      refine spec_bind (joined_tags_spec r y _ hj) fun tags ht => ok_of ⟨?_, hN _ _ _ _ hj⟩
      rw [said, ht]; rfl
    · subst h3
      rw [if_neg fun d => ‹¬ _› d.2.1]
      rw [k2]
      exact ok_of ⟨rfl, rfl⟩
  · rintro ⟨out, y⟩ ⟨h1, -⟩
    by_cases hl : reply.val.length = 64 * #(members o.q) + 1568 * #(peers o.q o.me)
    · obtain ⟨u, hu, eu⟩ := exists_on (m := 64) (members o.q) ((bytes reply.val).take (64 * #(members o.q))) (by simp; omega)
      obtain ⟨caps, hc, ec⟩ := exists_on (m := 1568) (peers o.q o.me) ((bytes reply.val).drop (64 * #(members o.q))) (by simp; omega)
      exact (no _ ⟨⟨u, caps, rfl⟩, o, role, hu, on_peers'.2 hc, by rw [eu, ec, List.take_append_drop]⟩).elim
    · obtain rfl := h1 hl
      rw [k2]; simp
end Link

theorem joins (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (_ : c.table = C.table) : C.Joins c g r := by
  constructor
  · rintro st x ⟨o, tid, nonce, hr, h, hd⟩
    unfold graupel_reshare.OldGreeted.join
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine Link.join_spec st.run st.host.val x st.sent.deref st.secrets.val.deref tid nonce hr (by simpa [alloc.vec.Vec.deref] using h)
      (fun y => (⟨y, st.share⟩ : graupel_reshare.OldJoined)) _ (fun g' y rid m hj => ?_) _ (fun _ => by simp) fun _ _ => by simp
    exact ⟨o, rid, by simp [Core.put], hj, hd⟩
  · rintro st x ⟨o, tid, nonce, hr, h, hd⟩
    unfold graupel_reshare.NewGreeted.join
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine Link.join_spec st.run st.host.val x st.sent.deref st.secrets.val.deref tid nonce hr (by simpa [alloc.vec.Vec.deref] using h)
      (fun y => (⟨y, st.group⟩ : graupel_reshare.NewJoined)) _ (fun g' y rid m hj => ?_) _ (fun _ => by simp) fun _ _ => by simp
    exact ⟨⟨o, rid, by simp [Core.put], hj, hd⟩, rfl⟩
end Refine.GraupelReshare
