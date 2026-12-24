import Refine.Nunatak.Proof.Keygen.Hello
/-! # Round 1 and the pair keys, for key generation and for an import -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)


variable {H : Hashes} {own : Bytes} {x : nunatak.keygen.Keygen} {st : State H}
theorem filter_below {β : Type} (f : Party → List β) (j : Party) :
    ((List.finRange 3).filter fun i => i.val < j.val + 1).flatMap f = ((List.finRange 3).filter fun i => i.val < j.val).flatMap f ++ f j := by
  fin_cases j <;> simp [List.finRange_succ]
theorem third_ne {i j : Party} (h : i ≠ j) : third i j ≠ i ∧ third i j ≠ j := by revert i j; decide
theorem third_inj {i j k : Party} (h : third i j = third i k) : j = k := by revert i j k; decide
variable [nunatak.Ext] (R : Runs H)
include R
theorem encapsulate_spec (E : Early H own x st) (parts : Std.Array (alloc.vec.Vec U8) 3#usize) (P : Party → Bytes)
    (hP : ∀ i ≠ st.me, bytes (parts.val[i.val]!).val = P i ∧ (P i).length = 32 + (2 - i.val) * 1568) :
    nunatak.keygen.Keygen.encapsulate x parts ⦃ r y => if ∃ j, KeyRefused H own j st.me (P j) then r = .Err .Malformed else
      ∃ out, r = .Ok out ∧ y = { x with heard := y.heard, keys := y.keys } ∧
        (∀ j : Party, bytes (out.val[j.val]!).val = if j = st.me then ctsBytes H (sentCts H own st.me P) else []) ∧
        (∀ j : Party, bytes ((y.heard.val[0]!).val[j.val]!).val =
          if j = st.me then bytes ((x.heard.val[0]!).val[j.val]!).val else P j) ∧
        bytes ((y.heard.val[1]!).val[st.me.val]!).val = ctsBytes H (sentCts H own st.me P) ∧
        (∀ j < st.me, bytes (y.keys.val[(third st.me j).val]!).val = str32 ((kem H).encaps (ekOf st.me P j) (coinsOf H own j)).2) ∧
        y.keys.val[st.me.val]! = x.keys.val[st.me.val]! ⦄ := by
  have big := usize_big
  have me := E.party
  have := st.me.isLt
  unfold nunatak.keygen.Keygen.encapsulate
  step with encapsulate_heard as ⟨x1, e1, h1⟩
  generalize x1.heard = hd at e1 h1
  subst e1
  step as ⟨o, ho⟩
  obtain ⟨ct, dct⟩ : ∃ ct : Party → Bytes, ct = fun j => .ofFn ((kem H).encaps (ekOf st.me P j) (coinsOf H own j)).1 := ⟨_, rfl⟩
  have lp : nunatak.keygen.Keygen.encapsulate_loop1 ⟨0#usize, x.party⟩ x.job x.party x.step x.own x.nonce hd x.held x.keys x.sid
      x.pieces x.work x.rho x.t x.pk x.t0 parts o true ⦃ keys out b => keys.val[st.me.val]! = x.keys.val[st.me.val]! ∧
        (b = true ↔ ¬ ∃ j, KeyRefused H own j st.me (P j)) ∧ (b = true →
        (∀ j : Party, bytes (out.val[j.val]!).val = if j = st.me then ctsBytes H (sentCts H own st.me P) else []) ∧
        ∀ j < st.me, bytes (keys.val[(third st.me j).val]!).val = str32 ((kem H).encaps (ekOf st.me P j) (coinsOf H own j)).2) ⦄ := by
    unfold nunatak.keygen.Keygen.encapsulate_loop1
    refine index_loop _ (fun k (y : Std.Array (Std.Array U8 32#usize) 3#usize × Std.Array (alloc.vec.Vec U8) 3#usize × Bool) =>
      y.1.val[st.me.val]! = x.keys.val[st.me.val]! ∧ (y.2.1.val[st.me.val]!).val.length ≤ 1568 * k ∧
      (y.2.2 = true ↔ ∀ j : Party, j.val < k → ¬ KeyRefused H own j st.me (P j)) ∧ (y.2.2 = true →
        (∀ j : Party, bytes (y.2.1.val[j.val]!).val =
          if j = st.me then ((List.finRange 3).filter fun i => i.val < k).flatMap ct else []) ∧
        ∀ j : Party, j.val < k → bytes (y.1.val[(third st.me j).val]!).val =
          str32 ((kem H).encaps (ekOf st.me P j) (coinsOf H own j)).2)) _ _ _ _ (by simp) ?_ ?_ ?_
    · exact ⟨rfl, by simp only [ho]; rfl, by simp, fun _ => ⟨fun j => by simp only [ho]; simp, by simp⟩⟩
    · rintro k it it' ⟨keys, out, b⟩ hk en ⟨same, room, hb, good⟩
      dsimp only at same room hb good
      obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨k.val, by omega⟩, rfl⟩
      have lt : j < st.me := by rw [Fin.lt_def]; omega
      have split' (i : Party) : i.val < k.val + 1 ↔ i.val < k.val ∨ i = j := by rw [Fin.ext_iff]; omega
      obtain ⟨ep, lp⟩ := hP j lt.ne
      simp only [nunatak.keygen.Keygen.encapsulate_loop1.body, en, bind_tc_ok, R.sizes.1, nonce_size]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i5, hi5⟩
      step as ⟨a, ha⟩
      step as ⟨v3, hv3⟩
      rw [bang _ hj] at hv3
      step as ⟨i7, hi7⟩
      have l3 : v3.val.length = 32 + (2 - j.val) * 1568 := by rw [← lp, ← ep, hv3, bytes_length]
      have : i7.val ≤ v3.val.length := by omega
      step as ⟨ek, hek, lek⟩
      have eek : bytes ek.val = ((P j).drop (32 + 1568 * (st.me.val - j.val - 1))).take 1568 := by
        rw [hek, List.slice, bytes_take, bytes_drop, hv3, ep]; congr 2 <;> omega
      have eek' : bytes ek.val = .ofFn (ekOf st.me P j) := by
        rw [eek]; exact (ofFn_fix_take (by rw [List.length_drop]; omega)).symm
      have cs := coins_spec (x := { x with heard := hd, keys := keys }) R E.seed k hj ek
      step with cs as ⟨c, hc⟩
      have enc := R.encaps
      step with enc as ⟨r, hr, lr⟩
      rw [hc] at hr
      cases r with
      | none =>
        have bad : KeyRefused H own j st.me (P j) := ⟨lt, by rw [← eek]; exact hr.symm⟩
        simp only [bind_tc_ok]
        step
        exact ⟨_, rfl, same, by dsimp only; omega, ⟨nofun, fun a => absurd bad (a j (by omega))⟩, nofun⟩
      | some y =>
        obtain ⟨cipher, key⟩ := y
        have fine : ¬ KeyRefused H own j st.me (P j) := fun a => by
          have := a.2; rw [← eek, ← hr] at this; cases this
        have lc : cipher.val.length = 1568 := lr _ rfl
        have val : (kem H).encaps (ekOf st.me P j) (coinsOf H own j) = (fix 1568 (bytes cipher.val), read32 (bytes key.val.val)) := by
          change (H.encaps _ _).elim _ _ = _
          rw [← eek', ← hr]; rfl
        have t3 := third_val lt.ne'
        simp only [LawfulMonad.bind_assoc, bind_tc_ok]
        step as ⟨pr, hv4, hback⟩
        obtain ⟨v4, back⟩ := pr
        simp only [LawfulMonad.bind_assoc, bind_tc_ok, Std.uncurry_apply_pair] at hv4 hback ⊢
        rw [bang _ me] at hv4
        have : v4.val.length + cipher.deref.val.length ≤ Usize.max := by rw [hv4, deref_val]; omega
        step as ⟨v5, hv5⟩
        step as ⟨a9, ha9⟩
        step as ⟨i8, hi8⟩
        step as ⟨i9, hi9⟩
        step as ⟨a10, ha10⟩
        step
        have e9 : i9.val = third st.me j := by omega
        have get (i : Party) : a10.val[i.val]! = if i = third st.me j then a9 else keys.val[i.val]! := by
          rw [ha10, Array.set_val_eq, set_bang (by simpa using by omega), e9]; simp only [Fin.val_inj]
        have put (i : Party) : (back v5).val[i.val]! = if i = st.me then v5 else out.val[i.val]! := by
          rw [hback, Array.set_val_eq, set_bang (by simpa using by omega), me]; simp only [Fin.val_inj]
        refine ⟨_, rfl, ?_, ?_, ?_, fun g => ⟨fun i => ?_, fun i hi => ?_⟩⟩ <;> dsimp only
        · rw [get, if_neg (third_ne lt.ne').1.symm, same]
        · rw [put, if_pos rfl, hv5, List.length_append, hv4, deref_val]; omega
        · rw [hb]
          exact ⟨fun a i hi => ((split' i).1 hi).elim (a i) fun e => e ▸ fine, fun a i hi => a i (by omega)⟩
        · rw [put]
          have := (good g).1 i
          split
          · rename_i e
            rw [e, if_pos rfl] at this
            rw [hv5, bytes_append, hv4, this, hj, filter_below, deref_val, dct]
            dsimp only
            rw [val, ofFn_fix _ _ (by rw [bytes_length, lc])]
          · rw [this, if_neg ‹_›]
        · rw [get]
          rcases (split' i).1 hi with l | rfl
          · rw [if_neg fun e => by have := congrArg Fin.val (third_inj e); omega, (good g).2 i l]
          · rw [if_pos rfl, val, ha9, str32_read32' (by simp)]
    · rintro it it' ⟨keys, out, b⟩ en ⟨same, -, hb, good⟩
      simp only [nunatak.keygen.Keygen.encapsulate_loop1.body, en, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, same, hb.trans ⟨fun a ⟨j, r⟩ => a j (me ▸ r.1) r, fun a j _ r => a ⟨j, r⟩⟩, fun g =>
        ⟨fun j => ((good g).1 j).trans (if_congr Iff.rfl ?_ rfl), fun j l => (good g).2 j (me ▸ l)⟩⟩
      rw [ctsBytes, sentCts, dct, me]
      exact (List.flatMap_map ..).symm
  step with lp as ⟨keys, out, b, same, hb, good⟩
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  step as ⟨a0, _⟩
  step
  step as ⟨a, back, ha, hback⟩
  step as ⟨v2, back1, hv2, hback1⟩
  step as ⟨a3, back2, ha3, hback2⟩
  step as ⟨v3, back3, _, hback3⟩
  split
  · rename_i g
    have put {r j} := put_bang (r := r) (j := j) ha hback hv2 hback1 ha3 hback2 (congrFun hback3 v1) (by simp) (by omega)
    refine (spec_ok _).2 ?_
    refine (if_neg (hb.1 g)).mpr ?_
    refine ⟨_, rfl, rfl, (good g).1, fun j => ?_, ?_, (good g).2, same⟩
    · rw [put (by omega) j.isLt, if_neg (by simp), h1 0 (by omega) j j.isLt, me]
      by_cases e : j = st.me
      · rw [if_neg (by simp [e]), if_pos e]
      · rw [if_pos ⟨rfl, fun z => e (Fin.ext z)⟩, if_neg e, (hP j e).1]
    · rw [put (by omega) st.me.isLt, if_pos ⟨rfl, me.symm⟩, hv1, deref_val, hv, bang _ me, (good g).1, if_pos rfl]
  · rename_i g
    exact (spec_ok _).2 ((if_pos (not_not.1 (mt hb.2 g))).mpr rfl)
theorem session_spec {job b} (hj : JobByte job b) (heard : Std.Array (Std.Array (alloc.vec.Vec U8) 3#usize) 2#usize)
    (small : ∀ r < 2, ∀ j < 3, ((heard.val[r]!).val[j]!).val.length ≤ 4000) : nunatak.keygen.session job heard ⦃ s =>
      bytes s.val = H.sha (ascii "nunatak/keygen" ++ [b] ++ (List.range 2).flatMap fun r =>
        (List.range 3).flatMap fun j => bytes ((heard.val[r]!).val[j]!).val) ⦄ := by
  have big := usize_big
  have inner (v : alloc.vec.Vec U8) (r : Usize) (hr : r.val < 2) (l : v.val.length ≤ 20000) :
      nunatak.keygen.session_loop0_loop0 ⟨0#usize, 3#usize⟩ heard v r ⦃ w => w.val.length ≤ v.val.length + 12000 ∧
        bytes w.val = bytes v.val ++ (List.range 3).flatMap fun j => bytes ((heard.val[r.val]!).val[j]!).val ⦄ := by
    unfold nunatak.keygen.session_loop0_loop0
    refine index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.keygen.session_loop0_loop0.body heard r y.1 y.2)
      (fun k w => w.val.length ≤ v.val.length + 4000 * k ∧
        bytes w.val = bytes v.val ++ (List.range k).flatMap fun j => bytes ((heard.val[r.val]!).val[j]!).val) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro k it it' w hk en ⟨lw, hw⟩
      have hk : k.val < 3 := hk
      simp only [nunatak.keygen.session_loop0_loop0.body, en, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨y, hy⟩
      rw [bang _ rfl] at ha hy
      have := small _ hr _ hk
      rw [← ha, ← hy] at this
      have : w.val.length + y.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
      step as ⟨z, hz⟩
      exact ⟨_, rfl, by rw [hz, List.length_append, deref_val]; omega,
        by rw [hz, bytes_append, hw, List.range_succ, List.flatMap_append, deref_val, hy, ha]; simp⟩
    · intro it it' w en hw
      simp only [nunatak.keygen.session_loop0_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hw⟩
  unfold nunatak.keygen.session
  step as ⟨l, hl⟩
  have : (alloc.vec.Vec.new U8).val.length + l.val.length ≤ Usize.max := by simp [hl]; omega
  step as ⟨v, hv⟩
  have el : bytes l.val = ascii "nunatak/keygen" := by rw [hl]; decide
  have ev : bytes v.val = ascii "nunatak/keygen" := by rw [hv, bytes_append, el]; rfl
  have lv : v.val.length = 14 := by simp [hv, hl]
  have mid : (match job with
      | .Generate roles => (do let i ← nunatak.Roles.byte roles; alloc.vec.Vec.push v i)
      | .Import => alloc.vec.Vec.push v 0#u8) ⦃ w => bytes w.val = ascii "nunatak/keygen" ++ [b] ⦄ := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨roles, ρ, rfl, ⟨a, c, -⟩, rfl⟩
    · step as ⟨w, hw⟩
      rw [hw, bytes_append, ev]; rfl
    · have := (ρ 0).isLt
      have := (ρ 1).isLt
      simp only [nunatak.Roles.byte, LawfulMonad.bind_assoc, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      rw [hw, bytes_append, ev]
      refine congrArg (_ ++ [·]) (Fin.ext ?_)
      change (UScalar.cast .U8 i1).val = (3 * (ρ 0).val + (ρ 1).val) % 256
      scalar_tac
  step with mid as ⟨w, hw⟩
  have lw : w.val.length = 15 := by rw [← bytes_length, hw, ← ev]; simp [lv]
  have outer : nunatak.keygen.session_loop0 ⟨0#usize, 2#usize⟩ heard w ⦃ z => bytes z.val = bytes w.val ++
      (List.range 2).flatMap fun r => (List.range 3).flatMap fun j => bytes ((heard.val[r]!).val[j]!).val ⦄ := by
    unfold nunatak.keygen.session_loop0
    refine index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.keygen.session_loop0.body heard y.1 y.2)
      (fun k z => z.val.length ≤ 15 + k * 12000 ∧ bytes z.val = bytes w.val ++
        (List.range k).flatMap fun r => (List.range 3).flatMap fun j => bytes ((heard.val[r]!).val[j]!).val) _ _ _ _ (by simp)
      (by simp [lw]) ?_ ?_
    · intro k it it' z hk en ⟨lz, hz⟩
      have hk : k.val < 2 := hk
      simp only [nunatak.keygen.session_loop0.body, en, bind_tc_ok]
      have := inner z k hk (by omega)
      step with this as ⟨y, ly, hy⟩
      have : y.val.length ≤ 15 + (k.val + 1) * 12000 := by omega
      exact ⟨_, rfl, this, by rw [hy, hz, List.range_succ (n := k.val), List.flatMap_append]; simp⟩
    · intro it it' z en hz
      simp only [nunatak.keygen.session_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hz.2⟩
  step with outer as ⟨z, hz⟩
  refine spec_mono (R.sha _) fun s hs => ?_
  rw [hs, deref_val, hz, hw]
theorem decapsulate_spec (E : Early H own x st) (two : st.stage = 2) (parts : Std.Array (alloc.vec.Vec U8) 3#usize) (P : Party → Bytes)
    (hP : ∀ i ≠ st.me, bytes (parts.val[i.val]!).val = P i ∧ (P i).length = i.val * 1568) {b} (job : JobByte x.job b) :
    nunatak.keygen.Keygen.decapsulate x parts ⦃ r x' => r = .Ok () ∧
      x' = { x with heard := x'.heard, keys := x'.keys, sid := x'.sid } ∧ bytes x'.sid.val = str64 (sidOf st P b) ∧
      ∀ p : Party, bytes (x'.keys.val[p.val]!).val = str32 (keysOf own st P (sidOf st P b) p) ⦄ := by
  have big := usize_big
  have me := E.party
  have := st.me.isLt
  obtain ⟨secret, dsecret⟩ : ∃ f : Party → Str32, ∀ j, f j = (run H own (st.shared (some <| ctsOf st P ·) j)).getD 0 := ⟨_, fun _ => rfl⟩
  unfold nunatak.keygen.Keygen.decapsulate
  step with decapsulate_heard as ⟨x1, e1, h1⟩
  generalize x1.heard = hd at e1 h1
  subst e1
  simp only [R.sizes.2, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  have lp : nunatak.keygen.Keygen.decapsulate_loop1 ⟨i, 3#usize⟩ x.job x.party x.step x.own x.nonce hd x.held x.keys x.sid
      x.pieces x.work x.rho x.t x.pk x.t0 parts true a ⦃ keys b => b = true ∧ keys.val[st.me.val]! = x.keys.val[st.me.val]! ∧
        ∀ j ≠ st.me, bytes (keys.val[(third st.me j).val]!).val = str32 (secret j) ⦄ := by
    unfold nunatak.keygen.Keygen.decapsulate_loop1
    refine index_loop _ (fun k (y : Std.Array (Std.Array U8 32#usize) 3#usize × Bool) => st.me.val < k ∧ y.2 = true ∧
      y.1.val[st.me.val]! = x.keys.val[st.me.val]! ∧
      ∀ j ≠ st.me, j.val < k → bytes (y.1.val[(third st.me j).val]!).val = str32 (secret j)) _ _ _ _ (by scalar_tac) ?_ ?_ ?_
    · refine ⟨by omega, rfl, rfl, fun j ne l => ?_⟩
      have lt : j < st.me := lt_of_le_of_ne (by rw [Fin.le_def]; omega) ne
      obtain ⟨k, e, hk⟩ := E.secrets two j lt
      rw [dsecret, shared_some E two P ne, if_neg (not_lt.2 lt.le), e]
      exact hk
    · rintro k it it' ⟨keys, b⟩ hk en ⟨lt, rfl, same, good⟩
      dsimp only at same good
      obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨k.val, hk⟩, rfl⟩
      have lt' : st.me < j := by rw [Fin.lt_def]; omega
      obtain ⟨ep, lp⟩ := hP j lt'.ne'
      simp only [nunatak.keygen.Keygen.decapsulate_loop1.body, en, bind_tc_ok, R.sizes.2]
      have sd := kem_seed_spec (x := { x with heard := hd, keys := keys }) R E.seed k hj
      step with sd as ⟨seed, hseed⟩
      step as ⟨v3, hv3⟩
      rw [bang _ hj] at hv3
      step as ⟨i3, hi3⟩
      have l3 : v3.val.length = j.val * 1568 := by rw [← lp, ← ep, hv3, bytes_length]
      have : i3.val ≤ v3.val.length := by omega
      step as ⟨c, hc, lc⟩
      have ec : bytes c.val = .ofFn (fix 1568 ((P j).drop (1568 * st.me.val))) := by
        rw [ofFn_fix_take (by rw [List.length_drop]; omega), hc, List.slice, bytes_take, bytes_drop, hv3, ep]; congr 2 <;> omega
      have dec := R.decaps seed c (by rw [← bytes_length, ec, List.length_ofFn])
      step with dec as ⟨r, key, er, hkey⟩
      cases er
      have t3 := third_val lt'.ne
      simp only [LawfulMonad.bind_assoc, bind_tc_ok]
      step as ⟨a9, ha9⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨a10, ha10⟩
      step
      have e5 : i5.val = third st.me j := by omega
      have get (i : Party) : a10.val[i.val]! = if i = third st.me j then a9 else keys.val[i.val]! := by
        rw [ha10, Array.set_val_eq, set_bang (by simpa using by omega), e5]; simp only [Fin.val_inj]
      refine ⟨_, rfl, by omega, rfl, ?_, fun i ne l => ?_⟩ <;> dsimp only
      · rw [get, if_neg (third_ne lt'.ne).1.symm, same]
      · rw [get]
        by_cases e : i = j
        · rw [e, if_pos rfl, dsecret, shared_some E two P lt'.ne', if_pos lt', ha9]
          change _ = str32 (read32 (H.decaps (.ofFn (coinsOf H own j).1) _))
          rw [← hseed, ← ec, ← hkey, str32_read32' (by simp)]
        · have : i.val ≠ j.val := fun z => e (Fin.ext z)
          rw [if_neg fun z => e (third_inj z), good i ne (by omega)]
    · rintro it it' ⟨keys, b⟩ en ⟨-, g, same, good⟩
      simp only [nunatak.keygen.Keygen.decapsulate_loop1.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, g, same, fun j ne => good j ne j.isLt⟩
  step with lp as ⟨keys, g, eg, same, good⟩
  subst eg
  have hello (j : Party) : bytes ((hd.val[0]!).val[j.val]!).val = helloBytes H ((st.heard₀ j).getD default) ∧
      ((hd.val[0]!).val[j.val]!).val.length ≤ 4000 := by
    obtain ⟨h, e, l, b⟩ := E.hello j (.inr two)
    rw [h1 0 (by omega) j j.isLt, if_neg (by simp), e, ← bytes_length, b]
    exact ⟨rfl, by rw [helloBytes_length]; omega⟩
  have cts (j : Party) : bytes ((hd.val[1]!).val[j.val]!).val = ctsBytes H (ctsOf st P j) ∧
      ((hd.val[1]!).val[j.val]!).val.length ≤ 4000 := by
    rw [h1 1 (by omega) j j.isLt, me, ← bytes_length]
    have := j.isLt
    by_cases e : j = st.me
    · obtain ⟨c, ec, l, b⟩ := E.cts two
      rw [if_neg (by simp [e]), e, b, ctsOf_me P ec]
      exact ⟨rfl, by rw [ctsBytes_length]; omega⟩
    · obtain ⟨b, l⟩ := hP j e
      rw [if_pos ⟨rfl, fun z => e (Fin.ext z)⟩, b, ctsOf_ne P e]
      exact ⟨(cts_read (by omega)).symm, by omega⟩
  have ses := session_spec R job hd fun r hr j hj => by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    exacts [(hello ⟨j, hj⟩).2, (cts ⟨j, hj⟩).2]
  step with ses as ⟨sid, hsid⟩
  have esid : bytes sid.val = str64 (sidOf st P b) := by
    rw [sidOf, ← funext fun j => (hello j).1, ← funext fun j => (cts j).1,
      finRange_flatMap 3 fun j => bytes ((hd.val[0]!).val[j]!).val, finRange_flatMap 3 fun j => bytes ((hd.val[1]!).val[j]!).val,
      List.append_assoc, ← str64_read64' (x := bytes sid.val) (by simp), hsid]
    simp only [List.range_succ (n := 1), List.range_one, List.flatMap_append, List.flatMap_singleton]
  have lp2 : nunatak.keygen.Keygen.decapsulate_loop2 ⟨0#usize, 3#usize⟩ x.party keys sid ⦃ y =>
      ∀ p : Party, bytes (y.val[p.val]!).val = str32 (keysOf own st P (sidOf st P b) p) ⦄ := by
    unfold nunatak.keygen.Keygen.decapsulate_loop2
    refine index_loop (fun y : Span × Std.Array (Std.Array U8 32#usize) 3#usize =>
      nunatak.keygen.Keygen.decapsulate_loop2.body x.party sid y.1 y.2) (fun k y => ∀ p : Party, bytes (y.val[p.val]!).val =
        if p.val < k then str32 (keysOf own st P (sidOf st P b) p) else bytes (keys.val[p.val]!).val) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro k it it' y hk en hy
      obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨k.val, hk⟩, rfl⟩
      have here := hy j
      rw [if_neg (by omega)] at here
      simp only [nunatak.keygen.Keygen.decapsulate_loop2.body, en, bind_tc_ok]
      change (if (k != x.party) = true then _ else _) ⦃ _ ⦄
      split
      · rename_i ne
        have ne : j ≠ st.me := fun e => by simp [usize_ext, hj, me, e] at ne
        have hk : k.val < 3 := hk
        step as ⟨a2, ha2⟩
        rw [bang _ hj] at ha2
        have := good (third st.me j) (third_ne ne.symm).1
        rw [third_third, ← here, ← ha2] at this
        have pk := pair_key_spec R a2 sid this esid
        step with pk as ⟨a3, ha3⟩
        step as ⟨a4, ha4⟩
        refine ⟨_, rfl, fun p => ?_⟩
        rw [ha4, Array.set_val_eq, set_bang (by simpa using hk), hj]
        by_cases e : p = j
        · rw [e, if_pos rfl, if_pos (by omega), ha3, keysOf, if_neg ne, dsecret]
        · have : p.val ≠ j.val := fun z => e (Fin.ext z)
          rw [if_neg this, hy p]; exact if_congr (by omega) rfl rfl
      · rename_i eq
        have eq : j = st.me := Fin.ext (by simpa [usize_ext, hj, me] using eq)
        refine (spec_ok _).2 ⟨_, rfl, fun p => ?_⟩
        by_cases e : p = j
        · rw [e, if_pos (by omega), here, eq, same, E.unused, keysOf, if_pos rfl, str32_zero]
        · have : p.val ≠ j.val := fun z => e (Fin.ext z)
          rw [hy p]; exact if_congr (by omega) rfl rfl
    · intro it it' y en hy
      simp only [nunatak.keygen.Keygen.decapsulate_loop2.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun p => (hy p).trans (if_pos p.isLt)⟩
  step with lp2 as ⟨y, hy⟩
  step as ⟨a3, _⟩
  step as ⟨a4, _⟩
  exact ⟨rfl, rfl, esid, hy⟩
omit [nunatak.Ext] R in
theorem Early.took {x' P} (E : Early H own x st) (T : Took H st P x x') : Early H own x' st := by
  rw [← T.1] at E
  exact ⟨E.party, E.seed, E.nonce, E.hello, E.cts, E.secrets, E.unused⟩
/-- decapsulate in key generation, after receive. -/
theorem decapsulate_keyed {x'} (h : Holds H own x st) (two : st.stage = 2) {parts P} (hP : Parts H st parts P) (T : Took H st P x x') :
    nunatak.keygen.Keygen.decapsulate x' parts ⦃ r x'' => r = .Ok () ∧
      x'' = { x' with heard := x''.heard, keys := x''.keys, sid := x''.sid } ∧ Keyed H x'' (keyedState own st P) ⦄ := by
  obtain ⟨roles, job, hρ⟩ := h.job
  have E := h.early.took T
  refine spec_mono (decapsulate_spec R E two parts P (fun i ne => ⟨(hP i).1, ?_⟩)
    (.inr ⟨roles, st.roles, by rw [← job, ← T.1], hρ, rfl⟩)) fun ⟨r, y⟩ ⟨a, b, c, d⟩ => ⟨a, b, by rw [b]; exact E.party, c, d⟩
  rw [(hP i).2, two]; simp [bodyLength, ne]
/-- Rounds 0 and 1, whatever the job. -/
theorem first_rounds (E : Early H own x st) (step : x.step.val = st.stage) (one : st.stage ≤ 1)
    (parts : Std.Array (alloc.vec.Vec U8) 3#usize) (P : Party → Bytes)
    (hP : st.stage = 1 → ∀ i ≠ st.me, bytes (parts.val[i.val]!).val = P i ∧ (P i).length = 32 + (2 - i.val) * 1568) :
    nunatak.keygen.Keygen.act x parts ⦃ r y => match run H own (st.step noExt expandA (inbox H own st P)) with
      | some o => ∃ out, r = .Ok out ∧ y = { x with heard := y.heard, keys := y.keys } ∧ o.2.stage = st.stage + 1 ∧
          o.2.me = st.me ∧ o.2.roles = st.roles ∧ o.2.kept = st.kept ∧ Early H own y o.2 ∧ Outs H o.2 st.stage out o.1
      | none => r = .Err .Malformed ⦄ := by
  have n₁ : st.me + 1 ≠ st.me := by generalize st.me = p; revert p; decide
  obtain z | z : st.stage = 0 ∨ st.stage = 1 := by omega
  · have ea : nunatak.keygen.Keygen.act x parts = (do let (a, y) ← nunatak.keygen.Keygen.hello x; ok (.Ok a, y)) := by
      unfold nunatak.keygen.Keygen.act; rw [step, z]; rfl
    have es : st.step noExt expandA (inbox H own st P) = st.round₀ := by unfold PState.step; rw [z]; rfl
    rw [ea, es, run_round₀, z]
    obtain ⟨⟨out, y⟩, e0, e, a, b⟩ := spec_imp_exists (hello_spec R E)
    rw [e0, bind_tc_ok]
    change (ok (core.result.Result.Ok out, y) : Result _) ⦃ _ ⦄
    refine (spec_ok _).2 ⟨out, rfl, show y = _ by rw [e], rfl, rfl, rfl, rfl, show Early H own y _ from ?_, if_pos rfl,
      fun j => ⟨?_, by omega⟩⟩
    · rw [e]
      refine ⟨E.party, E.seed, E.nonce, fun j c => ?_, nofun, nofun, E.unused⟩
      obtain rfl : j = st.me := by simpa using c
      exact ⟨_, Function.update_self .., eksOf_length _, a⟩
    · rw [b, if_pos (by omega : 0 < 2)]
      dsimp only
      split
      · first | rfl | (simp only [n₁, if_false]; rfl)
      · rfl
  · have ea : nunatak.keygen.Keygen.act x parts = nunatak.keygen.Keygen.encapsulate x parts := by
      unfold nunatak.keygen.Keygen.act; rw [step, z]; rfl
    have es : st.step noExt expandA (inbox H own st P) = st.round₁ (inbox H own st P) := by unfold PState.step; rw [z]; rfl
    rw [ea, es, run_round₁ E z, z]
    refine spec_mono (encapsulate_spec R E parts P (hP z)) fun ⟨r, y⟩ g => ?_
    by_cases fine : ∃ j, KeyRefused H own j st.me (P j)
    · rw [if_pos fine]; exact (if_pos fine).mp g
    obtain ⟨out, rfl, e, outs, heard, cts, secrets, same⟩ := (if_neg fine).mp g
    rw [if_neg fine]
    refine ⟨_, rfl, e, rfl, rfl, rfl, rfl, ?_, if_pos rfl, fun j => ⟨?_, by omega⟩⟩
    · obtain ⟨h, eh, lh, bh⟩ := E.hello st.me (.inl ⟨z, rfl⟩)
      refine ⟨by rw [e]; exact E.party, by rw [e]; exact E.seed, by rw [e]; exact E.nonce, fun j _ => ⟨_, rfl, ?_⟩,
        fun _ => ⟨_, Function.update_self .., sentCts_length .., cts⟩, fun _ j l => ⟨_, ?_, secrets j l⟩, same ▸ E.unused⟩
      · rw [heard, helloOf]
        split
        · rename_i m; rw [m, eh]; exact ⟨lh, bh⟩
        · rename_i m; exact ⟨blocksAt_length .., (hello_read (by rw [(hP z j m).2]; omega)).symm⟩
      · change st.me > j at l
        unfold PState.shared
        simp only [not_lt.2 l.le, if_false, Option.bind, ekFor_helloOf P l]
        rfl
    · rw [outs, if_pos (by omega : 1 < 2)]
      dsimp only
      split
      · first | rfl | (simp only [n₁, if_false]; rfl)
      · rfl
theorem acts_first {s : ℕ} (one : s ≤ 1) : Acts H s := by
  intro own x x' st parts P hs h hP T
  obtain ⟨roles, job, hρ⟩ := h.job
  have fields : x'.job = x.job ∧ x'.step = x.step := by rw [← T.1]; exact ⟨rfl, rfl⟩
  refine spec_mono (first_rounds R (h.early.took T) (fields.2 ▸ h.place.2.1) (by omega) parts P fun z i ne => ⟨(hP i).1, ?_⟩)
    fun ⟨r, y⟩ g => ?_
  · rw [(hP i).2, z]; simp [bodyLength, ne]
  revert g
  cases run H own (st.step noExt expandA (inbox H own st P)) <;> intro g
  swap
  · obtain ⟨out, rfl, e, a, b, c, d, E, O⟩ := g
    have ys : y.step = x.step := by rw [e]; exact fields.2
    refine ⟨_, rfl, ys, a, b, fun n hn => Early.holds ⟨E.party, E.seed, E.nonce, E.hello, E.cts, E.secrets, E.unused⟩
      ⟨roles, ?_, c ▸ hρ⟩ ?_ (by omega) (d.trans h.place.2.2.2), O, fun two => by omega⟩
    · rw [e]; exact fields.1.trans job
    · change n.val = _
      rw [hn, ys, a, h.place.2.1]
  · refine g.trans (congrArg _ ?_)
    unfold refusal
    obtain z | z : st.stage = 0 ∨ st.stage = 1 := by omega
    all_goals rw [z]; rfl

end Refine.Nunatak.Keygen
