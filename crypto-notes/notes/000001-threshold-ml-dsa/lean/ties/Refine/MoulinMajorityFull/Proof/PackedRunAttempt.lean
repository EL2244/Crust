import Refine.MoulinMajorityFull.Proof.PackedRunAttemptU
import Refine.MoulinMajorityFull.Proof.PackedRunAttemptWord
import Refine.MoulinMajorityFull.Proof.PackedRunBlockSend
import Refine.MoulinMajorityFull.Proof.PackedRunCoinKeep
import Refine.MoulinMajorityFull.Proof.PackedRunDeal
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical Aeneas.Std.WP Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

omit X in
theorem ptsS_kept {t : MoulinMajority.Task G} (V : Dealt) {j : ℕ} (h : j < 2816 + 256 * t.attempts) : ptsS t V true j = MoulinMajority.read V (keptValue t j) := by
  have e : j < (Packed.count t true).1 - rest t true := by simp only [Packed.count, if_true]; omega
  simp only [ptsS, lastFirst, if_true, if_pos e]; rfl
omit X in
theorem settle_grows {m m' : Prog} {k : ℕ} (g : m.Grows m' k) : m.settle.Grows m'.settle k :=
  { g with old := fun w hw => ⟨(g.old w hw).1, fun ys => by
      show m'.val (m'.path ys) w = m.val (m.path ys) w
      rw [(g.old w hw).2, show m'.path ys = m.path ys by unfold Prog.path; rw [g.same.2.2.2.2]]⟩ }
omit X in
theorem onW_landed {t : MoulinMajority.Task G} {V : Dealt} {member ρ c c' ms ms₁ made k} {γ : ℕ → Broadcast G} {u : List program.Masked} (r : Broadcast G)
    (M : MadeAt t V member (γ 3) ρ c ms made) (g : Went (ptsS t V) c ms c' ms₁ k) (v0 : ms₁.values = [])
    (b : ∀ ys, ms₁.board ys = (crossRelations t (γ 3)).map fun x => (x.1.map fun p => (MoulinMajority.read V p.1, MoulinMajority.read V p.2), MoulinMajority.read V x.2))
    (lu : u.length = t.attempts) (hu : ∀ τ (hτ : τ < u.length), (wv u[τ].values).listed = 0 ∧
      ms₁.Has (wv u[τ].values) 256 fun ys j => ptsS t V true (2816 + 256 * τ + j) + ys (0 + 256 * τ + j)) :
    OnW t V member (update γ 7 r) ρ c' (landS t 7 r ms₁).settle made u := by
  rw [landS, if_pos rfl]
  set L := (List.range (256 * t.attempts)).map fun j => (r.sum j).1 with hL
  have ev : (ms₁.land L).values = L := by simp [Prog.land, v0]
  unfold OnW
  rw [update_of_ne (by omega)]
  refine ⟨⟨M.1, fun b hb => ⟨(M.2 b hb).1.ext g.ext, (((M.2 b hb).2.1.grows g.grows).land L).settle, (M.2 b hb).2.2⟩⟩, lu,
    fun τ hτ => ⟨(hu τ hτ).1, ((hu τ hτ).2.land L).settle.congr fun ys j hj => ?_, ready_land (m := ms₁) L _⟩, fun ys => ?_⟩
  · have lt : 256 * τ + j < 256 * t.attempts := by omega
    rw [ptsS_kept _ (by omega), Prog.path, ev, if_pos (by simp [hL]; omega), List.getD_eq_getElem _ _ (by simp [hL]; omega), update_self]
    simp [hL]
  · have e (m : Prog) (zs : Ys) : m.seen zs = (m.board zs).zip m.values := by simp [Prog.seen, Prog.board, List.zip_map_left]
    rw [e, settle_board, show ∀ zs, (ms₁.land L).board zs = ms₁.board zs from fun _ => rfl, b, show (ms₁.land L).settle.values = L from ev,
      spent, update_self, update_of_ne (show 3 ≠ 7 by omega), List.map_map]
    refine List.ext_getElem (by simp [hL, crossRelations]) fun j h1 h2 => ?_
    simp [hL]

omit X in
theorem image_field {t : MoulinMajority.Task G} (tries : Usize) (ht : tries.val = t.attempts) (h32 : t.attempts ≤ 32) {β : Type} {P : Result β → Prop}
    {F : alloc.vec.Vec wire.Field → Result β} (k : ∀ fs, List.Forall₂ (FieldIs t 6 false) fs.val [.image (1536 * t.attempts)] →
      (∀ f ∈ fs.val, Thin f) → P (F fs) ) :
    P (do let i1 ← fips.LEN_K
          let i2 ← i1 * tries
          let v ← wire.Vector.values_q i2
          let f ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v ])
          let fs ← alloc.vec.Vec.push (alloc.vec.Vec.with_capacity wire.Field 1#usize) f
          F fs) := by
  have big := usize_room
  obtain ⟨i1, e1, h1⟩ := spec_imp_exists (show fips.LEN_K ⦃ r => r.val = 1536 ⦄ by unfold fips.LEN_K fips.K fips.N; step*)
  obtain ⟨i2, e2, h2⟩ := spec_imp_exists (Usize.mul_spec (x := i1) (y := tries) (by rw [h1, ht]; omega))
  obtain ⟨v, e3, h3⟩ := spec_imp_exists (vector_values_q_spec i2)
  obtain ⟨f, e4, a, b, d, e, g⟩ := spec_imp_exists (field_new wire.Route.Added (Array.make 1#usize [ v ]))
  obtain ⟨fs, e5, h5⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity wire.Field 1#usize) f
    (by simp [alloc.vec.Vec.with_capacity]; omega))
  have h5 : fs.val = [f] := h5
  simp only [e1, e2, e3, e4, e5, bind_tc_ok]
  refine k fs (h5 ▸ .cons ⟨by rw [e]; rfl, fun _ => ⟨by rw [e]; nofun, by rw [g]; nofun⟩, a, by
    rw [VecsAre, b]; exact .cons (by rw [h2, h1, ht] at h3; exact h3) .nil, e⟩ .nil) (by
    rw [h5]; intro z hz; rw [List.mem_singleton.1 hz]; exact ⟨by simp [b], by simp [d, b], by rw [g]; nofun⟩)

theorem attempt_meets (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {drawn coins made}
    (h : After6 C (coins, made) (x, fl) γ s) (hd : Drawn C γ drawn) {cs : Slice circuit.Coin} (hcs : cs.val = coins.val) :
    Meets X.toTables (line3 C) endKind (attempt_round C.I fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages x fl C.cls C.key drawn
      (alloc.vec.Vec.deref made) cs)
      ((earlyP C.p (staged C.t C.i γ 6 1)).run s) (C.line x)
      fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 6 γ γ' ∧ After7 C made.val d z γ' v.2 := by
  obtain ⟨mw, ms, st, hco, hm⟩ := h
  dsimp only at st hco hm
  have ht := hC.task
  have F := ht.facts
  have := F.K32; have := F.Kdvd; have := F.T_le
  have R := st.rests
  have S := R.summed
  simp only [show ¬ (8 ≤ 7) by omega, if_false, Nat.add_zero] at S
  have sp : Space ms (2 ^ 24) := ⟨R.room.2.1.mono (by omega), by rw [S.1]; omega, by have := R.room.2.2.2.1; omega⟩
  have dm : (alloc.vec.Vec.deref made).val = made.val := Audit.deref_val _
  have p0 : ms.products = 0 := by
    have : ms.claims = [] := List.length_eq_zero_iff.1 S.1
    simp [Prog.products, this]
  unfold attempt_round
  refine mirrored_spec (P := fun c => Meets _ _ _ c _ _ _) st.pk.summed.1 st.pk.summed.2.1 st.m (sp.mono (by omega)) ?_
  rintro ⟨mir, p1⟩ m1 d1 k1 r1 w1
  dsimp only at d1 w1
  have T1 : m1.taken true = 2816 := d1.taken.2.trans S.2.2.2.2
  have C1 : m1.count = 0 := d1.count.1.trans S.1
  refine meets_pre (crossing_spec d1.went.is d1.went.fine hC.cls (x := fun τ g => MoulinMajority.read (C.V s) (nonceCoeffs C.t (γ 3) τ g)) fl.attempts
    (by rw [dm, hm.1, st.attempts]; omega) (by rw [st.attempts]; omega) (fun b hb => ?_) w1 (by
      show _ ≤ _; rw [T1, d1.went.grows.same.2.2.1, st.pk.dealt.2.2.2, st.attempts]; simp only [Packed.count, if_true]; omega)
    (sp.rest d1 (by rw [st.attempts]; omega)) rfl) ?_
  · simp only [dm] at hb ⊢
    exact Wired.went ⟨(hm.2 b hb).1, (hm.2 b hb).2.1, fun ⟨_, _, e⟩ => by simp [R.ready.2] at e⟩ d1.went
  rintro ⟨p2, u⟩ ⟨m2, d2, k2, pr2, l2, w2⟩
  dsimp only at d2 l2 w2
  rw [st.attempts] at d2 l2 pr2
  simp only [T1, C1] at d2 w2
  have D := d1.trans d2
  have g := D.went.grows
  have C2 : m2.count = 256 * C.t.attempts := by rw [d2.count.1, C1, List.length_map, List.length_range, Nat.zero_add]
  have v2 : m2.values = [] := by rw [g.same.2.2.2.2, ← List.length_eq_zero_iff, S.2.2.1, S.1]
  have b2 (ys : Ys) : m2.board ys = (crossRelations C.t (γ 3)).map fun x => (x.1.map fun p => (MoulinMajority.read (C.V s) p.1, MoulinMajority.read (C.V s) p.2), MoulinMajority.read (C.V s) x.2) := by
    rw [D.board, show ms.board ys = [] by simp [Prog.board, List.length_eq_zero_iff.1 S.1], List.nil_append, List.nil_append, us_read]
    exact List.map_congr_left fun n hn => by rw [ptsS_kept _ (by have := List.mem_range.1 hn; omega)]; rfl
  have d0 := (Did.refl st.pk.wide.1 st.pk.wide.2.1 0).cast (L' := (leading C.t (γ 3) 7).map (evalP (C.V s))) le_rfl rfl rfl rfl
  refine meets_pre (round_spec ht (by omega) (by omega) (opens_of ht st (by omega) (by omega) d0 (by omega) rfl) (coins := cs)
    (hcs ▸ hco) (by simp)) ?_
  rintro ⟨q, cs1⟩ ⟨m3, b3⟩
  dsimp only at b3
  obtain ⟨j1, j2, -, j4, j5, j6, j7⟩ := joined ht st (by omega) (by omega) d0 (by omega) b3
  have nm : fl.packed.named.val.drop fl.packed.next.val = [] := by simp [R.named (by omega)]
  have I3 := (is_went st.pk b3.went).withSummed D.went.is (.of_grows g) D.went.fine
  have fly (data : alloc.vec.Vec (alloc.vec.Vec U8)) (hdata : owned data.val = [if C.party then [] else
      MoulinMajority.pack [(true, 1536 * C.t.attempts)] (coordinatorWord C.t C.A (C.R.r3 s) (C.R.dy s) (C.R.read s))]) (fs : alloc.vec.Vec wire.Field)
      (h1 : List.Forall₂ (FieldIs C.t 6 false) fs.val [.image (1536 * C.t.attempts)])
      (h2 : ∀ f ∈ fs.val, Thin f) :=
    send_next hC (n := 7) (by omega) (by omega) st (c := { fl.packed with wide := q, summed := p2 })
      ⟨⟨j4, j5, j6, j7 (by simp; omega), by omega⟩, g.mono (by omega), by rw [k2, k1]; omega, by
        have := d1.products; omega, by rw [D.taken.1, S.2.2.2.1], C2, by rw [d2.taken.2, T1]; rfl⟩ I3
      ⟨fun ys => j1 _, j2, by simp [nm], fun j _ hj => by simp [Named, Packed.ahead] at hj⟩ rfl (by simp [nm]) (fun e => absurd rfl e)
      (fun _ => by
        rw [Prog.boarding, g.same.2.2.2.1, S.2.1, S.1, List.drop_zero]
        have := congrArg (List.map fun z : Low => (z.1.map fun p => p.1 * p.2).sum + z.2) (b2 (m2.path 0))
        simp only [Prog.board, List.map_map, Function.comp_def] at this
        exact this)
      (more := fs) (data := data) (by rw [(further_eq ht.packed).2.2.2.2.1]; exact h1) h2 (by
        rw [(further_eq ht.packed).2.2.2.2.1, hdata]; cases C.party <;> simp [entryAt]) (b := true) rfl
  have fin (data : alloc.vec.Vec (alloc.vec.Vec U8)) (hdata : owned data.val = [if C.party then [] else
      MoulinMajority.pack [(true, 1536 * C.t.attempts)] (coordinatorWord C.t C.A (C.R.r3 s) (C.R.dy s) (C.R.read s))]) : Meets X.toTables (line3 C) endKind
      (do let i1 ← fips.LEN_K
          let i2 ← i1 * fl.attempts
          let v ← wire.Vector.values_q i2
          let f ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v ])
          let fields1 ← alloc.vec.Vec.push (alloc.vec.Vec.with_capacity wire.Field 1#usize) f
          let (r, party1, p4) ← exchange_packed C.run x { fl.packed with wide := q, summed := p2 } fl.ground true fields1 data true
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue got =>
            let (landed, first) := got
            let v1 ← link.received.Received.values field.Fq.Insts.Moulin_majority_fullFieldScalar landed first
            ok (core.result.Result.Ok (u, v1), party1, { fl with packed := p4 }, cs1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec program.Masked) × (alloc.vec.Vec field.Fq)) (core.convert.FromSame End) residual
            ok (r1, party1, { fl with packed := p4 }, cs1))
      ((earlyP C.p (staged C.t C.i γ 6 1)).run s) (C.line x)
      fun r z v => ∃ d γ', r = .Ok d ∧ v.1 = .done γ' ∧ Past 6 γ γ' ∧ After7 C made.val d z γ' v.2 := by
    refine image_field (P := fun c => Meets _ _ _ c _ _ _) fl.attempts st.attempts F.K32 fun fs h1 h2 => ?_
    refine meets_staged (Q := Next C 7 s γ fl { fl.packed with wide := q, summed := p2 } m3 m2) (fly data hdata fs h1 h2) ?_
      fun e z => ⟨(z.1, { fl with packed := z.2 }, cs1), by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok], rfl⟩
    rintro ⟨ld, first⟩ ⟨x7, p4⟩ r7 s7 ⟨ms7, st8, f7, -, e2, la⟩
    rw [if_pos (test_other (by omega))]
    simp only [Std.uncurry, branch_ok', bind_tc_ok]
    obtain rfl : first = 2#usize := UScalar.eq_of_val_eq e2
    refine meets_pre (la.seven rfl).2.2 fun v1 hv => ?_
    have O := onW_landed r7 hm D.went v2 b2 l2 w2
    have g7 := f7.grows
    have fl7 : (landS C.t 7 r7 m2).Fine (ptsS C.t (C.V s)) := by
      rw [landS, if_pos rfl]; exact D.went.fine.land (by simp [Prog.PreLand, v2, C2])
    have O' : OnW C.t (C.V s) C.party (update γ 7 r7) (C.R.read s) p4.summed ms7.settle made.val u.val := by
      have := (O.grows (ms' := ms7.settle) fl7.settle (settle_grows g7.1) g7.2.1 f7.ext.2)
      exact this
    have O'' := O'.later ht le_rfl f7.agrees rfl rfl
    rw [← f7.views.read (by omega)] at O''
    exact meets_done ⟨_, _, rfl, rfl, fun e he => update_of_ne (by omega) .., _, _, st8, b3.next _ _ f7.agrees, O''.1, O''.2,
      by rwa [update_self]⟩
  have e0 : ∀ w : alloc.vec.Vec U8, alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec U8)) w ⦃ d => owned d.val = [bytes w.val] ⦄ := fun w =>
    spec_mono (alloc.vec.Vec.push_spec _ w (by have := usize_room; simp; omega)) fun d hd => by rw [hd]; rfl
  rcases hk : C.key with _ | key
  · have mem := hC.key.1.2 hk
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, bind_tc_ok]
    exact meets_pre (e0 _) fun d hd => fin d (by rw [hd, mem]; rfl)
  · have mem : C.party = false := Bool.eq_false_iff.2 fun e => by simp [hC.key.1.1 e] at hk
    obtain ⟨rho, T, pk⟩ := hC.key.2 key (by simp [hk])
    have dy := st.dy
    simp only [mem, Bool.false_eq_true, false_or, show ¬ (7 = 3) by omega, if_false] at dy
    simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    refine meets_pre (word_spec ht hC.cls pk dy hd fl.attempts st.attempts (by rw [dm, hm.1]) (ρ := C.R.read s)
      (by simp only [dm]; intro b hb; simpa only [mem, Bool.false_eq_true, if_false] using (hm.2 b hb).2.2)) fun y hy => ?_
    refine meets_pre hy fun w hw => meets_pre (e0 _) fun d hd => fin d ?_
    rw [hd, hw, mem, (st.r3 (by omega)).1]; rfl
end Refine.MoulinMajorityFull.PackedRun
