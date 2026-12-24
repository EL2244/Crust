import Refine.Glaze.Proof.Honest
import Refine.Glaze.Proof.Top
import Refine.Glaze.Proof.Listed.Load
import Refine.Glaze.Statement.Public
/-! # The public calls -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes)
open Mldsa (Gives read)

theorem own_apart_spec (pairs : Slice Seed) (me : Usize) :
    session.own_apart pairs me ⦃ r => r = true ↔ OwnApart (strs pairs.val) me.val ⦄ := by
  have pl : (strs pairs.val).length = pairs.val.length := by simp [strs]
  have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = .replicate 32 0 := by rw [Std.Array.repeat_val]; decide
  unfold session.own_apart OwnApart
  rw [pl]
  dsimp only
  split
  · exact (spec_ok _).2 ⟨nofun, fun h => by have := h.1; scalar_tac⟩
  have hm : me.val < pairs.val.length := by scalar_tac
  obtain ⟨o, eo, ho⟩ := Start.at_pairs pairs me hm
  have loop (w : U8) : session.own_apart_loop ⟨0#usize, pairs.len⟩ pairs me w ⦃ r => r.val = 0 ↔ w.val = 0 ∧
      ∀ j < pairs.val.length, j ≠ me.val → (strs pairs.val)[j]! ≠ (strs pairs.val)[me.val]! ⦄ := by
    unfold session.own_apart_loop
    refine index_loop _ (fun u (r : U8) => r.val = 0 ↔ w.val = 0 ∧ ∀ j < u, j ≠ me.val → (strs pairs.val)[j]! ≠ (strs pairs.val)[me.val]!)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' r hi e h
      obtain ⟨a, ea, ha⟩ := Start.at_pairs pairs i (by simpa using hi)
      simp only [session.own_apart_loop.body, e, bind_tc_ok, lift]
      change spec (if _ then _ else _) _
      split <;> rename_i c
      · have c : i.val ≠ me.val := by simpa [UScalar.eq_equiv] using c
        simp only [ea, eo, bind_tc_ok]
        refine spec_bind (Start.equal_keys_spec a o) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [UScalar.val_or, Nat.or_eq_zero_iff, h, ht, ha, ho, Nat.forall_lt_succ_right]
        tauto
      · have c : i.val = me.val := by simpa [UScalar.eq_equiv] using c
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [h, Nat.forall_lt_succ_right]
        tauto
    · intro it it' r e h
      simp only [session.own_apart_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  simp only [eo, bind_tc_ok]
  refine spec_bind (Start.equal_keys_spec o _) fun w hw => spec_bind (loop w) fun r hr => ?_
  simp only [ct.open]
  rw [spec_ok, decide_eq_true_iff, UScalar.eq_equiv, show (0#u8 : U8).val = 0 from rfl, hr, hw, z32, ho]
  tauto
theorem hedge_spec (K : session.Key) (step : U8) (request fresh : Slice U8) (h1 : request.length < 2 ^ 61) (h2 : fresh.length < 2 ^ 61) :
    session.hedge K step request fresh ⦃ d => Gives d (stream cshake "glaze/hedge" (hedgeParts
      ((keyOf K).pairs.getD (keyOf K).id (.replicate 32 0)) (keyOf K).group (keyOf K).id step.val (bytes request.val) (bytes fresh.val))) 0 ⦄ := by
  unfold session.hedge
  refine spec_bind (Pₘ := fun o : Seed => bytes o.val = (keyOf K).pairs.getD (keyOf K).id (.replicate 32 0)) ?_ fun o ho => ?_
  · split
    · have c : K.id.val < K.pairs.val.length := by scalar_tac
      step as ⟨p, ep⟩
      rw [ep]; simp [keyOf, strs, c]
    · have c : K.pairs.val.length ≤ K.id.val := by scalar_tac
      refine (spec_ok _).2 ?_
      rw [List.getD_eq_default _ _ (by simpa [keyOf, strs] using c), Std.Array.repeat_val]; decide
  step as ⟨s0, e0⟩
  step as ⟨s1, e1⟩
  step as ⟨i, ei⟩
  step as ⟨a, ea⟩
  step as ⟨s2, e2⟩
  step as ⟨s3, e3⟩
  step as ⟨s4, e4⟩
  have e5 : s4.val = [s0, s1, s2, s3, request, fresh] := by rw [e4]; simp
  have e6 : s3.val = [step] := by rw [e3]; rfl
  clear e4 e3
  refine spec_mono (draw_new_spec (l := "glaze/hedge") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ s4 (by
    rw [e5]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by simp [e0], by simp [e1], by simp [e2], by rw [Slice.length, e6]; norm_num, h1, h2⟩)) fun d hd => ?_
  simp only [parts, e5, List.map_cons, List.map_nil, e0, e1, e2, e6, to_slice_val, PoolSteps.two_of ei ea, ho] at hd
  convert hd using 3
  simp [hedgeParts, keyOf, le_one, bytes]
theorem hedged_spec (K : session.Key) (step : U8) (m : Slice U8) (u : Seed) (h : m.length < 2 ^ 32) : ∃ z,
    session.hedged K step m u = ok ⟨z⟩ ∧ bytes z.val = hedge cshake (keyOf K) step.val (bytes m.val) (bytes u.val) := by
  have : session.hedged K step m u ⦃ z => bytes z.val.val = hedge cshake (keyOf K) step.val (bytes m.val) (bytes u.val) ⦄ := by
    unfold session.hedged
    simp only [lift, bind_tc_ok]
    step with hedge_spec K step m u.to_slice (by omega) (by simp) as ⟨d, hd⟩
    step with key_spec d hd as ⟨k, d', hk, _⟩
    exact (spec_ok _).2 (by rw [to_slice_val] at hk; exact hk)
  obtain ⟨z, e, hz⟩ := spec_imp_exists this
  exact ⟨z.val, e, hz⟩
theorem bare_spec (x y : Slice Ints) : list.bare x y ⦃ b => b = true ↔ ¬ ((∀ a ∈ y.val, ip a = 0) → ∀ a ∈ x.val, ip a = 0) ⦄ := by
  unfold list.bare
  refine spec_bind (KeyCheck.blank_spec y) fun b hb => spec_bind (KeyCheck.blank_spec x) fun c hc => (spec_ok _).2 ?_
  have z (v : Slice Ints) : (¬ ∃ a ∈ v.val.map ip, a ≠ 0) ↔ ∀ a ∈ v.val, ip a = 0 := by simp
  rw [z] at hb hc
  rw [← hb, ← hc]
  cases b <;> cases c <;> simp
theorem share_fits_spec (r : params.Row) (K : session.Key) : session.share_fits r K ⦃ b => b = true ↔ Tied r K ⦄ := by
  unfold session.share_fits Tied
  dsimp only
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (UScalar.eq_of_val_eq (by simpa using h.1)) (bne_iff_ne.1 c)⟩
  have l : K.share.val.length = K.tested.rest.x.val.length := by simpa [UScalar.eq_equiv] using c
  refine spec_bind (Listed.differences_spec _ _ (by simpa using l)) fun o ho => spec_bind (Listed.share_spec _) fun b hb =>
    spec_bind (bare_spec _ _) fun z hz => (spec_ok _).2 ?_
  simp only [deref_val] at ho hb hz
  rw [decide_eq_true_iff, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, hb, hz, bne_iff_ne, ne_eq, ho, decide_eq_true_iff,
    not_or, not_or, not_not, not_not, not_and, not_not, and_iff_right l, and_assoc]
theorem start_refuses [Ext] (s : session.Signer) (m u) (c : ¬ Opens s.group.val s.key) : s.pool_start m u = ok (.Err .Key, s) := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (own_apart_spec s.key.pairs.deref s.key.id)
  obtain ⟨f, ef, hf⟩ := spec_imp_exists (share_fits_spec s.group.val.row s.key)
  rw [deref_val] at hb
  cases b <;> cases f
  case true.true => exact (c ⟨hb.1 rfl, hf.1 rfl⟩).elim
  all_goals
    simp only [session.Signer.pool_start, eb, ef, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
theorem hedgeParts_hold : HedgeParts := ⟨own_apart_spec, hedge_spec, share_fits_spec, start_refuses⟩
theorem Tied.of_same {r K} (e : K.share = K.tested.rest.x) (h : (keyOf K).Ok) : Tied r K :=
  ⟨by rw [e], fun _ ha => h.1 _ (List.mem_map_of_mem ha), fun _ => by rw [e], fun z a ha => z a (e ▸ ha)⟩
/-- A public call is refused by a test, or it is a call below the hedge. -/
theorem offer_eq [Ext] (s : session.Signer) (a : Ask) (ha : a.Ok) : let κ := keyOf s.key
    if a.call.starts ∧ ¬ Opens s.group.val s.key then a.offer s = ok (.error .key, s) else
    ∃ a' : Ask, a'.Ok ∧ a'.call = a.call.hedged cshake κ ∧ a.offer s = a'.run s := by
  have deref (z : Seed) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) ⟨z⟩ = ok z := rfl
  cases a with
  | start m u =>
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (own_apart_spec s.key.pairs.deref s.key.id)
    obtain ⟨z, ez, hz⟩ := hedged_spec s.key session.step.START m u ha
    obtain ⟨f, ef, hf⟩ := spec_imp_exists (share_fits_spec s.group.val.row s.key)
    rw [deref_val] at hb
    dsimp only
    split_ifs with c
    · simp only [Ask.offer, start_refuses s m u c.2, bind_tc_ok]; rfl
    · have o : Opens s.group.val s.key := by_contra fun n => c ⟨trivial, n⟩
      obtain rfl : b = true := hb.2 o.1
      obtain rfl : f = true := hf.2 o.2
      refine ⟨.start m z, ha, by simp only [Ask.call, Call.hedged, hz, session.step.START]; rfl, ?_⟩
      simp only [Ask.offer, Ask.run, session.Signer.pool_start, eb, ef, ez, deref, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
        bind_tc_ok, ↓reduceIte]; rfl
  | check m u =>
    obtain ⟨z, ez, hz⟩ := hedged_spec s.key session.step.CHECK m u ha
    refine (if_neg fun c => c.1).mpr ⟨.check m z, ha, by simp only [Ask.call, Call.hedged, hz, session.step.CHECK]; rfl, ?_⟩
    simp only [Ask.offer, Ask.run, session.Signer.pool_check, ez, deref, bind_tc_ok]; rfl
  | commit m u =>
    obtain ⟨z, ez, hz⟩ := hedged_spec s.key session.step.COMMIT m u ha
    refine (if_neg fun c => c.1).mpr ⟨.commit m z, ha, by simp only [Ask.call, Call.hedged, hz, session.step.COMMIT]; rfl, ?_⟩
    simp only [Ask.offer, Ask.run, session.Signer.commit, ez, deref, bind_tc_ok]; rfl
  | score m u =>
    obtain ⟨z, ez, hz⟩ := hedged_spec s.key session.step.SCORE m u ha
    refine (if_neg fun c => c.1).mpr ⟨.score m z, ha, by simp only [Ask.call, Call.hedged, hz, session.step.SCORE]; rfl, ?_⟩
    simp only [Ask.offer, Ask.run, session.Signer.score, ez, deref, bind_tc_ok]; rfl
  | prove m u =>
    have cut : (if m.len < 36#usize then ok m else core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) m
        { «end» := 36#usize }) ⦃ n => n.val = m.val.take 36 ⦄ := by
      split
      · exact (spec_ok _).2 (List.take_of_length_le (by scalar_tac)).symm
      · step as ⟨n, en⟩
        simpa using en
    obtain ⟨n, en, hn⟩ := spec_imp_exists cut
    obtain ⟨z, ez, hz⟩ := hedged_spec s.key session.step.PROVE n (Std.Array.repeat 32#usize 0#u8) (by
      have : m.length < 2 ^ 32 := ha
      rw [Slice.length, hn, List.length_take]; omega)
    have z32 : bytes (Std.Array.repeat 32#usize 0#u8).val = .replicate 32 0 := by rw [Std.Array.repeat_val]; decide
    refine (if_neg fun c => c.1).mpr ⟨.prove m z, ha, by simp only [Ask.call, Call.hedged, hz, hn, z32, bytes_take, session.step.PROVE]; rfl, ?_⟩
    simp only [Ask.offer, Ask.run, session.Signer.prove, en, ez, deref, bind_tc_ok]; rfl
  | _ => exact (if_neg fun c => c.1).mpr ⟨_, ha, rfl, rfl⟩
theorem idle_stays {O Γ κ} {s s' : Signer} {c r} (hp : s.pool = none) (hc : ¬ c.starts) (e : s.step O Γ κ c = some (r, s')) :
    s'.pool = none := by
  cases c <;> simp only [Signer.step, Signer.onPool, Signer.ready, hp, Call.starts] at e hc <;> first | (cases e; exact hp) | (cases e; rfl) | exact hc.elim | exact absurd trivial hc
theorem hedges : Hedges := fun g K O ρ S => by
  refine ⟨fun s h a ha => ?_, fun h s o => ?_⟩
  · have := offer_eq s a ha
    rw [(h.stands S).key, (h.stands S).group] at this
    unfold Signer.take
    dsimp only at this
    split_ifs at this ⊢
    · rw [this]; exact Runs.ok ⟨rfl, rfl⟩
    · obtain ⟨a', ok', c, e⟩ := this
      rw [e, S.computes.H, ← c]
      exact (refines g K O ρ S).2 s h a' ok'
  · induction o with
    | new e => exact ⟨.new e, fun _ => .new e, fun _ => by cases Result.ok_injective e; rfl⟩
    | @step h s a r s' _ ha e ih =>
      have := offer_eq s a ha
      rw [(ih.1.stands S).key, (ih.1.stands S).group] at this
      dsimp only at this
      split_ifs at this with c
      · cases Result.ok_injective (this.symm.trans e)
        exact ⟨ih.1, fun y => absurd y c.2, ih.2.2⟩
      · obtain ⟨a', ok', c', e'⟩ := this
        rw [e'] at e
        refine ⟨.step ih.1 ok' e, fun y => ?_, fun n => ?_⟩
        · rw [List.map_append, List.map_singleton, ← c']; exact .step (ih.2.1 y) ok' e
        · have := idle_stays (by simp [signerOf, ih.2.2 n]) (fun m => c ⟨by revert m; rw [c']; cases a.call <;> exact id, n⟩)
            (ih.1.took S ok' e)
          simpa [signerOf] using this
theorem publicCompletes : PublicCompletes := by
  intro _ g O ρ S K s a Γ D h mine e
  suffices z : ∀ n, (∀ m ≤ n, S.Offers g s a m) → ∀ m ≤ n, S.Played O Γ m from
    ⟨fun n hn r => Honest.goesOn D n hn (z n r), fun r => Honest.adds D fun m hm => ⟨z 11 (fun m hm => (r m hm).1) m hm, (r m hm).2⟩⟩
  intro n r
  have below m (hm : m ≤ n) i (hi : i ∈ S.set) (x : Reached g (K i) (s m i)) : ∃ a' : Ask, a'.Ok ∧ a'.call = S.call Γ i m ∧
      a'.run (s m i) = ok (S.result m i, s (m + 1) i) := by
    have := offer_eq (s m i) _ (r m hm i hi).1
    rw [(x.stands (h i hi).1).key, (x.stands (h i hi).1).group, (h i hi).2.1] at this
    obtain ⟨a', ok', c, e'⟩ := (if_neg fun y => y.2 (mine i hi)).mp this
    exact ⟨a', ok', c.trans (r m hm i hi).2.1, e'.symm.trans (r m hm i hi).2.2⟩
  have reach m (hm : m ≤ n + 1) i (hi : i ∈ S.set) : Reached g (K i) (s m i) := by
    induction m with
    | zero => exact (h i hi).2.2
    | succ m ih => obtain ⟨a', ok', -, e'⟩ := below m (by omega) i hi (ih (by omega)); exact .step (ih (by omega)) ok' e'
  intro m hm i hi
  obtain ⟨a', ok', c, e'⟩ := below m hm i hi (reach m (by omega) i hi)
  rw [e, e, ← (h i hi).2.1, ← c]
  exact (reach m (by omega) i hi).took (h i hi).1 ok' e'
end Refine.Glaze
