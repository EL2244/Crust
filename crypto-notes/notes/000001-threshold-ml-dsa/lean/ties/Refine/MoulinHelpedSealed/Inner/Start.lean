import Refine.MoulinHelpedSealed.Inner.Quiet
open Common MoulinMajority MoulinHelped
/-! # The start of a sealed batch -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep Refine.Helped.Circ
variable {G : Setup} {X : Tables} {t : MoulinHelped.Task G} {key : KeyInfo}

theorem TaskIs.bare {c c' : committee.Task} {S K} {parts : List Bytes} (h : TaskIs c (.batch S key K : MoulinHelped.Task G) parts)
    (e : c' = { c with parts := c'.parts, sealed := true }) : BatchTaskIs (bareTask c') (.batch S key K : MoulinHelped.Task G) [] := by
  rw [e]; exact ⟨⟨S, key, K, rfl⟩, h.group, h.attempts, h.extra, h.audits, h.row, by simp, rfl, rfl⟩
/-- The test of a task reads its first six parts. -/
theorem suits_more {c c' : committee.Task} (on : committee.Shared) (e : c' = { c with parts := c'.parts, sealed := true }) {w}
    (ep : owned c'.parts.val = owned c.parts.val ++ [w]) (six : 6 ≤ c.parts.val.length) :
    committee.Task.suits (X := X.ext) c' on = committee.Task.suits (X := X.ext) c on := by
  have ln : c'.parts.val.length = c.parts.val.length + 1 := by simpa [owned] using congrArg List.length ep
  have at' (n : Usize) (hn : n.val < 6) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) c'.parts n =
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) c.parts n := by
    rw [vec_at _ _ (by omega), vec_at _ _ (by omega)]
    have := congrArg (·[n.val]?) ep
    simp only [owned, List.getElem?_map] at this
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact congrArg ok (alloc.vec.Vec.ext _ _ (bytes_injective (by simpa using this)))
  have g : c'.group = c.group := by rw [e]
  clear e
  unfold committee.Task.suits
  simp only [g, at' 3#usize (by decide), at' 5#usize (by decide), show c'.parts.len > 5#usize by scalar_tac, show c.parts.len > 5#usize by scalar_tac, if_true]
/-- Both programs start at their first place. -/
theorem runs_new (X : Tables) {CA : engine.Engine → Here G → ℕ → CheckRest G → Prop} {c : committee.Task} (hb : IsBatch t key) (hc : BatchTaskIs (bareTask c) t []) :
    prepare.Either.Insts.Moulin_majorityPrepareProgram.new c ⦃ p => ∀ H₀ : Here G, H₀.l.task = t → H₀.l.n = 0 → H₀.handed = 0 →
      Runs CA t p H₀ fun _ _ => afterFirst t H₀.l.party ⦄ := by
  have T := hc.group.sound
  unfold prepare.Either.Insts.Moulin_majorityPrepareProgram.new
  by_cases k0 : t.slots = 0
  · obtain ⟨S, K', et⟩ := hb
    have hp := Plain.isPlain T et k0
    rw [if_pos (show c.group.k = 0#usize from UScalar.eq_of_val_eq (hc.group.k.trans k0))]
    refine spec_bind (Pₘ := fun q => ∀ H₀ : Here G, H₀.l.task = t → H₀.l.n = 0 → Plain.At .live CA t.attempts t q H₀ fun _ _ => afterFirst t H₀.l.party) ?_
      fun q hq => (spec_ok _).2 fun H a b _ => .inl ⟨q, rfl, k0, hq H a b⟩
    generalize t.attempts = K at hp
    have sz := hp.size; have at' : c.attempts.val = K := hc.attempts.trans hp.attempts; have cd := Plain.coords
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hp.sizes
    obtain ⟨⟨u, v, euv⟩⟩ : Nonempty (∃ x y, c.extra.val = [x, y]) := ⟨List.length_eq_two.1 c.extra.property⟩
    have ex : nats c.extra.val = [t.macCount.1, t.macCount.2] := hc.extra
    rw [euv] at ex
    obtain ⟨hu, hv⟩ : u.val = t.macCount.1 ∧ v.val = t.macCount.2 := by simpa [nats] using ex
    have gd := hp.guards
    obtain ⟨cn, ec⟩ := Plain.coins_default
    unfold plain.Plain.new
    simp only [(two_index euv).1, (two_index euv).2, bind_tc_ok, Moulin.secret_new, ec]
    step as ⟨i, g0⟩; step as ⟨i1, g1⟩; step as ⟨i3, g3⟩; step as ⟨i4, g4⟩; step as ⟨i5, g5⟩
    rw [g4, cd] at g5
    step as ⟨i7, g7⟩; step as ⟨i8, g8⟩; step as ⟨i9, g9⟩; step as ⟨i10, g10⟩; step as ⟨i11, g11⟩; step as ⟨i12, g12⟩
    rw [cd] at g12
    step as ⟨i13, g13⟩
    refine spec_bind (Pₘ := Plain.Blank) (by
      simp [Plain.Blank, prepare.Outputs.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default, Pair.Insts.CoreDefaultDefault.default]) fun o ho => ?_
    refine spec_bind (engine_new _ (P := t.plan) ⟨by simp; omega, by simp; omega, ?_, by simp; omega, by simp; omega⟩) fun g hg =>
      (spec_ok _).2 fun H ht hn => ⟨ht, ?_⟩
    · show [i3.val, i7.val] = _; simp only [List.cons.injEq, and_true]; omega
    · subst ht; exact .first hn hg ho
  · rw [if_neg fun u => k0 (hc.group.k.symm.trans (congrArg (·.val) u))]
    exact spec_bind (show packed.Packed.new c ⦃ _ ⦄ from (Packed.programs X .live t k0).new (bareTask c) [] hc) fun q hq =>
      (spec_ok _).2 fun H a b d => .inr ⟨q, rfl, k0, hq H a b d⟩
theorem start_claim (X : Tables) (hG : Laid G) (hw : System.Platform.numBits = 64) : letI := X.ext;
    ∀ (own : committee.Share) (j : Party G) key y x S K (c c' : committee.Task) (draw : alloc.vec.Vec U8) nonce secret,
    ShareIs X own j key y x → x.keys (G.point j) = List.replicate 64 0 → let t : MoulinHelped.Task G := .batch S key K; let parts := taskParts X y [] x.view t
    TaskIs c t parts → c' = { c with parts := c'.parts, sealed := true } → owned c'.parts.val = parts ++ [text "sealed"] →
    bytes draw.val = nonce ++ secret → nonce.length = 64 → secret.length = 64 →
    prepare.Prepare.start_sealed (either X) own c' draw ⦃ r => if j ∈ S then ∃ s v, r = .Ok (s, v) ∧ bytes v.val = nonce ∧
      InnerAt X key x.share s (opened j t (parts ++ [text "sealed"]) nonce fun i => if i = j then [] else x.keys (G.point i)) (.first secret) else r = .Err .Task ⦄ := by
  intro own j key y x S K c c' draw nonce secret hs zero t parts hc ec ep ed ln ls
  have hg := hc.group; have T := hg.sound
  have hb : IsBatch t key := ⟨S, K, rfl⟩
  have gr : c'.group = c.group := by rw [ec]
  have bt : BatchTaskIs (bareTask c') t [] := TaskIs.bare hc ec
  have sl : c'.sealed = true := by rw [ec]
  have six : 6 ≤ c.parts.val.length := by have := hc.count.1; rw [← hc.bytes] at this; simpa [owned] using this
  have su := suits_more (X := X) own.public ec (by rw [ep, hc.bytes]) six
  clear ec
  have := usize_big; have kv := key_val
  unfold prepare.Prepare.start_sealed
  rw [gr]
  refine spec_bind (place_of_spec hg _) fun me ⟨hme, hno⟩ => spec_bind hg.size_spec fun n hn => ?_
  by_cases hj : j ∈ S
  swap
  · have := hno fun i hi e => hj ((point_injOn hG.ok key.committee (T.task.1 hi) (by simp [Setup.members, hs.home]) (e.trans hs.index) : i = j) ▸ hi)
    rw [if_neg (by simp only [t, partyList, Task.receiverList, Task.receivers, sort_empty, List.append_nil] at hn this; scalar_tac)]
    simp only [bind_tc_ok, require_eq, Bool.false_eq_true, if_false, branch_err, residual_err, spec_ok, if_neg hj]
  simp only [if_pos hj]
  generalize eH : opened j t (parts ++ [text "sealed"]) nonce (fun i => if i = j then [] else x.keys (G.point i)) = H
  have hm : j ∈ partyList t := mem_partiesOf.2 (.inl hj)
  have lt := placeOf_lt hm
  have hme := hme j hj hs.index.symm
  have e1 : H.l.task = t := eH ▸ rfl
  have e2 : H.l.party = j := eH ▸ rfl
  have e3 : H.l.nonce = nonce := eH ▸ rfl
  have e5 : H.keys = fun i => if i = j then [] else x.keys (G.point i) := eH ▸ rfl
  have n0 : H.l.n = 0 := eH ▸ rfl
  have st : H.l.start = 0 := eH ▸ rfl
  have a0 : H.l.attempts = 0 := eH ▸ rfl
  have sized (p) : x.keys p ≠ [] := fun e => by have := hs.sized p; rw [e] at this; cases this
  have ne (i) (n : i ≠ j) : H.keys i ≠ [] := by rw [e5]; dsimp only; rw [if_neg n]; exact sized _
  obtain ⟨o, no⟩ : ∃ o, j ≠ o := by
    have three : 1 < #S := by
      have := ((hG.ok.2 key.committee).2.2.resolve_left fun e => by have := T.task.1 hj; rw [show t.committee = key.committee from rfl, e] at this; simp at this).1
      have en : G.minBatch key.committee ≤ #S := T.task.2.2.1.1
      unfold Setup.minBatch at en
      omega
    obtain ⟨o, -, n⟩ := exists_mem_ne three j
    exact ⟨o, n.symm⟩
  rw [if_pos (by scalar_tac), su]
  refine spec_bind (suits_spec X hG hs.shared hc) ?_
  rintro _ rfl
  simp only [require_eq, if_true, branch_ok, bind_tc_ok, group_clone, Fips.key_clone, Moulin.secret_deref, Moulin.secret_new, empty_eq]
  refine spec_bind (placed_spec X hG hs hg rfl) fun ks hk => ?_
  replace hk := hk (fun i => x.keys (G.point i)) (fun i _ => rfl) (by simp [t, Task.receivers])
  have k1 := (hk j).1
  have k2 : ∀ i ∈ partyList t, i ≠ j → H.keys i ≠ [] → blockAt 64 (placeOf t i) (bytes ks.val) = H.keys i := fun i m n _ => by
    rw [(hk j).2 i m n (sized _), e5]; exact (if_neg n).symm
  refine spec_bind (new_live (H := H) (e1 ▸ hg) (e1 ▸ e2 ▸ hm) (e1 ▸ e2 ▸ hme) ⟨n0, st⟩ (e1 ▸ k1) (e1 ▸ e2 ▸ k2) fun _ => by
      rw [e1, e2]; exact ((hk o).2 j hm no (sized _)).trans zero)
    fun ch ⟨hch, _⟩ => ?_
  have ld : draw.val.length = 128 := by rw [← bytes_length, ed]; simp [ln, ls]
  refine spec_bind (Pts.vec_to draw _ (by omega)) fun nb enb => ?_
  have enb : bytes nb.val = nonce := by rw [enb, bytes_take, ed, kv, List.take_left' ln]
  obtain ⟨CA, hC⟩ := checks (G := G) X .live
  have pr : ClassReads c'.params (G.params t.committee) := bt.params
  have bch : ChannelIs .live false 0 (bareCh ch) H := ⟨hch.group, hch.member, hch.me, hch.session, hch.view, hch.round, hch.small, hch.keys, hch.own,
    hch.runs, hch.erased, rfl⟩
  have ok : RoundOk H.l := roundOk_session (e1 ▸ T) a0 (.inl (e1 ▸ hb.new))
  have fs : H.l.fields = [.nonces, .octets (t.rounders.sort (· ≤ ·))] := by rw [round_one n0 a0, e1]; rfl
  unfold prepare.Prepare.new
  simp only [Moulin.secret_deref, bind_tc_ok, Moulin.secret_new, empty_eq, to_vec_eq, gr, sl, if_true, bind_assoc_eq,
    rounding.Audit.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, Std.uncurry_apply_pair]
  refine spec_bind (hg.number_spec hm ((hch.me_eq (by simp)).trans (by rw [e1, e2]))) fun a _ => ?_
  refine spec_bind (commitments_spec (X := X) _ nb a (sd := []) (by rw [deref_val]; rfl) nofun (by simp)) fun cm _ => ?_
  refine spec_bind (nonces_spec (l := H.l) (e1 ▸ hg)) fun f hf => spec_bind (single_spec _ _) fun ⟨fields, entries⟩ ⟨g1, g2⟩ => ?_
  dsimp only at g1 g2
  simp only [Std.uncurry_apply_pair, bind_assoc_eq, bind_tc_ok]
  refine spec_bind (runs_new X (CA := CA) hb bt) fun p hp => spec_bind (Audit.new_spec T c' pr (gr ▸ hg.f) _) fun d ⟨_, _, hd⟩ => ?_
  refine spec_bind (send_quiet (X := X) bch fields entries [nonce] (by simp [g1]) (by simp [g2]) (by simp) fun k a b c => ?_) fun ⟨v, c1⟩ ⟨u1, u2⟩ => ?_
  · obtain rfl : k = 0 := by simpa using c
    have all : H.l.party ∈ (Field.nonces : MoulinHelped.Field G).senders H.l.task := hch.member
    refine ⟨H.l, .nonces, rfl, ok, by simp [fs], by simpa [g1] using hf, by simp [isTagged], ?_, fun _ => ?_⟩
    · simp [g2, all, enb]
    · simp [g2, routeOf, entryShape, shapeSize, ← bytes_length, enb, ln]
  dsimp only at u1 u2; subst u2
  have lp : (show alloc.vec.Vec U64 from own.mod_p).val.length = 5912 := by simpa using congrArg List.length hs.modP
  have lq : (show alloc.vec.Vec U32 from own.mod_q).val.length = 2608 := by simpa using congrArg List.length hs.modQ
  have sh : committee.SHARE.val = 2944 := by unfold committee.SHARE; rfl
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  step as ⟨a, ea⟩
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun a' ea' => ?_
  simp only [Steer.LEN_L_eq, bind_tc_ok]
  step as ⟨b', eb'⟩
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun b'' eb'' => (spec_ok _).2 ⟨_, _, rfl, by simpa using u1,
    ⟨j, S, K, _, nonce, _, eH.symm, ln, by have := hc.count.2; simp; omega, fun i _ n => ne i (e2 ▸ n)⟩, ⟨hs.shared.2.2, (if_pos rfl).mpr ⟨?_, ?_⟩, rfl⟩,
    ⟨by rw [e3]; exact ed, ls⟩, rfl, by rw [← eH]; exact ep, ?_, e1 ▸ pr, e1 ▸ hd, bch.fields _ _, ⟨f, _, g1, g2, hf, by rw [e3]; simpa using enb⟩,
    CA, p, hC, rfl, by rw [e1]; exact hp⟩
  · show HoldsP a'.val _ _
    rw [ea', ea, List.slice, List.drop_zero, sh]
    have a : HoldsIn fpLaws false (show alloc.vec.Vec U64 from own.mod_p).val 5912 x.share := holdsIn_p.2 hs.modP
    exact holdsIn_p.1 (HoldsIn.take' (b := false) (L := fpLaws) a (show 2944 ≤ 5912 by omega))
  · show HoldsQ b''.val _ _
    rw [eb'', eb', List.slice, List.drop_zero]
    have a : HoldsIn fqLaws true (show alloc.vec.Vec U32 from own.mod_q).val 2608 x.share := holdsIn_q.2 hs.modQ
    exact holdsIn_q.1 (HoldsIn.take' (b := true) (L := fqLaws) a (show 1280 ≤ 2608 by omega))
  · rw [e1]; exact ⟨bt.batch, gr ▸ hg, bt.attempts, bt.extra, bt.audits, bt.params, bt.few, bt.parts, rfl⟩
end Refine.Helped.Shut
