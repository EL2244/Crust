import Refine.MoulinHelpedSealed.Inner.Frames
import Refine.MoulinHelpedSealed.Inner.Nonces
open Common MoulinMajority MoulinHelped
/-! # The first reply and the second message of a sealed batch -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep Refine.Helped.Circ
open Refine.Helped.Plain (sent_l word_spec)
variable {G : Setup} {X : Tables} {key : KeyInfo} {share : Vals} {s : prepare.Prepare prepare.Either} {H : Here G}
/-- The batch has taken its first reply, and holds its seeds with their hashes. -/
structure Seeded (X : Tables) (key : KeyInfo) (share : Vals) (s : prepare.Prepare prepare.Either) (H : Here G) : Prop where
  early : EarlyIs X .live (bareEarly s.early) H
  core : Core X .live key share s
  sealed : s.early.task.sealed = true
  late : bytes (show alloc.vec.Vec U8 from s.late).val = seedHashes X H
  round : s.early.ch.round = 2#usize
theorem Seeded.stage (h : Seeded X key share s H) (st) : Seeded X key share { s with stage := st } H :=
  ⟨h.early, ⟨h.core.key, h.core.share, h.core.draw⟩, h.sealed, h.late, h.round⟩
/-- The session identifier, where the task has up to ten parts. -/
theorem session_nine {c : committee.Task} {parts : List Bytes} (h : owned c.parts.val = parts) (hp : parts.length ≤ 10)
    (v : Slice U8) {nonces : List Bytes} (hs : bytes v.val = nonces.flatten) (hn : ∀ x ∈ nonces, x.length = 64) :
    committee.Task.session (X := X.ext) c v ⦃ r => bytes r.val = hashed X "rid" (parts ++ nonces) ⦄ := by
  have hmax := v.property; have := usize_big
  have hl : v.val.length = 64 * nonces.length := by rw [← flatten_length hn, ← hs, bytes_length]
  unfold committee.Task.session committee.Task.session_loop committee.KEY
  simp only [parts_clone, bind_tc_ok]
  step as ⟨n, hn'⟩
  have hn' : n.val = nonces.length := by scalar_tac
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec (alloc.vec.Vec U8) => owned o.val = parts ++ nonces)
    (index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = parts ++ nonces.take k) _ _ _ _ (by simp) (by simpa using h) ?_ ?_)
    fun o ho => spec_mono (X.hash_owned_spec label_session _) fun r e => by rw [e, bytes_arr64, deref_val, ho, hashed]
  · intro i it it' o hi e ho
    have hi : i.val < nonces.length := by omega
    have hlo : o.val.length = parts.length + i.val := by simpa [owned, hi.le] using congrArg List.length ho
    simp only [committee.Task.session_loop.body, e, bind_tc_ok, committee.KEY, to_vec_eq]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', owned, List.map_append, show o.val.map _ = _ from ho, List.take_succ_eq_append_getElem hi, List.append_assoc]
    simp only [List.map_cons, List.map_nil, vec_mk_val, hz, List.slice, bytes_take, bytes_drop, hs]
    congr 3
    conv_lhs => rw [← List.take_append_drop i.val nonces, List.drop_eq_getElem_cons hi, List.flatten_append, List.flatten_cons]
    rw [List.drop_left' (by rw [flatten_length fun x hx => hn x (List.mem_of_mem_take hx)]; simp [hi.le, h1]),
      List.take_left' (by rw [hn _ (List.getElem_mem hi)]; omega)]
  · intro it it' o e ho
    simp only [committee.Task.session_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, hn', List.take_length]⟩
theorem chained_three (v : Array U8 64#usize) (c t : Slice U8) (ht : t.val ≠ []) :
    channel.chained (X := X.ext) v c t ⦃ r => bytes r.val = hashed X "view" [bytes v.val, bytes c.val, bytes t.val] ⦄ := by
  unfold channel.chained
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb, ht])]
  simp only [Std.lift, bind_tc_ok]
  exact spec_mono (hash_hashed X label_view _) fun r e => by simpa [parts] using e
theorem seeds_sized (secret v : Bytes) : (shutSeeds X H secret v).length = (if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0) ∧
    ∀ y ∈ shutSeeds X H secret v, y.length = 64 := by
  simp [shutSeeds, Stream.read]
/-- The seeds come from the secret and the hash, with their hashes on the nonce, and the draw goes. -/
theorem draw_seeds_spec {early skew} {nonce secret : Bytes} (hc : ChannelIs .live early skew (bareCh s.early.ch) H) (hb : IsBatch H.l.task key)
    (ht : BatchTaskIs (bareTask s.early.task) H.l.task []) (hd : bytes (show alloc.vec.Vec U8 from s.draw).val = nonce ++ secret)
    (ln : nonce.length = 64) (ls : secret.length = 64) :
    prepare.Prepare.draw_seeds (X := X.ext) (either X) s ⦃ q =>
      q = { s with early := { s.early with seeds := q.early.seeds }, late := q.late, draw := alloc.vec.Vec.new U8 } ∧
      let sd := shutSeeds X H secret (bytes s.early.ch.view.val)
      bytes (show alloc.vec.Vec U8 from q.early.seeds).val = sd.flatten ∧ bytes (show alloc.vec.Vec U8 from q.late).val =
        sd.zipIdx.flatMap fun (y, c) => (X.gOf "seed" [y, nonce, le 2 (H.l.task.number H.l.party), le 2 c]).read 0 192 ⦄ := by
  have kv := key_val; have := usize_big
  have hg : GroupIs s.early.ch.group H.l.task := hc.group
  have cn := hb.cands hg.sound
  have ld : (show alloc.vec.Vec U8 from s.draw).val.length = 128 := by rw [← bytes_length, hd]; simp [ln, ls]
  unfold prepare.Prepare.draw_seeds
  rw [Eng.take_secret]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, Moulin.secret_new, Moulin.secret_deref, Moulin.secret_deref_mut, Std.lift]
  refine spec_bind (hg.number_spec hc.member (hc.me_eq (by simp))) fun nb en => spec_bind (hg.rounders_spec hb.new) fun r er => ?_
  refine spec_bind (show channel.Channel.among _ r.deref ⦃ _ ⦄ from hc.among (ls := H.l.task.rounders.sort (· ≤ ·))
    (good_rounders (t := H.l.task)).2 (by rw [deref_val]; exact er)) fun b eb => ?_
  refine spec_bind (Pₘ := fun c : Usize => c.val = 64 * if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0) ?_ fun c ec => ?_
  · split
    · next u =>
      have : H.l.party ∈ H.l.task.rounders := (mem_sort _).1 (of_decide_eq_true (eb ▸ u) : _ ∧ _).2
      refine spec_bind (Pₘ := fun r => r.val = H.l.task.candidates) (by have := cands_spec ht; exact this) fun n en => ?_
      step as ⟨c, e⟩
      rw [e, kv, en, if_pos this]
    · next u =>
      have : H.l.party ∉ H.l.task.rounders := fun w => u (eb ▸ decide_eq_true ⟨by simp, (mem_sort _).2 w⟩)
      rw [if_neg this]; exact (spec_ok _).2 rfl
  have c4 : c.val ≤ 4096 := by rw [ec]; split <;> omega
  step as ⟨v, hv⟩
  refine spec_bind (Pts.vec_from _ _ (by rw [kv]; exact (show 64 ≤ 128 by omega).trans ld.ge)) fun s3 e3 => ?_
  have b3 : bytes s3.val = secret := by rw [e3, bytes_drop, hd, kv, List.drop_left' ln]
  refine spec_bind (X.prf_spec _ label_seeds _) fun st o => ?_
  simp only [alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  have lv : v.slice.val.length = c.val := by show v.val.length = _; simp [hv]
  refine spec_bind (o.at.fill _ (by omega)) ?_
  rintro ⟨_, s9⟩ ⟨e9, -⟩
  dsimp only at e9
  have e9 : bytes s9.val = (shutSeeds X H secret (bytes s.early.ch.view.val)).flatten := by
    rw [e9, lv, ec, read_split, shutSeeds, b3]
    simp [parts, Array.make, en]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pts.vec_to _ _ (by rw [kv]; exact (show 64 ≤ 128 by omega).trans ld.ge)) fun s12 e12 => ?_
  have b12 : bytes s12.val = nonce := by rw [e12, bytes_take, hd, kv, List.take_left' ln]
  have sz := seeds_sized (X := X) (H := H) secret (bytes s.early.ch.view.val)
  refine spec_bind (commitments_spec (X := X) _ s12 nb (sd := shutSeeds X H secret (bytes s.early.ch.view.val)) (by rw [deref_val]; exact e9) sz.2
    (by rw [sz.1]; split <;> omega)) fun w ew => (spec_ok _).2 ⟨rfl, e9, ?_⟩
  rw [ew, b12, en]
theorem land_first {secret : Bytes} (h : Opening X key share s H secret) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.land (X := X.ext) (either X) { s with stage := .Ended } y ⦃ z => z.2.stage = .Ended ∧
      match H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 with
      | .error (a, w) => ∃ b, z.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => (∃ d, z.1 = .Ok d) ∧ Seeded X key share z.2 (shutAfter X H secret x (unframe (bytes y.val)).1 (bytes s.early.ch.tail.val)) ⦄ := by
  obtain ⟨j, S, K, parts, nonce, keys, eH, ln, few, ky⟩ := h.model
  have hb : IsBatch H.l.task key := ⟨S, K, by rw [eH]; rfl⟩
  have n0 : H.l.n = 0 := by rw [eH]; rfl
  have st : H.l.start = 0 := by rw [eH]; rfl
  have a0 : H.l.attempts = 0 := by rw [eH]; rfl
  have lf : H.l.runBelow.isLeft := by rw [eH]; rfl
  have pa : H.past = [] := by rw [eH]; rfl
  have ep : H.l.parts = parts := by rw [eH]; rfl
  have lg : H.l.fast = false := by rw [eH]; rfl
  have en : H.l.nonce = nonce := by rw [eH]; rfl
  clear eH
  have T := h.ch.group.sound
  have fs : H.l.fields = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by
    rw [round_one n0 a0]; obtain ⟨S', K', e⟩ := hb; rw [e]; rfl
  obtain ⟨f, e, hf, he, F, ee⟩ := h.fields
  have fl := (first_flies .live T n0 a0).1
  have rd : s.early.ch.round = 1#usize := UScalar.eq_of_val_eq (by have := h.ch.round; rw [n0, st] at this; exact this)
  have ld : (show alloc.vec.Vec U8 from s.draw).val.length = 128 := by rw [← bytes_length, h.draw.1]; simp [en, ln, h.draw.2]
  have dr : alloc.vec.Vec.is_empty Global s.draw = ok false := by
    have : (show alloc.vec.Vec U8 from s.draw).val ≠ [] := fun u => by rw [u] at ld; cases ld
    simp [alloc.vec.Vec.is_empty, this]
  unfold prepare.Prepare.land
  rw [if_pos rd]
  unfold channel.Channel.open
  simp only [bind_assoc_eq]
  refine spec_bind (test_first (X := X) h.ch fl fs hf he F ee y) ?_
  rintro ⟨r, _⟩ ⟨rfl, q⟩
  generalize unframe (bytes y.val) = z at q ⊢
  cases et : H.testAt X z.1 z.2 with
  | error w =>
    obtain ⟨a, w⟩ := w
    simp only [et] at q
    obtain ⟨b, rfl, q⟩ := q
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, b, rfl, q⟩
  | ok x =>
  simp only [et] at q
  obtain ⟨d, rfl, D⟩ := q
  have hc := Here.cut_of_test X H et
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, bind_assoc_eq]
  have m : (Field.nonces : MoulinHelped.Field G) ∈ H.l.fields := by simp [fs]
  refine spec_bind (D.at fl.ok fs hc rfl) fun nb hnb => spec_bind (session_nine (X := X) h.parts (ep ▸ few) nb hnb fun n hn => ?_) fun a ha =>
    spec_bind D.shared.all_spec fun s1 hs1 => spec_bind (chained_three (X := X) a s1 _ (by rw [deref_val]; exact ht)) fun v hv => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact bytes_size fl.ok hc m rfl hi
  have ea : bytes a.val = H.ridAt X x := by rw [ha, Here.ridAt, if_pos n0]; rfl
  have ev : bytes v.val = shutView X H x z.1 (bytes s.early.ch.tail.val) := by rw [hv, ea, hs1, deref_val, shutView, if_pos n0]
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, Moulin.secret_deref, dr, if_true, Bool.false_eq_true, if_false]
  step as ⟨i1, hi1⟩
  · simp [D.fields]
  obtain ⟨last, el, -⟩ := spec_imp_exists (D.at fl.ok fs hc (n := i1) (by rw [hi1]; simp [D.fields]))
  rw [el, bind_tc_ok]
  have Tk := took_afterAt X H idle x z.1
  have nm := named_first (X := X) (x := x) (common := z.1) T n0 idle
  have ks : (H.afterAt X idle x z.1).keys = H.keys := by
    funext i
    have := keys_first X T h.ch.member n0 a0 hc idle i
    obtain ⟨S', K', e⟩ := hb
    rwa [if_neg (by rw [e]; simp [greeted])] at this
  have rn : ∀ i ∈ H.l.task.partners H.l.party, (H.afterAt X idle x z.1).runs i = (H.afterAt X idle x z.1).runKeyAt X ((H.afterAt X idle x z.1).keys i) i := fun i hi => by
    have hi' : i ∈ (H.linkAt X x z.1).task.partners (H.linkAt X x z.1).party := hi
    simp only [Here.afterAt, Here.tailAt, Here.landingAt, n0, if_true, Here.keyedAt, if_pos hi']
    rfl
  have lk := Tk.link
  generalize eH' : shutAfter X H secret x z.1 (bytes s.early.ch.tail.val) = H'
  have t' : H'.l.task = H.l.task := by rw [← eH']; exact Tk.t
  have p' : H'.l.party = H.l.party := by rw [← eH']; exact Tk.party
  have n' : H'.l.n = 1 := by rw [← eH']; exact Tk.n.trans (by rw [n0])
  have k' : H'.keys = H.keys := by rw [← eH']; exact ks
  have sid : H'.l.sid = H.ridAt X x := by rw [← eH']; show (H.afterAt X idle x z.1).l.sid = _; rw [lk]; rfl
  have dg : H'.l.digest = shutView X H x z.1 (bytes s.early.ch.tail.val) := by rw [← eH']; rfl
  have st' : H'.l.start = 0 := by rw [← eH']; show (H.afterAt X idle x z.1).l.start = _; rw [lk]; exact st
  have a' : H'.l.attempts = 0 := by rw [← eH']; show (H.afterAt X idle x z.1).l.attempts = _; rw [lk]; exact a0
  have lf' : H'.l.runBelow.isLeft := by rw [← eH']; show (H.afterAt X idle x z.1).l.runBelow.isLeft; rw [lk]; exact lf
  have no' : H'.l.nonce = nonce := by rw [← eH']; show (H.afterAt X idle x z.1).l.nonce = _; rw [lk]; exact en
  have lg' : H'.l.fast = false := by rw [← eH']; show (H.afterAt X idle x z.1).l.fast = _; rw [lk]; exact lg
  have pa' : H'.past.length = 1 := by rw [← eH']; show (H.afterAt X idle x z.1).past.length = _; rw [Tk.past, pa]; rfl
  have pt' : H'.l.parts = [] := by rw [← eH']; rfl
  have sd' : H'.seeds = shutSeeds X H' secret H'.l.digest := by
    rw [dg, shutSeeds, t', p', ← eH']; exact if_pos n0
  have nm' : H'.Named X := by rw [← eH']; exact nm
  have rn' : ∀ i ∈ H'.l.task.partners H'.l.party, H'.runs i = H'.runKeyAt X (H'.keys i) i := by
    rw [t', p', ← eH']; exact rn
  have ky' : H'.Keyed := fun i hi hn => by rw [k']; exact ky i (t' ▸ hi) (p' ▸ hn)
  have c0 := h.ch
  have hc0 : ChannelIs .live false 0 (bareCh { s.early.ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _, session := a, view := v, round := 2#usize }) H' :=
    ⟨t' ▸ c0.group, by rw [t', p']; exact c0.member, by rw [t', p']; exact c0.me, fun _ => ea.trans sid.symm, fun _ => ev.trans dg.symm,
      by rw [n', st']; rfl, le_rfl.trans (by omega), by rw [t', p', k']; exact c0.keys, by rw [t', p', k']; exact c0.own, by simp, c0.erased, rfl⟩
  refine spec_bind (transfer (derive_bare (E := X.ext) _) (hc0.derive_live (by omega) fun i hi => ⟨ky' i (partners_sub hi)
    fun e => hc0.group.sound.partners_nodup.2 (e ▸ hi), rn' i hi⟩)) fun c1 ⟨hc1, _⟩ => ?_
  refine spec_bind (draw_seeds_spec (X := X) (key := key) (H := H') (nonce := nonce) (secret := secret)
    (s := { s with early := { s.early with ch := c1, dithers := { s.early.dithers with session := c1.session } }, stage := .Ended })
    hc1 (t' ▸ hb) (t' ▸ h.task) (en ▸ h.draw.1) ln h.draw.2) fun q ⟨q1, q2, q3⟩ => (spec_ok _).2 ?_
  have vw : bytes c1.view.val = H'.l.digest := hc1.view (by omega)
  dsimp only at q2 q3
  rw [vw, ← sd'] at q2 q3
  have sz := seeds_sized (X := X) (H := H') secret H'.l.digest
  rw [← sd'] at sz
  have r2 : c1.round = 2#usize := UScalar.eq_of_val_eq (by have := hc1.round; rw [n', st'] at this; exact this)
  generalize q.early.seeds = sd at q1 q2
  generalize q.late = lt at q1 q3
  subst q1
  exact ⟨rfl, ⟨d, rfl⟩, ⟨⟨by rw [t', pt']; exact h.task, t' ▸ h.params, ⟨st', a', lf', by rw [pa', n']⟩, q2, sz, fun _ => hc1.session (by omega), by omega,
    t' ▸ h.widths, fun _ => nm', fun _ => ky', by omega, by omega, lg'⟩, hc1⟩, ⟨h.core.key, h.core.share, rfl⟩, h.sealed, by rw [seedHashes, no']; exact q3, r2⟩
theorem insert_at {α : Type} (a b : List α) (x : α) : (a ++ b).insertIdx a.length x = a ++ x :: b := by
  induction a with
  | nil => rfl
  | cons y a ih => simp [List.insertIdx_succ_cons, ih]
theorem send_second (h : Seeded X key share s H) (hb : IsBatch H.l.task key) (n1 : H.l.n = 1) {S : Outgoing G (PartyState G)} {m}
    (hs : S.step = .other) (hp : PartIs X .live (H.sent' S) (S.body H.own) (programFields H.l) m) (hq : S.spread = false)
    (hr : (H.sent' S).ReadsBack X) (hc : ∀ f ∈ H.l.fields, isTagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ∈ S.echo) :
    prepare.Prepare.send (X := X.ext) (either X) s m ⦃ z => bytes z.1.val = shutMessage X (H.sent' S) (S.body H.own) ∧ z.2.stage = s.stage ∧
      ∃ s', Less H.l.task 1 z.2 s' ∧ Core X .live key share (bare s') ∧ Waiting' X .live key (bare s').early (H.sent' S) ⦄ := by
  have he := h.early
  have h0 : H.l.n ≠ 0 := by omega
  have hn : H.l.n < lockAt H.l.task := by rw [n1]; unfold lockAt; split <;> omega
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, -⟩ := sent_l H hs
  obtain ⟨f0, -, -, f1, -⟩ := rounds_facts hb _ hn
  rw [← Plain.fields_at he] at f0 f1
  have f1 := f1 n1
  have fl := flies_sent he hb h0 hn hs hc
  have zd := sized_sent he hb h0 hn hs
  have ch' : ChannelIs .live true 0 (bareCh s.early.ch) (H.sent' S) := he.ch.sending ..
  have hg : GroupIs s.early.ch.group H.l.task := he.ch.group
  have T := hg.sound
  have cn := hb.cands T
  have cm : channel.COMMITMENT.val = 192 := by unfold channel.COMMITMENT; rfl
  have := usize_big
  have bt : BatchTaskIs (bareTask s.early.task) H.l.task H.l.parts := he.task
  have pf : programFields H.l = H.l.fields.dropLast.dropLast := if_pos n1
  generalize eP : programFields H.l = ps at hp pf
  rw [← pf] at f1
  have quiet : ∀ f ∈ H.l.fields, ¬ isTagged f := by
    obtain ⟨S', ⟨K, k, w, T'⟩, e⟩ := hb
    rw [Plain.fields_at he, n1, e]
    cases k <;> simp [Task.rounds, isTagged]
  obtain ⟨fields, entries⟩ := m
  obtain ⟨l1, l2⟩ := hp.lengths
  dsimp only at l1 l2
  have few : ps.length + 2 ≤ 4 := by
    have : H.l.fields.length ≤ 4 := by
      obtain ⟨S', ⟨K, k, w, T'⟩, e⟩ := hb
      rw [Plain.fields_at he, n1, e]
      cases k <;> simp [Task.rounds]
    rw [f1] at this; simpa using this
  let l₀ : Link G := { H.l with n := 0 }
  have ok₀ : RoundOk l₀ := roundOk_session T he.early.2.1 (.inl hb.new)
  have m₀ : Field.octets (H.l.task.rounders.sort (· ≤ ·)) ∈ l₀.fields := by
    rw [round_one (l := l₀) rfl he.early.2.1]
    obtain ⟨S', K', e⟩ := hb
    show _ ∈ firstFields H.l.task
    rw [e]; simp [firstFields]
  unfold prepare.Prepare.send
  simp only [Std.uncurry_apply_pair, h.round, if_true, h.sealed, bind_tc_ok, Std.lift, Moulin.secret_deref, Moulin.secret_new,
    empty_eq, Eng.take_secret, bind_assoc_eq]
  refine spec_bind (Pₘ := fun c => FieldIs l₀ c (.octets (H.l.task.rounders.sort (· ≤ ·)))) ?_ fun c₀ hc₀ => ?_
  · unfold prepare.committed_seeds
    refine spec_bind (Pₘ := fun r => r.val = H.l.task.candidates) (by have := cands_spec bt; exact this) fun i ei => ?_
    step as ⟨i1, e1⟩
    step as ⟨v, ev⟩
    have g : GroupIs s.early.task.group H.l.task := bt.group
    simp only [Std.lift, bind_tc_ok]
    exact spec_bind (g.rounders_spec hb.new) fun r er => plain_spec (l := l₀) g rfl rfl (by rw [deref_val]; exact er) fun _ _ =>
      .cons (by show OctetsIs _ (192 * H.l.task.candidates); simpa [e1, ei, cm] using ev) .nil
  refine spec_bind (push_eq _ _ (by omega)) fun fields1 g1 => spec_bind (push_eq _ _ (by omega)) fun entries1 k1 => ?_
  refine spec_bind hg.olds_spec fun v hv => spec_bind (plain_spec (l := (H.sent' S).l) (f := .toCoordinator H.l.task.partyList []) hg rfl rfl
    (by rw [deref_val]; exact hv) fun _ _ => .nil) fun c hc' => spec_bind hg.size_spec fun n en =>
    spec_bind (key_field (l := (H.sent' S).l) hg n1 hc' n en) fun c1 hc1 =>
    spec_bind (Pₘ := fun r => bytes (show alloc.vec.Vec U8 from r).val = (H.l.task.partners H.l.party).flatMap H.runs)
      (by have := he.ch.session_keys_spec; rw [if_pos ⟨nofun, rfl⟩] at this; exact this) fun keys hk =>
    spec_bind (push_eq _ _ (by simp [g1]; omega)) fun fields2 g2 => ?_
  have old : H.l.party ∈ H.l.task.partyList := by
    have := mem_partiesOf.1 he.ch.member; rw [hb.new] at this; exact mem_olds.2 (by simpa using this)
  have tail : ∀ (y : alloc.vec.Vec U8), bytes y.val = (H.sent' S).entryAt X (S.body H.own) (.octets H.l.task.partyList) →
      (do let entries2 ← alloc.vec.Vec.push entries1 y
          let v2 ← pack.Vector.bytes 64#usize
          let f ← wire.Field.plain s.early.ch.group .Word (Std.Array.empty Usize).to_slice (Array.make 1#usize [v2]).to_slice
          let fields4 ← alloc.vec.Vec.push fields2 f
          let entries4 ← alloc.vec.Vec.push entries2 (alloc.vec.Vec.new U8)
          let (v, c) ← channel.Channel.send (X := X.ext) s.early.ch (fields4, entries4)
          ok (v, { s with early := { s.early with ch := c, task := { s.early.task with sealed := true } }, late := alloc.vec.Vec.new U8 })) ⦃ z =>
        bytes z.1.val = shutMessage X (H.sent' S) (S.body H.own) ∧ z.2.stage = s.stage ∧
          ∃ s', Less H.l.task 1 z.2 s' ∧ Core X .live key share (bare s') ∧ Waiting' X .live key (bare s').early (H.sent' S) ⦄ := fun y hy => by
    refine spec_bind (push_eq _ _ (by simp [k1]; omega)) fun e2 k2 => ?_
    step as ⟨v2, h2⟩
    refine spec_bind (word_spec (l := (H.sent' S).l) hg (f := .word 64) rfl fun _ => ⟨rfl, h2⟩) fun f hf =>
      spec_bind (push_eq _ _ (by simp [g2, g1]; omega)) fun f4 g4 => spec_bind (push_eq _ _ (by simp [k2, k1]; omega)) fun e4 k4 => ?_
    obtain ⟨u1, -, q1⟩ := spec_imp_exists (push_eq fields c1 (by omega))
    obtain ⟨fs, -, q2⟩ := spec_imp_exists (push_eq u1 f (by simp [q1]; omega))
    obtain ⟨w1, -, q3⟩ := spec_imp_exists (push_eq entries y (by omega))
    obtain ⟨es, -, q4⟩ := spec_imp_exists (push_eq w1 (alloc.vec.Vec.new U8) (by simp [q3]; omega))
    have pt : PartIs X .live (H.sent' S) (S.body H.own) H.l.fields (fs, es) := by
      rw [f1]
      simpa [a1] using (hp.push hc1 (fun _ _ => hy) (m' := (u1, w1)) q1 q3).push hf (fun _ m => by simp [Field.senders] at m) (m' := (fs, es)) q2 q4
    have mi : MessageIs X .live (H.sent' S) (H.sent' S).l.last (fs, es) := PartIs.message X (a5 ▸ pt)
    let σ (f : MoulinHelped.Field G) : Bytes := if H.l.party ∈ f.senders H.l.task then (H.sent' S).entryAt X (S.body H.own) f else []
    have one (c : wire.Field) (e : alloc.vec.Vec U8) (f) (m : f ∈ H.l.fields) (F : FieldIs (H.sent' S).l c f)
        (E : H.l.party ∈ f.senders H.l.task → bytes e.val = (H.sent' S).entryAt X (S.body H.own) f) : Quiet (H.sent' S).l.task (H.sent' S).l.party c e (σ f) :=
      ⟨(H.sent' S).l, f, rfl, fl.ok, a5 ▸ m, F, quiet f m, by
        show σ f = if H.l.party ∈ f.senders H.l.task then _ else _
        simp only [σ]; split
        exacts [(E ‹_›).symm, rfl], fun u => by rw [← bytes_length, E u]; exact entry_size zd (a5 ▸ m) u fl.ok.sums⟩
    have sz := he.seedsSized
    have lh : (seedHashes X H).length = 192 * H.seeds.length := by
      rw [seedHashes, length_flat (n := 192) fun _ _ => by simp [Stream.read], List.length_zipIdx]
    have seeds : Quiet (H.sent' S).l.task (H.sent' S).l.party c₀ s.late (seedHashes X H) :=
      ⟨l₀, _, rfl, ok₀, m₀, hc₀, by simp [isTagged], by
        show _ = if H.l.party ∈ H.l.task.rounders.sort (· ≤ ·) then _ else _
        split
        · exact h.late.symm
        · next u => exact List.length_eq_zero_iff.1 (by rw [lh, sz.1, if_neg fun w => u ((mem_sort _).2 w)]), fun u => by
        have u : H.l.party ∈ H.l.task.rounders := (mem_sort _).1 u
        rw [← bytes_length, h.late, lh, sz.1, if_pos u]
        simp [routeOf, entryShape, shapeSize, l₀, a1]⟩
    refine spec_bind (send_quiet (X := X) ch' f4 e4 (ps.map σ ++ [seedHashes X H, σ (.octets H.l.task.partyList), σ (.word 64)])
      (by simp [g4, g2, g1, l1]) (by simp [k4, k2, k1, l2]) (by simp; omega) fun k a b c => ?_) fun ⟨v, c⟩ ⟨u1, u2⟩ => (spec_ok _).2 ?_
    · have e1 : f4.val = fields.val ++ [c₀, c1, f] := by simp [g4, g2, g1]
      have e2 : e4.val = entries.val ++ [s.late, y, alloc.vec.Vec.new U8] := by simp [k4, k2, k1]
      simp only [e1, e2]
      by_cases lt : k < ps.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_append_left (by simpa using lt), List.getElem_map]
        exact one _ _ _ (by rw [f1]; exact List.mem_append_left _ (List.getElem_mem _)) (hp.fields.get (l1 ▸ lt) lt) (hp.entries.get (l2 ▸ lt) lt nofun)
      · obtain ⟨i, rfl⟩ : ∃ i, k = ps.length + i := ⟨k - ps.length, by omega⟩
        have i3 : i < 3 := by simpa using c
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by simp)]
        simp only [l1, l2, List.length_map, Nat.add_sub_cancel_left]
        interval_cases i
        · exact seeds
        · exact one _ _ _ (by rw [f1]; simp) hc1 fun _ => hy
        · exact one _ _ _ (by rw [f1]; simp) hf fun m => by simp [Field.senders] at m
    dsimp only at u1 u2; subst u2
    refine ⟨?_, rfl, _, (if_pos rfl).mpr ⟨c₀, s.late, fs, es, ⟨l₀, rfl, rfl, hc₀⟩, by simp [q2, q1], by simp [q4, q3, q2, q1, l1, l2], ?_, ?_, rfl⟩,
      ⟨h.core.key, h.core.share, h.core.draw⟩, early_sent he.toEarlyBut S bt rfl rfl rfl rfl, hb, ?_, ⟨mi, a5 ▸ f0⟩, fl, fun _ => hr, hq, hn⟩
    · have filt (φ : MoulinHelped.Field G → Bytes) (L : List (MoulinHelped.Field G)) : (L.filter (H.l.party ∈ ·.senders H.l.task)).flatMap φ =
          (L.map fun f => if H.l.party ∈ f.senders H.l.task then φ f else []).flatten := by
        induction L with
        | nil => rfl
        | cons f l ih => by_cases c : H.l.party ∈ f.senders H.l.task <;> simp [c, ih]
      have pp : programFields (H.sent' S).l = ps := by rw [programFields, a3, a5]; exact eP
      rw [u1, shutMessage, if_neg (a3 ▸ h0), if_pos (a3.trans n1), pp, a1, a2, filt]
      simp [σ, Field.senders, old]; rfl
    · show f4.val = _
      rw [show fs.val = fields.val ++ [c1, f] by simp [q2, q1], show (fields.val ++ [c1, f]).length - 2 = fields.val.length by simp, insert_at]
      simp [g4, g2, g1]
    · show e4.val = _
      rw [show fs.val.length - 2 = entries.val.length by simp [q2, q1, l1, l2], show es.val = entries.val ++ [y, alloc.vec.Vec.new U8] by simp [q4, q3],
        insert_at]
      simp [k4, k2, k1]
    · rw [show keysStand .live (H.sent' S) = true by simp [keysStand, a3, h0]]; exact ch'.fields _ _
  step as ⟨b1, hb1⟩
  have runs : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64 := fun j hj => he.ch.runs_length nofun hj
  have en' : commitmentsAt X H.l.task H.l.sid H.l.party (bytes (show alloc.vec.Vec U8 from keys).val) =
      (H.sent' S).entryAt X (S.body H.own) (.octets H.l.task.partyList) := by
    rw [hk]; exact commitments_entry (H := H.sent' S) n1 runs _ _
  split
  · next c =>
    refine tail _ ?_
    have k0 : (show alloc.vec.Vec U8 from keys).val = [] := of_decide_eq_true (hb1 ▸ c)
    have : H.l.task.partners H.l.party = [] := by
      have := congrArg List.length hk
      rw [k0, length_flat runs] at this
      exact List.eq_nil_of_length_eq_zero (by have : 0 = 64 * _ := this; omega)
    rw [← en', commitmentsAt, this]; rfl
  · refine spec_bind (key_commitments_spec hg _ he.ch.member (he.ch.me_eq nofun) (by
      have := congrArg List.length hk
      rw [length_flat runs, bytes_length] at this
      rw [deref_val]; exact this.ge)) fun v3 h3 => tail v3 ?_
    rw [h3, deref_val, show bytes s.early.ch.session.val = H.l.sid from he.ch.session h0]; exact en'
end Refine.Helped.Shut
