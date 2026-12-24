import Refine.FrazilRobust.Proof.Case.Plain
import Refine.FrazilRobust.Proof.Case.Origin
/-! # The kinds 3 and 6 -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.letter (Reader)
open seed_engine.firm.dispute (Basic)
open frazil_robust.ahead (Ahead)
open Refine.Frazil.Sources (window window_read)
open Refine.SeedEngineFirm (logIn logOf)
variable [X : Ext] {aes : Cipher} {sh : Share} {k : Keys}

omit X in
theorem deg_eq (H : Holds sh k) : degreeOf k.terms = deg sh.group.profile := by rw [degreeOf, deg, H.keys.2.1.1, H.keys.2.1.2.2]
omit X in
theorem texts_spec (W : Words64) (s : items.Source) (l : Slice Usize) (more : Slice U8) {m A} (hA : Recalls m A) (hl : l.val.length ≤ 128) :
    case.told s l more A ⦃ r => bytes r.val = textsFor s (nats l.val) (bytes more.val) A ⦄ := by
  have copy := spec_mono (to_vec_spec more) fun r (e : r.val = more.val) => congrArg bytes e
  unfold case.told textsFor
  rcases A with _ | A
  · exact copy
  simp only [core.slice.Slice.is_empty, array_eq, bind_tc_ok, Option.filter_some, decide_eq_true_eq, List.isEmpty_iff, ← List.length_eq_zero_iff, bytes_length]
  by_cases c : more.val.length = 0 <;> by_cases d : A.source.rid = s.rid <;> simp only [c, d, if_true, if_false, and_self, and_false, false_and]
  · exact described_in_spec W A l hA hl
  all_goals exact copy
omit X in
theorem ne_digest (a b : Digest) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  rw [array_ne]
  exact congrArg ok (decide_eq_decide.2 (not_congr ⟨fun h => h ▸ rfl, fun h => Std.Array.ext _ _ (bytes_inj.1 h)⟩))
omit X in
theorem drew_at {σ p κ} {l : Slice Usize} {d : List draw.OfAttempt} (h : List.Forall₂ (DrewAttempt σ p κ) (nats l.val) d) :
    d.length = l.val.length ∧ ∀ i (hi : i < l.val.length) (h' : i < d.length), DrewAttempt σ p κ l.val[i].val d[i] := by
  obtain ⟨a, b⟩ := List.forall₂_iff_get.1 h
  exact ⟨by simpa using a.symm, fun i hi h' => by simpa [nats] using b i (by simpa using hi) h'⟩


/-! ## Kind 3 -/
omit X in
theorem audit_all_took (l : Slice Sheet) (x : audit.Sums) {y} (h : IsTotals x y) : Tracks (case.audit_all l x) (fun z r => Matches (fun _ a => z.2.val = a) z.1 r)
    (l.val.mapM fun s => (auditRows y.first y.second y.mu y.keys).foldlM Entry.on s) := by
  unfold case.audit_all case.audit_all_loop
  refine (each_loop (fun (y : Slice Sheet × Res Unit) => y.1.val) (·.2) (fun y => (y.2, y.1)) _ _ (l, .Ok ()) (by simp) rfl ?_ ?_ ?_).mono fun _ _ ⟨_, e, m⟩ => e ▸ m
  · rintro i it it' ⟨y, _⟩ hi e rfl
    simp only [case.audit_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, smut y i hi]
    exact .last (audit_rows_took _ x h) fun ⟨r, s⟩ _ h => (spec_ok _).2 ⟨_, rfl, matches_mono (fun _ _ e => e ▸ Slice.set_val_eq ..) _ _ h⟩
  · rintro i it it' ⟨y, _⟩ a e rfl
    simp [case.audit_all_loop.body, e, core.result.Result.is_ok]
  · rintro it it' ⟨y, _⟩ e
    simp [case.audit_all_loop.body, e]
omit X in
theorem mapM_rich {α β γ : Type} {f : α → Option β} {g : α → β → γ} : ∀ {l : List α} {r}, (l.mapM fun a => rich (f a) >>= fun w => pure (g a w)).run = ok r →
    ∃ u, r = .ok u ∧ List.Forall₂ (fun a y => ∃ w, f a = some w ∧ y = g a w) l u
  | [], _, h => ⟨[], (ok_inj h).symm, .nil⟩
  | a :: l, r, h => by
    rw [List.mapM_cons, bind_assoc] at h
    cases e : f a <;> rw [e] at h
    · simp [rich, run_bind] at h
    simp only [rich_some, pure_bind] at h
    obtain ⟨_, c, -⟩ | ⟨u, c, h⟩ := bind_ok h <;> obtain ⟨v, ⟨⟩, m⟩ := mapM_rich c
    exact ⟨_, (ok_inj h).symm, .cons ⟨_, e, rfl⟩ m⟩
theorem audited_runs (S : Sound aes) (G : Programs) (N : Nonces) (H : Holds sh k) (b more : Slice U8) {A} (hA : Recalls (degreeOf k.terms) A) (l : Slice Usize)
    (hl : ∀ j ∈ nats l.val, j < 32) :
    Tracks (case.audited (sh, k) (b, more, A) l) (Matches (·.val = ·)) (auditSheets aes sh k (bytes b.val) (bytes more.val) A (nats l.val)) := by
  have W := S.words
  have := huge W
  have hp := H.share.group.row
  simp only [case.audited, auditSheets, frazil.key.Share.impl.group, bind_tc_ok, show 160 = 64 + (32 + 64) from rfl, cut_add, lift]
  refine source_tracks W hp ⟨by simp, rfl⟩ l hl (by simp) fun s r u hs _ h => ?_
  have z := source_sizes hp hs
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_digest h (by simp) fun d _ _ h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_take h _ rfl (by simp) fun v _ _ lv h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine cut_digest h (by simp) fun e _ _ h => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, show 96 = 64 + 32 from rfl, ← List.drop_drop, List.take_left' (show (bytes v.val).length = 32 by simpa),
    List.drop_left' (show (bytes v.val).length = 32 by simpa), List.take_left' (show (bytes d.val).length = 64 by simp), List.drop_left' (show (bytes d.val).length = 64 by simp)]
  refine .step h.rest fun t ht => via (.plainly (ht ▸ (((sets_holds W).2 _ z.2.2.2.1).2.1 t).1)) (by simp) ?_
  rintro set _ e rfl
  obtain ⟨l8, lt⟩ := set_lt (ok_inj e)
  rw [nats_length] at l8
  have lt' (y) (m : y ∈ set.deref.val) : y.val < s.order.attempts.val := lt _ (List.mem_map_of_mem (deref_val set ▸ m))
  simp only [branch_ok, bind_tc_ok, ne_digest, decide_eq_true_eq]
  refine .step (texts_spec W s _ more hA (by simp; omega)) fun tx htx => .step (beside_spec _) fun a ha => ?_
  rw [deref_val] at ha htx
  rw [← htx, ← ha]
  refine .test (fun c => ?_) fun c => by simp [c]
  rw [if_neg (not_not.2 c)]
  refine via (by simpa only [deref_val, runs_iff] using nonces_spec W G N H s set.deref tx.deref A hs (by simp; omega) lt' hA) (by simp) ?_
  rintro x _ - ⟨rfl, lx, hx⟩
  simp only [branch_ok, bind_tc_ok]
  refine .step (draws_holds aes S k _ s.rid s.slots _ _ H.keys.1 hp H.keys.2.1 z.1 z.2.1 (by simp; omega) fun y m => by
    have := lt' y (by simpa using m); omega) fun ⟨dr, _⟩ ⟨hd, _⟩ => ?_
  obtain ⟨ld, hd⟩ := drew_at hd
  simp only [deref_val] at ld hd lx
  refine .bind (fun rows er r u => key_points S H hs set.deref (by simpa using l8) (fun y m => by have := lt' y m; omega) fun K e1 e2 => ?_)
    fun _ er => by obtain ⟨_, ⟨⟩, _⟩ := mapM_rich er
  obtain ⟨_, ⟨⟩, er⟩ := mapM_rich er
  obtain ⟨lr, er⟩ := List.forall₂_iff_get.1 er
  simp only [List.length_zip, nats_length, List.length_map, lx, min_self, List.get_eq_getElem, List.getElem_zip, List.getElem_map] at lr er
  revert r u
  refine blank_tracks k l fun o => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, case.audit_each, case.audit_each_loop]
  refine .last (guarded _ rows _ (·.2) (fun y => (y.2, y.1)) (fun _ (y : Slice Sheet × Res Unit) a => y.1.val = a) _ (o.slice, .Ok ()) _ (by simpa using lr)
    ⟨rfl, rfl⟩ ?_ ?_ ?_) ?_
  · rintro i it it' ⟨y, _⟩ _ hi e rfl rfl
    have hs' : i.val < set.val.length := lr ▸ hi
    obtain ⟨w, w1, w2⟩ := er i.val hs' hi
    generalize hc : sh.group.profile.t.val * (sh.group.profile.t.val + 1) / 2 = c at e2
    simp only [deref_val] at e1 e2
    have up : c * (i.val + 1) ≤ c * set.val.length := Nat.mul_le_mul_left _ hs'
    have := K.k.property
    have up' := up
    rw [mul_add] at up'
    simp only [case.audit_each_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, sat set.deref i (by simpa using hs'),
      sat x.deref i (by simpa [lx] using hs'), sat dr.deref i (by simpa [ld] using hs'), deref_val, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, w2]
    refine .step (Usize.div_spec K.k.deref.len (y := set.deref.len) (by simpa using List.ne_nil_of_length_pos (show 0 < set.val.length by omega))) fun n hn => ?_
    have hn : n.val = c := by rw [hn]; simp [e2, Nat.mul_div_cancel _ (show 0 < set.val.length by omega)]
    refine .step (Usize.mul_spec (x := n) (y := i) (by rw [hn]; scalar_tac)) fun p1 h1 => .step (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) fun p2 h2 =>
      .step (Usize.mul_spec (x := n) (y := p2) (by rw [hn, h2]; scalar_tac)) fun p3 h3 => ?_
    rw [hn] at h1 h3
    rw [h2, show (1#usize : Usize).val = 1 from rfl, mul_add, mul_one] at h3
    refine .step (part_spec K.k.deref p1 p3 (by omega) (by simp [e2]; omega)) fun t ht =>
      .step (((blends_holds W) _ hp).1 d _ v w (by simpa [nats] using w1)) fun w' hw => ?_
    have site := ((sites_holds W _ hp).1 s _ hs (show set.val[i.val].val < 128 by have := lt' set.val[i.val] (by simp); omega)).2
    have et : elsK t.val = pointsOf aes k s (siteOf sh.group.profile s set.val[i.val].val).keys := by
      rw [ht, elsK, List.map_take, List.map_drop, deref_val, ← elsK, e1, pointsOf, keysOf, ← List.map_drop, ← List.map_take, h1, show p3.val - c * i.val = c by omega,
        flatMap_cut (n := c) _ (fun y m => hc ▸ keys_length (((sites_holds W _ hp).1 s (word y) hs (by have := lt y m; rw [word_val (by omega)]; omega)).2 |>
          (word_val (show y < 2 ^ 32 by have := lt y m; omega) ▸ ·)) hp) (by simpa using hs')]
      simp [nats, pointsOf]
    have m := (hd i.val hs' (ld ▸ hs')).mask
    refine .step ((((blends_holds W) _ hp).2 w' w hw t (by rw [hw.2.2.2.2.2, ← keys_length site hp]; simpa [elsK, pointsOf] using congrArg List.length et)).2 _ _
      (deg sh.group.profile) hp.tabled.deg_le.2.1 (by rw [deref_val, hx _ (List.getElem_mem _), deg_eq H]) ⟨by
        simpa [residues] using congrArg List.length m, fun u hu => ?_⟩) fun q ⟨hq, _⟩ => ?_
    · obtain ⟨_, -, e⟩ := List.mem_map.1 (m ▸ show u.val ∈ nats dr.val[i.val].mask.val from List.mem_map_of_mem (deref_val _ ▸ hu))
      exact e ▸ ZMod.val_lt _
    simp only [deref_val, m, et] at hq
    simp only [nats, List.getElem_map] at hq ⊢
    exact .last (audit_all_took y q hq) fun ⟨r, s⟩ _ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro i it it' ⟨y, _⟩ a e rfl
    simp [case.audit_each_loop.body, e, core.result.Result.is_ok]
  · rintro it it' ⟨y, _⟩ e
    simp [case.audit_each_loop.body, e]
  · rintro _ (a | a) ⟨⟨y, r⟩, rfl, h⟩
    · cases matches_err' h; simp
    · obtain ⟨_, rfl, h⟩ := matches_ok' h; simpa using h

/-! ## Kind 6 -/
theorem carried_data (S : Sound aes) (H : Holds sh k) {s} (hs : IsSource sh.group s) (n : Usize) (hn : n.val < 512) : case.carried k sh.group.profile s n ⦃ r =>
    r = .Wide (wordsOf (coordsG _ 32 (turnOf (ofBatch aes k (bytes s.rid.val)) (slotOf s n.val) n.val))) ⦄ := by
  have hp := H.share.group.row
  have z := source_sizes hp hs
  simp only [case.carried, lift, bind_tc_ok, case.carried_loop]
  refine spec_bind (draws_holds aes S k _ s.rid s.slots _ _ H.keys.1 hp H.keys.2.1 z.1 z.2.1 (by simp) (by simp; omega)) fun ⟨_, x⟩ ⟨_, hx⟩ => ?_
  obtain ⟨o, _, ⟨-, ho⟩, e, ex⟩ := List.forall₂_cons_left_iff.1 (show List.Forall₂ _ [n.val] _ from hx)
  rw [List.forall₂_nil_left_iff.1 e] at ex
  refine spec_bind (SeedEngine.Proof.small_spec _ H.keys.1.valid) fun E ⟨hm, he, _⟩ => ?_
  have m8 := hm.bounds.2.1
  have lc := congrArg List.length ho
  simp only [nats_length, List.length_append, List.length_replicate, Source.deg, ofBatch, show o.scaled.val.length = 8 from o.scaled.property] at lc
  refine spec_bind (list_loop _ UScalar.val (fun c => (nats o.scaled.val)[c]!) (fun _ => True) _ _ rfl ?_ ?_) fun v ⟨hv, _⟩ => (spec_ok _).2 (congrArg _ (wordsOf_of ?_).symm)
  · intro c it it' y hc e ly
    simp only [case.carried_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, vix, vat x.val 0#usize (by simp [ex]), ex,
      show (0#usize : Usize).val = 0 from rfl, List.getElem_cons_zero, SeedEngine.Proof.Gr.aget o.scaled c (by simp; omega), lift]
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, by rw [nats_get]; exact U32.cast_U64_val_eq _⟩
  · intro it it' y e
    simp [case.carried_loop.body, e]
  · rw [nats, hv, ho, he]
    exact List.ext_getElem (by simp [slotOf, Source.deg, ofBatch]; omega) fun i h h' => by unfold slotOf at h' ⊢; simp [List.getElem?_append_left h', h']
theorem basic_all_took (l : Slice Sheet) (k : Keys) (s G last row x) : Tracks (case.basic_all l k (s, G, last) row x)
    (fun z r => Matches (fun _ a => z.2.val = a) z.1 r) (l.val.mapM (basicRow (some k) s G last row x)) := by
  simp only [case.basic_all, case.basic_all_loop]
  refine (each_loop (fun (y : Slice Sheet × Res Unit) => y.1.val) (·.2) (fun y => (y.2, y.1)) _ _ (l, .Ok ()) (by simp) rfl ?_ ?_ ?_).mono fun _ _ ⟨_, e, m⟩ => e ▸ m
  · rintro i it it' ⟨y, _⟩ hi e rfl
    simp only [case.basic_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, smut y i hi, core.option.Option.as_ref]
    exact .last (basic_row_took _ _ _ _ _ _ _) fun ⟨r, s⟩ _ h => (spec_ok _).2 ⟨_, rfl, matches_mono (fun _ _ e => e ▸ Slice.set_val_eq ..) _ _ h⟩
  · rintro i it it' ⟨y, _⟩ a e rfl
    simp [case.basic_all_loop.body, e, core.result.Result.is_ok]
  · rintro it it' ⟨y, _⟩ e
    simp [case.basic_all_loop.body, e]
omit X in
theorem rowIn_ok {s G u row} (h : (rowIn s G u).run = ok (.ok row)) : 9 ≤ u.length ∧ ∀ r n, row = .Carried r n → s.order.kits.val ≤ 512 → n.val < 512 := by
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, c, h⟩ := bind_ok h
  obtain ⟨c, -⟩ | ⟨-, ⟨⟩⟩ := test_ok c
  refine ⟨c, ?_⟩
  rintro r n rfl z
  obtain ⟨_, -, ⟨⟩⟩ | ⟨_, -, h⟩ := bind_ok h
  split_ifs at h with c1 c2 c3 c4
  · cases ok_inj h
  · cases ok_inj h
  · obtain ⟨_, -, ⟨⟩⟩ | ⟨x, -, h⟩ := bind_ok h
    obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 (orElse_ok (ok_inj h))
  · cases ok_inj h
    rw [word_val (by omega)]; omega
  · cases ok_inj h
theorem part_tracks (S : Sound aes) (H : Holds sh k) {s} (hs : IsSource sh.group s) (G : Plan) (row : Basic) (h : ∀ r n, row = .Carried r n → n.val < 512) :
    Tracks (case.part k (sh.group.profile, s, G) row) (Matches (· = ·)) (match row with
      | .Lane w i => (·.head?) <$> runsOf k s G [(w.val, i.val, 1)]
      | .Carried _ n => pure (some (.Wide (wordsOf (coordsG _ 32 (turnOf (ofBatch aes k (bytes s.rid.val)) (slotOf s n.val) n.val)))))
      | _ => pure none) := by
  cases row <;> simp only [case.part]
  · exact .pure (by simp)
  · exact .pure (by simp)
  · simp only [SeedEngineFirm.Proof.Clone.plan, bind_tc_ok, lift]
    rename_i w i
    rw [show (Array.make 1#usize [(w, i, 1#usize)]).to_slice = (vec [(w, i, 1#usize)]).deref from Slice.ext _ _ (by simp [toVec_val])]
    refine .map (runs_tracks s G _ (by simp [toVec_val]) (by simp) fun d ld => .pure ?_)
    obtain ⟨x, e⟩ := List.length_eq_one_iff.1 ld
    simp [alloc.vec.Vec.remove, e]
  · exact .pure (spec_bind (carried_data S H hs _ (h _ _ rfl)) fun _ e => by simp [e])
theorem dead_runs (S : Sound aes) (D : DeadCases) (H : Holds sh k) (b : Slice U8) (l : Slice Usize) (hl : ∀ j ∈ nats l.val, j < 32) :
    Tracks (case.dead (sh, k) b l) (Matches (·.val = ·)) (deadSheets aes sh k (bytes b.val) (nats l.val)) := by
  have W := S.words
  have hp := H.share.group.row
  simp only [case.dead, deadSheets, frazil.key.Share.impl.group, bind_tc_ok]
  refine source_tracks W hp ⟨by simp, rfl⟩ l hl (by simp) fun s r u hs _ h => .call (fun ⟨L, G⟩ e => ?_) fun _ e => by simp [e]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e]
  have R := fun x e => ((D W).2 s G).1 b r x h.1 (h.2 ▸ e)
  refine .bind (fun row e => .step (R _ e) fun ⟨y, r'⟩ ⟨m, hr⟩ => ?_) fun a e => spec_bind (R _ e) fun ⟨y, r'⟩ ⟨m, _⟩ => by cases matches_err' m; simp
  obtain ⟨row', rfl, e'⟩ := matches_ok' m
  subst row'
  obtain ⟨l9, lt⟩ := rowIn_ok e
  have lu : u.length = b.val.length - r.val := by simp [← h.2]
  have hr := hr (by have := h.1; omega)
  have part := part_tracks S H hs G row fun r n e => lt r n e (source_sizes hp hs).2.2.2.2
  cases row <;> simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, reduceCtorEq, exists_false, if_false, if_true, Bool.false_eq_true, end_eq, exists_eq',
    ← zeros64, digestOf_bytes, Basic.Word.injEq, OfNat.ofNat_ne_zero] <;> refine .test (fun c => ?_) fun c => ?_
  case Word.refine_2 => simp [digest_err r' b (by simp only [originOf, List.length_nil] at c; omega)]
  case Join.refine_2 | Lane.refine_2 | Carried.refine_2 => rw [same_short G _ b r' (by omega)]; simp
  case' Word.refine_1 =>
    obtain ⟨y, r1, e, hy, h1⟩ := digest_ok r' b (by omega)
    simp only [e, bind_tc_ok, uncurry_apply_pair, branch_ok]
    refine same_tracks G _ b r1 (by omega) (by simp [originOf]) (by simp) fun r2 h2 => .test (fun d => ?_) fun d => by
      simp [show ¬ r2.val = b.val.length by omega]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, if_pos (show r2.val = b.val.length by omega)]
    rw [digestOf_of (d := y) (by
      simp only [originOf, List.length_nil] at d
      rw [hy, List.take_of_length_le (by simp; omega), bytes_drop, ← h.2, List.drop_drop, hr])]
  case' Join.refine_1 | Lane.refine_1 | Carried.refine_1 =>
    refine same_tracks G _ b r' (by omega) (by simp [← h.2, hr]) (by simp) fun r2 h2 => .test (fun d => ?_) fun d => by
      simp [show ¬ r2.val = b.val.length by omega]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, if_pos (show r2.val = b.val.length by omega)]
  all_goals
    refine via part (by simp) ?_
    rintro x _ - rfl
    simp only [branch_ok, bind_tc_ok]
    refine blank_tracks k l fun o => ?_
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    refine .last (basic_all_took o.slice k s G _ _ x) ?_
    rintro ⟨r, y⟩ (a | a) h
    · cases matches_err' h; simp
    · obtain ⟨_, rfl, h⟩ := matches_ok' h; simpa using h

end Refine.FrazilRobust.Proof.Parts
