import Refine.GraupelKeygen.Proof.DeskSum
import Refine.MoulinUnaided.Proof.Honest
/-! # src/coordinator.rs: the rounds from 23 on -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open moulin_mpc
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Desk
omit X in theorem senders_all (r : ℕ) : senders (ofAll r) = .signers := by
  unfold ofAll; split <;> simp [senders, Field.values, echo, plain]
omit X in theorem hands_all (g : Open) : Hands g.all [] := fun f hf o h e => by
  have : ∀ f ∈ ofAll g.round, ∀ o h, f.route ≠ .products o h := by unfold ofAll; split <;> simp [Field.values, echo, plain]
  exact absurd e (this f hf o h)
omit X in theorem mem_owing {g : Open} {j} : j ∈ g.owing ↔ j < (if g.round = 24 then g.com.T else g.com.N) ∧ g.came j = none := by
  simp [Open.owing]
omit X in theorem mem_all {g : Open} {j} : j ∈ g.all.owing ↔ j < g.com.N ∧ g.all.came j = none := by
  have : g.all.owing = (List.range g.com.N).filter fun j => g.all.came j = none := by
    unfold Gather.owing; rw [show g.all.fields = ofAll g.round from rfl, senders_all, show g.all.parties = first g.com.N from rfl, places_first _ _ (by simp)]
  simp [this]
omit X in theorem many (r : ℕ) : Many (ofUploaders r) := uploads_sane r
omit X in theorem no_uploads {r : ℕ} (h : ¬ (r = 24 ∨ r = 26)) : ofUploaders r = [] := by
  unfold ofUploaders; split <;> simp_all
omit X in theorem split3 {a b : List Form} {n} {y : Bytes} : Fits (a ++ b ++ [.bytes n]) y ↔
    len a + n ≤ y.length ∧ Fits a (y.take (len a)) ∧ Fits b ((y.drop (len a)).take (y.length - n - len a)) := by
  rw [List.append_assoc, fits_append, fits_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have l1 := h1.1; have l2 := h2.1; have l3 := h3.1
    simp only [List.length_take, List.length_drop, len_cons, len_bytes, len_nil] at l1 l2 l3
    exact ⟨by omega, h1, by rwa [show y.length - n - len a = len b by omega]⟩
  · rintro ⟨h0, h1, h2⟩
    have l2 := h2.1
    simp only [List.length_take, List.length_drop] at l2
    rw [show y.length - n - len a = len b by omega] at h2
    exact ⟨h1, h2, fits_bytes (by simp; omega)⟩
omit X in theorem upload_val : rounds.UPLOAD.val = 24 ∧ rounds.STORE.val = 32 ∧ rounds.MASK.val = 23 := by
  unfold rounds.UPLOAD rounds.STORE rounds.MASK; exact ⟨rfl, rfl, rfl⟩
omit X in theorem into_engine (a) : core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort a = ok (.Engine a) := rfl
omit X in theorem residual_engine {T} (a) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    error.Abort.Insts.CoreConvertFromAbort (.Err a) = ok (.Err (.Engine a)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]
omit X in theorem check_is (a : Stop) (b : Bool) : graupel_keygen.error.check a b = ok (if b then .Ok () else .Err a) := by
  cases b <;> rfl
omit X in theorem push_upTo {α β : Type} (φ : α → β) (F : ℕ → β)
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) {b : Usize} {s : alloc.vec.Vec α}
    (h0 : s.val = []) (hs : ∀ (i : Usize) it it' (s : alloc.vec.Vec α), i.val < b.val → nextOf it = ok (some i, it') → s.val.length = i.val →
      body (it, s) ⦃ r => ∃ s' a, r = cont (it', s') ∧ s'.val = s.val ++ [a] ∧ φ a = F i ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.map φ = upTo b.val F ⦄ := by
  refine spec_mono (run_loop body (fun k s => s.val.map φ = upTo k F) id (by simp) (by simp [h0, upTo]) (fun i it it' s _ hi e h => ?_) hd) ?_
  · refine spec_mono (hs i it it' s hi e (by simpa using congrArg List.length h)) ?_
    rintro _ ⟨s', a, rfl, h1, h2⟩
    exact ⟨s', rfl, by rw [h1, upTo_succ, List.map_append, h]; simp [h2]⟩
  · rintro r ⟨_, h, rfl⟩; exact h

theorem open_spec (hU : Lawful U) {C : Committee} (hv : C.Valid U) (r t n : Usize) (hr : 23 ≤ r.val ∧ r.val ≤ 32) (ht : t.val = C.T) (hn : n.val = C.N) :
    coordinator.Late.open r t n ⦃ l => OpenIs l ⟨C, r.val, fun _ => none⟩ ⦄ := by
  obtain ⟨w, -, -, -, hF⟩ := hU
  obtain ⟨T2, TN, N128, -⟩ := hv
  have big := usize_big
  let g : Open := ⟨C, r.val, fun _ => none⟩
  unfold coordinator.Late.open
  refine spec_bind (of_uploaders_spec hF r) fun o ho => ?_
  refine spec_bind (Pₘ := fun u : Option gather.Gather => if r.val = 24 ∨ r.val = 26 then ∃ G ∈ u, Summing G g.uploads (ofUploaders r.val) else u = none) ?_
    fun u hu => ?_
  · split_ifs at ho ⊢ with c
    · obtain ⟨f, rfl, hf⟩ := Option.map_eq_some_iff.1 ho
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (first_spec t (by omega)) fun p hp => spec_bind (new_one (f := f) (by simp [alloc.slice.Slice.into_vec]) hf hp.1 (many _))
        fun G hG => (spec_ok _).2 ⟨G, rfl, (holds_iff (T := C.T) (many _) (by omega) rfl rfl).2 ?_⟩
      have : g.uploads = ⟨[field (ofUploaders r.val)], first C.T, fun _ => none⟩ := by simp [Open.uploads, g]
      rwa [this, ← ht]
    · obtain rfl := Option.map_eq_none_iff.1 ho
      exact (spec_ok _).2 rfl
  unfold coordinator.Late.open_loop0 coordinator.Late.open_loop1
  refine spec_bind (push_upTo (fun v : alloc.vec.Vec U8 => bytes v.val) (fun _ => []) _ rfl (fun i it it' s hi e hs => ?_)
    fun it it' s e => by simp only [coordinator.Late.open_loop0.body, e, bind_tc_ok]; rfl) fun P hP => ?_
  · simp only [coordinator.Late.open_loop0.body, e, bind_tc_ok]
    step as ⟨s', hs'⟩
    exact ⟨_, _, rfl, hs', rfl⟩
  refine spec_bind (push_upTo id (fun j => decide (j ∉ g.owing)) _ rfl (fun i it it' s hi e hs => ?_)
    fun it it' s e => by simp only [coordinator.Late.open_loop1.body, e, bind_tc_ok]; rfl) fun K hK => ?_
  · have := upload_val.1
    simp only [coordinator.Late.open_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i c
      step as ⟨s', hs'⟩
      refine ⟨_, _, rfl, hs', ?_⟩
      have : r.val = 24 := by rw [c, this]
      simp [mem_owing, g, this, ← ht]
    · rename_i c
      step as ⟨s', hs'⟩
      refine ⟨_, _, rfl, hs', ?_⟩
      have : r.val ≠ 24 := fun e => c (UScalar.eq_of_val_eq (by rw [e, this]))
      simp [mem_owing, g, this, ← hn, hi]
  refine spec_bind (of_all_spec r (first n.val)) fun v hv => spec_bind (first_spec n (by omega)) fun p hp => ?_
  refine spec_bind (gather_new w hp.1 hv) fun G hG => (spec_ok _).2 ⟨⟨rfl, hr⟩, by simp, by simpa [hn] using hK, ?_, hu, ?_⟩
  · have : g.all = ⟨ofAll r.val, first C.N, fun _ => none⟩ := by simp [Open.all, g]
    show GatherIs G g.all
    rwa [this, ← hn]
  · show owned P.val = _
    rw [owned, hP, ht]; exact upTo_congr fun _ _ => by simp

variable {l : coordinator.Late} {g : Open}
omit X in theorem owing_spec (h : OpenIs l g) (hv : g.com.Valid U) : coordinator.Late.owing l ⦃ v => nats v.val = g.owing ⦄ := by
  obtain ⟨T2, TN, N128, -⟩ := hv
  have big := usize_big
  have tl : l.taken.val.length = g.com.N := by simp [h.taken]
  unfold coordinator.Late.owing coordinator.Late.owing_loop
  refine spec_mono (run_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter fun j => j ∈ g.owing) id
    (by simp) rfl (fun i it it' s _ hi e hs => ?_)
    fun it it' s e => by simp only [coordinator.Late.owing_loop.body, e, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < l.taken.val.length := by simpa using hi
    have sl : s.val.length ≤ i.val := by
      have := congrArg List.length hs
      simp only [nats, List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    simp only [coordinator.Late.owing_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    simp only [h.taken, upTo_getElem] at hb
    split
    · rename_i yes
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, hs]; simpa [hb] using yes
    · rename_i no
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      have : i.val ∈ g.owing := by simpa [hb] using no
      rw [List.range_succ, List.filter_append, ← hs, hs']; simp [nats, this]
  · rintro r ⟨_, hr, rfl⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, tl] at hr ⊢
    rw [hr]
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => by omega) (List.pairwise_lt_range.filter _)
      (List.pairwise_lt_range.filter _) ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.filter _)).2 fun a => ?_)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, mem_owing]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have := h.1; split_ifs at this <;> omega

theorem forms_spec (hF : Forms U) (h : OpenIs l g) (j : Usize) : coordinator.Late.upload_forms l j ⦃ v => formsOf v.val = g.own j.val ⦄ := by
  have pl : l.points.val.length = g.com.T := by simpa [owned] using congrArg List.length h.points
  unfold coordinator.Late.upload_forms Open.own
  refine spec_bind (of_uploaders_spec hF _) fun o ho => ?_
  rw [h.round.1] at ho
  split_ifs at ho with c
  · obtain ⟨f, rfl, hf⟩ := Option.map_eq_some_iff.1 ho
    dsimp only
    split <;> refine (spec_ok _).2 ?_
    · rw [if_pos (by scalar_tac)]; exact (parts hf).2.1
    · rw [if_neg (by scalar_tac)]; rfl
  · obtain rfl := Option.map_eq_none_iff.1 ho
    exact (spec_ok _).2 (by rw [no_uploads c, ite_self]; rfl)

theorem take_spec (hU : Lawful U) (h : OpenIs l g) (hv : g.com.Valid U) (j : Usize) (y : Slice U8) :
    coordinator.Late.take l j y ⦃ r => match g.take j.val (bytes y.val) with
      | .ok g' => r.1 = .Ok () ∧ OpenIs r.2 g' | .error a => r.1 = .Err a ∧ OpenIs r.2 g ⦄ := by
  obtain ⟨w, -, -, -, hF⟩ := hU
  obtain ⟨T2, TN, N128, -⟩ := hv
  have big := usize_big
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have tl : l.taken.val.length = g.com.N := by simp [h.taken]
  have pl : l.points.val.length = g.com.T := by simpa [owned] using congrArg List.length h.points
  have refuse : ¬ (j.val ∈ g.owing ∧ Fits (g.own j ++ g.middle j ++ [.bytes g.points]) (bytes y.val)) →
      g.take j.val (bytes y.val) = .error (.Engine .Message) := fun n => by simp only [Open.take, test, if_neg n]; rfl
  unfold coordinator.Late.take
  simp only [into_engine, bind_tc_ok, check_is]
  refine spec_bind (Pₘ := fun b : Bool => b ↔ j.val ∈ g.owing) ?_ fun b hb => ?_
  · split
    · step as ⟨b, hb⟩
      simp [hb, h.taken]
    · refine (spec_ok _).2 ⟨nofun, fun c => ?_⟩
      have := (mem_owing.1 c).1; split_ifs at this <;> scalar_tac
  cases b
  · rw [refuse fun c => by simpa using hb.2 c.1]
    simp only [Bool.false_eq_true, if_false, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have owes := hb.1 rfl
  obtain ⟨jM, none'⟩ := mem_owing.1 owes
  have jN : j.val < g.com.N := by split_ifs at jM <;> omega
  simp only [if_true, branch_ok, bind_tc_ok]
  have m := many g.round
  have ownFine : (∀ v ∈ g.own j, v.Fine) ∧ len (g.own j) < 2 ^ 29 := by
    unfold Open.own; split_ifs
    · exact ⟨fun v hv => sane_fine w (m.2.2 v hv).1, m.2.1⟩
    · simp
  refine spec_bind (forms_spec hF h j) fun forms hf => ?_
  refine spec_bind (len_ok w (l := forms.deref) (by rw [deref_val, hf]; exact ownFine.1) (by rw [deref_val, hf]; omega)) fun own ho => ?_
  rw [deref_val, hf] at ho
  refine spec_bind (Pₘ := fun n : Usize => n.val = g.points) ?_ fun pts hp => ?_
  · have := upload_val.1; have := h.round.1
    unfold Open.points
    split
    · rename_i c
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      refine spec_mono (Usize.mul_spec (by rw [hi1, hi]; simp [tl, pl]; omega)) fun x hx => ?_
      rw [if_pos (by rw [← h.round.1, c]; assumption), hx, hi1, hi]; simp [tl, pl]
    · rename_i c
      exact (spec_ok _).2 (by rw [if_neg fun e => c (UScalar.eq_of_val_eq (by omega))]; rfl)
  have ps : g.points < 2 ^ 30 := by unfold Open.points pointBytes; split_ifs <;> omega
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun b : Bool => b ↔ len (g.own j) + g.points ≤ (bytes y.val).length ∧ Fits (g.own j) ((bytes y.val).take (len (g.own j)))) ?_
    fun b hb => ?_
  · split
    · step as ⟨s2, hs2⟩
      refine spec_mono (fits_spec (l := forms.deref) (by rw [deref_val, hf]; exact ownFine.1) (by rw [deref_val, hf]; omega) s2) fun b hb => ?_
      rw [hb, deref_val, hf, hs2, ← ho, ← bytes_take]
      simp only [List.slice_zero_j, bytes_length]
      exact ⟨fun c => ⟨by scalar_tac, c⟩, And.right⟩
    · exact (spec_ok _).2 ⟨nofun, fun c => by have := c.1; simp only [bytes_length] at this; scalar_tac⟩
  cases b
  · rw [refuse fun c => by simpa using hb.2 ⟨(split3.1 c.2).1, (split3.1 c.2).2.1⟩]
    simp only [Bool.false_eq_true, if_false, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩
  obtain ⟨room, fitsOwn⟩ := hb.1 rfl
  simp only [bytes_length] at room
  simp only [if_true, branch_ok, bind_tc_ok]
  step as ⟨e, he⟩
  simp only [Slice.len_val, Slice.length] at he
  refine spec_bind (slice_range y (by omega) (by omega)) fun mid hm => ?_
  have hm' : bytes mid.val = ((bytes y.val).drop (len (g.own j))).take ((bytes y.val).length - g.points - len (g.own j)) := by
    rw [hm, ho, he, hp, bytes_length]
  have owes' : j.val ∈ g.all.owing := mem_all.2 ⟨jN, by simp [Open.all, none']⟩
  refine spec_bind (gather_take w h.all j mid) fun ⟨r2, G⟩ hr => ?_
  by_cases fm : Fits (g.middle j) (bytes mid.val)
  swap
  · have : g.all.take j (bytes mid.val) = .error .Message := by
      simp only [Gather.take, check]; rw [if_neg fun c => fm c.2]; rfl
    rw [this] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [refuse fun c => fm (hm' ▸ (split3.1 c.2).2.2)]
    simp only [Std.uncurry_apply_pair, branch_err, residual_engine, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have : g.all.take j (bytes mid.val) = .ok (g.all.put j (bytes mid.val)) := by
    simp only [Gather.take, check]; rw [if_pos ⟨owes', fm⟩]; rfl
  rw [this] at hr
  obtain ⟨rfl, hG⟩ := hr
  have fits : Fits (g.own j ++ g.middle j ++ [.bytes g.points]) (bytes y.val) := split3.2 ⟨by simpa using room, fitsOwn, hm' ▸ fm⟩
  have total : y.val.length = len (g.own j) + len (g.middle j) + g.points := by simpa [add_assoc] using fits.1
  let g' : Open := { g with came := Function.update g.came j (some (bytes y.val)) }
  have took : g.take j (bytes y.val) = .ok g' := by simp only [Open.take, test, if_pos (And.intro owes fits)]; rfl
  rw [took]
  have all' : g'.all = g.all.put j (bytes mid.val) := by
    simp only [Open.all, Gather.put, g', Gather.mk.injEq, true_and]
    funext k
    by_cases c : k = j.val
    · subst c
      rw [Function.update_self, Function.update_self, if_neg (by rintro ⟨a, b⟩; rw [if_pos a] at jM; omega), hm', bytes_length]
      simp only [Option.map_some, Option.some.injEq]
      congr 1; show len (g.middle _) = _; omega
    · rw [Function.update_of_ne c, Function.update_of_ne c]; rfl
  have taken' : l.taken.val.set j true = upTo g.com.N fun k => decide (k ∉ g'.owing) := by
    rw [h.taken]
    refine List.ext_getElem (by simp) fun k a b => ?_
    simp only [List.getElem_set, upTo_getElem, mem_owing, g']
    split
    · rename_i c; simp [← c]
    · rename_i c; rw [Function.update_of_ne (Ne.symm c)]
  have came' : ∀ k z, g'.came k = some z → k < (if g.round = 24 then g.com.T else g.com.N) ∧ Fits (g.own k ++ g.middle k ++ [.bytes g.points]) z := by
    intro k z hz
    by_cases c : k = j.val
    · subst c; simp only [g', Function.update_self, Option.some.injEq] at hz; exact ⟨jM, hz ▸ fits⟩
    · simp only [g', Function.update_of_ne c] at hz; exact h.came k z hz
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  have e2 : bytes s2.val = (bytes y.val).take (len (g.own j)) := by rw [hs2, ← ho, ← bytes_take, List.slice_zero_j]
  have e3 : bytes s3.val = (bytes y.val).drop (len (g.own j) + len (g.middle j)) := by rw [hs3, ← bytes_drop]; congr 2; omega
  have points' (c : ¬ (j.val < g.com.T ∧ (g.round = 24 ∨ g.round = 26))) :
      owned l.points.val = upTo g.com.T fun k => ((g'.came k).getD []).drop (len (g.own k) + len (g.middle k)) := by
    rw [h.points]
    refine upTo_congr fun k hk => ?_
    by_cases d : k = j.val
    · subst d
      have : g.points = 0 := by unfold Open.points; rw [if_neg (by tauto)]
      simp only [g', Function.update_self, none', Option.getD_none, Option.getD_some, List.drop_nil]
      exact (List.drop_of_length_le (by simp; omega)).symm
    · simp only [g', Function.update_of_ne d]
  refine spec_bind (Pₘ := fun r : core.result.Result Unit Stop × coordinator.Late => r.1 = .Ok () ∧ r.2.taken = l.taken ∧
    OpenIs { r.2 with taken := alloc.vec.Vec.set l.taken j true } g') ?_ ?_
  swap
  · rintro ⟨_, l1⟩ ⟨rfl, e1, h1⟩
    dsimp only at e1 h1
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, e1]
    step as ⟨_, back, _, hback⟩
    rw [hback]; exact h1
  have done (c : ¬ (j.val < g.com.T ∧ (g.round = 24 ∨ g.round = 26))) :
      OpenIs { l with all := G, taken := alloc.vec.Vec.set l.taken j true } g' := by
    refine ⟨h.round, came', by simpa using taken', all' ▸ hG, ?_, points' c⟩
    have := h.uploads
    split_ifs at this ⊢ with d
    · have : g'.uploads = g.uploads := by
        simp only [Open.uploads, g', Gather.mk.injEq, true_and]
        funext k
        split_ifs with a
        · rw [Function.update_of_ne (by rintro rfl; exact c ⟨a, d⟩)]; rfl
        · rfl
      rwa [this]
    · exact this
  unfold coordinator.Late.take_upload
  dsimp only
  split
  · exact (spec_ok _).2 ⟨rfl, rfl, done fun c => by scalar_tac⟩
  have jT : j.val < g.com.T := by scalar_tac
  have up := h.uploads
  split_ifs at up with d
  swap
  · rw [up]; exact (spec_ok _).2 ⟨rfl, rfl, by simpa [up] using done fun c => d c.2⟩
  obtain ⟨H, eH, hH⟩ := up
  rw [show l.uploads = some H from eH]
  have own' : g.own j = ofUploaders g.round := if_pos jT
  refine spec_bind (take_one w m ((holds_iff (T := g.com.T) m (by omega) rfl rfl).1 hH) j s2 jT (by simp [Open.uploads, none'])
    (by rw [e2, ← own']; exact fitsOwn)) fun ⟨r3, H'⟩ ⟨e, hH'⟩ => ?_
  obtain rfl : r3 = _ := e
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨_, back, _, hback⟩
  refine ⟨h.round, came', by simpa using taken', all' ▸ hG, ?_, ?_⟩
  · rw [if_pos d]
    have : g'.uploads = g.uploads.put j (bytes s2.val) := by
      simp only [Open.uploads, Gather.put, g', Gather.mk.injEq, true_and]
      funext k
      by_cases c : k = j.val
      · subst c; rw [Function.update_self, Function.update_self, if_pos jT, e2]; rfl
      · rw [Function.update_of_ne c, Function.update_of_ne c]; rfl
    exact ⟨H', rfl, (holds_iff (T := g.com.T) m (by omega) rfl rfl).2 (this ▸ hH')⟩
  · show owned (back v).val = _
    rw [hback, alloc.vec.Vec.set_val_eq, owned, List.map_set, ← owned, h.points]
    refine List.ext_getElem (by simp [g']) fun k a b => ?_
    simp only [List.getElem_set, upTo_getElem, g']
    split
    · rename_i c; subst c; rw [Function.update_self, hv, e3]; rfl
    · rename_i c; rw [Function.update_of_ne (Ne.symm c)]; rfl
end Desk
end Refine.GraupelKeygen
