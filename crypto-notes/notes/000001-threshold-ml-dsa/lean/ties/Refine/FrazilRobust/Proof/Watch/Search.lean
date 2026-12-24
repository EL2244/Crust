import Refine.FrazilRobust.Proof.Watch.Base
import Refine.FrazilRobust.Proof.Audited.Case
/-! # Calls for accounts, and the search in a dead batch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Watcher
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open seed_engine.relay (Relay)
open seed_engine.firm (Fault)
open seed_engine.firm.account.sheet (Sheet)
open Refine.FrazilRobust.Proof.Ahead
open Refine.FrazilRobust.Proof.Bureau hiding mem_rising rising_lt has_spec deref_val
open Refine.Frazil.Batch (at_vec at_slice passed_on)
open Watching

/-- The call o holds the cases l. -/
def Added (base : Inquiry) (l : List (Bytes × Sheet)) (o : Inquiry) : Prop :=
  o = { base with case := bytesOf (l.getLast?.elim [] (·.1)), shadows := vec (l.map (·.2)) }
/-- The state of a loop that adds cases until the first refusal. -/
def Adding (base : Inquiry) (k : ℕ) (good : Bool) (o : Inquiry) : Except Abort (List (Bytes × Sheet)) → Prop
  | .ok l => good = true ∧ Added base l o ∧ l.length = k
  | .error _ => good = false
theorem add_rule {γ} {c : Result (Res (alloc.vec.Vec U8 × Sheet))} {x} (h : Runs IsCase c x) {base l o k} (a : Adding base k true o (.ok l)) (hk : k < 2 ^ 31)
    {f : Bool × Inquiry → Result γ} {Q} (hf : ∀ good o' r, Adding base (k + 1) good o' r → f (good, o') ⦃ y => Q y r ⦄) :
    Tracks (c >>= fun r => Inquiry.add o r >>= f) Q ((fun b => l ++ [b]) <$> x) := by
  obtain ⟨-, rfl, rfl⟩ := a
  refine .map (.both h (fun _ a m => .pure ?_) fun _ e m => ?_)
  · obtain ⟨⟨u, s⟩, rfl, m⟩ := matches_ok' m
    simp only [Inquiry.add, uncurry_apply_pair, push_eq _ s (show (vec (l.map (·.2))).val.length < _ by rw [toVec_val (by simp; omega)]; simpa using hk), bind_tc_ok]
    refine hf _ _ _ ⟨rfl, ?_, by simp⟩
    simp only [Added, List.getLast?_concat, Option.elim, ← m.1, bytesOf_bytes, List.map_append, List.map_singleton, ← m.2, toVec_val (show (l.map (·.2)).length < _ by simp; omega)]
  · rw [matches_err' m, Inquiry.add, bind_tc_ok]; exact hf _ _ _ rfl
theorem inquiry_run {S ask beside made z} (h : (inquiryOf S ask beside made).run = ok (.ok z)) : ∃ x, (made.foldlM (fun out c => (fun b => out ++ [b]) <$> c) []).run = ok x ∧
    z = x.toOption.map fun l => ⟨Script.set S, bytesOf ask, bytesOf (l.getLast?.elim [] (·.1)), bytesOf beside, vec (l.map (·.2)), none⟩ := by
  obtain ⟨x, e, h⟩ := thenMap_ok h
  exact ⟨x, by rwa [mapM_eq_foldlM] at e, Except.ok.inj h⟩
theorem adding_zero (U ask) : Adding ⟨U, ask, vec [], vec [], vec [], none⟩ 0 true ⟨U, ask, vec [], vec [], vec [], none⟩ (.ok []) := ⟨rfl, rfl, rfl⟩
theorem new_eq (U ask) : Inquiry.new U ask = ok ⟨U, ask, vec [], vec [], vec [], none⟩ := by simp only [Inquiry.new, toVec_nil]
theorem told_spec (w : Watch) (D : ∀ d ∈ w.described.val, d.val.length = 30752) (n : Usize) (hn : n.val ≤ w.audited.val.length) (h8 : n.val ≤ 8) :
    Watch.told w n ⦃ v => bytes v.val = ((audited w).take n.val).flatMap fun y => (owned w.described.val).getD y [] ⦄ := by
  have := usize_big
  unfold Watch.told Watch.told_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = ((audited w).take k).flatMap (fun y => (owned w.described.val).getD y []) ∧
    v.val.length ≤ 30752 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi en ⟨hv, l⟩
    simp only [Watch.told_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec _ i (show i.val < w.audited.val.length by omega)]
    rw [take_step _ (show i.val < (audited w).length by simp [audited]; omega), List.flatMap_append, List.flatMap_singleton, ← hv,
      show (audited w)[i.val]'(by simp [audited]; omega) = w.audited.val[i.val].val by simp [audited, nats]]
    split
    · rename_i c
      have c : w.audited.val[i.val].val < w.described.val.length := by scalar_tac
      have := D _ (List.getElem_mem c)
      rw [at_vec _ _ c, bind_tc_ok]
      exact spec_bind (extend_spec v _ (by simp; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by simp [hu, owned, c], by simp [hu]; omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.getD_eq_default _ _ (by simp [owned]; scalar_tac)]; simp, by omega⟩
  · rintro it it' v en ⟨hv, -⟩
    simp only [Watch.told_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem totals_fit {m b s} (h : totalsOf m b = some s) : s.Fits m := by
  unfold totalsOf at h; split at h
  · rename_i c; cases h; exact c.choose_spec.1
  · cases h

variable [X : Ext] [L : Laws]
/-- The sums on audited attempt number i, in a message of the right length. -/
theorem sums_at (W : Words64) {g w} (K : Kept' g w) (m : Slice U8) (each i : Usize) (he : each.val = totalsSize g.profile)
    (hm : m.val.length = totalsSize g.profile * (audited w).length) (hi : i.val < (audited w).length) {γ} {k : Res audit.Sums → Result γ} {Q}
    (h : ∀ r, Matches IsTotals r (orElse .Malformed (totalsAt g w (bytes m.val) i.val)) → k r ⦃ Q ⦄) : (do
      let i1 ← each * i
      let i2 ← i + 1#usize
      let i3 ← each * i2
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) m { start := i1, «end» := i3 }
      let r ← audit.Sums.take g.profile s
      k r) ⦃ Q ⦄ := by
  have := m.property; have := K.audited.2.1; have := usize_big
  have : each.val * (i.val + 1) ≤ each.val * (audited w).length := Nat.mul_le_mul_left _ hi
  have : each.val * (i.val + 1) = each.val * i.val + each.val := Nat.mul_succ ..
  rw [← he] at hm
  refine spec_bind (Usize.mul_spec (by omega)) fun a ha => spec_bind (Usize.add_spec (by simp; omega)) fun b hb => ?_
  have hb : b.val = i.val + 1 := hb
  refine spec_bind (Usize.mul_spec (by rw [hb]; omega)) fun c hc => ?_
  rw [hb] at hc
  step as ⟨s, hs, _⟩
  refine spec_bind ((L.answers W _ K.row.robust).2.1 s) fun r hr => h r ?_
  rwa [totalsAt, if_pos (by rw [← he]; simpa using hm), ← he, ← bytes_drop, ← bytes_take, ← ha, show each.val = c.val - a.val by omega, ← List.slice, ← hs]
theorem all_sums_spec (W : Words64) {g w} (K : Kept' g w) (m : Slice U8) (n : Usize) (hn : n.val = (audited w).length)
    (hm : m.val.length = totalsSize g.profile * (audited w).length) :
    watch.all_sums g.profile m n ⦃ v => List.Forall₂ IsTotals v.val ((List.range (audited w).length).filterMap (totalsAt g w (bytes m.val))) ⦄ := by
  have := K.audited.2.1
  unfold watch.all_sums watch.all_sums_loop
  refine spec_bind (L.answers W _ K.row.robust).1 fun each he => index_loop _ (fun k (v : alloc.vec.Vec audit.Sums) =>
    List.Forall₂ IsTotals v.val ((List.range k).filterMap (totalsAt g w (bytes m.val)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi en hv
    have l : v.val.length ≤ i.val := hv.length_eq.trans_le ((List.length_filterMap_le ..).trans (by simp))
    simp only [watch.all_sums_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine sums_at W K m each i he hm (hn ▸ hi) fun r hr => ?_
    rw [List.range_succ, List.filterMap_append]
    cases e : totalsAt g w (bytes m.val) i.val <;> rw [e] at hr
    · rw [matches_err' hr]; exact (spec_ok _).2 ⟨_, rfl, by simpa [e] using hv⟩
    · obtain ⟨x, rfl, hx⟩ := matches_ok' hr
      simp only [push_eq v x (by omega), bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [toVec_val (by simp; omega)]; simpa [e] using forall₂_snoc hv hx⟩
  · rintro it it' v en hv
    simp only [watch.all_sums_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hv⟩

theorem on_message_spec {aes} (E : Sound aes) {g w} (G : FirmGroup g) (K : Kept' g w) (j : Usize) (late texts m : Slice U8)
    (hm : late.val ≠ [] → m.val.length = totalsSize g.profile * (audited w).length) :
    Runs IsCase (Watch.on_message w (g, j) (late, texts) m) (if bytes late.val = [] then keysShadow g w.terms j.val w.source (audited w) (elementsIn (bytes m.val))
      else sumsShadow g w.terms j.val w.source (bytes w.last.val) (bytes late.val) (audited w) (bytes texts.val)
        ((List.range (audited w).length).filterMap (totalsAt g w (bytes m.val)))) := by
  have early := (L.early aes E g w.terms j w.source w.last texts G K.row.valid K.row.serves K.source).1 w.audited.deref (by simpa using K.eight) (by simpa using K.below)
  unfold Watch.on_message
  simp only [uncurry_apply_pair, slice_empty, bind_tc_ok, decide_eq_true_eq, runs_iff]
  by_cases c : late.val = []
  · rw [if_pos c, if_pos (by simp [c])]
    exact .step (((L.sets E.words).2 0#usize (by simp)).2.1 m).2 fun v hv => by simpa only [deref_val, hv, audited, runs_iff] using early.2 v.deref
  · rw [if_neg c, if_neg (by simpa [bytes] using c)]
    refine .step (all_sums_spec E.words K m _ (by simp [audited]) (hm c)) fun v hv => ?_
    simpa only [deref_val, audited, runs_iff] using early.1 late v.deref _ (by rwa [deref_val]) fun x hx => by
      obtain ⟨i, -, e⟩ := List.mem_filterMap.1 hx
      unfold totalsAt at e; dsimp only at e; split at e
      exacts [totals_fit e, by cases e]

/-- **After sums or points that do not fit.** -/
theorem misfit_spec {aes} (E : Sound aes) {g w} (G : FirmGroup g) (K : Kept' g w) (D : ∀ d ∈ w.described.val, d.val.length = 30752) (late : Slice U8)
    (messages : Slice (alloc.vec.Vec U8)) (hm : messages.val.length = (all w).length)
    (hl : late.val ≠ [] → ∀ m ∈ messages.val, m.val.length = totalsSize g.profile * (audited w).length) :
    Leads (Watch.misfit w g late messages) (Went g) (inside (misfit g w (bytes late.val) (owned messages.val))) w := by
  have := K.eight
  have nil : bytes late.val = [] ↔ late.val = [] := by simp [bytes]
  refine .tail (.inside fun x e => .pure ?_)
  obtain ⟨_, -, ⟨⟩⟩ | ⟨z, u, e⟩ := bind_ok e
  cases ok_inj e
  obtain ⟨r, u', rfl⟩ := inquiry_run u
  clear u e
  unfold Watch.misfit Watch.misfit_loop
  simp only [preparers_eq, slice_empty, bind_tc_ok, decide_eq_true_eq, lift_eq, one_vec, new_eq, ← apply_ite ok]
  refine spec_bind (told_spec w D _ (by split <;> simp) (by split <;> simp; omega)) fun texts ht => spec_bind (all_spec K) fun v hv => ?_
  have ht : bytes texts.val = if bytes late.val = [] then [] else (audited w).flatMap fun y => (owned w.described.val).getD y [] := by
    rw [ht]; simp only [nil]; split <;> simp [audited, List.take_of_length_le]
  rw [← ht] at u' ⊢
  have := hv.len
  let base : Inquiry := ⟨w.source.birth.preparers, vec [if late.val = [] then case.KEYS else case.AUDIT], vec [], vec [], vec [], none⟩
  refine spec_bind (Tracks.fold (Q := fun y r => ∃ k, Adding base k y.2 y.1 r) _ _ _ (fun k y r => Adding base k y.2 y.1 r) _ _ _ (by simp [owned]; omega)
    (adding_zero ..) ?_ ?_ ?_ r u') ?_
  · rintro i it it' ⟨o, good⟩ l hi en a
    obtain rfl : good = true := a.1
    have hi : i.val < v.val.length := by simp [owned] at hi; omega
    simp only [Watch.misfit_loop.body, en, bind_tc_ok, uncurry_apply_pair, if_true, at_vec v i hi, at_slice messages i (by omega)]
    rw [List.getElem_map, List.getElem_zip, ← (hv.at' _ hi).1, show (owned messages.val)[i.val]'(by simp [owned]; omega) = bytes messages.val[i.val].val by simp [owned]]
    have on := on_message_spec E G K v.val[i.val] late texts.deref messages.val[i.val].deref fun c => by simpa using hl c _ (List.getElem_mem _)
    exact add_rule (by simpa only [deref_val] using on) a (by omega) fun _ _ _ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro i it it' ⟨o, _⟩ e - en rfl
    simp only [Watch.misfit_loop.body, en, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨o, good⟩ r en a
    simp only [Watch.misfit_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, a⟩
  rintro ⟨o, good⟩ ⟨_, a⟩
  rcases r with e | l
  · obtain rfl : good = false := a
    exact (spec_ok _).2 ⟨ends_none.symm, rfl, by simp [ends, Except.toOption]⟩
  · obtain ⟨rfl, rfl, -⟩ := a
    refine (spec_ok _).2 ⟨?_, rfl, trivial⟩
    have kind : vec [if late.val = [] then case.KEYS else case.AUDIT] = bytesOf [if late.val = [] then 4 else 3] := by
      split; exacts [one_byte case.KEYS 4 (by simp [case.KEYS]; rfl), one_byte case.AUDIT 3 (by simp [case.AUDIT]; rfl)]
    simp only [Except.toOption, Option.map_some, Option.elim, toVec_nil, crew, set_self, bytesOf_bytes, nil, base, kind, if_true]

theorem on_claims_spec (W : Words64) {g w} (K : Kept' g w) (s row) (claims : Slice seed_engine.store.Data) (hc : (all w).length ≤ claims.val.length) {G views}
    (e : seed_engine.firm.dispute.Search.view s = ok (G, views)) {last} (el : (beforeCommit G views.val).run = ok (.ok last)) {x}
    (ex : (rowIn w.source G (askBytes row)).run = ok x) {z} (ez : ∀ r, x = .ok r → (inquiryOf (crew w.source) (le 1 6 ++ askBytes row) []
      (((all w).zip claims.val).map fun x => basicShadow w.terms x.1 w.source G (digestOf last) r x.2)).run = ok (.ok z)) (en : ∀ e, x = .error e → z = none) :
    Watch.on_claims w s row claims ⦃ o => o = z ⦄ := by
  obtain ⟨ask, rows⟩ := L.dead W
  obtain ⟨rowAt, lastAt, basic⟩ := rows w.source G
  have := usize_big
  unfold Watch.on_claims Watch.on_claims_loop
  simp only [e, preparers_eq, bind_tc_ok, uncurry_apply_pair, lift_eq, one_vec, new_eq]
  refine spec_bind (ask row) fun a ha => ?_
  have la : a.val.length = 9 := by rw [← bytes_length, ha]; cases row <;> simp [askBytes]
  refine spec_bind (extend_spec _ _ (by simp [toVec_val, la]; omega)) fun b hb => spec_bind (all_spec K) fun v hv => spec_bind (lastAt views last el) fun d hd => ?_
  have hb : bytes b.val = le 1 6 ++ askBytes row := by rw [hb, toVec_val (by simp), ← ha]; simp [case.BASIC, bytes]; rfl
  refine spec_bind (rowAt b.deref 1#usize x (by rw [← bytes_length, deref_val, hb]; simp) (by rw [deref_val, hb]; simpa [le] using ex)) ?_
  rintro ⟨r, _⟩ ⟨m, -⟩
  rcases x with err | row'
  · rw [show r = _ from matches_err' m, en err rfl]; exact (spec_ok _).2 rfl
  obtain ⟨_, rfl, rfl⟩ := matches_ok' m
  obtain ⟨r, u, rfl⟩ := inquiry_run (ez _ rfl)
  clear ez en
  rw [digestOf_of hd] at u
  have := hv.len
  let base : Inquiry := ⟨w.source.birth.preparers, b, vec [], vec [], vec [], none⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (Tracks.fold (Q := fun y r => ∃ k, Adding base k y.1 y.2 r) _ _ _ (fun k y r => Adding base k y.1 y.2 r) _ _ _ (by simp; omega)
    (adding_zero ..) ?_ ?_ ?_ r u) ?_
  · rintro i it it' ⟨good, o⟩ l hi en a
    obtain rfl : good = true := a.1
    have hi : i.val < v.val.length := by simp at hi; omega
    simp only [Watch.on_claims_loop.body, en, bind_tc_ok, uncurry_apply_pair, if_true, at_vec v i hi, at_slice claims i (by omega)]
    rw [List.getElem_map, List.getElem_zip, ← (hv.at' _ hi).1]
    exact add_rule (basic _ _ d _ _ (counts_of W K.row.robust K.source).body) a (by omega) fun _ _ _ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro i it it' ⟨_, o⟩ e - en rfl
    simp only [Watch.on_claims_loop.body, en, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨good, o⟩ r en a
    simp only [Watch.on_claims_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, a⟩
  rintro ⟨good, o⟩ ⟨_, a⟩
  rcases r with e | l
  · obtain rfl : good = false := a
    exact (spec_ok _).2 rfl
  · obtain ⟨rfl, rfl, -⟩ := a
    exact (spec_ok _).2 (by simp only [Except.toOption, Option.map_some, crew, set_self, bytesOf_of hb]; rfl)

theorem search_spec (W : Words64) {g w} (K : Kept' g w) (s aid next active before) :
    Leads (Watch.search w (s, aid) next active before) (Went g) (searching s aid next active before) w := by
  unfold searching Watch.search
  refine .get ?_
  cases next with
  | Ask U x | Key x =>
    simp only [uncurry_apply_pair, lift_eq, bind_tc_ok, one_vec, kinds]
    exact .becomes (.pure ((spec_ok _).2 ⟨rfl, rfl, rfl, K.base, K.audited, trivial⟩))
  | End f => exact .pure (by simp only [uncurry_apply_pair, ended_eq, bind_tc_ok]; exact (spec_ok _).2 (went_end rfl (endOf_end f)))
  | Accounts row claims =>
    refine .ask fun ⟨G, views⟩ e => .inside fun last el => .demand fun hc => .ending fun x ex => ?_
    have on {z} := on_claims_spec W K s row claims.deref (by simpa using hc) e el ex (z := z)
    rcases x with err | r
    · exact .pure (spec_bind (on (by rintro _ ⟨⟩) fun _ _ => rfl) (by rintro _ rfl; exact (spec_ok _).2 ⟨ends_none.symm, rfl, trivial⟩))
    refine .map (.inside fun z ez => .pure (spec_bind (on (by rintro _ ⟨⟩; simpa only [deref_val] using ez) (by rintro _ ⟨⟩)) ?_))
    intro o eo
    rw [eo]
    cases z
    exacts [(spec_ok _).2 ⟨ends_none.symm, rfl, trivial⟩, (spec_ok _).2 ⟨rfl, rfl, trivial⟩]

theorem in_search_spec (W : Words64) {g w} (K : Kept' g w) (R s aid asked active) (got : Slice (Option (alloc.vec.Vec U8))) :
    Leads (Watch.in_search w R (s, aid, asked) active got) (Went g) (do
      inside (demand (∀ j ∈ rising asked.val, j < got.val.length))
      let x ← inside (ask (seed_engine.firm.dispute.Search.take dead.Aid.Insts.Seed_engineFirmDisputeOuter s R aid asked
        (sliceOf (vec ((rising asked.val).map (got.val[·]!))))))
      searching x.2 aid x.1 active (vec [])) w := by
  unfold Watch.in_search Watch.in_search_loop
  refine .demand fun h => .ask fun ⟨next, s'⟩ e => .step (members_spec asked) fun v hv => ?_
  have l : v.val.length = (rising asked.val).length := by simpa using congrArg List.length hv
  have := rising_le asked.val
  refine .step (push_loop _ (fun i x => x = got.val[(rising asked.val)[i]!]!) _ _ rfl (by simp; omega) (fun i it it' u hi en => ?_) fun it it' u en => by
    simp only [Watch.in_search_loop.body, en, bind_tc_ok, uncurry_apply_pair]) fun a ha => ?_
  · have hi : i.val < v.val.length := by simpa using hi
    have ei : v.val[i.val].val = (rising asked.val)[i.val]! := map_at! hv _ hi
    have lt : v.val[i.val].val < got.val.length := h _ (hv ▸ mem_nats (List.getElem_mem _))
    refine ⟨ok got.val[v.val[i.val].val], ?_, (spec_ok _).2 (by rw [← ei, getElem!_pos])⟩
    simp only [Watch.in_search_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec v i hi, at_slice got _ lt]
    cases got.val[v.val[i.val].val] <;> simp [core.option.Option.Insts.CoreCloneClone.clone, vec_clone]
  · rw [sliceOf_list (s := a.deref) (by
      rw [deref_val, ← List.map_id a.val, map_of (g := id) ha]
      exact List.ext_getElem (by simp [l]) fun i h1 h2 => by simp [show i < (rising asked.val).length by simpa using h2])] at e
    simp only [e, bind_tc_ok, uncurry_apply_pair, ← toVec_nil]
    exact search_spec W K _ _ _ _ _

end Refine.FrazilRobust.Proof.Watcher
