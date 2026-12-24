import Refine.FrazilRobust.Proof.Watch.Done
import Refine.FrazilRobust.Proof.Watch.Search
import Refine.SeedEngine.Proof.K.Basic
/-! # The sums of (A2) -/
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
open frazil_robust.commit (At)

theorem idxOf_filter {l : List ℕ} (h : l.Nodup) {k} (hk : k < l.length) {p : ℕ → Bool} (hp : p l[k]) : (l.filter p).idxOf l[k] = (l.take k).countP p := by
  have no : l[k] ∉ (l.take k).filter p := fun c => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (List.mem_of_mem_filter c)
    rw [List.getElem_take] at e
    have := (h.getElem_inj_iff).1 e
    simp at hi; omega
  conv_lhs => enter [2]; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk, List.filter_append, List.filter_cons_of_pos hp]
  rw [List.idxOf_append_of_notMem no, List.idxOf_cons_self, List.countP_eq_length_filter]; rfl
theorem chosen_bit {α : Type} (l : List (ℕ × α)) (p : ℕ × α → Bool) (j) : (setOf ((l.filter p).map (·.1))).testBit j ↔ ∃ x ∈ l, p x = true ∧ x.1 = j := by
  simp [testBit_setOf, and_assoc]
/-- The sums in the message x on audited attempt number i have their form and meet the opening of a member. -/
def Good (g : Group) (w : Watch) (a : (ℕ × Blend) × ℕ) (x : ℕ × Bytes) : Prop := ∃ s ∈ totalsAt g w x.2 a.2, let u := site g w a.1.1
  u.members.testBit x.1 → Meets g.profile u a.1.2 x.1 (openings w a.2)[rankIn u.members x.1]! s
/-- The openings on audited attempt y, which has number i. -/
structure Opens (g : Group) (w : Watch) (y i : ℕ) : Prop where
  lt : i < w.opened.val.length ∧ i < (audited w).length
  fits : List.Forall₂ (fun j (o : Shown) => o.Fits g.profile (site g w y) j) (rising (site g w y).members) (openings w i)
theorem Opens.eq {g w y i} (h : Opens g w y i) : openings w i = (w.opened.val[i]'h.lt.1).val.map shownIn := by rw [openings, getElem!_pos]

variable [X : Ext] [L : Laws]
theorem sums_in_spec (W : Words64) {g w} (K : Kept' g w) (m : Slice U8) (i n : Usize) (hn : n.val = (audited w).length) (hi : i.val < (audited w).length) :
    watch.sums_in g.profile m i n ⦃ o => Option.Rel IsTotals o (totalsAt g w (bytes m.val) i.val) ⦄ := by
  have := K.audited.2.1; have := K.row.m; have := usize_big
  unfold watch.sums_in
  refine spec_bind (L.answers W _ K.row.robust).1 fun each he => ?_
  have : each.val * n.val ≤ 2 ^ 12 * 8 := Nat.mul_le_mul (by rw [he, totalsSize]; omega) (by omega)
  refine spec_bind (Usize.mul_spec (by omega)) fun c hc => ?_
  rw [he, hn] at hc
  split
  · rw [totalsAt, if_neg (by simp; scalar_tac)]; exact (spec_ok _).2 .none
  refine sums_at W K m each i he (by scalar_tac) hi fun r hr => ?_
  cases e : totalsAt g w (bytes m.val) i.val <;> rw [e] at hr
  · rw [matches_err' hr]; exact (spec_ok _).2 .none
  · obtain ⟨x, rfl, hx⟩ := matches_ok' hr; exact (spec_ok _).2 (.some hx)
omit X L in
theorem at_fits {g w m i s} (h : totalsAt g w m i = some s) : s.Fits (deg g.profile) := by
  unfold totalsAt at h; dsimp only at h; split at h
  exacts [totals_fit h, by cases h]

theorem meets_spec (W : Words64) {g w} (K : Kept' g w) {a u y z} (ea : siteIn a = site g w y) (F : (siteIn a).Fits g.profile) (B : IsBlend g.profile u z) (i rank j : Usize)
    (O : Opens g w y i.val) (hj : j.val < g.profile.n.val) (hr : (site g w y).members.testBit j.val → rank.val = rankIn (site g w y).members j.val) (m : Slice U8)
    (sums : alloc.vec.Vec audit.Sums) (ls : sums.val.length < 2 ^ 31) {l} (hs : List.Forall₂ IsTotals sums.val l) :
    Watch.meets w (g.profile, a, u) (i, rank, j) m sums ⦃ good sums' => (good = true ↔ Good g w ((y, z), i.val) (j.val, bytes m.val)) ∧
      List.Forall₂ IsTotals sums'.val (l ++ (totalsAt g w (bytes m.val) i.val).toList) ⦄ := by
  have := K.row.n
  unfold Watch.meets Good
  simp only [uncurry_apply_pair]
  refine spec_bind (sums_in_spec W K m i _ (by simp [audited]) O.lt.2) fun o ho => ?_
  generalize e : totalsAt g w (bytes m.val) i.val = s at ho
  cases ho with
  | none => exact (spec_ok _).2 ⟨by simp, by simpa using hs⟩
  | @some x s hx =>
    simp only [sends_eq W K.row.robust F (show j.val < 32 by omega), bind_tc_ok, ea, push_eq sums x ls]
    refine spec_bind (Pₘ := fun c : Bool => c = true ↔ ((site g w y).members.testBit j.val → Meets g.profile (site g w y) z j.val
      (openings w i.val)[rankIn (site g w y).members j.val]! s)) ?_ fun c hc => (spec_ok _).2 ⟨by simpa using hc, by
        rw [toVec_val (by simp; omega)]; exact forall₂_snoc hs hx⟩
    split
    swap; · simp [*]
    rename_i c
    have mem : j.val ∈ rising (site g w y).members := mem_rising.2 ⟨by omega, c⟩
    have lt : rank.val < (openings w i.val).length := by rw [hr c, ← O.fits.length_eq]; exact rankIn_lt mem
    have lt' : rank.val < (w.opened.val[i.val]'O.lt.1).val.length := by simpa [O.eq] using lt
    have at' : (openings w i.val)[rank.val] = shownIn (w.opened.val[i.val]'O.lt.1).val[rank.val] := by simp [O.eq]
    have fit := O.fits.get (i := rank.val) (by rw [O.fits.length_eq]; exact lt) lt
    simp only [List.get_eq_getElem, at', show (rising (site g w y).members)[rank.val]'(by rw [O.fits.length_eq]; exact lt) = j.val by
      simp only [hr c]; exact get_rankIn mem] at fit
    rw [at_vec _ i O.lt.1, bind_tc_ok, at_vec _ rank lt', bind_tc_ok, ← hr c, getElem!_pos (openings w i.val) _ lt, at', ← ea]
    exact spec_mono (((L.tests W _ K.row.robust).2.2 a F).1 u z j _ x s B hj (ea ▸ fit) hx (at_fits e) (ea ▸ c)) fun _ h => by simpa [ea ▸ c] using h

theorem meet_spec (W : Words64) {g w} (K : Kept' g w) {a u y z} (ea : siteIn a = site g w y) (F : (siteIn a).Fits g.profile) (hy : y < 128) (B : IsBlend g.profile u z)
    (i : Usize) (O : Opens g w y i.val) (m : Slice (alloc.vec.Vec U8)) (hm : m.val.length = (all w).length) :
    Watch.meet w (g.profile, a, u) i m ⦃ sums bad => List.Forall₂ IsTotals sums.val ((owned m.val).filterMap (totalsAt g w · i.val)) ∧
      ∀ j, bad.val.testBit j ↔ ∃ x ∈ (all w).zip (owned m.val), ¬ Good g w ((y, z), i.val) x ∧ x.1 = j ⦄ := by
  have sub : rising (site g w y).members = (all w).filter (site g w y).members.testBit := by
    have := (((((L.sources W).2.2.2 g K.row.robust).2.2 _ K.source).2.2.2.2 (word y) (by rw [word_val] <;> omega)).2.1 1#usize (by simp)).2.2
    rw [word_val (by omega)] at this
    exact sorted_ext (rising_sorted _) ((rising_sorted _).filter _) fun j => by simpa [mem_rising, all, site, siteOf] using fun _ => sub_iff.1 this j
  have := usize_big
  unfold Watch.meet Watch.meet_loop
  simp only [uncurry_apply_pair, preparers_eq, bind_tc_ok]
  refine spec_bind (all_spec K) fun v hv => ?_
  have := hv.len
  refine index_loop _ (fun k (x : alloc.vec.Vec audit.Sums × Usize × U32) => List.Forall₂ IsTotals x.1.val (((owned m.val).take k).filterMap (totalsAt g w · i.val)) ∧
    x.2.1.val = ((all w).take k).countP (site g w y).members.testBit ∧
    ∀ j, x.2.2.val.testBit j ↔ ∃ x ∈ ((all w).zip (owned m.val)).take k, ¬ Good g w ((y, z), i.val) x ∧ x.1 = j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨sums, rank, bad⟩ hk en ⟨hs, hr, hb⟩
    have hk : k.val < v.val.length := by simpa using hk
    obtain ⟨e, lt, lt'⟩ := hv.at' _ hk
    dsimp only at hs hr hb
    have ls : sums.val.length ≤ k.val := hs.length_eq.trans_le ((List.length_filterMap_le ..).trans (List.length_take_le ..))
    have lr : rank.val ≤ k.val := hr.trans_le (List.countP_le_length.trans (List.length_take_le ..))
    simp only [Watch.meet_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec v k hk, at_slice m k (by omega), lift_eq, sends_eq W K.row.robust F lt', ea]
    refine spec_bind (meets_spec W K ea F B i rank _ O lt (fun c => ?_) _ sums (by omega) hs) ?_
    · rw [hr, rankIn, sub, e]; exact (idxOf_filter (rising_nodup _) _ (e ▸ c)).symm
    rintro ⟨good, sums'⟩ ⟨hg, hs'⟩
    refine spec_bind (flag_spec _ _ lt') fun f hf => spec_bind (Usize.add_spec (by have := Bool.toNat_le ((site g w y).members.testBit v.val[k.val].val); rw [bool_val]; omega))
      fun r hr' => (spec_ok _).2 ⟨_, rfl, ?_, ?_, fun j => ?_⟩
    · rw [take_step _ (show k.val < (owned m.val).length by simp [owned]; omega), List.filterMap_append]
      rw [show (owned m.val)[k.val]'(by simp [owned]; omega) = bytes m.val[k.val].deref.val by simp [owned], List.filterMap_cons]
      cases e : totalsAt g w (bytes m.val[k.val].deref.val) i.val <;> simpa only [e, Option.toList, List.filterMap_nil] using hs'
    · rw [take_step _ (show k.val < (all w).length by omega), List.countP_append, ← hr, ← e, hr', bool_val]
      cases c : (site g w y).members.testBit v.val[k.val].val <;> simp [c]
    · rw [take_step _ (show k.val < ((all w).zip (owned m.val)).length by simp [owned]; omega), UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hb, hf,
        List.getElem_zip, ← e, show (owned m.val)[k.val]'(by simp [owned]; omega) = bytes m.val[k.val].deref.val by simp [owned]]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← hg]
      cases good <;> simp [Nat.testBit_two_pow]
  · rintro it it' ⟨sums, rank, bad⟩ en ⟨hs, -, hb⟩
    rw [List.take_of_length_le (by simp [owned]; omega)] at hs hb
    simp only [Watch.meet_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs, hb⟩

theorem fit_spec (W : Words64) {g w} (K : Kept' g w) {u y z} (F : (site g w y).Fits g.profile) (B : IsBlend g.profile u z) (i : Usize) (O : Opens g w y i.val)
    (sums : Slice audit.Sums) {l} (hs : List.Forall₂ IsTotals sums.val l) (ll : l.length = (all w).length) (fit : ∀ s ∈ l, s.Fits (deg g.profile)) :
    Watch.fit w u i sums ⦃ fits claims => let s := fittedSum w.terms (crew w.source) l
      (fits = true ↔ s ≠ none) ∧ (claims = true ↔ s = none ∨ ∃ k ∈ claimedKeys (openings w i.val), s = some (z.onKeys k)) ⦄ := by
  have := K.row.n
  obtain ⟨fitted, claimed, -⟩ := L.tests W _ K.row.robust
  have len : (openings w i.val).length = g.profile.t.val := by rw [← O.fits.length_eq, ← K.row.panel]; exact F.panels.2.1
  have len' : (w.opened.val[i.val]'O.lt.1).val.length = g.profile.t.val := by simpa [O.eq] using len
  unfold Watch.fit
  simp only [preparers_eq, bind_tc_ok, at_vec _ i O.lt.1]
  refine spec_bind (fitted w.terms _ sums l K.row.valid K.row.serves K.source.crew.1 (fun c => ?_) hs ll fit) fun o ho => ?_
  · have := K.source.crew.2; rw [crew, c, card_zero] at this; omega
  rw [crew, ← ho]
  rcases o with _ | sum
  · exact (spec_ok _).2 (by simp)
  refine spec_bind (claimed _ (by simp; omega) (by simp; omega) fun x hx => ?_) fun o ho => ?_
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (show shownIn x ∈ openings w i.val from O.eq ▸ List.mem_map_of_mem (by simpa using hx))
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hn
    have := (O.fits.get (i := n) (O.fits.length_eq ▸ lt) lt).keys.2
    rw [List.get_eq_getElem, e] at this
    simpa [shownIn, elsK, len'] using this
  rw [deref_val, ← O.eq] at ho
  rw [← ho]
  rcases o with _ | keys
  · exact (spec_ok _).2 (by simp)
  refine spec_bind ((L.blends W _ K.row.robust).2 u z B keys.deref ?_).1 fun k hk => spec_bind (SeedEngine.Proof.eqK_spec k sum) fun b hb =>
    (spec_ok _).2 (by simp [hb, hk, eq_comm])
  unfold claimedKeys at ho
  dsimp only at ho
  split at ho
  swap; · cases ho
  have := congrArg List.length (Option.some.inj ho)
  have pairs := pairsOf_length (List.range g.profile.t.val)
  rw [List.length_range] at pairs
  rw [B.2.2.2.2.2, ← pairs_count _ _ pairs]
  simpa [elsK, len] using this

theorem test_spec (W : Words64) {g w} (K : Kept' g w) (S : Summed g w) (i : Usize) (hi : i.val < (audited w).length) (late : Slice U8) {z}
    (hz : blend g.profile (bytes w.last.val) (audited w)[i.val] (bytes late.val) = some z) (m : Slice (alloc.vec.Vec U8)) (hm : m.val.length = (all w).length) (bad : U32) :
    Watch.test w g.profile (i, late) m bad ⦃ bad' fits claims => let s := fittedSum w.terms (crew w.source) ((owned m.val).filterMap (totalsAt g w · i.val))
      (∀ j, bad'.val.testBit j ↔ bad.val.testBit j ∨ ∃ x ∈ (all w).zip (owned m.val), ¬ Good g w (((audited w)[i.val], z), i.val) x ∧ x.1 = j) ∧
      (bad'.val = 0 → (fits = true ↔ s ≠ none) ∧ (claims = true ↔ s = none ∨ ∃ k ∈ claimedKeys (openings w i.val), s = some (z.onKeys k))) ⦄ := by
  have hi' : i.val < w.audited.val.length := by simpa [audited] using hi
  have ey : (audited w)[i.val] = w.audited.val[i.val].val := by simp [audited, nats]
  have lt : w.audited.val[i.val].val < 128 := (K.below _ (List.getElem_mem _)).trans_le K.count
  have O : Opens g w (audited w)[i.val] i.val := ⟨⟨S.2.2.2.2.2.1 ▸ hi, hi⟩, S.2.2.2.2.2.2 (_, i.val) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))⟩
  rw [ey] at hz O ⊢
  unfold Watch.test
  simp only [uncurry_apply_pair, at_vec _ i hi', bind_tc_ok, lift_eq]
  refine spec_bind (site_spec W K.row.robust K.source _ lt) fun a ⟨ea, F⟩ => spec_bind ((L.blends W _ K.row.robust).1 _ _ late z hz) fun u B => ?_
  refine spec_bind (meet_spec W K ea F lt B i O m hm) ?_
  rintro ⟨sums, more⟩ ⟨hs, hb⟩
  have bits (j) : (bad ||| more).val.testBit j ↔ bad.val.testBit j ∨ more.val.testBit j := by simp [Nat.testBit_or]
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 ⟨fun j => by rw [bits, hb], fun c => absurd c ((nonzero rfl).1 ‹_›)⟩
  have zero : (bad ||| more).val = 0 := not_not.1 (mt (nonzero rfl).2 ‹_›)
  refine spec_bind (fit_spec W K (site_fits W K.row.robust K.source lt) B i O sums.deref (by rwa [deref_val]) ?_ fun s hs => by
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 hs; exact at_fits e) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨fun j => by rw [← hb, ← bits, zero]; rfl, fun _ => h⟩
  rw [← hm, ← show (owned m.val).length = m.val.length by simp [owned]]
  refine List.length_filterMap_eq_countP.trans (List.countP_eq_length.2 fun x hx => ?_)
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have hn' : n < ((all w).zip (owned m.val)).length := by simp [owned] at hn ⊢; omega
  obtain ⟨s, e, -⟩ : Good g w _ ((all w).zip (owned m.val))[n] := by_contra fun c => by
    have := (bits _).2 (.inr ((hb _).2 ⟨_, List.getElem_mem hn', c, rfl⟩))
    simp [zero] at this
  rw [List.getElem_zip] at e
  simp [Option.mem_def.1 e]

theorem summed_spec {aes} (E : Sound aes) {g} (_ : FirmGroup g) {w} (K : Kept' g w) (lk : Locked w) (S : Summed g w) (M : Misfits g w) (v : Array U8 32#usize)
    (m : Slice (alloc.vec.Vec U8)) (hm : m.val.length = (all w).length) :
    Leads (Watch.summed w g v m) (Went g) (summed g (bytes v.val) (owned m.val)) w := by
  obtain ⟨rule, er⟩ := rule_keys
  unfold summed Watch.summed Watch.summed_loop
  refine .get (.rich fun blends e => ?_)
  obtain ⟨lb, hb⟩ := of_mapM e
  extract_lets n each bad sum
  have le : each.length = (audited w).length := by simp [each, lb]
  refine .step (over_loop each _ (fun k (x : U32 × Bool × Bool) => (∀ j, x.1.val.testBit j ↔ ∃ a ∈ k, ∃ y ∈ (all w).zip (owned m.val), ¬ Good g w a y ∧ y.1 = j) ∧
      (x.1.val = 0 → (x.2.1 = true ↔ ∀ a ∈ k, sum a.2 ≠ none) ∧ (x.2.2 = true ↔ ∀ a ∈ k, sum a.2 = none ∨ ∃ c ∈ claimedKeys (openings w a.2), sum a.2 = some (a.1.2.onKeys c))))
    (fun x => x.1 = g ∧ x.2.1.val = bad ∧ (bad = 0 → (x.2.2.1 = true ↔ ∀ a ∈ each, sum a.2 ≠ none) ∧
      (x.2.2.2 = true ↔ ∀ a ∈ each, sum a.2 = none ∨ ∃ c ∈ claimedKeys (openings w a.2), sum a.2 = some (a.1.2.onKeys c)))) _ _ (by simp [le, audited, n]) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨b, fits, claims⟩ hi en ⟨h1, h2⟩
    have ei : each[i.val] = (((audited w)[i.val]'(le ▸ hi), blends[i.val]'(lb ▸ le ▸ hi)), i.val) := by simp [each]
    simp only [Watch.summed_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift_eq]
    refine spec_bind (test_spec E.words K S i (le ▸ hi) v.to_slice (z := blends[i.val]'(lb ▸ le ▸ hi)) (by rw [to_slice_val, hb _ (le ▸ hi), List.getElem?_eq_getElem]) m hm b) ?_
    rintro ⟨b', f, c⟩ ⟨k1, k2⟩
    refine (spec_ok _).2 ⟨_, rfl, fun j => by simp only [k1, h1, ei, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left], fun z => ?_⟩
    have z' : b.val = 0 := Nat.eq_of_testBit_eq fun j => by simpa [show b'.val = 0 from z] using fun c => (k1 j).2 (.inl c)
    simp only [Bool.and_eq_true, (h2 z').1, (h2 z').2, (k2 z).1, (k2 z).2, ei, List.forall_mem_append, List.forall_mem_singleton, sum, and_self]
  · rintro it it' ⟨b, fits, claims⟩ en ⟨h1, h2⟩
    have eb : b.val = bad := bits_ext fun j => by
      simp only [h1, bad, chosen_bit, decide_eq_true_eq, Good, not_forall]
      exact ⟨fun ⟨a, ha, y, hy, c, e⟩ => ⟨y, hy, ⟨a, ha, c⟩, e⟩, fun ⟨y, hy, ⟨a, ha, c⟩, e⟩ => ⟨a, ha, y, hy, c, e⟩⟩
    simp only [Watch.summed_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, eb, eb ▸ h2⟩
  rintro ⟨_, b, fits, claims⟩ ⟨rfl, eb, h⟩
  simp only [uncurry_apply_pair, nonzero eb, er, rule_eq, bind_tc_ok, if_true, lift_eq, one_vec, send_eq, kinds]
  by_cases c : bad ≠ 0
  · rw [if_pos c, if_pos c]; exact .pure ((spec_ok _).2 ⟨(ends_of eb rfl).symm, rfl, trivial⟩)
  obtain ⟨h1, h2⟩ := h (not_not.1 c)
  rw [if_neg c, if_neg c]
  by_cases d : ∃ a ∈ each, sum a.2 = none
  · rw [if_pos d, if_neg (by simpa [h1] using d)]
    refine to_slice_val v ▸ M v.to_slice m hm ((if_neg (by simp [← List.length_eq_zero_iff])).mpr ⟨by simp, fun x hx i hi => ?_⟩)
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    have hn' : n < ((all w).zip (owned m.val)).length := by simp [owned]; omega
    by_contra k
    have : bad.testBit ((all w).zip (owned m.val))[n].1 := by
      refine (chosen_bit ..).2 ⟨_, List.getElem_mem hn', ?_, rfl⟩
      refine (@decide_eq_true_eq _ (_)).mpr fun all' => k ?_
      obtain ⟨s, e, -⟩ := all' _ (List.getElem_mem (show i < each.length from le ▸ hi))
      simp only [each, List.getElem_zipIdx, List.getElem_zip, owned, List.getElem_map, Nat.zero_add] at e
      simp [Option.mem_def.1 e]
    simp [not_not.1 c] at this
  have none : ∀ a ∈ each, sum a.2 ≠ none := fun a ha k => d ⟨a, ha, k⟩
  rw [if_neg d, if_pos (h1.2 none)]
  by_cases k : ∀ a ∈ each, ∃ c ∈ claimedKeys (openings w a.2), sum a.2 = some (a.1.2.onKeys c)
  · rw [if_pos k, if_pos (h2.2 fun a ha => .inr (k a ha))]
    exact .pure (done_spec E.words K lk S.1 ⟨S.2.1, S.2.2.1⟩ S.2.2.2.1)
  · rw [if_neg k, if_neg fun c => k fun a ha => (h2.1 c a ha).resolve_left (none a ha)]
    exact .becomes (.pure ((spec_ok _).2 ⟨by rw [strings_of (v := vec [alloc.vec.Vec.new U8]) (by simp [toVec_val, owned])]; rfl, rfl, rfl, K.base, K.audited, lk, S⟩))

end Refine.FrazilRobust.Proof.Watcher
