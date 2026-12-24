import Refine.FrazilRobust.Proof.Watch.Done
/-! # Single keys -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Watcher
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil_robust.watch (Watch Next Kept Members Reading)
open Refine.FrazilRobust.Proof.Ahead
open Refine.FrazilRobust.Proof.Bureau hiding mem_rising rising_lt has_spec deref_val
open Refine.FrazilRobust.Proof.Lists (vec_tail slice_part)
open Refine.Frazil.Batch (at_vec at_slice take_next)
open Watching

theorem foldl_or {α : Type} (f : α → ℕ) (l : List α) (b : ℕ) : l.foldl (fun a x => a ||| f x) b = b ||| l.foldl (fun a x => a ||| f x) 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih => simp [ih, Nat.or_assoc]
theorem ite_swap {α : Type} (c d : Prop) [Decidable c] [Decidable d] (x y z : α) :
    (if c then if d then x else y else if d then x else z) = if d then x else if c then y else z := by split_ifs <;> rfl
/-- The openings on an audited attempt are those of its T members. -/
theorem opened_at {g w} (K : Kept' g w) (S : Summed g w) {i} (hi : i < (audited w).length) (F : (site g w (audited w)[i]).Fits g.profile) :
    ∃ h : i < w.opened.val.length, openings w i = w.opened.val[i].val.map shownIn ∧ w.opened.val[i].val.length = g.profile.t.val ∧
      (∀ x ∈ w.opened.val[i].val, x.keys.val.length = g.profile.t.val) ∧ List.Forall₂ (fun j (o : Shown) => o.Fits g.profile (site g w (audited w)[i]) j)
        (rising (site g w (audited w)[i]).members) (openings w i) := by
  obtain ⟨-, -, -, -, -, lo, fit⟩ := S
  have fit := fit ((audited w)[i], i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
  have e : openings w i = (w.opened.val[i]'(by omega)).val.map shownIn := by rw [openings, getElem!_pos _ _ (by omega)]
  refine ⟨by omega, e, by simpa [e] using fit.length_eq.symm.trans (F.panels.2.1.trans K.row.panel), fun x hx => ?_, fit⟩
  simpa [shownIn, elsK] using each_of (fit.imp fun _ _ h => h.keys.2) (shownIn x) (e ▸ List.mem_map_of_mem hx)
/-- Part number i among n parts of c items. -/
theorem chunk_spec {α β : Type} (s : Slice α) (c i : Usize) {n} (h : s.val.length = c.val * n) (hi : i.val < n) (hn : n ≤ 8) {k : Slice α → Result β} {Q}
    (hk : ∀ u : Slice α, u.val = (s.val.drop (c.val * i.val)).take c.val → u.val.length = c.val → k u ⦃ Q ⦄) : (do
    let a ← c * i
    let b ← i + 1#usize
    let d ← c * b
    let u ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, d⟩
    k u) ⦃ Q ⦄ := by
  have := s.property; have := usize_big
  have : c.val * (i.val + 1) ≤ c.val * n := Nat.mul_le_mul_left _ hi
  have : c.val * (i.val + 1) = c.val * i.val + c.val := Nat.mul_succ ..
  refine spec_bind (Usize.mul_spec (by omega)) fun a ha => spec_bind (Usize.add_spec (by simp; omega)) fun b hb => ?_
  replace hb : b.val = i.val + 1 := hb
  refine spec_bind (Usize.mul_spec (by rw [hb]; omega)) fun d hd => ?_
  rw [hb] at hd
  refine spec_bind (slice_part s a d (by omega) (by omega)) fun u hu => ?_
  rw [show d.val - a.val = c.val by omega, ha] at hu
  exact hk u hu (by rw [hu, List.length_take, List.length_drop]; omega)

variable [X : Ext] [L : Laws]
theorem points_spec (W : Words64) {g w} (m : Slice (alloc.vec.Vec U8)) (hm : m.val.length = (all w).length) (v : Slice Usize) (V : Lists g w v.val)
    (n : Usize) (hn : n.val ≤ 2 ^ 11) : let message (j : ℕ) := (owned m.val)[rankIn (crew w.source) j]!
    watch.points m v n ⦃ d U => U.val = those (all w) (fun j => (message j).length = 32 * n.val) ∧
      SeedEngineFirm.ArePoints w.terms .K n.val U.val d.val fun j => .k (elementsIn (message j)) ⦄ := by
  intro message
  have := usize_big; have := V.len
  let R (a : seed_engine.store.Data) (j : ℕ) : Prop := Batch.IsVec (degreeOf w.terms) (degreeOf w.terms) .K n.val a (.k (elementsIn (message j))) ∧
    (Batch.Vec.k (elementsIn (message j))).There
  unfold watch.points watch.points_loop
  refine spec_mono (over_loop (all w) _ (fun k (z : alloc.vec.Vec seed_engine.store.Data × U32) => z.2.val = those k (fun j => (message j).length = 32 * n.val) ∧
    List.Forall₂ R z.1.val (k.filter fun j => (message j).length = 32 * n.val)) (fun z => z.2.val = those (all w) (fun j => (message j).length = 32 * n.val) ∧
    List.Forall₂ R z.1.val ((all w).filter fun j => (message j).length = 32 * n.val)) _ _ (by simp; omega) ⟨rfl, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨d, U⟩ hi e ⟨hU, hd⟩
    obtain ⟨ej, -, lt⟩ := V.at' i.val (by omega)
    have em : message (all w)[i.val] = bytes (m.val[i.val]'(by omega)).val := by
      exact (congrArg ((owned m.val)[·]!) (rankIn_get _ _ hi)).trans (map_at! rfl _ _).symm
    have ld : d.val.length ≤ 32 := hd.length_eq.le.trans ((List.length_filter_le ..).trans (by simp; omega))
    simp only [watch.points_loop.body, e, bind_tc_ok, uncurry_apply_pair, at_slice m i (by omega), at_slice v i (by omega), lift_eq]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun c hc => ?_
    rw [those_concat, List.filter_append, em, bytes_length]
    split <;> rename_i u
    · have u : (m.val[i.val]'(by omega)).val.length = 32 * n.val := by scalar_tac
      refine spec_bind (bit_spec _ lt) fun b hb => spec_bind ((((L.sets W).2 0#usize (by simp)).2.1 _).2) fun x hx => ?_
      rw [push_eq d _ (by omega), bind_tc_ok, if_pos u, List.filter_cons_of_pos (by simpa [em] using u)]
      rw [deref_val, ← em] at hx
      exact (spec_ok _).2 ⟨_, rfl, by rw [UScalar.val_or, hb, ej]; exact congrArg (· ||| _) hU, by
        rw [toVec_val (by simp; omega)]
        exact forall₂_snoc hd ⟨⟨rfl, by simpa [elsK, elementsIn, em, u] using congrArg List.length hx, hx⟩, nofun⟩⟩
    · have u : (m.val[i.val]'(by omega)).val.length ≠ 32 * n.val := by scalar_tac
      rw [if_neg u, List.filter_cons_of_neg (by simpa [em] using u)]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hU, by simpa using hd⟩
  · rintro it it' z e h
    simp only [watch.points_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨d, U⟩ ⟨hU, hd⟩
  exact ⟨hU, by rw [SeedEngineFirm.ArePoints, show Batch.listed U.val = rising U.val from rfl, hU]; rw [all, rising_those]; convert hd; rfl⟩

theorem liars_spec (W : Words64) {g w} (K : Kept' g w) (S : Summed g w) (keys : Slice seed_engine.k.K) :
    let each := g.profile.t.val * (g.profile.t.val + 1) / 2; keys.val.length = each * (audited w).length →
    Watch.liars w g.profile keys ⦃ r => r.val = (audited w).zipIdx.foldl
      (fun a x => a ||| falseClaims (site g w x.1) (openings w x.2) (((elsK keys.val).drop (each * x.2)).take each)) 0 ⦄ := by
  intro each lk
  have R := K.row
  have := each_le R; have := K.eight; have := usize_big; have N := K.count
  have la : (audited w).length = w.audited.val.length := nats_length _
  unfold Watch.liars Watch.liars_loop
  refine each_spec R fun c hc => over_loop (audited w).zipIdx _ (fun k (r : U32) => r.val = k.foldl
    (fun a x => a ||| falseClaims (site g w x.1) (openings w x.2) (((elsK keys.val).drop (each * x.2)).take each)) 0) _ _ _ (by simp [la]) rfl ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < w.audited.val.length := by simpa [la] using hi
    have y : (audited w)[i.val] = w.audited.val[i.val].val := by simp [audited, nats]
    simp only [Watch.liars_loop.body, e, bind_tc_ok, uncurry_apply_pair, at_vec _ i hi, lift_eq]
    refine spec_bind (site_spec W R.robust K.source _ ((K.below _ (List.getElem_mem hi)).trans_le N)) fun a ⟨ea, F⟩ => ?_
    rw [← y] at ea
    obtain ⟨lo, eo, l1, l2, -⟩ := opened_at K S (la ▸ hi) (by rw [site, ← ea]; exact F)
    rw [at_vec _ i lo, bind_tc_ok]
    refine chunk_spec keys c i (hc ▸ lk) (la ▸ hi) (by omega) fun s hs ls => ?_
    rw [hc] at hs ls
    refine spec_bind (((L.tests W _ R.robust).2.2 a F).2 _ s (by simpa using l1) (by simpa using l2) ls)
      fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.foldl_append, UScalar.val_or, hb, h, ea, deref_val, ← eo, hs, List.getElem_zipIdx]
    simp [elsK, site, each]
  · intro it it' r e h
    simp only [Watch.liars_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem single_spec {aes} (E : Sound aes) {g w} (K : Kept' g w) (S : Summed g w) (M : Misfits g w) (m : Slice (alloc.vec.Vec U8))
    (hm : m.val.length = (all w).length) (late : U32) : Leads (Watch.single w g m late) (Went g) (single g (owned m.val) late.val) w := by
  have W := E.words
  have R := K.row
  have := each_le R; have := K.eight; have := usize_big; have := R.n
  have la : (audited w).length = w.audited.val.length := nats_length _
  have pos : 0 < (audited w).length := List.length_pos_iff.2 S.2.2.2.2.1
  unfold single Watch.single
  refine .get fun a t e => ?_
  simp only [preparers_eq, bind_tc_ok, ite_swap, lift_eq]
  have : g.profile.t.val * (g.profile.t.val + 1) / 2 * (audited w).length ≤ 153 * 8 := Nat.mul_le_mul (by omega) (by omega)
  refine each_spec R fun c hc => spec_bind (Usize.mul_spec (by rw [hc]; simp [← la]; omega)) fun n hn => spec_bind (all_spec K) fun v V => ?_
  replace hn : n.val = g.profile.t.val * (g.profile.t.val + 1) / 2 * (audited w).length := by rw [hn, hc, la]; rfl
  refine spec_bind (points_spec W m hm v.deref (by rwa [deref_val]) n (by omega)) ?_
  rintro ⟨d, U⟩ ⟨hU, hd⟩
  dsimp only at hU hd e
  rw [← hn, ← hU] at e
  rw [uncurry_apply_pair]
  have few : U.val < 2 ^ w.terms.n.val := by rw [hU, R.serves.1]; exact those_lt fun _ => Bureau.rising_lt K.source.crew.1
  have : 0 < n.val := hn ▸ Nat.mul_pos (Nat.div_pos (Nat.mul_le_mul (show 1 ≤ _ by omega) (show 2 ≤ _ by omega)) two_pos) pos
  obtain ⟨fits, read, -⟩ := L.fits W w.terms .K n U d.deref _ ⟨R.valid, few, ⟨.inl (by simp [Batch.PlainRing]), nofun, nofun⟩, this, by unfold Batch.cap; omega⟩
    (by rw [deref_val]; exact hd)
  generalize eb : w.source.birth.preparers &&& ~~~U &&& ~~~late = bad
  rw [show ((crew w.source).ldiff U.val).ldiff late.val = bad.val by rw [← eb, and_not, and_not]; rfl] at e
  refine spec_bind fits fun f hf => (?_ : Leads _ _ _ w) a t e
  rw [← hf]
  cases f
  · rw [if_neg (by simp)]
    split <;> rename_i u
    · rw [if_pos ⟨congrArg (·.val) u, by simp⟩]
      refine M _ m hm ((if_pos rfl).mpr fun x hx => hn ▸ ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have b : U.val.testBit ((all w)[i]'(by omega)) := u ▸ (mem_rising.1 (List.getElem_mem _)).2
      have := ((testBit_those ..).1 (hU ▸ b)).2
      rwa [show rankIn _ (all w)[i] = i from rankIn_get _ _ (hm ▸ hi), owned, ← map_at! rfl _ hi, bytes_length] at this
    · rw [if_neg fun c => u (UScalar.eq_of_val_eq c.1), if_pos (.inl (by simp))]
      exact .pure ((spec_ok _).2 (ends_of rfl rfl ▸ went_end rfl ⟨_, _, rfl⟩))
  rw [if_pos rfl, if_neg (by simp)]
  refine .step (ones_spec _) fun x hx => ?_
  rw [UScalar.val_or] at hx
  split <;> rename_i u
  · rw [if_pos (.inr (.inl (by scalar_tac)))]; exact .pure ((spec_ok _).2 (ends_of rfl rfl ▸ went_end rfl ⟨_, _, rfl⟩))
  refine .step (ones_spec _) fun z hz => ?_
  split <;> rename_i u'
  · rw [if_pos (.inr (.inr (by scalar_tac)))]; exact .pure ((spec_ok _).2 (ends_of rfl rfl ▸ went_end rfl ⟨_, _, rfl⟩))
  rw [if_neg (by simp only [not_true, false_or, not_or]; scalar_tac)]
  refine .pure (spec_bind (read (.Slot 0#usize) (fun c => by rw [c, card_zero] at hz; scalar_tac) (.inl R.valid.2.2.2.2.1)) fun r hr => ?_)
  obtain ⟨k, rfl, lk, ek⟩ : ∃ k, r = .K k ∧ k.val.length = n.val ∧ elsK k.val = (SeedEngineFirm.through w.terms .K n.val U.val
      (fun j => .k (elementsIn (owned m.val)[rankIn (crew w.source) j]!)) (SeedEngineFirm.slotAt w.terms 0)).ks := by
    cases r <;> first | exact hr.elim | exact ⟨_, rfl, hr.2⟩ | exact nomatch hr.1
  simp only [seed_engine.store.Data.k, bind_tc_ok]
  refine spec_bind (liars_spec W K S _ (by rw [deref_val, lk, hn])) fun b hb => (spec_ok _).2 ?_
  rw [foldl_or, ← ek, ← deref_val k, ← hb, ← UScalar.val_or, ends_of rfl (and_not late _)]
  exact went_end rfl ⟨_, _, rfl⟩

end Refine.FrazilRobust.Proof.Watcher
