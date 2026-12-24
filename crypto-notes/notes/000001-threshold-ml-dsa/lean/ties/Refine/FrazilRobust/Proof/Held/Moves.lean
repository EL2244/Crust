import Refine.FrazilRobust.Proof.Held.Open
import Refine.SeedEngineFirm.Proof.Crew
import Refine.SeedEngineFirm.Proof.Loops
/-! # Accounts, disputes and signed sketches -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

theorem public_at {g} {y : Tale} (h : y.Public g 0) {n : ℕ} (hn : n ≤ y.released) : y.Public g n :=
  ⟨⟨⟨h.signers, h.counts.1, h.counts.2.1, h.counts.2.2.1, hn, h.counts.2.2.2.2⟩, h.seats, h.hashes, h.numbers⟩, h.shown, h.terms⟩
theorem shadow_shown {g t j} {y : Tale} {s x a b} (h : y.steps ≠ [] → s = y.shown) :
    disputeShadow g t j { y with shown := s } x a b = disputeShadow g t j y x a b := by
  by_cases c : y.steps = []
  · have : (Tale.sheaves { y with shown := s } g.profile x.height).flatMap (Tale.rightsTold g.profile { y with shown := s }) =
        (y.sheaves g.profile x.height).flatMap (y.rightsTold g.profile) := by simp [sheaves_eq, c, Tale.rightsTold]
    unfold disputeShadow; dsimp only; rw [this]; rfl
  · rw [h c]
theorem bit_test {ty : UScalarTy} {x y z one : UScalar ty} {k : ℕ} (h1 : one.val = 1) (hy : y.val = x.val >>> k) (hz : z.val = (y &&& one).val) :
    (z.val = 1 ↔ x.val.testBit k) ∧ (z.val = 0 ↔ ¬ x.val.testBit k) := by
  rw [hz, UScalar.val_and, hy, h1, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp only [decide_eq_true_eq, true_and]; omega

variable [X : Ext]
theorem rank_idx {S j : ℕ} (h : j ∈ rising S) : ((rising S).filter (· < j)).length = (rising S).idxOf j := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (Frazil.Proof.Lists.filter_lt_get (rising_sorted S) h)
  conv_rhs => rw [← e]
  exact ((rising_nodup S).idxOf_getElem _ lt).symm
theorem prove_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) (b : alloc.vec.Vec U8) (shadow) {x}
    (e : ownAccount aes h (bytes b.val) [] shadow none = .ok x) :
    case.prove h (b.deref, (Std.Array.empty U8).to_slice) shadow none ⦃ r h' => Matches (bytes ·.val = ·) r x.1 ∧ h' = x.2 ⦄ :=
  (holding_holds aes hX b.deref (Std.Array.empty U8).to_slice none).2.2 h shadow x hh.holds (fun _ q => nomatch q)
    (by rwa [deref_val, show bytes (Std.Array.empty U8).to_slice.val = [] by simp [Std.Array.empty]])

theorem account_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) {l o x} (hl : IsList l o) (hf : FitList h.share.group h.keys.me.val o) (i : Usize)
    (e : o.account aes h i.val = .ok x) : list.List.account l h i ⦃ r l' h' => Moved h.share.group h.keys.me.val x r l' h' ⦄ := by
  have W := hX.words
  have stop {a : Abort} (e : (.ok (.error a, o, h) : Move Bytes _) = .ok x) :
      (ok (core.result.Result.Err a, l, h) : Result _) ⦃ r l' h' => Moved h.share.group h.keys.me.val x r l' h' ⦄ := by
    cases ok_inj e; exact (spec_ok _).2 ⟨rfl, hl, rfl, hf⟩
  simp only [Opened.account, andThen_bind, andThen_test, andThen_plainly] at e
  unfold list.List.account
  dsimp only
  split <;> rename_i c
  · rw [if_neg (by have : l.bodies.val.length ≤ i.val := by scalar_tac
                   simp [bodies_eq hl, this])] at e
    exact stop e
  have hi : i.val < l.bodies.val.length := by scalar_tac
  have some' : (∃ b ∈ o.bodies[i.val]?, b.asked ≠ []) ↔ l.bodies.val[i.val].asked.val ≠ [] := by simp [bodies_eq hl, hi, sealedOf]
  simp only [index_eq _ i hi, bind_tc_ok, alloc.vec.Vec.is_empty, List.isEmpty_iff]
  split <;> rename_i c1
  · rw [if_neg (by rw [some']; exact not_not.2 c1)] at e; exact stop e
  rw [if_pos (some'.2 c1)] at e
  refine spec_bind (sent_under_spec W hl hf i) fun r hr => ?_
  rw [← hr, body_at hl hi] at e
  rcases r with _ | d
  · exact stop e
  simp only [Option.map_some, orElse] at e ⊢
  split <;> rename_i c2
  · rw [if_neg (not_not.2 (show (sealedOf _).proved = true from c2))] at e; exact stop e
  rw [if_pos (show ¬ (sealedOf _).proved = true from c2)] at e
  obtain ⟨w, ew, e⟩ := andThen_rich e
  have pos := List.length_pos_iff.2 c1
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun k ⟨hk, _⟩ => ?_
  have lk : k.val < l.bodies.val[i.val].asked.val.length := by simp at hk; omega
  have last : (sealedOf l.bodies.val[i.val]).asked.getLast! = bytes (l.bodies.val[i.val].asked.val[k.val]).to_slice.val := by
    simp at hk; simp [sealedOf, List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, ← hk, lk]
  rw [last] at ew e
  simp only [index_eq _ k lk, bind_tc_ok, lift, group_eq, me_eq]
  refine spec_bind (sums_spec W hh hl hf d i _ hi ew) fun s ⟨s1, s2, _⟩ => ?_
  have run := (lateCases_holds aes hX _ h.keys.terms h.keys.me l.story hh.holds.share.group hh.seeded.valid hh.holds.keys.2.1 hh.terms.2.2.2.1).2 i
    (l.bodies.val[i.val].asked.val[k.val]).to_slice s.deref (fit_kept hl hf).tale.1.toTold (by simpa using s2)
  rw [deref_val, s1] at run
  have same : ∀ v, lanesShadow h.share.group h.keys.terms h.keys.me.val o.tale i.val v w = lanesShadow h.share.group h.keys.terms h.keys.me.val (tale l.story) i.val v w := by
    obtain ⟨s, ch, pt, pk, nm, rfl, -⟩ := view_of hl; exact fun _ => rfl
  rw [same] at e
  obtain ⟨a, u, rfl⟩ | ⟨a, u, e⟩ := andThen_ok e <;> refine spec_bind (run _ u) fun r hr => ?_
  · cases matches_err' hr
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact stop rfl
  obtain ⟨⟨c, sh⟩, rfl, h1, h2⟩ := matches_ok' hr
  obtain ⟨y, ey, rfl⟩ := thenMap_ok e
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, index_mut_eq _ i hi]
  exact spec_bind (prove_spec hX hh c sh (by rw [h1, show sh = _ from h2]; exact ey)) fun ⟨r, h'⟩ ⟨p1, p2⟩ => (spec_ok _).2
    ⟨p1, isList_bodies hl i hi _ _ rfl, p2, fit_bodies hf _ _ fun b hb => ⟨rfl, rfl, (hf.bodies.2 b (List.mem_of_getElem? hb)).2.2⟩⟩

theorem chain_test {β : Type} (l : list.List) (b : Slice U8) (n : Usize) (T E : Result β) (Q : β → Prop) (hl : n.val ≤ l.bodies.val.length) (hb : 65 ≤ b.val.length)
    (hT : (0 < n.val → (kept l).bodies[n.val - 1]!.chain = (bytes b.val).drop 65) → T ⦃ Q ⦄)
    (hE : ¬ (0 < n.val → (kept l).bodies[n.val - 1]!.chain = (bytes b.val).drop 65) → E ⦃ Q ⦄) : (if n > 0#usize then do
      let i ← n - 1#usize
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body) l.bodies i
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b { start := 65#usize }
      let c ← seed_engine.hash.same x.chain.to_slice s
      if c then T else E else T) ⦃ Q ⦄ := by
  split <;> rename_i c
  swap; · exact hT fun q => absurd q c
  have c : 0 < n.val := c
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun i ⟨hi, _⟩ => ?_
  have hi : i.val = n.val - 1 := hi
  rw [index_eq _ i (by omega), bind_tc_ok]
  refine spec_bind (slice_tail b _ hb) fun s es => spec_bind (SeedEngine.Proof.same_spec _ _) fun r hr => ?_
  have : r = true ↔ (0 < n.val → (kept l).bodies[n.val - 1]!.chain = (bytes b.val).drop 65) := by
    rw [hr, es, ← bytes_drop]; simp [kept, raw, ← hi, c, show i.val < l.bodies.val.length by omega, sealedOf]
  split <;> rename_i q
  exacts [hT (this.1 q), hE (mt this.2 q)]

theorem dispute_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) {l o x} (hl : IsList l o) (hf : FitList h.share.group h.keys.me.val o) (b : Slice U8)
    (ho : o.held) (e : o.dispute aes h (bytes b.val) = .ok x) : list.List.dispute l h b ⦃ r l' h' => Moved h.share.group h.keys.me.val x r l' h' ⦄ := by
  have W := hX.words
  have := umax W; have := hh.sizes.t; have := hh.sizes.f
  have fk := fit_kept hl hf
  have stop {a : Abort} {h'} (e : (.ok (.error a, o, h') : Move Bytes _) = .ok x) :
      (ok (core.result.Result.Err a, l, h') : Result _) ⦃ r l' h' => Moved h.share.group h.keys.me.val x r l' h' ⦄ := by
    cases ok_inj e; exact (spec_ok _).2 ⟨rfl, hl, rfl, hf⟩
  have same : o.bodies = (kept l).bodies ∧ o.tale.released = (tale l.story).released ∧ (∀ x, o.sketches aes h x = (kept l).sketches aes h x) ∧
      (∀ n, o.elements h n = (kept l).elements h n) ∧ (∀ n, o.tale.sheaves h.share.group.profile n = (kept l).tale.sheaves h.share.group.profile n) ∧
      ∀ x a c, disputeShadow h.share.group h.keys.terms h.keys.me.val o.tale x a c = disputeShadow h.share.group h.keys.terms h.keys.me.val (tale l.story) x a c := by
    obtain ⟨s, ch, pt, pk, nm, rfl, q⟩ := view_of hl; exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => shadow_shown q⟩
  simp only [Opened.dispute, andThen_bind, andThen_test, calling_map, andThen_pure, bytes_length, same.2.2.1, same.2.2.2.1, same.2.2.2.2.2, (fields_eq hl).2.2] at e
  unfold list.List.dispute
  dsimp only
  refine ite_spec (fun c => ?_) fun c => ?_
  · rw [if_neg (by split <;> scalar_tac)] at e; exact stop e
  have c : 65 ≤ b.val.length := by scalar_tac
  rw [bytes_getD (by omega)] at e
  have hn : (UScalar.cast .Usize b.val[0]).val = b.val[0].val := by scalar_tac
  obtain ⟨u1, v1⟩ := shift_ok 17#i32 (by simp)
  obtain ⟨u2, v2⟩ := shift_ok 16#i32 (by simp)
  have e0 : Slice.index_usize b 0#usize = ok b.val[0] := slice_index_eq b 0#usize (by simp; omega)
  have e3 : (UScalar.cast_fromBool .Usize (decide (b.val[0] > 0#u8))).val = if b.val[0].val = 0 then 0 else 1 := by
    by_cases q : b.val[0].val = 0 <;> simp [q, nums, Nat.pos_iff_ne_zero]
  refine ok_step e0 (ok_step rfl ?_)
  refine spec_bind (Usize.mul_spec (by rw [e3]; split <;> simp <;> omega)) fun i4 e4 => spec_bind (Usize.add_spec (by rw [e4, e3]; split <;> simp <;> omega))
    fun i5 e5 => ?_
  have e5 : i5.val = if b.val[0].val = 0 then 65 else 129 := by rw [e5, e4, e3]; split <;> simp
  rw [← e5, ← hn] at e
  refine ite_spec (fun c1 => ?_) fun c1 => ?_
  · rw [if_neg (by scalar_tac)] at e; exact stop e
  rw [if_pos (by scalar_tac)] at e
  refine ok_step e0 (ok_step rfl ?_)
  generalize UScalar.cast .Usize b.val[0] = n at e hn
  have lb : o.bodies.length = l.bodies.val.length := by simp [bodies_eq hl]
  refine ite_spec (fun c2 => ?_) fun c2 => ?_
  · rw [if_neg (by rw [lb]; scalar_tac)] at e; exact stop e
  have c2 : n.val ≤ l.bodies.val.length := by scalar_tac
  refine ite_spec (fun c3 => ?_) fun c3 => ?_
  · rw [if_neg (by rw [(fields_eq hl).1]; cases hq : l.quarrel <;> simp_all [core.option.Option.is_some])] at e
    exact ok_step (rule.ONE_ANSWER.eq_def.trans v1) (ok_step rfl (stop e))
  simp only [rule.HEIGHT, v2, holds_eq, bind_tc_ok, if_true, lift, ct.open]
  rw [if_pos ⟨lb ▸ c2, by rw [(fields_eq hl).1]; cases hq : l.quarrel <;> simp_all [core.option.Option.is_some]⟩, same.1] at e
  refine chain_test l b n _ _ _ c2 c (fun q => ?_) fun q => stop (by rwa [if_neg q] at e)
  rw [if_pos q] at e
  obtain ⟨ψ, eψ, e⟩ := andThen_rich e
  simp only [Array.to_slice_mut, uncurry_apply_pair, group_eq, me_eq, bind_tc_ok, ct.open_slice]
  refine spec_bind (slice_part b _ _ (by simp) (by simpa using c)) fun s es => spec_bind (copy_into _ s (by simp [es]; omega)) fun t et =>
    spec_bind (d_spec W _) fun d ed => ?_
  generalize (Array.repeat 64#usize 0#u8).from_slice t = dl at et
  have ex : feud ⟨d, n, dl⟩ = ⟨(tale l.story).d, n.val, ((bytes b.val).drop 1).take 64⟩ := by rw [feud, ed, et, es, bytes_take, bytes_drop]; rfl
  rw [← ex] at eψ e
  obtain ⟨l1, l2⟩ := sketches_length eψ
  rw [others_length hh.terms.2.2.2.1 fk] at l1 l2
  have rel : n.val ≤ (tale l.story).released := same.2.1 ▸ hf.bodies.1 ▸ lb ▸ c2
  refine spec_bind (sketches_spec hX hh fk _ eψ) fun sk hs => spec_bind (open_spec W hh hl.2 fk n) fun op ⟨o1, o2⟩ =>
    spec_bind (((opens_holds W).2.2.2.1 sk ψ hs (by split at l2 <;> omega)).1 _ (by simp)) fun out eo => ?_
  have run := (lateCases_holds aes hX _ h.keys.terms h.keys.me l.story hh.holds.share.group hh.seeded.valid hh.holds.keys.2.1 hh.terms.2.2.2.1).1
    ⟨d, n, dl⟩ op sk _ _ (public_at fk.tale.1 rel) o1 hs
  obtain ⟨a, u, rfl⟩ | ⟨a, u, e⟩ := andThen_ok e <;> refine spec_bind (run _ u) fun r hr => ?_
  · cases matches_err' hr
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact stop rfl
  obtain ⟨⟨c, sh⟩, rfl, h1, h2⟩ := matches_ok' hr
  obtain ⟨⟨y, h'⟩, ey, e⟩ := ok_of_bind e
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (prove_spec hX hh c sh (x := (y, h')) (by rw [h1, show sh = _ from h2]; exact ey)) fun ⟨r, h''⟩ ⟨p1, p2⟩ => ?_
  cases (p2 : h'' = h')
  rcases y with a | a
  · cases matches_err' p1
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_eq]
    exact stop e
  obtain ⟨v, rfl, ev⟩ := matches_ok' p1
  obtain ⟨_, u, -⟩ | ⟨_, u, e⟩ := andThen_ok e <;> obtain ⟨short, ⟨⟩⟩ := demand_ok u
  cases ok_inj e
  have lo := congrArg List.length eo
  have lv := congrArg List.length ev
  simp only [bytes_length, Both.bytes, List.length_append, flatK_length, flatSix_length] at lo lv
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by split at l2 <;> simp at lo ⊢ <;> omega)) fun z ez => (spec_ok _).2 ⟨by simp [Matches, ez, eo, ev], ?_, rfl,
    hf.tale, hf.seats, fun q => absurd ho q, same.1 ▸ hf.bodies, hf.sent, ?_⟩
  · have := isList_with hl l.bodies (some (⟨d, n, dl⟩, sk)) 0#u64 (by simpa using hs.2)
    rwa [← bodies_eq hl, Option.map_some, hs.1, same.1] at this
  · rintro _ ⟨⟩
    exact ⟨same.2.1 ▸ rel, by simp [feud], by simp [feud], l1, same.2.2.2.2.1 _ ▸ l2⟩

end Refine.FrazilRobust.Proof.Lists
