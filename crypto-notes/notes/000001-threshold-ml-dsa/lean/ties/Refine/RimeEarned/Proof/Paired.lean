import Refine.RimeEarned.Statement.Paired
import Refine.RimeEarned.Proof.Session.Seated
import Refine.RimeEarned.Proof.Respond.Met
import Refine.RimeEarned.Proof.Guards.Pieces
import Refine.RimeEarned.Proof.Guards.Store
import Refine.RimeEarned.Proof.FixedSet.Held
/-! # The six steps run the test Paired on any process -/
noncomputable section
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned RimeCapped Fips204 Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {y : process.Process} {x : signer.Signer}
def Stops {α : Type} (r : Res α) : Prop := ∃ e, r = .Err e
/-- After a question mark, a refusal leaves as a refusal. -/
theorem try_off {α β : Type} {r : Res α} {P : β → Prop} {f} (hc : ∀ a, Only (f (.Continue a)) P) (hb : ∀ e, Only (f (.Break (.Err e))) P) :
    Only (core.result.Result.Insts.CoreOpsTry.branch r >>= f) P := by
  cases r with
  | Ok a => rw [branch_ok, bind_tc_ok]; exact hc a
  | Err e => rw [branch_err, bind_tc_ok]; exact hb e
theorem home_only {gid} (h : y.signer gid = ok (some x)) (seat account) : Only (y.home seat gid account) fun r => ∀ s, r = .Ok s → s = x := by
  have k : Only (y.key gid >>= fun a => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held) y.keys a >>= fun z =>
      core.hint.black_box z.s.g.gid >>= fun n => core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n gid >>= fun b =>
        if b = true then ok (core.result.Result.Ok z.s : Res signer.Signer) else ok (.Err .Fault)) fun r => ∀ s, r = .Ok s → s = x := fun r e => by
    unfold process.Process.signer at h
    generalize y.key gid = m at h e
    induction m using Result.cases with
    | vis i k => rw [bind_tc_vis] at e; exact absurd e (by simp)
    | div => rw [bind_tc_div] at e; exact absurd e (by simp)
    | ret a =>
      rw [bind_tc_ok] at h e
      dsimp only at h
      split at h
      swap; · cases Result.ok_injective h
      generalize alloc.vec.Vec.index _ y.keys a = n at h e
      induction n using Result.cases with
      | vis i k => rw [bind_tc_vis] at e; exact absurd e (by simp)
      | div => rw [bind_tc_div] at e; exact absurd e (by simp)
      | ret z =>
        rw [bind_tc_ok] at h e
        rw [core.hint.black_box, bind_tc_ok, array_eq, bind_tc_ok] at e
        cases Result.ok_injective h
        split at e <;> cases Result.ok_injective e
        exacts [fun s q => by cases q; rfl, fun s q => by cases q]
  unfold process.Process.home
  refine .bind fun r => try_off (fun a => .bind fun b => ?_) fun e => by simp only [residual_err]; exact .ok fun _ q => by cases q
  split_ifs
  · refine .bind fun i => ?_
    dsimp only
    split_ifs
    · exact k
    · exact .ok fun _ q => by cases q
  · exact .ok fun _ q => by cases q
theorem fits_only {n : session.Name} (h : y.signer n.gid = ok (some x)) (step b) : Only (n.fits y step b) fun r => ∀ s, r = .Ok s → s = x := by
  unfold session.Name.fits
  refine .of (home_only h _ _) fun r hr => ?_
  cases r with
  | Err e => simp only [branch_err, bind_tc_ok, residual_err]; exact .ok fun _ q => by cases q
  | Ok s =>
    obtain rfl := hr s rfl
    simp only [branch_ok, bind_tc_ok]
    refine .bind fun _ => ?_
    split_ifs
    · exact .ok fun _ q => by cases q
    refine .bind fun _ => ?_
    split_ifs
    · refine .bind fun _ => .bind fun _ => ?_
      split_ifs
      exacts [.ok fun _ q => by cases q; rfl, .ok fun _ q => by cases q]
    · exact .ok fun _ q => by cases q
theorem still_off (hx : x.sound = ok false) : respond.still_sound x = ok (.Err .Fault) := by
  unfold respond.still_sound; rw [hx, bind_tc_ok]; rfl
theorem reveal_only {u : session.Refined} (h : y.signer u.d.name.gid = ok (some x)) (hx : x.sound = ok false) (gid ctx msg b) :
    Only (session.reveal_step u y gid ctx msg b) Stops := by
  unfold session.reveal_step
  refine .of (fits_only h _ b) fun r hr => ?_
  cases r with
  | Err e => simp only [branch_err, bind_tc_ok, residual_err]; exact .ok ⟨_, rfl⟩
  | Ok s =>
    obtain rfl := hr s rfl
    simp only [branch_ok, bind_tc_ok, still_off hx, branch_err, residual_err]; exact .ok ⟨_, rfl⟩
theorem sign_only {u : session.Revealed} (h : y.signer u.r.d.name.gid = ok (some x)) (hx : x.sound = ok false) (b) :
    Only (session.sign_step u y b) Stops := by
  unfold session.sign_step
  refine .of (fits_only h _ b) fun r hr => ?_
  cases r with
  | Err e => simp only [branch_err, bind_tc_ok, residual_err]; exact .ok ⟨_, rfl⟩
  | Ok s =>
    obtain rfl := hr s rfl
    simp only [branch_ok, bind_tc_ok, still_off hx, branch_err, residual_err]; exact .ok ⟨_, rfl⟩
theorem responses_only {u : session.Flagged} (h : y.signer u.name.gid = ok (some x)) (hx : x.sound = ok false) (b) :
    Only (session.responses u y b) Stops := by
  unfold session.responses
  refine .of (fits_only h _ b) fun r hr => ?_
  cases r with
  | Err e => simp only [branch_err, bind_tc_ok, residual_err]; exact .ok ⟨_, rfl⟩
  | Ok s =>
    obtain rfl := hr s rfl
    simp only [branch_ok, bind_tc_ok, still_off hx, branch_err, residual_err]; exact .ok ⟨_, rfl⟩
theorem respond_only {u : session.Flagged} (account b) (hx : Only (session.responses u y b) Stops) :
    Only (u.respond y account b) fun z => z.2 = y ∧
      if account = u.name.account then ∃ n c, session.asked b = ok n ∧ y.covers u.name.gid account n = ok c ∧
        if c then ∃ e, z.1 = .Err (.Ended e) else ∃ v w, wire.wait b = ok v ∧ w.val = v.val ∧ z.1 = .Err (.Wait u w)
      else z.1 = .Err (.Stranger u) := by
  unfold session.Flagged.respond
  rw [array_ne, bind_tc_ok]
  by_cases c : account = u.name.account
  swap
  · rw [if_pos (by simpa using c)]; exact .ok ⟨rfl, by rw [if_neg c]⟩
  rw [if_neg (by simpa using c)]
  simp only [if_pos c]
  refine .of (Q := fun n => session.asked b = ok n) (fun _ e => e) fun n en => ?_
  refine .of (Q := fun k => y.covers u.name.gid account n = ok k) (fun _ e => c ▸ e) fun k ek => ?_
  split_ifs with d
  · refine .of (Q := fun w => w.2 = y ∧ Stops w.1) ?_ ?_
    · unfold session.respond_step
      refine .of hx ?_
      rintro _ ⟨e, rfl⟩
      simp only [branch_err, bind_tc_ok, residual_err]; exact .ok ⟨rfl, _, rfl⟩
    · rintro ⟨_, _⟩ ⟨rfl, e, rfl⟩
      simp only [Std.uncurry_apply_pair, session.ended, bind_tc_ok]
      exact .ok ⟨rfl, n, k, en, ek, by rw [if_pos d]; exact ⟨_, rfl⟩⟩
  · refine .of (Q := fun v => wire.wait b = ok v) (fun _ e => e) fun v ev => ?_
    simp only [lift, bind_tc_ok]
    exact .of (.spec (to_vec_spec _)) fun w hw => .ok ⟨rfl, n, k, en, ek, by rw [if_neg d]; exact ⟨v, w, ev, by simpa using hw, rfl⟩⟩
omit [rime_earned.Ext] in
theorem tested_later : TestedLater := fun y x hx account b => by
  refine ⟨fun u gid ctx msg r h e => ?_, fun u r h e => ?_, fun u r y' h e => respond_only account b (responses_only h hx b) _ e⟩
  · refine (?_ : Only (u.reveal y account gid ctx msg b) fun r =>
      if account = u.d.name.account then ∃ e, r = .Err (.Ended e) else r = .Err (.Stranger u)) _ e
    unfold session.Refined.reveal
    rw [array_ne, bind_tc_ok]
    by_cases c : account = u.d.name.account
    swap
    · rw [if_pos (by simpa using c)]; exact .ok (by rw [if_neg c])
    rw [if_neg (by simpa using c)]
    refine .of (reveal_only h hx gid ctx msg b) ?_
    rintro _ ⟨e, rfl⟩
    exact .ok (by rw [if_pos c]; exact ⟨e, rfl⟩)
  · refine (?_ : Only (u.sign y account b) fun r =>
      if account = u.r.d.name.account then ∃ e, r = .Err (.Ended e) else r = .Err (.Stranger u)) _ e
    unfold session.Revealed.sign
    rw [array_ne, bind_tc_ok]
    by_cases c : account = u.r.d.name.account
    swap
    · rw [if_pos (by simpa using c)]; exact .ok (by rw [if_neg c])
    rw [if_neg (by simpa using c)]
    refine .of (sign_only h hx b) ?_
    rintro _ ⟨e, rfl⟩
    exact .ok (by rw [if_pos c]; exact ⟨e, rfl⟩)
omit [rime_earned.Ext] in
theorem faults_all : Faults := fun x hx set mirror vw share ready list out r out' e => by
  refine (?_ : Only (respond.put_responses x set mirror vw share ready list out) fun w => w.1 = .Err .Fault ∧ w.2 = out) _ e
  unfold respond.put_responses
  simp only [bind_tc_ok, still_off hx, branch_err, residual_err]
  refine .bind fun _ => ?_
  split_ifs
  exacts [.ok ⟨rfl, rfl⟩, .bind fun ⟨_, _⟩ => .ok ⟨rfl, rfl⟩]
omit [rime_earned.Ext] in
theorem masked_all : Masked := fun x ρ set mirror row nf p ne vw share ready list out r out' ⟨j, m, u, eu⟩ e => by
  refine (?_ : Only (respond.put_responses x set mirror vw share ready list out) fun w => w.1 = .Err .Fault ∧ w.2 = out) _ e
  unfold respond.put_responses
  rw [Resp.kind_fixed row, bind_tc_ok, if_neg (by simpa using nf)]
  refine .of (Resp.named_only row p set mirror vw share ready list) ?_
  rintro ⟨all, named⟩ n
  obtain rfl : named = false := Bool.eq_false_iff.2 fun c => (n.1 c).elim ne fun c => c j m u eu
  unfold respond.still_sound
  simp only [Std.uncurry_apply_pair, bind_assoc]
  refine .bind fun v => ?_
  cases v <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, branch_ok, branch_err, residual_err] <;> exact .ok ⟨rfl, rfl⟩
theorem stamp_only (gid account) : Only (y.stamp gid account) fun r => r.2.keys = y.keys := by
  unfold process.Process.stamp
  refine .bind fun _ => ?_
  dsimp only
  split_ifs
  · exact .ok rfl
  refine .bind fun _ => ?_
  split_ifs
  · exact .ok rfl
  iterate 10 refine .bind fun _ => ?_
  exact .ok rfl
theorem commit_off (hx : x.sound = ok false) (seat account fresh stamp b) :
    session.commit_step x seat account fresh stamp b = ok (.Err .Fault) := by
  unfold session.commit_step
  simp only [still_off hx, branch_err, residual_err, bind_tc_ok]
theorem commit_only (hx : x.sound = ok false) {b gid} (e : pack.digest_at b 1#usize = ok gid) (h : y.signer gid = ok (some x)) (account fresh) :
    Only (session.Process.commit y account fresh b) fun r => Stops r.1 := by
  unfold session.Process.commit
  refine .bind fun _ => ?_
  split_ifs
  · exact .ok ⟨_, rfl⟩
  refine .bind fun _ => ?_
  split_ifs
  · exact .ok ⟨_, rfl⟩
  iterate 3 refine .bind fun _ => ?_
  split_ifs
  · exact .ok ⟨_, rfl⟩
  rw [e, bind_tc_ok]
  refine .of (stamp_only gid account) ?_
  rintro ⟨r, y1⟩ k
  have h1 : y1.signer gid = ok (some x) := by
    rw [← h]; unfold process.Process.signer process.Process.key; rw [show y1.keys = y.keys from k]
  simp only [Std.uncurry_apply_pair]
  refine try_off (fun _ => .bind fun _ => try_off (fun seat => ?_) fun e => ?_) fun e => ?_
  · refine .of (home_only h1 seat account) fun r hr => ?_
    cases r with
    | Err e => simp only [branch_err, bind_tc_ok, residual_err]; exact .ok ⟨_, rfl⟩
    | Ok s =>
      obtain rfl := hr s rfl
      simp only [branch_ok, bind_tc_ok, commit_off hx]; exact .ok ⟨_, rfl⟩
  all_goals simp only [residual_err, bind_tc_ok]; exact .ok ⟨_, rfl⟩
omit [rime_earned.Ext] in
theorem tested_first : TestedFirst := fun y x b hx => by
  refine ⟨fun _ _ _ _ => commit_off hx _ _ _ _ b, fun account fresh gid r y' e h q => commit_only hx e h account fresh _ q,
    fun u f set h => ?_, fun u f h => ?_, fun u gid ctx msg h => ?_, fun u h => ?_, fun u n h e c => ?_⟩
  · unfold session.Committed.open session.open_step session.open_tests
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    simp only [h, still_off hx, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended, Std.uncurry_apply_pair]
  · unfold session.Opened.refine session.refine_step
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    simp only [h, still_off hx, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended]
  · unfold session.Refined.reveal session.reveal_step
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    simp only [h, still_off hx, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended]
  · unfold session.Revealed.sign session.sign_step
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    simp only [h, still_off hx, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended]
  · unfold session.Flagged.respond session.respond_step session.responses
    rw [array_ne, bind_tc_ok, if_neg (by simp)]
    simp only [h, e, c, still_off hx, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended, if_true, Std.uncurry_apply_pair]
section
open Pieces.Sh Groups Guards capped
variable {φ : Fns}
theorem same_key {N : Usize} (a b : Array U8 N) : ∃ r, wipe.same a.to_slice b.to_slice = ok r ∧ (r = true ↔ a = b) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (same_spec a.to_slice b.to_slice)
  exact ⟨r, e, h.trans ⟨fun c => Aeneas.Std.Array.ext _ _ (by simpa using c), fun c => c ▸ rfl⟩⟩
theorem pieces_paired (x : pieces.shares.Shares) (g j k) (h : x.brief g = ok k) :
    signer.Signer.sound ⟨g, j, .Pieces x⟩ ⦃ (· = true ↔ j = x.i ∧ k = x.short) ⦄ := by
  obtain ⟨r, e, hr⟩ := same_key k x.short
  show pieces.shares.Shares.paired x g j ⦃ _ ⦄
  unfold pieces.shares.Shares.paired
  simp only [h, bind_tc_ok, index_full, e]
  split_ifs with c
  · exact (spec_ok _).2 (by simp [c, hr])
  · exact (spec_ok _).2 (by simp [c])
theorem groups_paired (x : groups.store.Store) (g : group.Group) (j : U16) (o k) (ho : groups.store.own_key x.gid x.i x.body = ok o)
    (hk : x.held g.row = ok k) :
    signer.Signer.sound ⟨g, j, .Groups x⟩ ⦃ (· = true ↔ j.val = x.i.val ∧ g.gid = x.gid ∧ o = x.own ∧ k = x.seal) ⦄ := by
  obtain ⟨r1, e1, h1⟩ := same_key g.gid x.gid
  obtain ⟨r2, e2, h2⟩ := same_key o x.own
  obtain ⟨r3, e3, h3⟩ := same_key k x.seal
  have q : core.convert.num.FromUsizeU16.from j = x.i ↔ j.val = x.i.val := by rw [UScalar.eq_equiv]; simp
  show groups.store.Store.paired x g j ⦃ _ ⦄
  unfold groups.store.Store.paired groups.store.Store.owns
  simp only [lift, bind_tc_ok, whole_index, e1, ho, e2]
  rw [← q, ← h1, ← h2, ← h3]
  by_cases c : core.convert.num.FromUsizeU16.from j = x.i
  · simp only [c, if_true, bind_tc_ok, hk, e3]
    cases r1 <;> cases r2 <;> simp [spec_ok, hk, e3]
  · simp only [c, if_false, bind_tc_ok]
    exact (spec_ok _).2 (by simp)
theorem groups_apart (x : groups.store.Store) (g : group.Group) (j : U16) (h : j.val ≠ x.i.val ∨ g.gid ≠ x.gid) :
    signer.Signer.sound ⟨g, j, .Groups x⟩ = ok false := by
  obtain ⟨r1, e1, h1⟩ := same_key g.gid x.gid
  have q : core.convert.num.FromUsizeU16.from j = x.i ↔ j.val = x.i.val := by rw [UScalar.eq_equiv]; simp
  show groups.store.Store.paired x g j = _
  unfold groups.store.Store.paired
  simp only [lift, bind_tc_ok, e1]
  by_cases c : core.convert.num.FromUsizeU16.from j = x.i
  · obtain rfl : r1 = false := Bool.eq_false_iff.2 fun d => h.elim (fun n => n (q.1 c)) fun n => n (h1.1 d)
    simp [c]
  · simp [c]
theorem own_any (C : Computes φ) (gid) (i : Usize) (v : groups.store.Body) (hi : i.val < 32) (hl : v.pairs.val.length ≤ 2 ^ 10) :
    groups.store.own_key gid i v
      ⦃ (bytes ·.val = φ.H "own" [bytes gid.val, le 2 i.val, (v.pairs.val.eraseIdx i.val).flatMap (bytes ·.val)] 32) ⦄ := by
  have := @usize_big
  unfold groups.store.own_key
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "own" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun room _ => ?_
  refine spec_bind (keys_any v i room (by omega)) fun ks hks => ?_
  have lk := length_of hks
  have := List.length_eraseIdx_le v.pairs.val i.val
  rw [keys_length] at lk
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0, Slice.length]; omega)) fun f3 ⟨h3, _⟩ => spec_mono (secret_spec C h3 _) fun own hown => ?_
  rw [hown, cast16 i (by omega), deref_val, hks]; simp [Head.hash]
end
omit [rime_earned.Ext] in
theorem paired_all : Paired := ⟨tested_first, tested_later, faults_all, fun _ C => ⟨fun g j x k h => by
    unfold signer.Signer.sound
    simp only [kind_eq, bind_tc_ok, FixedSet.paired_eq h]
    cases g.row.kind <;> simp [kind, spec_ok], fun g j x h => by
    unfold signer.Signer.sound
    simp only [kind_eq, bind_tc_ok]
    revert h; cases g.row.kind <;> simp [kind], pieces_paired,
  fun x g j h => by show pieces.shares.Shares.paired x g j = _; unfold pieces.shares.Shares.paired; rw [if_neg h],
  fun x g r hp er lr => Pieces.Sh.brief_any C x g r hp er lr, groups_paired, groups_apart, own_any C⟩⟩
end Refine.RimeEarned
