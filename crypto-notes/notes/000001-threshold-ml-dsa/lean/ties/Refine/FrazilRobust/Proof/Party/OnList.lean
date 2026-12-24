import Refine.FrazilRobust.Proof.Party.Start
import Refine.FrazilRobust.Proof.Party.Timers
import Refine.FrazilRobust.Proof.Rules.Held
/-! # The parts on a list -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parties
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

open frazil_robust.party (Party Approval)
open Refine.FrazilRobust.Proof.Lists

variable {P : Party} {A : Option Approval} {M : Memory}
def After (P : Party) (A : Option Approval) (y : Res (alloc.vec.Vec U8) × Party) (r : Except Abort Bytes × Memory) : Prop := Post P (y.1, y.2, A) r
theorem After.of {Q : Party} {y r} (h : After Q A y r) (e : Q.used = P.used) : After P A y r := ⟨h.1, h.2.1, h.2.2.1, e ▸ h.2.2.2⟩
theorem empty_eq (b : Slice U8) : core.slice.Slice.is_empty b = ok (decide (bytes b.val = [])) := by
  simp [core.slice.Slice.is_empty, ← List.length_eq_zero_iff]

variable [X : Ext]
theorem on_held (h : IsParty P A M) (f : FitMemory M) (i : Usize) {o} (eo : M.lists[i.val]? = some o)
    (code : list.List → Result (Res (alloc.vec.Vec U8) × list.List × holder.Holder))
    (g : holder.Holder → Opened → Move Bytes (Opened × holder.Holder))
    (hc : ∀ l x, IsList l o → g M.holder o = .ok x → code l ⦃ r l' h' => Moved M.holder.share.group M.holder.keys.me.val x r l' h' ⦄)
    (hp : Fits.Light M.holder o (g M.holder o)) : Follows (do
      let (l, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice list.List) P.lists i
      let (r, l1, h) ← code l
      ok (r, { P with holder := h, lists := back l1 })) (After P A) (onHeld i.val g) M := by
  intro r e
  change M.lists[i.val]?.elim _ _ = _ at e
  rw [eo] at e
  obtain ⟨x, ex, rfl⟩ := thenMap_ok e
  obtain ⟨hi, hl⟩ := list_lt h eo
  obtain ⟨⟨t, -⟩, u⟩ := hp x ex
  refine ok_step (index_mut_eq _ i hi) (spec_bind (hc _ x hl ex) fun ⟨r, l', h'⟩ ⟨m1, m2, m3, m4⟩ => (spec_ok _).2 ⟨m1, ?_, ?_, up_of rfl⟩)
  · have := update h h' P.salt P.ahead P.stock (v := P.lists.set i l') (by simpa using forall₂_set h.lists i.val m2) (fields h).2.2.2.1.symm
    rwa [← (fields h).2.1, ← (fields h).2.2.1, show h' = x.2.2 from m3] at this ⊢
  · rw [u]; exact Fits.holder_fit (Fits.set_fit f eo m4 (by rw [t])) _ _

theorem show_spec (h : IsParty P A M) (f : FitMemory M) (i : Usize) {o} (eo : M.lists[i.val]? = some o) (b : Slice U8) (hb : 33 ≤ b.val.length) :
    Follows (Party.show P i b) (fun y r => Matches (·.val = ·) y.1 r.1 ∧ IsParty y.2 A r.2 ∧ FitMemory r.2 ∧ y.2.used = P.used ∧
      r.2.lists[i.val]? = some o.shut ∧ r.2.holder = M.holder ∧ ∀ n, r.1 = .ok n → n < o.bodies.length) (showing i.val (bytes b.val)) M := by
  have := @usize_big
  obtain ⟨hi, hl⟩ := list_lt h eo
  obtain ⟨u, eu⟩ := shift_ok 18#i32 (by simp)
  have lt := (List.getElem?_eq_some_iff.1 eo).1
  unfold Party.show showing
  simp only [slice_index_eq b 0#usize (by simp; omega), index_eq _ i hi, lift, bind_tc_ok, rule.SHOWING, eu, holds_eq, if_true, eo, Option.mem_def,
    Option.some.injEq, exists_eq_left']
  have e0 : (UScalar.cast .Usize (b.val[(0#usize).val]'(by simp; omega))).val = byteIn (bytes b.val) 0 := by rw [cast_byte, byteIn_at b (by omega)]; rfl
  have small : byteIn (bytes b.val) 0 < 256 := Fin.isLt _
  generalize UScalar.cast .Usize _ = n at e0
  refine .step (slice_part b _ _ (by simp) (by simpa using hb)) fun s es => .step (accepts_spec hl n s) fun c hc => .get ?_
  rw [es, bytes_take, bytes_drop, e0] at hc
  simp only [eo, Option.some.injEq, exists_eq_left']
  have good : (if c = true then ok true else ok false : Result Bool) = ok c := by cases c <;> rfl
  rw [good, bind_tc_ok]
  refine .becomes (.test (fun q => .pure ?_) fun q => ?_)
  · rw [if_pos (hc.2 q), if_pos q]
    refine spec_bind (Usize.add_spec (by simp; omega)) fun k hk => spec_bind (close_spec h i k lt (keep := some (byteIn (bytes b.val) 0 + 1))
      fun j _ => by simp [hk, e0]) fun Q u => (spec_ok _).2 ⟨e0, u.1, Fits.close_fit f _ _, u.2, (Fits.close_at eo _).1, (Fits.close_at eo _).2, ?_⟩
    rintro _ ⟨⟩
    obtain ⟨a, ea, -⟩ := q
    exact (List.getElem?_eq_some_iff.1 ea).1
  · rw [if_neg (mt hc.1 q), if_neg q]
    exact spec_bind (close_spec h i _ lt keeps_none) fun Q u => (spec_ok _).2 ⟨rfl, u.1, Fits.close_fit f _ _, u.2, (Fits.close_at eo _).1, (Fits.close_at eo _).2, nofun⟩

theorem next_spec {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (i : Usize) {o} (eo : M.lists[i.val]? = some o) (ho : ¬ o.held) (b : Slice U8)
    (hb : bytes b.val ≠ []) {x} (e : o.step aes M.holder M.shelf (byteIn (bytes b.val) 0) (bytes b.val).tail = some x) : Party.next P i b ⦃ y => After P A y (match x with
      | .ok y => (.ok y.1, { M with lists := M.lists.set i.val y.2.1, shelf := y.2.2 })
      | .error e => (.error e, M.close i.val none)) ⦄ := by
  obtain ⟨hi, hl⟩ := list_lt h eo
  obtain ⟨f1, f2, f3, f4, -⟩ := fields h
  have pos : 0 < b.val.length := by simpa using List.length_pos_iff.2 hb
  have mem := List.mem_of_getElem? eo
  unfold Party.next
  refine ok_step (index_mut_eq _ i hi) (ok_step (slice_index_eq b 0#usize pos) (ok_step rfl (spec_bind (slice_tail b _ pos) fun s es => ?_)))
  refine spec_bind (steps_holds aes hX P.holder (f1 ▸ f.holder.1) _ o P.stock _ s (.new U8) hl ho (f1 ▸ (f.lists.2 o mem).1) (f1 ▸ f4 ▸ f.holder.2)
    (f4 ▸ Fits.committed_of f mem ho) (by rw [cast_byte]; exact U8.lt_succ_max _) (by simp) x
    (by rw [cast_byte, es, bytes_drop, ← f1, ← f4, ← e, byteIn_at b pos]; simp)) fun ⟨r, l', st', out⟩ q => ?_
  rcases r with _ | a <;> rcases x with a' | y <;> first | exact q.elim | skip
  · obtain ⟨q1, -, q2, q3, -⟩ := q
    have := update h P.holder P.salt P.ahead st' (v := P.lists.set i l') (by simpa using forall₂_set h.lists i.val q2) q3
    exact ok_step rfl (ok_step rfl (ok_step rfl ((spec_ok _).2 ⟨by simpa [Matches] using q1, by rwa [← f1, ← f2, ← f3] at this ⊢, Fits.step_fit f eo ho e, up_of rfl⟩)))
  · obtain ⟨rfl, rfl, -, o', q1, q2, q3⟩ := q
    have := update h P.holder P.salt P.ahead P.stock (v := P.lists.set i l') (by simpa using forall₂_set h.lists i.val q1) rfl
    have lt := (List.getElem?_eq_some_iff.1 eo).1
    have same : Memory.close { M with holder := P.holder, salt := P.salt, work := P.ahead, shelf := P.stock.val, lists := M.lists.set i.val o' } i.val none =
        M.close i.val none := by
      have : o'.shut.positions = o.shut.positions := congrArg Opened.positions q3
      simp [Memory.close, lt, (List.getElem?_eq_some_iff.1 eo).2, q2, ho, q3, Memory.left, f1, f2, f3, f4, show o'.positions = o.positions from this]
    refine ok_step rfl (spec_bind (Pₘ := fun z => IsParty z.1 A (M.close i.val none) ∧ z.1.used = P.used) (ok_step (wipe_vec _ (fun _ => ⟨_, rfl⟩) _)
      (spec_bind (close_spec this i _ (by simpa using lt) keeps_none) fun Q u => (spec_ok _).2 ⟨same ▸ u.1, u.2⟩)) fun ⟨Q, _⟩ u => ?_)
    exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, u.1, Fits.close_fit f _ _, up_of u.2⟩))

theorem shut_spec' (h : IsParty P A M) (f : FitMemory M) (i : Usize) (hi : i.val < M.lists.length) (kind : U8) (b : Slice U8) :
    Follows (Party.shut P i kind b) (After P A) ((fun _ => []) <$> inside (test ((kind.val = 11 ∨ kind.val = 12) ∧ bytes b.val = []) .Malformed))
      (if kind.val = 12 then { M.close i.val none with lists := (M.close i.val none).lists.eraseIdx i.val } else M.close i.val none) := by
  have e11 : kind = letter.CLOSE ↔ kind.val = 11 := by simp [letter.CLOSE, UScalar.eq_equiv]
  have e12 : kind = letter.DISMISS ↔ kind.val = 12 := by simp [letter.DISMISS, UScalar.eq_equiv]
  unfold Party.shut
  refine .step (close_spec h i _ hi keeps_none) fun Q u => .step (P := fun R => IsParty R A (if kind.val = 12 then
    { M.close i.val none with lists := (M.close i.val none).lists.eraseIdx i.val } else M.close i.val none) ∧ R.used = P.used) ?_ fun R v => ?_
  · refine ite_spec (fun c => spec_bind (remove_eq _ i (by rw [u.1.lists.length_eq, close_lists]; simpa using hi)) fun ⟨_, w⟩ ew => (spec_ok _).2 ⟨?_, u.2⟩)
      fun c => (spec_ok _).2 ⟨by rw [if_neg (mt e12.2 c)]; exact u.1, u.2⟩
    rw [if_pos (e12.1 c)]; exact ⟨u.1.same, ew ▸ forall₂_erase u.1.lists _, u.1.used, u.1.last⟩
  have fit : FitMemory (if kind.val = 12 then { M.close i.val none with lists := (M.close i.val none).lists.eraseIdx i.val } else M.close i.val none) := by
    split; exacts [Fits.erase_fit (Fits.close_fit f _ _) _, Fits.close_fit f _ _]
  generalize (if kind.val = 12 then _ else _ : Memory) = N at v fit ⊢
  simp only [empty_eq, bind_tc_ok, bne_iff_ne, ne_eq, e11, e12, decide_eq_true_eq]
  refine .map (.test (fun c => .pure ?_) fun c => ?_) <;> split_ifs <;> first | exact (spec_ok _).2 ⟨rfl, v.1, fit, up_of v.2⟩ | tauto

theorem on_list_spec {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (i : Usize) (kind : U8) (b : Slice U8) :
    Follows (Party.on_list P i kind b) (After P A) (onList aes i.val kind.val (bytes b.val)) M := by
  have k {x : U8} {n : ℕ} (e : x.val = n) : kind = x ↔ kind.val = n := by rw [UScalar.eq_equiv, e]
  have e9 := k (show letter.NEXT.val = 9 by simp [letter.NEXT])
  have e10 := k (show letter.SHOW.val = 10 by simp [letter.SHOW])
  have e13 := k (show letter.LANES.val = 13 by simp [letter.LANES])
  have e14 := k (show letter.PLACES.val = 14 by simp [letter.PLACES])
  have e15 := k (show letter.DISPUTE.val = 15 by simp [letter.DISPUTE])
  have e16 := k (show letter.SKETCH.val = 16 by simp [letter.SKETCH])
  have len (n : Usize) : b.len = n ↔ b.val.length = n.val := by simp [UScalar.eq_equiv]
  unfold onList
  refine .get (.rich fun o eo => ?_)
  obtain ⟨hi, hl⟩ := list_lt h eo
  have lt := (List.getElem?_eq_some_iff.1 eo).1
  have hh := f.holder.1
  have fit {N} (f : FitMemory N) {o} (e : N.lists[i.val]? = some o) := (f.lists.2 o (List.mem_of_getElem? e)).1
  have shut := shut_spec' h f i lt kind b
  rw [bytes_length]
  by_cases c9 : kind.val = 9
  · simp only [Party.on_list, e9, e10, e13, e14, e15, e16, c9, Nat.reduceEqDiff, reduceIte, empty_eq, bind_tc_ok, index_eq _ i hi, ← held_eq hl, false_and,
      true_and, decide_eq_true_eq] at shut ⊢
    by_cases c : bytes b.val ≠ [] ∧ ¬ o.held
    · rw [if_pos c, if_neg c.1, if_neg c.2]
      refine .rich fun x ex => ?_
      have := next_spec hX h f i eo c.2 b c.1 ex
      rcases x with a | x
      exacts [.becomes (.throw this), .becomes (.pure this)]
    · rw [if_neg c]
      refine .becomes ?_
      split_ifs <;> first | exact shut | tauto
  by_cases c10 : kind.val = 10
  · simp only [Party.on_list, e9, e10, e13, e14, e15, e16, c10, Nat.reduceEqDiff, reduceIte, false_and, true_and, len, UScalar.ofNatCore_val_eq] at shut ⊢
    split
    swap; · exact .becomes shut
    refine .map (.both (show_spec h f i eo b (by omega)) (fun ⟨r, Q⟩ a t q => .pure ?_) fun ⟨r, Q⟩ a t q => ?_)
    · obtain ⟨_, rfl, -⟩ := matches_ok' q.1
      exact ok_step rfl ((spec_ok _).2 ⟨rfl, q.2.1, q.2.2.1, up_of q.2.2.2.1⟩)
    · cases matches_err' q.1
      exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, q.2.1, q.2.2.1, up_of q.2.2.2.1⟩))
  by_cases c13 : kind.val = 13
  · simp only [Party.on_list, e9, e10, e13, e14, e15, e16, c13, Nat.reduceEqDiff, reduceIte, false_and, true_and, len, UScalar.ofNatCore_val_eq] at shut ⊢
    split <;> rename_i c
    swap; · exact .becomes shut
    refine .both (show_spec h f i eo b (by omega)) (fun ⟨r, Q⟩ a t q => ?_) fun ⟨r, Q⟩ a t q => ?_
    swap
    · cases matches_err' q.1
      exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, q.2.1, q.2.2.1, up_of q.2.2.2.1⟩))
    obtain ⟨⟨n, rfl, rfl⟩, q1, q2, q3, q4, q5, q6⟩ := And.intro (matches_ok' q.1) q.2
    obtain ⟨s, es, ev⟩ := spec_imp_exists (slice_tail b 33#usize (by simp; omega))
    have := on_held q1 q2 i q4 (fun l => do let (r, l') ← list.List.lanes l Q.holder n s; ok (r, l', Q.holder))
      (fun h o => Calling.andThen (tried (o.lanesOn h n.val ((bytes b.val).drop 33))) (o, h) fun y => .ok (.ok y.1, y.2, h)) (fun l x il ex => ?_)
      (Fits.light_lanes rfl _ _)
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, es, bind_assoc] at this ⊢
      refine .mono (P := After Q A) (cast ?_ this) fun _ _ u => After.of u q3
      congr 2; funext ⟨l, back⟩; simp only [uncurry_apply_pair, bind_assoc]; congr 1; funext ⟨r, l'⟩; simp only [uncurry_apply_pair, bind_tc_ok]
    have run := (showings_holds aes hX _ q2.holder.1 l _ n il (fit q2 q4) (q6 _ rfl)).2 s
    rw [ev, bytes_drop, (fields q1).1] at run
    rw [(fields q1).1] at ex ⊢
    obtain ⟨a, u, rfl⟩ | ⟨a, u, v⟩ := andThen_ok ex <;> refine spec_bind (run _ (by simp; omega) (tried_ok u)) fun ⟨r, l'⟩ z => (spec_ok _).2 ?_
    · obtain ⟨rfl, rfl⟩ := z; exact ⟨rfl, il, rfl, (fields q1).1 ▸ fit q2 q4⟩
    · cases ok_inj v; obtain ⟨⟨w, rfl, z1⟩, z2, z3⟩ := z; exact ⟨z1, z2, rfl, z3⟩
  by_cases c14 : kind.val = 14
  · simp only [Party.on_list, e9, e10, e13, e14, e15, e16, c14, Nat.reduceEqDiff, reduceIte, false_and, true_and, len, UScalar.ofNatCore_val_eq] at shut ⊢
    split
    swap; · exact .becomes shut
    unfold Party.places
    refine .map (.both (show_spec h f i eo b (by omega)) (fun ⟨r, Q⟩ a t q => .pure ?_) fun ⟨r, Q⟩ a t q => ?_)
    · obtain ⟨⟨n, rfl, rfl⟩, q1, q2, q3, q4, q5, q6⟩ := And.intro (matches_ok' q.1) q.2
      obtain ⟨j, il⟩ := list_lt q1 q4
      exact ok_step rfl (ok_step (index_eq _ i j) (spec_bind (showings_holds aes hX _ q2.holder.1 _ _ n il (fit q2 q4) (q6 _ rfl)).1 fun v ev =>
        (spec_ok _).2 ⟨ev, q1, q2, up_of q3⟩))
    · cases matches_err' q.1
      exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, q.2.1, q.2.2.1, up_of q.2.2.2.1⟩))
  by_cases c16 : kind.val = 16
  · simp only [Party.on_list, e9, e10, e13, e14, e15, e16, c16, Nat.reduceEqDiff, reduceIte, false_and, true_and, len, UScalar.ofNatCore_val_eq] at shut ⊢
    split <;> rename_i c
    swap; · exact .becomes shut
    simp only [slice_index_eq b 0#usize (by simp; omega), slice_index_eq b 1#usize (by simp; omega), lift, bind_tc_ok]
    refine on_held h f i eo (fun l => list.List.sign l P.holder _ _) _ (fun l x il ex => ?_) (Fits.light_sign _ _ _ _)
    rw [← (fields h).1]
    exact (disputes_holds aes hX _ hh l o x il (fit f eo)).2.2 _ _ (by rwa [cast_byte, cast_byte, ← byteIn_at, ← byteIn_at])
  by_cases c15 : kind.val = 15
  · simp only [Party.on_list, e9, e10, e13, e14, e15, e16, c15, Nat.reduceEqDiff, reduceIte, false_and]
    refine .becomes (.step (close_spec h i _ lt keeps_none) fun Q u => ?_)
    have f' := Fits.close_fit f i.val none
    have e' := (Fits.close_at eo none).1
    refine .mono (on_held u.1 f' i e' (fun l => list.List.dispute l Q.holder b) _ (fun l x il ex => ?_) (Fits.light_dispute _ rfl _)) fun _ _ q => q.of u.2
    rw [← (fields u.1).1]
    exact (disputes_holds aes hX _ f'.holder.1 l _ x il (fit f' e')).2.1 b rfl ex
  · simp only [Party.on_list, e9, e10, e13, e14, e15, e16, c9, c10, c13, c14, c15, c16, reduceIte, false_and]
    exact .becomes shut

end Refine.FrazilRobust.Proof.Parties
