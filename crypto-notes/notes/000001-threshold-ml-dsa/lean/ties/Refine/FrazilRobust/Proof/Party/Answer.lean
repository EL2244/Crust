import Refine.FrazilRobust.Proof.Party.Letters
import Refine.Mldsa.Proof.Hash
/-! # Letters, and a new party -/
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

variable {P : Party} {A : Option Approval} {M : Memory} [X : Ext] {aes : Cipher}
theorem take_part_spec (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) {k : ℕ} (room : Room' P (k + 1)) (kind : U8) (b : Slice U8)
    (out : alloc.vec.Vec (alloc.vec.Vec U8)) (refused : Option Abort) (ho : out.val.length < 2 ^ 20) :
    Follows (Party.take_part P A (kind, b) out refused) (fun y r => IsParty y.2.1 y.2.2.1 r.2 ∧ FitMemory r.2 ∧ Room' y.2.1 k ∧
      y.2.2.2.1.val.length ≤ out.val.length + 1 ∧ Matches (fun _ a => a = (owned y.2.2.2.1.val, y.2.2.2.2)) y.1 r.1)
      (takesPart aes (owned out.val, refused) (kind.val, bytes b.val)) M := by
  have W := hX.words
  obtain ⟨r1, r2, r3, r4⟩ := room
  obtain ⟨c1, c2, c3, c4⟩ := counts h
  have e8 : kind = letter.LIST ↔ kind.val = 8 := by simp [letter.LIST, UScalar.eq_equiv]
  have e13 : (UScalar.cast_fromBool .U64 (decide (kind ≥ letter.LANES))).val = if 13 ≤ kind.val then 1 else 0 := by
    by_cases c : 13 ≤ kind.val <;> simp [letter.LANES, nums, c]
  unfold Party.take_part takesPart
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine .step (U64.add_spec (by rw [e13, U64.max_eq]; split <;> omega)) fun i hi => .modify ?_
  rw [e13] at hi
  generalize hQ : ({ P with used := { P.used with served := i } } : Party) = Q
  generalize hN : ({ M with served := M.served + if 13 ≤ kind.val then 1 else 0 } : Memory) = N
  have q : IsParty Q A N := by rw [← hQ, ← hN]; exact ⟨h.same, h.lists, by simp [c1, c2, c3, c4, hi], h.last⟩
  have g : FitMemory N := by rw [← hN]; exact ⟨f.holder, f.work, f.lists, f.apart⟩
  have u : Q.used.batches = P.used.batches ∧ Q.used.attempts = P.used.attempts ∧ Q.used.lists = P.used.lists ∧ Q.used.served.val ≤ P.used.served.val + 1 := by
    rw [← hQ]; exact ⟨rfl, rfl, rfl, by rw [hi]; split <;> omega⟩
  have u4 := u.2.2.2
  have first : Follows (if kind = letter.LIST then do let (a, Q', B) ← Party.list Q A b; ok (Q', B, a) else do let (a, Q') ← Party.part Q kind b; ok (Q', A, a))
      (fun y r => Post Q (y.2.2, y.1, y.2.1) r) (if kind.val = 8 then listing aes (bytes b.val) else onPart aes kind.val (bytes b.val)) N := by
    simp only [e8]
    split
    · exact .last (list_spec hX q g (by rw [← (counts q).2.2.1, u.2.2.1]; omega) b) fun ⟨_, _, _⟩ _ p => (spec_ok _).2 p
    · exact .last (part_spec hX q g ⟨by rw [u.1]; omega, by rw [u.2.1]; omega⟩ kind b) fun ⟨_, _⟩ _ p => (spec_ok _).2 p
  refine .bind (fun x t e => ?_) fun _ _ e => by obtain ⟨_, -, ⟨⟩⟩ := thenMap_ok e
  obtain ⟨⟨x, t⟩, e', ⟨⟩⟩ := thenMap_ok e
  refine .step (first _ e') fun ⟨Q', B, a⟩ ⟨p1, p2, p3, p4, p5, p6, p7⟩ => .step ((letters_holds W).1 kind) fun c hc => ?_
  dsimp only at p1 p2 p3 p4 p5 p6 p7
  have room : Room' Q' k := ⟨by rw [u.1] at p4; omega, by rw [u.2.1] at p5; omega, by rw [u.2.2.1] at p6; omega, by rw [p7]; omega⟩
  have push (v : alloc.vec.Vec U8) : (do let o ← alloc.vec.Vec.push out v; ok (core.result.Result.Ok (), Q', B, o, refused) : Result (Res Unit × _)) ⦃ y =>
      IsParty y.2.1 y.2.2.1 t ∧ FitMemory t ∧ Room' y.2.1 k ∧ y.2.2.2.1.val.length ≤ out.val.length + 1 ∧
      Matches (fun _ a => a = (owned y.2.2.2.1.val, y.2.2.2.2)) y.1 (.ok (owned out.val ++ [bytes v.val], refused)) ⦄ :=
    spec_bind (push_at W _ _ (by omega)) fun o eo => (spec_ok _).2 ⟨p2, p3, room, by simp [eo], by simp [Matches, eo, owned]⟩
  simp only [hc, e8, alloc.vec.Vec.is_empty, bind_tc_ok]
  have side : (if kind.val = 8 then ok (decide ¬ out.val.isEmpty = true) else ok false : Result Bool) = ok (decide (kind.val = 8 ∧ owned out.val ≠ [])) := by
    split <;> simp [*, owned]
  rcases a with v | a <;> rcases x with a' | w <;> first | exact p1.elim | skip
  · cases (p1 : _ = w)
    refine .pure ?_
    split
    · simp only [side, bind_tc_ok, party.put_answer, ct.open_slice, bind_assoc, uncurry_apply_pair]; exact push v
    · exact (spec_ok _).2 ⟨p2, p3, room, Nat.le_succ _, rfl⟩
  · cases (p1 : a = a')
    by_cases d : Answered kind.val
    · simp only [if_pos d, if_neg (not_not.2 d), side, bind_tc_ok, party.put_answer, decide_eq_true_eq]
      split
      · simp only [bind_assoc, bind_tc_ok, uncurry_apply_pair]; exact .pure (push _)
      · exact .throw (ok_step rfl ((spec_ok _).2 ⟨p2, p3, room, Nat.le_succ _, rfl⟩))
    · simp only [if_neg d, if_pos d]
      exact .pure ((spec_ok _).2 ⟨p2, p3, room, Nat.le_succ _, rfl⟩)

theorem read_spec (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (room : Room' P 256) (b : Slice U8) : Follows (Party.read P A b)
    (fun y r => Matches (bytes ·.val = ·) y.1 r.1 ∧ IsParty y.2.1 y.2.2 r.2 ∧ FitMemory r.2) (reads aes (bytes b.val)) M := by
  have W := hX.words
  unfold Party.read reads Party.read_loop
  refine .step ((letters_holds W).2.1 b).1 fun r hr => .clear (fun l el => ?_) fun a ea => by
    cases matches_err' (ea ▸ hr); exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, h, f⟩))
  obtain ⟨v, rfl, rfl⟩ := matches_ok' (el ▸ hr)
  have lv : v.val.length ≤ 256 := by simpa [partsIn] using partsOf_length (Option.filter_eq_some_iff.1 (orElse_ok el)).1
  simp only [branch_ok, bind_tc_ok]
  let I (k : ℕ) (s : Party × Option Approval × alloc.vec.Vec (alloc.vec.Vec U8) × Option Abort × Res Unit) (r : Except Abort (List Bytes × Option Abort) × Memory) : Prop :=
    IsParty s.1 s.2.1 r.2 ∧ FitMemory r.2 ∧ Room' s.1 (256 - k) ∧ s.2.2.1.val.length ≤ k ∧ Matches (fun _ a => a = (owned s.2.2.1.val, s.2.2.2.1)) s.2.2.2.2 r.1
  refine .both (.fold _ _ _ I (Q := I v.val.length) _ _ _ (by simp [partsIn]) ⟨h, f, room, le_rfl, rfl⟩ ?_ ?_ ?_) ?_ ?_
  · rintro i it it' ⟨Q, B, out, refused, res⟩ a t hi e ⟨q1, q2, q3, q4, q5⟩
    have hi : i.val < v.val.length := by simpa [partsIn] using hi
    obtain ⟨_, rfl, rfl⟩ := matches_ok' q5
    obtain ⟨kind, body, e0⟩ : ∃ u w, v.val[i.val] = (u, w) := ⟨_, _, rfl⟩
    simp only [Party.read_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, index_eq v i hi, e0, partsIn, List.getElem_map]
    rw [← deref_val body]
    exact .last (take_part_spec hX q1 q2 (k := 256 - (i.val + 1)) (by rwa [show 256 - (i.val + 1) + 1 = 256 - i.val by omega]) kind _ out refused (by dsimp only at q4; omega))
      fun ⟨_, _, _, _, _⟩ _ ⟨u1, u2, u3, u4, u5⟩ => (spec_ok _).2 ⟨_, rfl, u1, u2, u3, by dsimp only at q4 u4 ⊢; omega, u5⟩
  · rintro i it it' ⟨Q, B, out, refused, res⟩ a t hi e ⟨q1, q2, ⟨a1, a2, a3, a4⟩, q4, q5⟩
    cases matches_err' q5
    simp only [Party.read_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok]
    exact (spec_ok _).2 ⟨_, rfl, q1, q2, ⟨by omega, by omega, by omega, by omega⟩, Nat.le_succ_of_le q4, rfl⟩
  · rintro it it' ⟨Q, B, out, refused, res⟩ r e q
    simp only [Party.read_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [partsIn] using q⟩
  · rintro ⟨Q, B, out, refused, res⟩ a t ⟨q1, q2, -, -, q5⟩
    obtain ⟨_, rfl, rfl⟩ := matches_ok' q5
    refine .demand fun c => ?_
    have join : (do let v ← letter.join out.deref; ok (core.result.Result.Ok v, Q, B) : Result (Res _ × _)) ⦃ y =>
        Matches (bytes ·.val = ·) y.1 (.ok (joinUp (owned out.val))) ∧ IsParty y.2.1 y.2.2 t ∧ FitMemory t ⦄ :=
      spec_bind ((letters_holds W).2.2.2 out.deref (by rwa [deref_val])) fun v hv => (spec_ok _).2 ⟨by rwa [deref_val] at hv, q1, q2⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, alloc.vec.Vec.is_empty, List.isEmpty_iff]
    rcases refused with _ | e
    · exact .pure join
    · simp only [show owned out.val = [] ↔ out.val = [] by simp [owned]]
      split
      exacts [.throw ((spec_ok _).2 ⟨rfl, q1, q2⟩), .pure join]
  · rintro ⟨Q, B, out, refused, res⟩ a t ⟨q1, q2, -, -, q5⟩
    cases matches_err' q5
    exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, q1, q2⟩))

omit X in
theorem lower_spec (o : Option U64) (L : List ℕ) (e : o.map (·.val) = L.min?) (k : U64) :
    party.lower o k ⦃ r => r.map (·.val) = (L ++ [k.val]).min? ⦄ := by
  unfold party.lower
  rcases o with _ | x
  · exact (spec_ok _).2 (by rw [List.min?_eq_none_iff.1 e.symm]; rfl)
  · refine spec_bind (Pₘ := fun m : U64 => m.val = min x.val k.val) ?_ fun m em => (spec_ok _).2 ?_
    · step as ⟨r, hr⟩
      simp only [hr, core.cmp.impls.OrdU64.min]; split <;> scalar_tac
    · rcases L with _ | ⟨y, L⟩
      · cases e
      · simp only [List.min?, Option.map_some, Option.some.injEq] at e
        simp only [List.cons_append, List.min?, List.foldl_append, List.foldl_cons, List.foldl_nil, Option.map_some, em, e]
/-- The number of the list that a part names, if it is a step. -/
def namedBy (M : Memory) (x : Part) : Option ℕ := if x.1 = 9 ∧ 10 ≤ x.2.length then ((M.find x.2).bind (M.lists[·]?)).map (·.born) else none
theorem older_spec (h : IsParty P A M) (o : Option U64) (L : List ℕ) (e : o.map (·.val) = L.min?) (kind : U8) (b : Slice U8) :
    Party.older P o kind b ⦃ r => r.map (·.val) = (L ++ (namedBy M (kind.val, bytes b.val)).toList).min? ⦄ := by
  have no (c : namedBy M (kind.val, bytes b.val) = none) : (ok o : Result _) ⦃ r => r.map (·.val) = (L ++ (namedBy M (kind.val, bytes b.val)).toList).min? ⦄ :=
    (spec_ok _).2 (by rw [c, e]; simp)
  have e9 : kind = letter.NEXT ↔ kind.val = 9 := by simp [letter.NEXT, UScalar.eq_equiv]
  have e10 : party.SHORT.val = 10 := by simp [party.SHORT]
  unfold Party.older
  refine ite_spec (fun c => no (if_neg fun z => by simp [e9.2 z.1] at c)) fun c => ite_spec (fun d => no (if_neg fun z => ?_)) fun d => ?_
  · have := z.2; rw [bytes_length] at this; scalar_tac
  have len : 10 ≤ b.val.length := by scalar_tac
  have is : kind.val = 9 ∧ 10 ≤ (bytes b.val).length := ⟨e9.1 (UScalar.eq_of_val_eq (by simpa using c)), by rwa [bytes_length]⟩
  refine spec_bind (find_spec h b len) fun r er => ?_
  rcases r with _ | j
  · exact no (by rw [namedBy, if_pos is, ← er]; rfl)
  have hj : j.val < P.lists.val.length := h.lists.length_eq ▸ find_lt er.symm
  obtain ⟨x, ex, hx⟩ := list_at h hj
  have val : namedBy M (kind.val, bytes b.val) = some P.lists.val[j.val].born.val := by
    rw [namedBy, if_pos is, ← er, ← (names_eq hx).2.2]; simp [ex]
  rw [val]
  simp only [index_eq _ j hj, bind_tc_ok]
  exact lower_spec o L e _
theorem stepped_spec (W : Words64) (h : IsParty P A M) (b : Slice U8) : Party.stepped P b ⦃ r => r.map (·.val) = M.oldest (bytes b.val) ⦄ := by
  unfold Party.stepped Party.stepped_loop Memory.oldest
  refine spec_bind ((letters_holds W).2.1 b).1 fun r hr => ?_
  cases el : openUp (bytes b.val) with
  | none => cases matches_err' (el ▸ hr); exact (spec_ok _).2 rfl
  | some l =>
  obtain ⟨v, rfl, rfl⟩ := matches_ok' (el ▸ hr)
  refine index_loop _ (fun k (r : Option U64) => r.map (·.val) = (((partsIn v.val).take k).filterMap (namedBy M)).min?) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e q
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨kind, body, e0⟩ : ∃ u w, v.val[i.val] = (u, w) := ⟨_, _, rfl⟩
    simp only [Party.stepped_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq v i hi, e0]
    refine spec_bind (older_spec h r _ q kind body.deref) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ey, List.take_succ_eq_append_getElem (by simpa [partsIn] using hi), List.filterMap_append, deref_val]
    simp only [partsIn, List.getElem_map, e0, List.filterMap_cons, List.filterMap_nil]
    cases namedBy M (kind.val, bytes body.val) <;> rfl
  · intro it it' r e q
    simp only [Party.stepped_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [partsIn])] at q⟩
omit X in
theorem or_new_spec {Q : Party} {N : Memory} {b} (o : Option U64) (e : o.map (·.val) = M.oldest b) (k : U64) (ek : k.val = M.begun) (eq : Q.used.lists.val = N.begun) :
    Party.or_new Q o k ⦃ r => r.map (·.val) = M.oldestTo N b ⦄ := by
  have one (x : Option ℕ) : x = x.toList.min? := by cases x <;> rfl
  unfold Party.or_new Memory.oldestTo
  rw [← ek, ← eq]
  split <;> rename_i c
  · rw [if_pos (show k.val < Q.used.lists.val from c)]
    step as ⟨i, hi⟩
    rw [← hi]
    exact lower_spec o _ (e.trans (one _)) i
  · rw [if_neg (show ¬ k.val < Q.used.lists.val from c), List.append_nil]
    exact (spec_ok _).2 (e.trans (one _))

theorem answering : Answering := by
  intro aes hX P A M n b h f room
  obtain ⟨c1, c2, c3, c4⟩ := counts h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at room
  refine (does_iff).2 ?_
  unfold Party.answer answers
  refine .step (P := fun s => s.val = [b]) ((spec_ok _).2 (by simp)) fun s es => .step (SeedEngine.Proof.digest_spec _ _ (by unfold Label; decide)) fun d ed => ?_
  rw [show joined s = bytes b.val by simp [joined, parts, es]] at ed
  rw [← ed]
  obtain ⟨i, a, r, k, el⟩ : ∃ i a r k, P.last = (i, a, r, k) := ⟨_, _, _, _, rfl⟩
  have last {Q : Party} {B N} (q : IsParty Q B N) (g : FitMemory N) : Follows (if n != Q.last.1 then ok (core.result.Result.Err Abort.Order, Q, B) else do
        let c ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 d Q.last.2.1
        if c then ok (core.result.Result.Err Abort.Order, Q, B) else do let r ← party.again Q.last.2.2.1; ok (r, Q, B))
      (fun y r => Matches (bytes ·.val = ·) y.1 r.1 ∧ IsParty y.2.1 y.2.2 r.2 ∧ FitMemory r.2) (do
        let M ← get
        inside (test (n.val = M.last.1 ∧ bytes d.val = M.last.2.1) .Order)
        inside (plainly M.last.2.2.1)) N := by
    obtain ⟨l1, l2, l3, -⟩ := q.last
    simp only [array_ne, bind_tc_ok, bne_iff_ne, ne_eq, decide_eq_true_eq]
    refine .get (.test (fun c => fun _ e => ?_) fun c => ite_spec (fun _ => (spec_ok _).2 ⟨rfl, q, g⟩) fun u => ite_spec (fun _ => (spec_ok _).2 ⟨rfl, q, g⟩)
      fun u' => absurd ⟨l1 ▸ congrArg _ (not_not.1 u), l2 ▸ congrArg (bytes ·.val) (not_not.1 u')⟩ c)
    obtain ⟨_, ⟨⟩, rfl⟩ := And.intro trivial (inside_ok e) |>.2.imp fun _ z => And.intro (ok_inj z.1) z.2
    rw [if_neg (not_not.2 (UScalar.eq_of_val_eq (c.1.trans l1.symm))), if_neg (not_not.2 (bytes_eq.1 (c.2.trans l2.symm)))]
    generalize Q.last.2.2.1 = z, N.last.2.2.1 = w at l3
    rcases z with z | z <;> rcases w with w | w <;> first | exact l3.elim | skip
    · exact spec_bind (Pₘ := fun r => ∃ v, r = .Ok v ∧ v.val = z.val.val) (ok_step rfl (spec_bind (to_vec_spec _) fun v ev => (spec_ok _).2 ⟨v, rfl, by simpa using ev⟩))
        fun _ ⟨v, e1, e2⟩ => (spec_ok _).2 ⟨by rw [e1]; exact (congrArg bytes e2).trans l3, q, g⟩
    · exact ok_step rfl ((spec_ok _).2 ⟨l3, q, g⟩)
  have l1 : i.val = M.last.1 := by have := h.last.1; rwa [el] at this
  simp only [el, uncurry_apply_pair]
  refine .get ?_
  rw [← l1]
  split <;> rename_i c
  · rw [if_pos (show i.val < n.val from c)]
    refine .bind (fun x t e => ?_) fun _ _ e => by obtain ⟨_, -, ⟨⟩⟩ := thenMap_ok e
    obtain ⟨⟨x, t⟩, e', ⟨⟩⟩ := thenMap_ok e
    simp only [bind_assoc]
    refine .step (stepped_spec hX.words h b) fun old eo => .step (read_spec hX h f ⟨by omega, by omega, by omega, by omega⟩ b _ e') fun ⟨y, Q, B⟩ ⟨q1, q2, q3⟩ => .modify ?_
    obtain ⟨z, ez, hz⟩ : ∃ z, party.kept y = ok z ∧ Matches (bytes ·.val.val = ·) z x := by
      rcases y with y | y
      exacts [⟨.Ok ⟨y⟩, by simp [party.kept, zeroize.Zeroizing.new], by cases x <;> exact q1⟩, ⟨.Err y, rfl, by cases x <;> exact q1⟩]
    simp only [uncurry_apply_pair, ez, bind_tc_ok, bind_assoc]
    refine .step (or_new_spec old eo _ c3 (counts q2).2.2.1) fun new en => ?_
    exact last (Q := { Q with last := (n, d, z, new) }) ⟨q2.same, q2.lists, q2.used, rfl, rfl, hz, en⟩ ⟨q3.holder, q3.work, q3.lists, q3.apart⟩
  · rw [if_neg (show ¬ i.val < n.val from c), bind_tc_ok]
    have := last h f
    simp only [el] at this
    obtain ⟨_, _, _, _, _, _, _⟩ := P
    cases el
    exact this

theorem h_read (M : Common.Bytes) (n : ℕ) : Fips204.real.h M n = Mldsa.read (Fips204.Keccak.shake256 M) 0 n := by
  simp only [Mldsa.read, Fips204.Xof.h, Fips204.real, Nat.zero_add]
theorem starting : Starting := by
  refine ⟨fun sh k claims fresh => ?_, fun h hh => ⟨⟨hh, by simp [FitShelf]⟩, fun _ e => (nomatch e), by simp, .nil⟩, fun g ctx M => ?_⟩
  · obtain ⟨s, es, ev⟩ := spec_imp_exists stocks_holds.1
    have e (α : Type) : (Script.vec [] : alloc.vec.Vec α) = .new α := toVec_self (.new α)
    unfold Party.new thenMap
    rw [map_eq_pure_bind]
    congr 1; funext r
    rcases r with h | a
    · simp only [branch_ok, bind_tc_ok, es, party.Used.Insts.CoreDefaultDefault.default, e, digestOf_of zeros_eq, show s = .new _ from vec_ext ev]; rfl
    · simp only [branch_err, bind_tc_ok, residual_eq]; rfl
  · unfold Approval.new frazil.key.Group.impl.tr
    simp only [bind_tc_ok]
    refine spec_bind (Mldsa.mu_spec _ ctx M) fun o ⟨h1, h2⟩ => ?_
    rcases o with _ | μ
    · simpa [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] using h1
    · exact ok_step rfl ((spec_ok _).2 ⟨by simpa using h1, by rintro _ ⟨⟩; exact ⟨rfl, (h2 μ rfl).trans (h_read _ 64)⟩⟩)

end Refine.FrazilRobust.Proof.Parties
