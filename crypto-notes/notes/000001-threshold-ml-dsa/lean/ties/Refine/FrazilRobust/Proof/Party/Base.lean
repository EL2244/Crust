import Refine.FrazilRobust.Statement.Party
import Refine.FrazilRobust.Proof.Held
import Refine.FrazilRobust.Proof.List
import Refine.FrazilRobust.Proof.Letter
/-! # The reading of a party, short names, and the end of a list -/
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
theorem fields (h : IsParty P A M) : M.holder = P.holder ∧ M.salt = P.salt ∧ M.work = P.ahead ∧ M.shelf = P.stock.val ∧ M.word = A := by
  have := h.same; simp only [Prod.mk.injEq] at this; exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm⟩
theorem update (h : IsParty P A M) (h' s w) (st : stock.Stock) {v : alloc.vec.Vec list.List} {L m} (hl : List.Forall₂ IsList v.val L) (e : st.val = m) :
    IsParty { P with holder := h', salt := s, ahead := w, stock := st, lists := v } A { M with holder := h', salt := s, work := w, shelf := m, lists := L } :=
  ⟨by rw [e, (fields h).2.2.2.2], hl, h.used, h.last⟩
theorem list_at (h : IsParty P A M) {i : ℕ} (hi : i < P.lists.val.length) : ∃ o, M.lists[i]? = some o ∧ IsList P.lists.val[i] o :=
  ⟨_, List.getElem?_eq_getElem (h.lists.length_eq ▸ hi), h.lists.get hi _⟩
theorem list_lt (h : IsParty P A M) {i o} (e : M.lists[i]? = some o) : ∃ hi : i < P.lists.val.length, IsList P.lists.val[i] o := by
  have hi : i < P.lists.val.length := h.lists.length_eq ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨o', e', hl⟩ := list_at h hi
  exact ⟨hi, Option.some.inj (e'.symm.trans e) ▸ hl⟩
theorem forall₂_set {α β : Type} {R : α → β → Prop} {a b} (h : List.Forall₂ R a b) (i : ℕ) {x y} (r : R x y) : List.Forall₂ R (a.set i x) (b.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons p q ih => cases i; exacts [.cons r q, .cons p (ih _)]
theorem forall₂_erase {α β : Type} {R : α → β → Prop} {a b} (h : List.Forall₂ R a b) (i : ℕ) : List.Forall₂ R (a.eraseIdx i) (b.eraseIdx i) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons p q ih => cases i; exacts [q, .cons p (ih _)]
theorem names_eq {l o} (h : IsList l o) : o.coin = ident l.coin ∧ o.positions = Desk.pairs l.positions.val ∧ o.born = l.born.val := by
  obtain ⟨s, ch, pt, pk, nm, rfl, -⟩ := view_of h
  exact ⟨rfl, rfl, rfl⟩
theorem byteIn_at (b : Slice U8) {i : ℕ} (h : i < b.val.length) : byteIn (bytes b.val) i = b.val[i].val := bytes_getD h
theorem orElse_ok {β : Type} {e : Abort} {x : Option β} {a} (h : orElse e x = .ok a) : x = some a := by cases x <;> cases h; rfl
theorem orElse_error {β : Type} {e e' : Abort} {x : Option β} (h : orElse e x = .error e') : x = none ∧ e' = e := by cases x <;> cases h; exact ⟨rfl, rfl⟩
theorem cast_byte (x : U8) : (UScalar.cast .Usize x).val = x.val := by scalar_tac
/-- Closing list number i shuts this list and leaves the others. -/
theorem close_lists (M : Memory) (i keep) : (M.close i keep).lists = M.lists.modify i Opened.shut := by
  unfold Memory.close
  rcases e : M.lists[i]? with _ | o
  · exact (List.modify_eq_self (List.getElem?_eq_none_iff.1 e)).symm
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simp [List.modify_eq_set_get _ hi]

variable [X : Ext]
theorem index_spec (b : Slice U8) (h : 2 ≤ b.val.length) : party.index b ⦃ r => r.val = number ((bytes b.val).take 2) ⦄ := by
  have := @usize_big
  unfold party.index
  refine ok_step (slice_index_eq b 0#usize (by simp; omega)) (ok_step rfl (ok_step (slice_index_eq b 1#usize (by simp; omega)) (ok_step rfl ?_)))
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a ha => spec_mono (Usize.add_spec (by scalar_tac)) fun r hr => ?_
  obtain ⟨x, y, t, e⟩ : ∃ x y t, b.val = x :: y :: t := by
    rcases hb : b.val with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | simp [hb] at h
  simp only [hr, ha, cast_byte, e]
  simp [number, Nat.ofDigits]
theorem hits_spec (x : frazil.view.Name) (first : Slice U8) (kind : U8) (i : Usize) (this : Bool) (h : first.val.length ≤ 64) {c : Prop} (hc : this = true ↔ c) :
    party.hits x first kind i this ⦃ r => (r = true ↔ Hits (bytes first.val, i.val) (kind.val = 3) c (ident x)) ⦄ := by
  unfold party.hits
  refine spec_bind (stocks_holds.2.2.2.2.1 _ first h) fun b hb => ?_
  split_ifs <;> simp_all [Hits, ident, UScalar.eq_equiv]
theorem find_spec (h : IsParty P A M) (b : Slice U8) (hb : 10 ≤ b.val.length) : Party.find P b ⦃ r => r.map (·.val) = M.find (bytes b.val) ⦄ := by
  unfold Party.find Party.find_loop Memory.find
  generalize hp : (fun o : Opened => decide (Hits _ False True o.coin)) = p
  refine index_loop _ (fun k (r : Option Usize) => r.map (·.val) = (M.lists.take k).findIdx? p) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e q
    have hi : i.val < P.lists.val.length := by simpa using hi
    obtain ⟨o, eo, hl⟩ := list_at h hi
    have lt : i.val < M.lists.length := h.lists.length_eq ▸ hi
    simp only [Party.find_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi]
    rw [List.take_add_one, eo, List.findIdx?_append, ← q]
    rcases r with _ | r
    · refine ite_spec (fun _ => spec_bind (slice_head b _ (by simp; omega)) fun s es => spec_bind (slice_tail b _ (by simp; omega)) fun t et =>
        spec_bind (index_spec t (by simp [et]; omega)) fun k hk => spec_bind (hits_spec _ s _ k _ (by simp [es]) (c := True) (by simp)) fun c hc => ?_) fun c => absurd rfl c
      have : p o = c := by
        rw [← hp, Bool.eq_iff_iff, hc, es, hk, et, ← (names_eq hl).1, decide_eq_true_iff]; simp [shortIn, bytes_take, bytes_drop]
      split <;> rename_i z <;> refine (spec_ok _).2 ⟨_, rfl, ?_⟩ <;> simp [List.findIdx?_cons, this, z, Nat.min_eq_left lt.le]
    · exact ite_spec (fun c => nomatch c) fun _ => (spec_ok _).2 ⟨_, rfl, rfl⟩
  · intro it it' r e q
    simp only [Party.find_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h.lists.length_eq])] at q⟩
theorem find_lt {b i} (e : M.find b = some i) : i < M.lists.length := (List.findIdx?_eq_some_iff_getElem.1 e).1

theorem leave_spec (h : Holder) (st : stock.Stock) (x : frazil.view.Name × frazil.view.Name) (frees : Bool) :
    party.leave h st x frees ⦃ r => let k := if frees then some stock.Mark.Free else none
      r.val = (Shelf.markAttempt st.val (ident x.1) k).markKit (ident x.2) (if Shelf.kitMark st.val (ident x.2) = some .Masked then none else k) ⦄ := by
  obtain ⟨a, k⟩ := x
  obtain ⟨u, e⟩ := shift_ok 23#i32 (by simp)
  unfold party.leave
  refine ok_step (a := if frees then some stock.Mark.Free else none) (by split <;> rfl) ?_
  simp only [uncurry_apply_pair, rule.KIT_MARK, e, holds_eq, bind_tc_ok, if_true]
  refine spec_bind ((stocks_holds.2.2.2.2.2 st).2.1 k).2.2.1 fun o eo => spec_bind (stocks_holds.2.1 o .Masked) fun b hb =>
    ok_step (a := if Shelf.kitMark st.val (ident k) = some .Masked then none else if frees then some stock.Mark.Free else none) (by split <;> simp_all) ?_
  exact spec_bind (((stocks_holds.2.2.2.2.2 st).2.1 a).2.2.2 _).1 fun s es => spec_mono (((stocks_holds.2.2.2.2.2 s).2.1 k).2.2.2 _).2 fun r hr => by rw [hr, es]
/-- The word for a first kept position, or for none. -/
def Keeps' (k : Usize) (keep : Option ℕ) : Prop := ∀ i < Usize.max, k.val ≤ i ↔ ∃ a ∈ keep, a ≤ i
theorem keeps_none : Keeps' party.NONE none := fun i hi => by simp [party.NONE]; omega
theorem close_spec (h : IsParty P A M) (i k : Usize) {keep} (hi : i.val < M.lists.length) (hk : Keeps' k keep) :
    Party.close P i k ⦃ P' => IsParty P' A (M.close i.val keep) ∧ P'.used = P.used ⦄ := by
  have hi : i.val < P.lists.val.length := h.lists.length_eq ▸ hi
  obtain ⟨o, eo, hl⟩ := list_at h hi
  obtain ⟨f1, f2, f3, f4, -⟩ := fields h
  obtain ⟨u, e⟩ := shift_ok 20#i32 (by simp)
  unfold Party.close Memory.close
  simp only [index_eq _ i hi, bind_tc_ok, rule.HELD, e, holds_eq, eo, Option.elim_some, index_mut_eq _ i hi, uncurry_apply_pair]
  refine ok_step (a := P.lists.val[i.val].held) (by split <;> simp_all) (ok_step (a := if o.held then 0#usize else P.lists.val[i.val].positions.len)
    (by rw [held_eq hl]; split <;> rfl) (spec_bind (Pₘ := fun s : stock.Stock => s.val = if o.held then M.shelf else Memory.left o keep M.shelf) ?_ fun s es =>
    spec_bind (shut_spec hl) fun l' hl' => spec_bind (stocks_holds.2.2.2.2.2 s).2.2.2 fun s' es' => (spec_ok _).2 ⟨?_, rfl⟩))
  · unfold Party.close_loop Memory.left
    generalize hf : (fun (m : Shelf) (x : (Ident × Ident) × ℕ) => _) = f
    refine index_loop _ (fun n (s : stock.Stock) => s.val = (o.positions.zipIdx.take n).foldl f M.shelf) _ _ _ _ (by simp) f4.symm ?_ ?_
    · intro n it it' s hn en q
      have hn : n.val < P.lists.val[i.val].positions.val.length := by split at hn <;> simp_all
      simp only [Party.close_loop.body, en, bind_tc_ok, uncurry_apply_pair, index_eq _ i hi, index_eq _ n hn]
      refine spec_bind (leave_spec _ s _ _) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa [(names_eq hl).2.1, Desk.pairs] using hn), List.foldl_append, ← q, hr, ← hf]
      have := hk n.val (hn.trans_le P.lists.val[i.val].positions.property)
      simp [(names_eq hl).2.1, Desk.pairs, nums, this]
    · intro it it' s en q
      simp only [Party.close_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      split at q <;> rename_i c
      · simpa [c] using q
      · rwa [if_neg c, ← List.take_of_length_le (l := o.positions.zipIdx) (i := P.lists.val[i.val].positions.len.val) (by simp [(names_eq hl).2.1, Desk.pairs])]
  · have := update h P.holder P.salt P.ahead s' (v := P.lists.set i l') (by simpa using forall₂_set h.lists i.val hl') (es ▸ es')
    rwa [← f1, ← f2, ← f3] at this ⊢

/-- A loop that closes the lists that meet a test. -/
theorem closing (h : IsParty P A M) (body : Span × Party → Result (ControlFlow (Span × Party) Party)) (f : Memory → Opened × ℕ → Memory)
    (hf : ∀ N x, (f N x).lists = N.lists ∨ (f N x).lists = N.lists.modify x.2 Opened.shut)
    (hs : ∀ (i : Usize) it it' Q N o, nextOf it = ok (some i, it') → IsParty Q A N → N.lists[i.val]? = some o →
      body (it, Q) ⦃ r => ∃ Q', r = .cont (it', Q') ∧ IsParty Q' A (f N (o, i.val)) ∧ Q'.used = Q.used ⦄)
    (hd : ∀ it it' Q, nextOf it = ok (none, it') → body (it, Q) = ok (.done Q)) :
    loop body (⟨0#usize, P.lists.len⟩, P) ⦃ Q => IsParty Q A (M.lists.zipIdx.foldl f M) ∧ Q.used = P.used ⦄ := by
  refine index_loop _ (fun n Q => IsParty Q A ((M.lists.zipIdx.take n).foldl f M) ∧ Q.used = P.used ∧
    ∀ j, n ≤ j → ((M.lists.zipIdx.take n).foldl f M).lists[j]? = M.lists[j]?) _ _ _ _ (by simp) ⟨h, rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' Q hi e ⟨q1, q2, q3⟩
    have hi : i.val < M.lists.length := by simpa [h.lists.length_eq] using hi
    refine spec_mono (hs i it it' Q _ _ e q1 ((q3 _ le_rfl).trans (List.getElem?_eq_getElem hi))) fun r ⟨Q', a, b, c⟩ => ⟨Q', a, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_zipIdx, zero_add]
    refine ⟨b, c.trans q2, fun j hj => ?_⟩
    rcases hf ((M.lists.zipIdx.take i.val).foldl f M) (M.lists[i.val], i.val) with u | u <;> rw [u, ← q3 j (by omega)]
    exact List.getElem?_modify_ne _ _ (by dsimp only; omega)
  · rintro it it' Q e ⟨q1, q2, -⟩
    rw [hd it it' Q e, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h.lists.length_eq])] at q1, q2⟩

theorem names_spec {l o} (hl : IsList l o) (first : Slice U8) (kind : U8) (i : Usize) (h : first.val.length ≤ 64) :
    party.names l first kind i ⦃ r => (r = true ↔ Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 2) o.coin ∨ ∃ x ∈ o.positions,
      Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 0) x.1 ∨ Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 1) x.2) ⦄ := by
  unfold party.names party.names_loop
  rw [(names_eq hl).1, (names_eq hl).2.1]
  refine spec_bind (hits_spec _ first kind i _ h (c := kind.val = 2) (by simp [UScalar.eq_equiv])) fun out ho => ?_
  generalize hp : (fun x : Ident × Ident => Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 0) x.1 ∨ Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 1) x.2) = p
  refine index_loop _ (fun n (r : Bool) => r = true ↔ out = true ∨ ∃ x ∈ (Desk.pairs l.positions.val).take n, p x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro n it it' r hn e q
    have hn : n.val < l.positions.val.length := by simpa using hn
    obtain ⟨a, k, e0⟩ : ∃ u v, l.positions.val[n.val] = (u, v) := ⟨_, _, rfl⟩
    simp only [party.names_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ n hn, e0]
    refine spec_bind (hits_spec _ first kind i _ h (c := kind.val = 0) (by simp [UScalar.eq_equiv])) fun b hb =>
      spec_bind (hits_spec _ first kind i _ h (c := kind.val = 1) (by simp [UScalar.eq_equiv])) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [Desk.pairs] using hn)]
    simp only [Bool.or_eq_true, q, hb, hc, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc, ← hp, Desk.pairs,
      List.getElem_map, e0]
  · intro it it' r e q
    simp only [party.names_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [Desk.pairs]), ho, ← hp] at q⟩
theorem spend_spec (h : IsParty P A M) (first : Slice U8) (kind : U8) (i : Usize) (hf : first.val.length ≤ 64) :
    Party.spend P first kind i ⦃ P' => IsParty P' A (M.spend (bytes first.val, i.val) kind.val) ∧ P'.used = P.used ⦄ := by
  unfold Party.spend Party.spend_loop Memory.spend
  dsimp only
  refine spec_bind (closing h _ (fun N o => if Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 2) o.1.coin ∨ ∃ x ∈ o.1.positions,
      Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 0) x.1 ∨ Hits (bytes first.val, i.val) (kind.val = 3) (kind.val = 1) x.2 then N.close o.2 none else N)
    (fun N x => by split; exacts [.inr (close_lists ..), .inl rfl]) ?_ fun it it' Q e => by simp [Party.spend_loop.body, e])
    fun Q ⟨q1, q2⟩ => ?_
  · intro j it it' Q N o e q eo
    obtain ⟨hj, hl⟩ := list_lt q eo
    simp only [Party.spend_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ j hj]
    refine spec_bind (names_spec hl first kind i hf) fun b hb => ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (mt hb.2 c)], rfl⟩
    exact spec_bind (close_spec q j _ (q.lists.length_eq ▸ hj) keeps_none) fun Q' u => (spec_ok _).2 ⟨_, rfl, by rw [if_pos (hb.1 c)]; exact u.1, u.2⟩
  generalize List.foldl _ M _ = N at q1 ⊢
  obtain ⟨f1, f2, f3, f4, -⟩ := fields q1
  refine spec_bind ((stocks_holds.2.2.2.2.2 Q.stock).1 first hf) fun o eo => spec_bind (Pₘ := fun s : stock.Stock => s.val =
    (N.shelf.batch (bytes first.val)).elim N.shelf (N.shelf.spend · kind.val i.val)) ?_ fun s es => spec_bind (stocks_holds.2.2.2.2.2 s).2.2.2 fun s' es' =>
    (spec_ok _).2 ⟨?_, q2⟩
  · rw [f4, ← eo]
    rcases o with _ | b
    · exact (spec_ok _).2 rfl
    · exact ((stocks_holds.2.2.2.2.2 Q.stock).2.2.1 b _ (List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.1 eo.symm).1)).2 kind i
  · have := update q1 Q.holder Q.salt Q.ahead s' q1.lists (es ▸ es')
    rwa [← f1, ← f2, ← f3] at this ⊢

end Refine.FrazilRobust.Proof.Parties
