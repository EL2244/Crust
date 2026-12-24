import Refine.ChainLocked.Proof.Boards.Cards
/-! # Boards, and the walk along a chain -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii faults quorum epochOf IsLast)
open Refine.Chain (dig num toHeader toCommittee toProposal Formed)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be numberAt readTerms readCard newMembers vouchBody)
open Refine.RangeKeys (Wide Gives A64 sto sfrom srange vext aext sidx)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps

@[step] theorem board_clone_spec (b : record.Board) : record.Board.Insts.CoreCloneClone.clone b ⦃ r => r = b ⦄ := by
  simp [record.Board.Insts.CoreCloneClone.clone, bytes.bytes.Bytes.Insts.CoreCloneClone.clone, lift]
@[step] theorem board_empty_spec : record.Board.empty ⦃ r => boardOf r = .empty ⦄ := by
  simp [record.Board.empty, bytes.bytes.Bytes.new, boardOf, Board.empty, bytesOf]
theorem head_cases (x : Slice U8) : x.val = [] ∧ core.slice.Slice.is_empty x = ok true ∨
    ∃ k rest, x.val = k :: rest ∧ core.slice.Slice.is_empty x = ok false ∧ Slice.index_usize x 0#usize = ok k := by
  rcases e : x.val with _ | ⟨k, rest⟩
  · exact .inl ⟨rfl, by simp [core.slice.Slice.is_empty, e]⟩
  · exact .inr ⟨k, rest, rfl, by simp [core.slice.Slice.is_empty, e], by simp [Slice.index_usize, e]⟩
theorem bytes_eq_nil {l : List U8} : bytes l = [] ↔ l = [] := by cases l <;> simp

variable {S : Suite} {O : Oracles} {R : Relay} [X : Ext] (U : Runs X S O R) (b : record.Board)
  (K : chain_core.committee.Committee) (h : Formed K.members.val) (d : A48)
include U h

theorem carded_spec (e : U64) (he : e.val + 1 < 2 ^ 64) (x : Slice U8) (hx : Small x.val) : b.carded K d e x ⦃ r =>
    r.map boardOf = (vouched S O (toCommittee K) (dig d) (e.val + 1) (quorum (toCommittee K).length) (bytesOf x)).map
      fun r => { boardOf b with next := (bytesOf x).take r.1 } ⦄ := by
  have h1 := h.1
  unfold record.Board.carded
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have ln : K.members.val.length = n.val := by simp [hn, toCommittee]
  step as ⟨q, hq⟩
  step with vouched_spec U K h d i q (by rw [hq, quorum]; omega) x hx as ⟨o, ho, hl⟩
  rw [← hn, ← hq, ← hi, ← ho]
  rcases o with _ | ⟨a, z⟩
  · simp
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (sto x a (hl _ rfl)) fun s ⟨hs, _⟩ => ?_
  step as ⟨c, hc⟩
  step as ⟨b1, hb1⟩
  simp [boardOf, hb1, hc, bytesOf, hs, bytes_take]

theorem ended_spec (x : Slice U8) : b.ended K d x ⦃ r => r.map boardOf =
    if Retires S (toCommittee K) (dig d) (boardOf b).running (bytesOf x) then some { boardOf b with retired := true } else none ⦄ := by
  have h1 := h.1
  have h2 := h.2.1
  have := usize_big
  unfold record.Board.ended Retires
  step as ⟨n, hn⟩
  have ln : K.members.val.length = n.val := by simp [hn, toCommittee]
  step as ⟨f, hf⟩
  have : f.val < n.val := by rw [hf, faults]; omega
  step as ⟨c, hc⟩
  step as ⟨s, hs⟩
  step with tab_of_spec as ⟨t, ht⟩
  rw [← hn, ← hf, ← hc]
  rw [hs, tabOf] at ht
  rcases t with _ | t
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine (spec_ok _).2 (by rw [if_neg fun w => by rw [if_neg (c := (bytesOf b.running).length < 64) (not_lt.2 w.1)] at ht; cases ht]; rfl)
  have l : 64 ≤ (bytesOf b.running).length := by by_contra n; rw [if_pos (by omega)] at ht; cases ht
  rw [if_neg (by omega)] at ht
  have ht : bytes t.val = (bytesOf b.running).take 64 := Option.some.inj ht
  simp only [branch_some, bind_tc_ok]
  step with retirement_spec as ⟨body, hb⟩
  have lb : body.val.length = 65 := by simpa using congrArg List.length hb
  step with Refine.Chain.list_size_spec n c (by omega) (by omega) as ⟨z, hz⟩
  have hz : Setting.listLen ⟨n.val⟩ c.val = z.val := hz.symm
  simp only [hz]
  split
  swap
  · exact (spec_ok _).2 (by rw [if_neg fun w => by have := w.2.1; simp at this; scalar_tac]; rfl)
  refine spec_bind (sto x z (by scalar_tac)) fun u ⟨hu, _⟩ => ?_
  step with Refine.Chain.list_check_spec U.chain K d body.deref c u h (by simp; omega) as ⟨p, hp, _⟩
  rw [deref_val, hb, ht, hu, bytes_take] at hp
  split
  · step as ⟨b1, hb1⟩
    rw [if_pos ⟨l, by simp; scalar_tac, hp.1 ‹_›⟩, hb1]; rfl
  · exact (spec_ok _).2 (by rw [if_neg fun w => ‹¬ p = true› (hp.2 w.2.2)]; rfl)

theorem apply_spec (e : U64) (he : e.val + 1 < 2 ^ 64) (x : Slice U8) (hx : Small x.val) : b.apply K d e x ⦃ r =>
    r.map boardOf = (boardOf b).apply S O (toCommittee K) (dig d) e.val (bytesOf x) ⦄ := by
  unfold record.Board.apply
  rcases head_cases x with ⟨ex, e0⟩ | ⟨k, rest, ex, e0, i0⟩
  · simp [Board.apply, bytesOf, ex]
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (sfrom x 1#usize (by simp [ex]))
  have hs : s.val = rest := by simpa [ex] using hs
  have small : Small s.val := by rw [hs]; unfold Small at hx ⊢; simp [ex] at hx; omega
  have kv (c : U8) : k = c ↔ byte k = byte c := byte_injective.eq_iff.symm
  have tail := ended_spec U b K h d s
  simp only [e0, i0, es, bind_tc_ok, bytes.bytes.Bytes.is_empty, record.NOTHING, record.CARD, record.RETIREMENT, kv, Bool.false_eq_true, if_false,
    show bytesOf x = byte k :: bytesOf s by simp [bytesOf, ex, hs], Board.apply, show byte 0#u8 = 0 from rfl, show byte 1#u8 = 1 from rfl,
    show byte 2#u8 = 2 from rfl, List.isEmpty_iff, boardOf, ne_eq, bytesOf, bytes_eq_nil] at tail ⊢
  by_cases c0 : byte k = 0
  · simp only [c0, if_true]
    step as ⟨b1, hb1⟩
    rw [hb1]; rfl
  by_cases c1 : byte k = 1
  · by_cases n : b.next.val = []
    · simp only [c1, n, if_true, and_self]
      exact carded_spec U b K h d e he s small
    · simp [c1, n]
  by_cases c2 : byte k = 2 <;> by_cases r : b.running.val = [] <;> cases t : b.retired <;> simp [c0, c1, c2, r] at tail ⊢
  exact tail

theorem after_spec (L : U64) (hd : chain_core.header.Header) (hL : 2 ≤ L.val) (x : Slice U8) (hx : Small x.val) : b.after L K hd x ⦃ r =>
    r.map (fun y => (boardOf y.1, y.2)) = (boardOf b).after S O L.val (toCommittee K) (toHeader hd) (bytesOf x) ⦄ := by
  unfold record.Board.after Board.after
  step as ⟨l, hl⟩
  rw [show (toHeader hd).height.val = hd.height.val from rfl]
  split
  · rw [if_neg (not_not.2 (hl.1 ‹_›))]
    rcases head_cases x with ⟨ex, e0⟩ | ⟨k, rest, ex, e0, i0⟩
    · simp [bytesOf, ex]
    simp only [e0, i0, bind_tc_ok, record.NOTHING, bytesOf, ex, bytes_cons, List.head?_cons, Bool.false_eq_true, if_false]
    by_cases c : k = 0#u8
    · subst c
      rw [if_neg (by simp), if_neg (c := some (byte 0#u8) ≠ some 0) (by decide)]
      step as ⟨t, ht⟩
      split
      · step as ⟨z, hz⟩
        simp [hz, ht.1 ‹_›]
      · step as ⟨n, hn⟩
        step as ⟨z, hz⟩
        simp only [boardOf, Board.empty, Board.mk.injEq] at hz
        simp [boardOf, hz, hn, mt ht.2 ‹_›]
    · rw [if_pos (by simpa using c), if_pos (c := some (byte k) ≠ some 0) fun w => c (byte_injective (Option.some.inj w))]
      simp
  · rw [if_pos (mt hl.2 ‹_›)]
    step as ⟨e, he⟩
    have : e.val + 1 < 2 ^ 64 := by
      have : hd.height.val / L.val ≤ hd.height.val / 2 := Nat.div_le_div_left hL (by norm_num)
      rw [he, epochOf]; scalar_tac
    step with apply_spec U b K h hd.domain e this x hx as ⟨o, ho⟩
    rw [← he, show (toHeader hd).domain = dig hd.domain from rfl, ← ho]
    rcases o with _ | c
    · simp
    simp only [branch_some, bind_tc_ok, bytes.bytes.Bytes.is_empty]
    by_cases r : c.running.val = [] <;> cases t : c.retired <;> simp [r, t, boardOf, bytesOf, bytes_eq_nil]

omit U h X
theorem boards (S O R) : Boards S O R := fun U d e x hx =>
  ⟨spec_mono (note_spec d e) fun _ h => h.1, fun p hp => spec_mono (message_spec U.wide d p hp) fun _ h => h.1, tab_of_spec x,
    served_spec x, fun n => recorded_spec U.wide n d e x hx, max_record_spec, fun k _ L h v p hk => is_final_spec U k L h v p hk x,
    fun K h => ⟨fun _ _ hy => members_spec U hy K h d, fun c hc => spec_mono (vouched_spec U K h d e c hc x hx) fun _ h => h.1,
      keys_new_spec U K h d e x hx, fun b => ⟨fun he => apply_spec U b K h d e he x hx, fun L hd hL => after_spec U b K h L hd hL x hx⟩⟩⟩

theorem walks (S O R) : Walks S O R := by
  intro X U L l hL hl
  induction l with
  | nil =>
    unfold walk
    step as ⟨b, hb⟩
    simp [along, hb]
  | cons x l ih =>
    unfold walk
    refine spec_bind (ih fun y hy => hl y (List.mem_cons_of_mem _ hy)) fun r hr => ?_
    rw [List.map_cons, along, ← hr]
    rcases r with _ | b
    · simp
    · exact after_spec U b.1 x.1 (hl x List.mem_cons_self).1 L x.2.1 hL x.2.2 (hl x List.mem_cons_self).2

end Refine.ChainLocked
