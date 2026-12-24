import Refine.Freshet.Proof.Game.Voted
import Refine.Freshet.Proof.Game.Steps
import Refine.Freshet.Proof.Holding
/-! # The two votes -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {C : Calls Y} {g : Y.Table} {a : Rho × Mat} {k : Pairs Y} {x : setting.Setting}
section Moved
variable {s : State Y} {t : Notes Y} {m : Views.State Y.St} {i : Party Y} {T : table.Table} {h h' : holding.Holding} {n : Note Y}
/-- Either no vote can be asked of party i, or the three states hold its values. -/
theorem Rel.cases (r : Rel C g a k s t m) (i : Party Y) : (s.members = none ∧ t.members = none) ∨ ∃ l, s.members = some l ∧
    t.members = some (membersOf l) ∧ ((s.held i = none ∧ t.held i = none) ∨
      ∃ T h n, s.held i = some (T, h) ∧ t.held i = some n ∧ HeldRel C g a m i T h n) := by
  have tie := r.tied i
  rcases es : s.members with _ | l
  · exact .inl ⟨rfl, by rw [← r.members, es]; rfl⟩
  refine .inr ⟨l, rfl, by rw [← r.members, es]; rfl, ?_⟩
  rcases e : s.held i with _ | ⟨T, h⟩ <;> rcases e' : t.held i with _ | n <;> rw [e, e'] at tie
  · exact .inl ⟨rfl, rfl⟩
  · exact tie.elim
  · exact tie.elim
  · exact .inr ⟨T, h, n, rfl, rfl, tie⟩
/-- The relation after party i has voted. -/
theorem Rel.voted (r : Rel C g a k s t m) {n' v1 v3 V S} (hn : t.held i = some n) (hT : n'.T = n.T)
    (others : ∀ j ≠ i, v1 j = m.v1 j ∧ v3 j = m.v3 j) (kept : ∀ p u, m.v1 i p = some u → v1 i p = some u)
    (held : HeldRel C g a { m with v1, v3 } i T h n') (sub : s.votes ⊆ V)
    (votes : ∀ p M, ((∃ u, v1 i p = some (M, u)) → (i, false, M) ∈ V) ∧ (v3 i p = some M → (i, true, M) ∈ V))
    (signed : ∀ j b, (j, b) ∈ S → (j, b) ∈ t.signed ∨ j = i ∧ ∃ l ∈ t.members, ∃ p M d c, v1 i p = some (M, d, c) ∧
      n.T.placeOf M = .ok p ∧ d = g (.g (.digest (n.T.tab ++ M))) ∧ b = stringOf l i (statement n.T.tab (.ofFn c) M))
    (sent : ∀ j b M, (j, b, M) ∈ V → (j, b, M) ∈ s.votes ∨ j = i ∧ ∃ u ∈ n'.sent b (Y.view M), u.1 = M)
    (marks : ∀ b p, (∀ u ∈ n.sent b p, u ∈ n'.sent b p) ∧
      (n.sent b p = none → (n.marks b)[p]! = plain → n'.sent b p = none ∧ (n'.marks b)[p]! = plain)) :
    Rel C g a k { s with held := update s.held i (some (T, h)), votes := V }
      { t with held := update t.held i (some n'), signed := S } { m with v1, v3 } :=
  { r with
    shaped := held.laid.shaped
    held := r.held_keep (m' := { m with v1, v3 }) (x := (T, h)) rfl rfl rfl (fun j e => ⟨rfl, others j e⟩) held
    votes := fun j p M => by
      by_cases e : j = i
      · subst e; exact votes p M
      · dsimp only; rw [(others j e).1, (others j e).2]
        exact ⟨fun c => sub ((r.votes j p M).1 c), fun c => sub ((r.votes j p M).2 c)⟩
    signed := fun j b hb hr => by
      rcases signed j b hb with old | ⟨rfl, l, hl, new⟩
      · obtain ⟨l, hl, u, hu, c⟩ := r.signed j b old hr
        by_cases e : j = i
        · subst e
          cases hn.symm.trans hu
          exact ⟨l, hl, n', by dsimp only; rw [update_self]; rfl,
            hT ▸ c.imp id fun ⟨p, M, d, c, e, q⟩ => ⟨p, M, d, c, kept _ _ e, q⟩⟩
        · exact ⟨l, hl, u, by dsimp only; rw [update_of_ne e]; exact hu, by dsimp only; rw [(others j e).1]; exact c⟩
      · exact ⟨l, hl, n', by dsimp only; rw [update_self]; rfl, .inr (hT ▸ new)⟩
    sent := fun j b M c => by
      rcases sent j b M c with old | ⟨rfl, new⟩
      · obtain ⟨u, hu, w, hw, q⟩ := r.sent j b M old
        by_cases e : j = i
        · subst e
          cases hn.symm.trans hu
          exact ⟨n', update_self .., w, (marks _ _).1 w hw, q⟩
        · exact ⟨u, (update_of_ne e ..).trans hu, w, hw, q⟩
      · exact ⟨n', update_self .., new⟩
    plains := fun j b p c => by
      obtain ⟨u, hu, q⟩ := r.plains j b p c
      by_cases e : j = i
      · subst e
        cases hn.symm.trans hu
        exact ⟨n', update_self .., (marks _ _).2 q.1 q.2⟩
      · exact ⟨u, (update_of_ne e ..).trans hu, q⟩ }
/-- A Rust holding with the values of the note is the table's own. -/
theorem HeldRel.again (H : HeldRel C g a m i T h n) (own : Own T h') {marks} (e : holdingOf h' = holds m i n.o n.T marks) :
    h'.tab = T.tab ∧ HoldingGood (tableOf T) h' := by
  have : h'.tab = T.tab := Std.Array.ext _ _ (bytes_injective ((congrArg Holding.tab e).trans (congrArg Table.tab H.table).symm))
  exact ⟨this, own this⟩
/-- A first vote keeps the rule on marks. -/
theorem HeldRel.cast_marked (H : HeldRel C g a m i T h n) {final p M v vote l} (e : n.T.placeOf M = .ok p)
    (hm : mark (n.marks final) p v = .ok l) (b q u)
    (hu : update n.sent final (update (n.sent final) p (some (M, v, vote))) b q = some u) :
    n.T.placeOf u.1 = .ok q ∧ ((update n.marks final l b)[q]! = zeros 64 → u.2.1 = zeros 64) := by
  by_cases eb : b = final
  · subst eb
    rw [update_self] at hu ⊢
    by_cases eq : q = p
    · subst eq; rw [update_self] at hu; cases hu; exact ⟨e, (mark_set hm).1⟩
    · rw [update_of_ne eq] at hu; rw [(mark_set hm).2 q eq]; exact H.marked b q u hu
  · rw [update_of_ne eb] at hu ⊢; exact H.marked b q u hu
/-- A first vote keeps the votes that were sent and the marks of plain votes. -/
theorem cast_kept {final p v l w} (hm : mark (n.marks final) p v = .ok l) (new : n.sent final p = none)
    (free : ¬ (n.marks final)[p]! = plain) (b q) :
    (∀ u ∈ n.sent b q, u ∈ update n.sent final (update (n.sent final) p (some w)) b q) ∧ (n.sent b q = none →
      (n.marks b)[q]! = plain → update n.sent final (update (n.sent final) p (some w)) b q = none ∧
        (update n.marks final l b)[q]! = plain) := by
  by_cases eb : b = final
  · subst eb
    rw [update_self, update_self]
    by_cases eq : q = p
    · subst eq; exact ⟨fun u c => (nomatch new.symm.trans c), fun _ c => (free c).elim⟩
    · rw [update_of_ne eq, (mark_set hm).2 q eq]; exact ⟨fun _ => id, And.intro⟩
  · rw [update_of_ne eb, update_of_ne eb]; exact ⟨fun _ => id, And.intro⟩
/-- The relation after party i has sent a vote again. -/
theorem Rel.again (r : Rel C g a k s t m) (hn : t.held i = some n) (H : HeldRel C g a m i T h n) (own : Own T h') {final p l u}
    (sent : n.sent final p = some u) (hm : mark (n.marks final) p u.2.1 = .ok l)
    (e : holdingOf h' = holds m i n.o n.T (update n.marks final l)) {M} (hM : u.1 = M) {S}
    (signed : ∀ j b, (j, b) ∈ S → (j, b) ∈ t.signed ∨ j = i ∧ ∃ l ∈ t.members, ∃ p M d c, m.v1 i p = some (M, d, c) ∧
      n.T.placeOf M = .ok p ∧ d = g (.g (.digest (n.T.tab ++ M))) ∧ b = stringOf l i (statement n.T.tab (.ofFn c) M)) :
    Rel C g a k { s with held := update s.held i (some (T, h')), votes := (i, final, M) :: s.votes }
      { t with signed := S } m := by
  rw [mark_again hm (H.marked _ _ _ sent).2, update_eq_self] at e
  have := r.voted (T := T) (h := h') (v1 := m.v1) (v3 := m.v3) (V := (i, final, M) :: s.votes) hn rfl (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => id) { H with own := (H.again own e).2, tab := (H.again own e).1, holding := e } (List.subset_cons_self ..)
    (fun p M => ⟨fun c => .tail _ ((r.votes i p M).1 c), fun c => .tail _ ((r.votes i p M).2 c)⟩) signed
    (fun j b M' c => (List.mem_cons.1 c).symm.imp id fun c => by
      cases c; exact ⟨rfl, u, by rw [← hM, (H.laid.place (H.marked _ _ _ sent).1).1]; exact sent, hM⟩)
    fun _ _ => ⟨fun _ => id, And.intro⟩
  rwa [← hn, update_eq_self] at this
/-- The vote that a party sends first in a view is the one that the note keeps. -/
theorem cast_sent (L : Laid a m n.T) {final M p v vote} (e : n.T.placeOf M = .ok p) (j b M')
    (c : (j, b, M') ∈ (i, final, M) :: s.votes) : (j, b, M') ∈ s.votes ∨
      j = i ∧ ∃ u ∈ update n.sent final (update (n.sent final) p (some (M, v, vote))) b (Y.view M'), u.1 = M' :=
  (List.mem_cons.1 c).symm.imp id fun c => by
    cases c; exact ⟨rfl, (_, v, vote), by rw [(L.place e).1, update_self, update_self]; rfl, rfl⟩
/-- After a meeting, the two games need not agree. -/
theorem coupled_met (p : PMF (Said × State Y)) :
    Coupled (fun u (v : (Said × Notes Y) × Views.State Y.St) => v.1.2.Stopped ∨ u.1 = v.1.1 ∧ Rel C g a k u.2 v.1.2 v.2) 1 0 p
      (below g a k (pure (none, { t with met := True })) m) :=
  Coupled.of_forall _ fun v hv _ => by rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact .inl (.inr trivial)
/-- The code signs the statement of a vote. -/
theorem fixed_statement (C : Calls Y) (a : Rho × Mat) (ok : Y.Ok) (hw : Wide) (good : TableGood T) (l : members.Members) {M : Slice U8}
    (len : M.val.length < 2 ^ 60) (vote : Bytes) (s' : State Y) :
    Common.fixed g (step (vec (vote.take 32) >>= fun c => .Ok <$> notarization.statement T.tab c.deref M) s fun body =>
      signs k l i body vote s') = (Common.fixed g (onH (Y.K.sign (k i).2 (stringOf (membersOf l) i
        (statement (tableOf T).tab (vote.take 32) (bytes M.val)))))).map fun σ => (some (.ok (vote, σ)), s') := by
  have short : (vote.take 32).length ≤ 32 := List.length_take_le ..
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (vec_spec (vote.take 32) (by unfold Wide at hw; omega))
  have lc : c.val.length ≤ 32 := by rwa [← bytes_length, hc]
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (((notarizations (C.O g a) _ (X := C.X (C.O g a)) _ ⟨hw, C.runs g a, good.setting⟩).1 M c.deref
    (by unfold Short; omega)).2.2 T.tab (by unfold Short; rw [deref_val]; omega))
  rw [deref_val, hc] at hb
  have tab : T.tab.val.length = 64 := T.tab.property
  rw [step_ok (y := b) (by rw [ec, bind_tc_ok, eb]; exact map_pure ..), fixed_signs ok hw g k l i b (by
    rw [← bytes_length, hb]; simp only [statement, List.length_append, bytes_length, List.length_singleton, tab]; omega), hb]
  rfl
end Moved

theorem follows_notarize (hw : Wide) (i M) : Follows C g a k x (.notarize i M) := fun s t m r => by
  let X : Ext := C.X (C.O g a)
  rw [host, relay]
  obtain ⟨e1, e2⟩ | ⟨l, e1, e2, ⟨e3, e4⟩ | ⟨T, h, n, e3, e4, H⟩⟩ := r.cases i
  · simp only [e1, e2]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  · simp only [e1, e2, e3, e4]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  simp only [e1, e2, e3, e4]
  by_cases len : M.val.length < 2 ^ 60
  swap
  · rw [if_neg len, if_neg fun c => len c.2]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  rw [if_pos len, if_pos ⟨r.running, len⟩]
  obtain ⟨⟨res, h'⟩, er, post⟩ := spec_imp_exists (((((votes (C.O g a)).2.2 T hw (C.runs g a) H.good).2 h
    fun _ => H.own).2 M (by unfold Short; omega)).1)
  rw [H.holding, H.table] at post
  rcases e : n.T.placeOf (bytes M.val) with k' | p
  · have no : (holds m i n.o n.T n.marks).notarize (C.O g a) n.T (bytes M.val) = .error k' := by
      simp only [Holding.notarize, Holding.on, holds, if_true, e]; rfl
    rw [no] at post
    rcases res with _ | k''
    · cases post.1
    obtain ⟨q, rfl⟩ := post
    cases q
    rw [stepOn_err er e3]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.1 (H.laid.ready.2 p (H.laid.place e).2.1)
  rw [H.laid.notarize (C.tables g a) n.marks e hΦ, first_base] at post
  dsimp only
  rw [below_bind, serve_askG, PMF.pure_bind, below_bind, serve_askG, PMF.pure_bind, cast]
  dsimp only
  obtain ⟨d, hd⟩ : ∃ d : Dig, d = g (.g (.digest (n.T.tab ++ bytes M.val))) := ⟨_, rfl⟩
  rw [← hd] at post ⊢
  rcases hm : mark (n.marks false) p (.ofFn d) with k' | marks <;> rw [hm] at post
  · rcases res with _ | k''
    · cases post.1
    obtain ⟨q, rfl⟩ := post
    cases q
    rw [stepOn_err er e3]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  rcases res with vote | _
  swap
  · cases post.1
  obtain ⟨q, own⟩ := post
  obtain ⟨q1, q2⟩ := Prod.mk.inj (Except.ok.inj q)
  rw [stepOn_ok er, fixed_statement C a r.ok hw H.good l len, ← show _ = bytes vote.val from q1, H.table]
  have old := H.first p
  rcases sent : n.sent false p with _ | u <;> rw [sent] at old <;> dsimp only
  · by_cases free : (n.marks false)[p]! = plain
    · rw [if_pos free]; exact coupled_met _
    rw [if_neg free, below_bind, serve_first C.base n.o H.laid H.honest H.tabs e hΦ old hd, PMF.pure_bind, below_askSign]
    refine coupled_maps _ fun σ => .inr ⟨rfl, r.voted (v3 := m.v3) e4 rfl (fun j c => ⟨update_of_ne c .., rfl⟩) (fun q u c => ?_)
      { H with
        own := (H.again own q2.symm).2, tab := (H.again own q2.symm).1, laid := { H.laid with shaped := { H.laid.shaped with } }
        holding := q2.symm, first := fun q => ?_, second := H.second, marked := H.cast_marked e hm }
      (List.subset_cons_self ..) (fun q M' => ⟨fun ⟨u, c⟩ => ?_, fun c => .tail _ ((r.votes i q M').2 c)⟩)
      (fun j b hb => ?_) (cast_sent H.laid e) (cast_kept hm sent free)⟩
    · rw [update_self, update_of_ne (by rintro rfl; cases old.symm.trans c), c]
    · simp only [update_self]
      by_cases c : q = p
      · subst c; simp only [update_self]; exact ⟨Φ, d, hΦ, e, hd, rfl, rfl, rfl⟩
      · simp only [update_of_ne c]; exact H.first q
    · rw [update_self] at c
      by_cases c' : q = p
      · subst c'; rw [update_self] at c; cases c; exact .head _
      · rw [update_of_ne c'] at c; exact .tail _ ((r.votes i q M').1 ⟨u, c⟩)
    · rcases List.mem_cons.1 hb with c | c
      · cases c; exact .inr ⟨rfl, _, e2, p, _, _, _, by rw [update_self, update_self], e, hd, by rw [← take_first]; rfl⟩
      · exact .inl c
  by_cases same : (u.1, u.2.1) = (bytes M.val, .ofFn d)
  swap
  · rw [if_neg same]; exact coupled_met _
  obtain ⟨s1, s2⟩ := Prod.mk.inj same
  obtain ⟨Φ', d', c1, -, c2, -, c3, c4⟩ := old
  cases hΦ.symm.trans c1
  rw [s1, ← hd] at c2
  subst c2
  rw [if_pos same, below_askSign, c3]
  refine coupled_maps _ fun σ => .inr ⟨rfl, r.again e4 H own sent (s2 ▸ hm) q2.symm s1 fun j b hb => ?_⟩
  rcases List.mem_cons.1 hb with c | c
  · cases c; exact .inr ⟨rfl, _, e2, p, _, _, _, s1 ▸ c4, e, hd, by rw [c3, take_first]⟩
  · exact .inl c
/-- An honest party whose statement under the note was signed has sent its notarize vote on this table with this check. -/
theorem Rel.vote_of_statement {s t m} (r : Rel C g a k s t m) {l} (hl : t.members = some l) {tab M : Bytes} (len : tab.length = 64)
    (noted : Noted Y M) {j : Party Y} {c : Fin 32 → Fin 256} (hj : (j, stringOf l j (statement tab (.ofFn c) M)) ∈ t.signed) :
    m.v1 j (Y.view M) = some (M, g (.g (.digest (tab ++ M))), c) := by
  obtain ⟨l', hl', n, hn, q⟩ := r.signed j _ hj ⟨statement tab (.ofFn c) M, by
    simp only [stringOf, Members.message, (r.listed l hl).1], .inl ⟨rfl, by
      rwa [statement, List.drop_left' (by simp only [List.length_append, List.length_singleton, len, List.length_ofFn])]⟩⟩
  cases hl.symm.trans hl'
  obtain ⟨-, q⟩ | ⟨_, -, -, ⟨-, z⟩ | ⟨_, _, n', -, z, H⟩⟩ := r.cases j
  · cases hl.symm.trans q
  · cases z.symm.trans hn
  cases z.symm.trans hn
  rcases q with q | ⟨p', M', d, c', q1, q2, q3, q4⟩
  · cases (List.cons.inj (body_of_string q)).1
  have := body_of_string q4
  simp only [statement, List.append_assoc, List.append_cancel_left_eq] at this
  obtain ⟨t1, this⟩ := List.append_inj this (len.trans H.laid.tab.symm)
  obtain ⟨t2, rfl⟩ := List.append_inj this (by rw [List.length_ofFn, List.length_ofFn])
  cases List.ofFn_injective t2
  rw [(H.laid.place q2).1, q1, q3, t1]
/-- A message with a place in the table of the session repeats the note. -/
theorem Laid.noted {m : Views.State Y.St} {T : Table} (h : Laid a m T) {M : Bytes} {p : ℕ} (e : T.placeOf M = .ok p) : Noted Y M := by
  rw [Table.placeOf, show T.terms.viewOf M = (Y.terms []).viewOf M by rw [h.terms]; rfl] at e
  rcases c : (Y.terms []).viewOf M with _ | v
  · rw [c] at e; cases e
  · exact ⟨v, c⟩

omit [Lock] in
/-- The signers of a list, as parties. -/
theorem listed_card {who : List ℕ} {c : ℕ} (h : Y.s.Rising who) (hc : who.length = c) :
    (Finset.univ.filter fun j : Party Y => j.val + 1 ∈ who).card = c := by
  rw [← hc, ← List.toFinset_card_of_nodup (h.1.imp ne_of_lt)]
  refine Finset.card_bij (fun j _ => j.val + 1) (fun j hj => List.mem_toFinset.2 (Finset.mem_filter.1 hj).2)
    (fun _ _ _ _ e => Fin.ext (Nat.succ_injective e)) fun u hu => ?_
  have := h.2 u (List.mem_toFinset.1 hu)
  have e : u - 1 + 1 = u := by omega
  exact ⟨⟨u - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm ▸ List.mem_toFinset.1 hu⟩, e⟩

/-- A notarization under the note that passes with no forgery has N - 2f honest votes. -/
theorem Rel.unfooled {s t m} (r : Rel C g a k s t m) {l} (hl : t.members = some l) {tab M : Bytes} (len : tab.length = 64)
    {who : List ℕ} (rise : Y.s.Rising who) (count : who.length = Y.s.t) {chk : Party Y → Fin 32 → Fin 256}
    (signed : ∀ j ∉ Y.C, j.val + 1 ∈ who → (j, stringOf l j (statement tab (.ofFn (chk j)) M)) ∈ t.signed) :
    Rel C g a k { s with fooled := s.fooled ∨ Noted Y M ∧ s.Few false M } t m :=
  { r with
    sound := by
      rintro (c | ⟨noted, few⟩)
      · exact r.sound c
      refine not_le.2 few (le_trans ?_ ((Finset.le_card_sdiff Y.C (Finset.univ.filter fun j : Party Y => j.val + 1 ∈ who)).trans
        (Finset.card_le_card fun j hj => ?_)))
      · rw [listed_card rise count, r.ok.2.1, Spec.Setting.t]; omega
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, (r.votes j _ M).1
        ⟨_, r.vote_of_statement hl len noted (signed j h2 (Finset.mem_filter.1 h1).2)⟩⟩ }

set_option maxRecDepth 4000 in
theorem follows_finalize (hw : Wide) (hx : SettingIs x Y.s) (i M b) : Follows C g a k x (.finalize i M b) := fun s t m r => by
  let X : Ext := C.X (C.O g a)
  rw [host, relay]
  obtain ⟨e1, e2⟩ | ⟨l, e1, e2, ⟨e3, e4⟩ | ⟨T, h, n, e3, e4, H⟩⟩ := r.cases i
  · simp only [e1, e2]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  · simp only [e1, e2, e3, e4]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  simp only [e1, e2, e3, e4]
  by_cases len : M.val.length < 2 ^ 60
  swap
  · rw [if_neg len, if_neg fun c => len c.2]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  rw [if_pos len, if_pos ⟨r.running, len⟩]
  have short : Short M.val := by unfold Short; omega
  obtain ⟨res, er, post⟩ := spec_imp_exists (((notarizations (C.O g a) _ x ⟨hw, C.runs g a, hx⟩).1 M b short).2.1 l
    (r.listed _ e2).2.2.1)
  split
  swap
  · next no =>
    rw [checkClaim_bad _ _ _ no] at post
    rcases res with _ | k'
    · cases post.1
    cases post
    rw [step_err er]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  next φ who h1 h2 =>
  obtain ⟨d, hd⟩ : ∃ d : Dig, d = g (.g (.digest ((bytes b.val).take 64 ++ bytes M.val))) := ⟨_, rfl⟩
  rw [checkClaim_read (C.tables g a) (r.listed _ e2).2.2.1 _ h1 h2 hd] at post
  generalize (fun e : Fin (Y.s.f + 1) => φ[e.val]!) = ψ at post ⊢
  obtain ⟨chk, hchk⟩ : ∃ chk : Party Y → Fin 32 → Fin 256, chk = fun j => g (.g (.check d j (Locks.evalRow ψ (Y.St.x j)))) := ⟨_, rfl⟩
  obtain ⟨f, ef, fresh⟩ := below_verifyAll C g a k (membersOf l) ((bytes b.val).drop Y.s.claimLen) who
    (fun j => statement ((bytes b.val).take 64) (.ofFn (chk j)) (bytes M.val)) t m
  rw [below_bind, serve_askG, PMF.pure_bind, ← hd, below_bind, serve_each g a k (v := chk) fun j => hchk ▸ serve_askG g a k _ m,
    PMF.pure_bind, below_bind, show Common.fixed g (Prog.serve (under a k) (verifyAll ..) m) = _ from ef, PMF.pure_bind]
  dsimp only
  rcases f with _ | f
  swap
  · rw [if_pos (.inl rfl)]; exact Coupled.of_forall _ fun v hv _ => by
      rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact .inl (.inl rfl)
  rw [show ({ t with forged := none } : Notes Y) = t by
    rw [← Option.not_isSome_iff_eq_none.1 fun c => r.running (.inl c)], if_neg r.running]
  simp only [← show ∀ j, chk j = _ from congrFun hchk] at post
  split at post
  swap
  · next no =>
    rcases res with _ | k'
    · cases post.1
    cases post
    rw [if_pos no, step_err er]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  next good =>
  rcases res with o | _
  swap
  · cases post
  obtain ⟨⟨rise, inside⟩, count, -, long⟩ := signers_some h2
  replace r := r.unfooled e2 (List.length_take_of_le (by
    rw [List.length_drop, Spec.Setting.listLen, Spec.Setting.claimLen] at long; omega)) ⟨rise, inside⟩ count
    fun j hc hj => fresh rfl j hc hj (good j hj)
  rw [if_neg (not_not.2 good), step_ok er, ← e1]
  replace e3 : ({ s with fooled := s.fooled ∨ Noted Y (bytes M.val) ∧ s.Few false (bytes M.val) } : State Y).held i = _ := e3
  generalize ({ s with fooled := s.fooled ∨ Noted Y (bytes M.val) ∧ s.Few false (bytes M.val) } : State Y) = s at r e3 ⊢
  obtain ⟨⟨res, h'⟩, er', post'⟩ := spec_imp_exists (((((votes (C.O g a)).2.2 T hw (C.runs g a) H.good).2 h
    fun _ => H.own).2 M short).2 o (post.2.trans (congrArg (·.n) (H.table ▸ H.laid.s)).symm))
  rw [H.holding, H.table, ← Except.ok.inj post.1] at post'
  have refused : ∀ k', (holds m i n.o n.T n.marks).finalize (C.O g a) n.T (bytes M.val)
      ⟨(bytes b.val).take 64, .ofFn d, .ofFn (g (.g (.salt d ψ))), bytes M.val⟩ = .error k' → res = .Err k' ∧ h' = h := fun k' no => by
    rw [no] at post'
    rcases res with _ | k''
    · cases post'.1
    · obtain ⟨q, rfl⟩ := post'; cases q; exact ⟨rfl, rfl⟩
  by_cases tab : (bytes b.val).take 64 ≠ n.T.tab
  · obtain ⟨rfl, rfl⟩ := refused .Table (by
      simp only [Holding.finalize, Holding.on, holds, if_true, Opened.challenge, ne_eq, not_true, if_false, if_pos tab]; rfl)
    rw [if_pos tab, stepOn_err er' e3]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  rw [if_neg tab]
  rw [not_not.1 tab] at hd fresh good refused post'
  rcases e : n.T.placeOf (bytes M.val) with k' | p
  · obtain ⟨rfl, rfl⟩ := refused k' (by
      simp only [Holding.finalize, Holding.on, holds, if_true, Opened.challenge, ne_eq, not_true, if_false, e]; rfl)
    rw [stepOn_err er' e3]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.1 (H.laid.ready.2 p (H.laid.place e).2.1)
  obtain ⟨key, hk, -⟩ := H.laid.key (H.laid.place e).2.1
  rw [H.laid.finalize (C.tables g a) n.marks e hΦ d _ hk, second_base] at refused post'
  dsimp only
  rw [below_bind, serve_askG, PMF.pure_bind, below_bind, r.keys]
  simp only [hk, Option.map_some, Option.getD_some]
  rw [show Common.fixed g (Prog.serve (under a k) (Common.digest askH _ _) m) = PMF.pure _ from rfl, PMF.pure_bind, below_bind,
    show Common.fixed g (Prog.serve (under a k) (Common.challengeOf askH _ _) m) = PMF.pure _ from rfl, PMF.pure_bind, cast]
  dsimp only
  obtain ⟨mu, hmu⟩ : ∃ mu : Bytes, mu = take 64 (g (.h (take 64 (g (.h (PK.of a key.t).encode)) ++
    Core.formatted (g (.g (.salt d ψ))) (bytes M.val)))) := ⟨_, rfl⟩
  rw [← hmu] at refused post' ⊢
  rcases hm : mark (n.marks true) p mu with k' | marks <;> rw [hm] at refused post'
  · obtain ⟨rfl, rfl⟩ := refused k' rfl
    rw [stepOn_err er' e3]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  rcases res with vote | _
  swap
  · cases post'.1
  obtain ⟨q, own⟩ := post'
  obtain ⟨q1, q2⟩ := Prod.mk.inj (Except.ok.inj q)
  rw [stepOn_ok er', ← show _ = bytes vote.val from q1]
  have old := H.second p
  rcases sent : n.sent true p with _ | u <;> rw [sent] at old <;> dsimp only
  · by_cases free : (n.marks true)[p]! = plain
    · rw [if_pos free]; exact coupled_met _
    rw [if_neg free, below_bind, hchk, serve_second C.base n.o H.laid H.honest H.tabs e hΦ old hd hk (listed_card ⟨rise, inside⟩ count)
      (fun j hj hc => ?_) (hmu ▸ rfl), PMF.pure_bind]
    · refine Coupled.pure (.inr ⟨rfl, r.voted (v1 := m.v1) e4 rfl (fun j c => ⟨rfl, update_of_ne c ..⟩) (fun _ _ => id)
        { H with
          own := (H.again own q2.symm).2, tab := (H.again own q2.symm).1, laid := { H.laid with shaped := { H.laid.shaped with } }
          holding := q2.symm, first := H.first, second := fun q => ?_, marked := H.cast_marked e hm }
        (List.subset_cons_self ..) (fun q M' => ⟨fun c => .tail _ ((r.votes i q M').1 c), fun c => ?_⟩) (fun _ _ => .inl)
        (cast_sent H.laid e) (cast_kept hm sent free)⟩)
      · simp only [update_self]
        by_cases c : q = p
        · subst c; simp only [update_self]; exact ⟨Φ, hΦ, trivial, hd ▸ rfl⟩
        · simp only [update_of_ne c]; exact H.second q
      · rw [update_self] at c
        by_cases c' : q = p
        · subst c'; rw [update_self] at c; cases c; exact .head _
        · rw [update_of_ne c'] at c; exact .tail _ ((r.votes i q M').2 c)
    · have := (Finset.mem_filter.1 hj).2
      rw [← show chk j = _ from congrFun hchk j, hd, ← (H.laid.place e).1]
      exact r.vote_of_statement e2 H.laid.tab (H.laid.noted e) (fresh rfl j hc this (good j this))
  by_cases same : (u.1, u.2.1) = (bytes M.val, mu)
  swap
  · rw [if_neg same]; exact coupled_met _
  obtain ⟨s1, s2⟩ := Prod.mk.inj same
  obtain ⟨Φ', c1, c2, c3⟩ := old
  cases hΦ.symm.trans c1
  rw [if_pos same, c3, s1, s2, ← hd]
  exact Coupled.pure (.inr ⟨rfl, r.again e4 H own sent (s2 ▸ hm) q2.symm s1 fun _ _ => .inl⟩)

end Refine.Freshet.Code
