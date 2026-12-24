import Refine.MoulinMajorityFull.Proof.CoordinatorCodeLand
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeSpec
open MoulinMajority moulin_majority_full.coordinator
open _root_.Rust MoulinMajority moulin_majority_full.coordinator moulin_majority_full.signer.session
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : _root_.MoulinMajority.Party G}
variable {ρ : Rels} {h : Session G} {α β : Type}

theorem u8Of_spec {x : ℕ} (hx : x < 256) : u8Of x ⦃ r => r.val = x ⦄ := by
  rw [u8Of, if_pos hx]; exact (spec_ok _).2 (Nat.mod_eq_of_lt hx)
theorem from_end {T : Type} (e : End) : ∃ x, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    error.Error.Insts.CoreConvertFromEnd (.Err e) = ok (.Err x) := by
  obtain ⟨x, hx⟩ : ∃ x, error.Error.Insts.CoreConvertFromEnd.from e = ok x := by
    unfold error.Error.Insts.CoreConvertFromEnd.from; repeat' split
    all_goals exact ⟨_, rfl⟩
  exact ⟨x, by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, hx]⟩
theorem party_eq (a b : U8) : Party.Insts.CoreCmpPartialEqParty.eq (.Old a) (.Old b) = ok (decide (a.val = b.val)) := by
  simp [Party.Insts.CoreCmpPartialEqParty.eq, Std.lift, core.cmp.impls.PartialEqU8.eq, UScalar.eq_equiv]
  exact fun h => (h rfl).elim
variable {P : List (_root_.MoulinMajority.Party G)}
def Placed (P : List (_root_.MoulinMajority.Party G)) (l : List signer.session.Party) : Prop := l.map pointOf = P.map G.point ∧ ∀ x ∈ l, x matches .Old _
theorem Placed.at {l} (e : Placed P l) {k} (hk : k < l.length) : ∃ (a : U8) (u : k < P.length), l[k] = .Old a ∧ a.val = G.point P[k] := by
  have ln : l.length = P.length := by simpa using congrArg List.length e.1
  have := e.2 _ (List.getElem_mem hk)
  have p : pointOf l[k] = G.point P[k] := by simpa [hk, ln ▸ hk] using congrArg (·[k]?) e.1
  cases q : l[k] with
  | Old a => exact ⟨a, ln ▸ hk, rfl, by simpa [q, pointOf] using p⟩
  | New a => simp [q] at this
theorem place_of_spec (s : Slice signer.session.Party) (e : Placed P s.val) (x : U8) : signer.session.place_of s (.Old x) ⦃ r =>
    match P.find? (G.point · = x.val) with | some j => ∃ p, r = .Ok p ∧ P[p.val]? = some j | none => r = .Err .NoSuchRun ⦄ := by
  have ln : s.val.length = P.length := by simpa using congrArg List.length e.1
  unfold signer.session.place_of place_of_loop
  refine Plan.scan_loop _ (fun k => ∀ j ∈ P.take k, G.point j ≠ x.val) _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' _ hk nx hr
    have hk : k.val < s.val.length := by simpa using hk
    obtain ⟨a, u, ea, pa⟩ := e.at hk
    simp only [place_of_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    rw [hy, ea, party_eq, bind_tc_ok]
    by_cases c : a.val = x.val
    · rw [if_pos (by simpa using c), spec_ok]
      have : P.find? (G.point · = x.val) = some P[k.val] := List.find?_eq_some_iff_getElem.2 ⟨by simp [← pa, c], k.val, u, rfl, fun m hm => by
        simpa using hr _ (List.mem_take_iff_getElem.2 ⟨m, by omega, rfl⟩)⟩
      rw [this]; exact ⟨k, rfl, List.getElem?_eq_getElem u⟩
    · rw [if_neg (by simpa using c), spec_ok]
      refine ⟨rfl, fun j m => ?_⟩
      rw [List.take_succ_eq_append_getElem u, List.mem_append, List.mem_singleton] at m
      exact m.elim (hr j) fun q => by rw [q, ← pa]; exact c
  · intro it nx hr
    simp only [place_of_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.find?_eq_none.2 fun j m => by simpa using hr j (by simpa [ln] using m)]
    trivial
theorem place_in (s : Slice signer.session.Party) (e : Placed P s.val) (nd : P.Nodup) {o} (pre : o <+: P) (x : U8) : signer.session.place_of s (.Old x) ⦃ r =>
    match o.find? (G.point · = x.val) with
    | some j => ∃ p, r = .Ok p ∧ o[p.val]? = some j | none => r = .Err .NoSuchRun ∨ ∃ p, r = .Ok p ∧ o.length ≤ p.val ⦄ := by
  obtain ⟨u, rfl⟩ := pre
  refine spec_mono (place_of_spec s e x) fun r k => ?_
  rw [List.find?_append] at k
  cases q : o.find? (G.point · = x.val) with
  | some j =>
    rw [q] at k
    obtain ⟨p, rfl, hp⟩ := k
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some q)
    have lt := (List.getElem?_eq_some_iff.1 hn).1
    obtain rfl : p.val = n := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hp).1 nd).1 (hp.trans (hn.symm.trans (List.getElem?_append_left lt).symm))
    exact ⟨p, rfl, hn⟩
  | none =>
    rw [q, Option.none_or] at k
    cases q' : u.find? (G.point · = x.val) <;> rw [q'] at k
    · exact .inl k
    · obtain ⟨p, rfl, hp⟩ := k
      refine .inr ⟨p, rfl, not_lt.1 fun lt => ?_⟩
      rw [List.getElem?_append_left lt] at hp
      exact List.find?_eq_none.1 q _ (List.mem_of_getElem? hp) (List.find?_some (p := fun a => decide (G.point a = x.val)) q')
theorem parties_at_spec (s : Slice signer.session.Party) (e : Placed P s.val) (few : P.length ≤ 128) (c : Slice Usize) {l : List (_root_.MoulinMajority.Party G)}
    (hl : l.Sublist P) (ec : nats c.val = l.map P.idxOf) : parties_at s c ⦃ v => v.val.map pointOf = l.map G.point ⦄ := by
  have ln : c.val.length = l.length := by simpa using congrArg List.length ec
  have ls : s.val.length = P.length := by simpa using congrArg List.length e.1
  have := hl.length_le
  unfold parties_at parties_at_loop
  refine Plan.span_loop _ (fun k (v : alloc.vec.Vec signer.session.Party) => v.val.map pointOf = (l.take k).map G.point) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' v _ hk nx hv
    have hk : k.val < l.length := by simpa [ln] using hk
    have vl : v.val.length = k.val := by simpa [hk.le] using congrArg List.length hv
    simp only [parties_at_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    have ep : p.val = P.idxOf l[k.val] := by simpa [nats, hp, ln, hk] using congrArg (·[k.val]?) ec
    have lt : p.val < P.length := ep ▸ List.idxOf_lt_length_of_mem (hl.subset (List.getElem_mem _))
    obtain ⟨a, u, ea, pa⟩ := e.at (ls ▸ lt)
    step as ⟨y, hy⟩
    step as ⟨v', hv'⟩
    rw [hv', List.map_append, hv, List.take_succ_eq_append_getElem hk, List.map_append, hy, ea]
    simp [pointOf, pa, ep]
  · intro it v nx hv
    simp only [parties_at_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simpa [ln] using hv
theorem take_loop_spec {Out} (s : signer.session.Session Out) (e : Placed P s.places.val) (few : P.length ≤ 128) (a b : Usize) (ha : a.val = 0)
    (v : alloc.vec.Vec link.Reply) (hb : b.val ≤ v.val.length) (hv : b.val ≤ P.length) :
    Session.take_loop ⟨a, b⟩ s v (.new _) ⦃ s' r => s' = s ∧
      r.val.map (fun y => (y.1.val, replyOf y.2)) = (P.map G.point).zip ((v.val.take b.val).map replyOf) ⦄ := by
  have ls : s.places.val.length = P.length := by simpa using congrArg List.length e.1
  unfold Session.take_loop
  refine Plan.span_loop (σ := alloc.vec.Vec link.Reply × alloc.vec.Vec (U8 × link.Reply)) _ (fun k y => y.1.val.length = v.val.length ∧ y.1.val.drop k = v.val.drop k ∧
    y.2.val.map (fun y => (y.1.val, replyOf y.2)) = (P.map G.point).zip ((v.val.take k).map replyOf)) _ a b (v, .new _) (by omega) (by simp [ha]) ?_ ?_
  · rintro k it it' ⟨w, r⟩ _ hk nx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have rl : r.val.length = k.val := by have := congrArg List.length h3; simp at this; omega
    obtain ⟨x, u, ex, px⟩ := e.at (k := k.val) (by omega)
    have wk : w.val[k.val]'(by omega) = v.val[k.val]'(by omega) := by
      have := congrArg (·[0]?) h2
      simp only [List.getElem?_drop, Nat.add_zero] at this
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some_inj] at this
    simp only [Session.take_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    rw [hy, ex]
    step as ⟨z, back, hz, hback⟩
    simp only [blank, alloc.sync.Arc.new, plain, bind_tc_ok, uncurry_apply_pair]
    step as ⟨r', hr'⟩
    refine ⟨by simp [hback, h1], ?_, ?_⟩
    · rw [hback, alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega), ← List.drop_drop, h2, List.drop_drop]
    · rw [hr', List.map_append, h3, List.take_succ_eq_append_getElem (by omega), List.map_append, hz, wk]
      conv_rhs => rw [← List.take_append_drop k.val (P.map G.point), List.zip_append (by simp; omega)]
      rw [List.drop_eq_getElem_cons (by simpa using u)]
      simp [px, List.take_take, List.zip_eq_zip_take_min (l₁ := P.map G.point), show k.val ≤ P.length from u.le, show k.val ≤ v.val.length by omega]
  · rintro it ⟨w, r⟩ nx ⟨-, -, h3⟩
    simp only [Session.take_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨rfl, h3⟩
theorem take_far [Rust.Ext] {A : coordinator.Coordinator} (e : CoordinatorIs ρ A h) {p : Usize} (far : h.t.partyList.length ≤ p.val) (d) : A.take p d = ok (.Err .NoRun, A) := by
  unfold Coordinator.take
  rw [goes_on, bind_tc_ok]
  have fl := e.round
  cases u : A.round <;> cases u' : h.round <;> rw [u, u'] at fl <;> cases fl
  · simp only [plain, bind_tc_ok, uncurry_apply_pair]; rw [← u]
  rename_i F M fl
  have tl : F.taken.val.length = h.t.partyList.length := by simp [fl.code.taken]
  have : F.take p d = ok (.Err .NoRun, F) := by unfold coordinator.Round.take; dsimp only; rw [if_pos (by scalar_tac)]
  simp only [plain, bind_tc_ok, uncurry_apply_pair, this, Bool.false_eq_true, if_false]
  rw [← u]
theorem show_far {A : coordinator.Coordinator} (e : CoordinatorIs ρ A h) {p : Usize} (far : h.t.partyList.length ≤ p.val) (d) : A.take_disclosure p d = ok (.Err .NoRun, A) := by
  unfold Coordinator.take_disclosure
  have a := e.inquiry
  cases u : A.inquiry <;> cases u' : h.inquiry <;> rw [u, u'] at a <;> cases a <;> try rfl
  rename_i B I a
  have tl : B.answered.val.length = h.t.partyList.length := by simp [a.answered]
  have : B.take p d = ok (.Err .NoRun, B) := by unfold replay.Inquiry.take; dsimp only; rw [if_pos (by scalar_tac)]
  simp only [bind_tc_ok, uncurry_apply_pair, this]
  rw [← u]
theorem complaint_far {A : coordinator.Coordinator} (e : CoordinatorIs ρ A h) {p : Usize} (far : h.t.partyList.length ≤ p.val) (d) : A.take_complaint p d = ok (.Err .NoRun, A) := by
  unfold Coordinator.take_complaint
  rw [goes_on, bind_tc_ok]
  split; · rfl
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Out.quorum_len e.group)
  simp only [plain, bind_tc_ok, is_batch e.group, if_true, en]
  rw [if_pos (by scalar_tac)]
variable [X : Rust.Ext]
omit X in
theorem ref_word {X : Tables} {S T U : Type} {call : S → U8 → Slice U8 → Result (T × S)} {read : T → U} {s x d} {q : Mo β} {R : U × S → β → Prop}
    (hw : System.Platform.numBits = 64) (hx : x < 256) (hd : d.length < 2 ^ 60)
    (u : ∀ (a : U8) (w : Slice U8), a.val = x → bytes w.val = d → Ref X (call s a w) q fun y b => R (read y.1, y.2) b) :
    Ref X (onWord call read s x d) q R := by
  unfold onWord
  refine ref_code (u8Of_spec hx) fun a ea => ref_code (vec_spec d (by simp [Usize.max, Usize.numBits, hw]; omega)) fun w ew l b rn cl => ?_
  exact spec_bind (u a _ ea (by simpa [alloc.vec.Vec.deref] using ew) l b rn cl) fun y k => (spec_ok _).2 k
omit X in
theorem Taken.done {A : coordinator.Coordinator} {r o} (e : CoordinatorIs ρ A h) (k : Taken ρ A h () r o) : CoordinatorIs ρ r.2 (o.getD (.error, h)).2 ∧ ((o.getD (.error, h)).2.t = h.t ∧ (o.getD (.error, h)).2.whole = h.whole) ∧
    (r.1 = .Ok () ∧ (o.getD (.error, h)).1 = .waits ∨ (∃ x, r.1 = .Err x) ∧ (o.getD (.error, h)).1 = .error) := by
  rcases o with _ | ⟨y, h'⟩
  · exact ⟨k.2 ▸ e, ⟨rfl, rfl⟩, .inr ⟨⟨_, k.1⟩, rfl⟩⟩
  · exact ⟨k.1, k.2.1, k.2.2.elim (fun a => .inl ⟨a.2, a.1⟩) fun a => .inr ⟨⟨_, a.2⟩, a.1⟩⟩
omit X in
theorem SessionIs.on {Out} {s : signer.session.Session Out} (e : SessionIs ρ t s h) {A' h'} (e' : CoordinatorIs ρ A' h') (o : Onward h h') :
    SessionIs ρ t { s with coordinator := some A' } h' := by
  obtain ⟨w, -, -, -, ⟨P, a, b⟩, c⟩ := e
  exact ⟨o.1.trans w, A', rfl, e', ⟨P, o.2.elim (· ▸ a) fun u => u ▸ (after_olds _).trans a, b⟩, c⟩
end Refine.MoulinMajorityFull.Coordinator
