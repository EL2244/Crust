import Refine.MoulinMajorityFull.Proof.CoordinatorCodeSession
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeTurn
open MoulinMajority
open moulin_majority_full.signer.session
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {ρ : Rels} [X : MoulinMajority.Rust.Ext]

theorem calls_ref {K} (law : Courses X ρ) (law' : Replays X K) {Out O Q : Type} (I : Outcome Out) (read : Out → O)
    (out : Turn → Session G → Option Q) (R : O → Q → Prop) (hI : ∀ y u A h (s : Slice signer.session.Party), TurnIs y u → CoordinatorIs ρ A h → h.whole = t →
      (∃ P, h.t.partyList <+: P ∧ P <+: t.partyList ∧ s.val.map pointOf = P.map G.point) → (∀ x ∈ s.val, x matches .Old _) →

      I.of y (some A) s ⦃ r o => match out u h with | some b => ∃ a, r = .Ok a ∧ R (read a) b | none => o = some A ∧ ∃ x, r = .Err x ⦄) :
    CallsRef X.toTables (sessionCalls I read) (Session.calls K out) (SessionIs ρ t) R where
  take := by
    intro s h x d ss hx hd
    obtain ⟨-, A, hA, e, ⟨P, p1, p2, p3⟩, p4⟩ := id ss
    have pl : Placed P s.places.val := ⟨p3, p4⟩
    refine ref_word e.group.wide hx hd fun a w ea ew => ?_
    unfold signer.session.Session.take Session.replies
    rw [LawfulMonad.bind_assoc]
    refine ref_code (place_in _ (by rw [Plan.deref_val]; exact pl) (p2.sublist.nodup (Finset.sort_nodup _ _)) p1 a) fun r k => ?_
    simp only [Session.calls, Session.party, ← ea, ← ew]
    cases q : h.t.partyList.find? (G.point · = a.val) <;> rw [q] at k
    · obtain rfl | ⟨p, rfl, far⟩ := k
      · simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact ref_pure ((spec_ok _).2 ⟨rfl, ss⟩)
      obtain ⟨x', ex⟩ := from_end (T := Option (core.ops.range.Range Usize × alloc.vec.Vec link.Reply)) .NoRun
      simp only [plain, bind_tc_ok, uncurry_apply_pair, hA, take_far e far, ex]
      exact ref_pure ((spec_ok _).2 ⟨rfl, ss.on e ⟨rfl, .inl rfl⟩⟩)
    obtain ⟨p, rfl, hp⟩ := k
    simp only [plain, bind_tc_ok, hA, Option.elim, LawfulMonad.bind_assoc]
    intro l z rn cl
    refine spec_bind (take_ref law e hp w l z rn cl) ?_
    rintro ⟨r, A'⟩ ⟨e', et, tk⟩
    replace ss := ss.on e' et
    obtain ⟨y, h'⟩ := z
    cases y with
    | waits => cases tk; simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨rfl, ss⟩
    | error =>
      obtain ⟨x, rfl⟩ := tk
      obtain ⟨x', ex⟩ := from_end (T := Option (core.ops.range.Range Usize × alloc.vec.Vec link.Reply)) x
      simp only [plain, bind_tc_ok, uncurry_apply_pair, ex]; exact (spec_ok _).2 ⟨rfl, ss⟩
    | replies m =>
      obtain ⟨v, rfl, k⟩ := tk
      have few : P.length ≤ 128 := p2.length_le.trans (by obtain ⟨rfl, -⟩ := id ss; exact e'.whole.1.few)
      have ol := p1.length_le
      simp only [plain, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.is_empty, coordinator.Coordinator.impl.readers]
      split_ifs with em <;> simp only [plain, bind_tc_ok, uncurry_apply_pair]
      · have em : v.val = [] := by simpa using em
        refine spec_bind (take_loop_spec { s with coordinator := some A' } pl few 0#usize 0#usize rfl v (by simp) (by simp)) ?_
        rintro ⟨_, r⟩ ⟨rfl, hr⟩
        have : m = [] := k.elim (·.1) fun u => by rw [u.2.2.2, em]; simp
        exact (spec_ok _).2 ⟨by rw [tookOf, hr, em, this]; simp, ss⟩
      · obtain ⟨m1, r0, r1, r2⟩ := k.resolve_left fun z => em (by simp [z.2])
        dsimp only at r0 r1 r2
        refine spec_bind (take_loop_spec { s with coordinator := some A' } pl few A'.readers.start A'.readers.end r0 v (by omega) (by omega)) ?_
        rintro ⟨_, r⟩ ⟨rfl, hr⟩
        refine (spec_ok _).2 ⟨?_, ss⟩
        obtain ⟨u, rfl⟩ := p1
        simp only [tookOf, hr, r2, Took.replies.injEq]
        refine List.ext_getElem (by simp; omega) fun n a b => ?_
        simp at a b
        simp [List.getElem_append_left (show n < (h.t.partyList.map G.point).length by simp; omega)]
  complaint := by
    intro s h x d ss hx hd
    obtain ⟨-, A, hA, e, ⟨P, p1, p2, p3⟩, p4⟩ := id ss
    have pl : Placed P s.places.val := ⟨p3, p4⟩
    refine ref_word e.group.wide hx hd fun a w ea ew => ref_pure ?_
    unfold Session.take_complaint
    refine spec_bind (place_in _ (by rw [Plan.deref_val]; exact pl) (p2.sublist.nodup (Finset.sort_nodup _ _)) p1 a) fun r k => ?_
    simp only [Session.party, ← ea, ← ew]
    cases q : h.t.partyList.find? (G.point · = a.val) <;> rw [q] at k
    · obtain rfl | ⟨p, rfl, far⟩ := k
      · simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, ss⟩
      obtain ⟨x', ex⟩ := from_end (T := Unit) .NoRun
      simp only [plain, bind_tc_ok, uncurry_apply_pair, hA, complaint_far e far, ex]
      exact (spec_ok _).2 ⟨rfl, ss.on e ⟨rfl, .inl rfl⟩⟩
    obtain ⟨p, rfl, hp⟩ := k
    simp only [plain, bind_tc_ok, hA, Option.bind_some]
    refine spec_bind (take_complaint_spec e hp w) ?_
    rintro ⟨r, A'⟩ k
    obtain ⟨e', et, ⟨rfl, y⟩ | ⟨⟨x, rfl⟩, y⟩⟩ := k.done e
    · simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨y.symm, ss.on e' ⟨et.2, .inl et.1⟩⟩
    · obtain ⟨x', ex⟩ := from_end (T := Unit) x
      simp only [plain, bind_tc_ok, uncurry_apply_pair, ex]; exact (spec_ok _).2 ⟨y.symm, ss.on e' ⟨et.2, .inl et.1⟩⟩
  disclosure := by
    intro s h x d ss hx hd
    obtain ⟨-, A, hA, e, ⟨P, p1, p2, p3⟩, p4⟩ := id ss
    have pl : Placed P s.places.val := ⟨p3, p4⟩
    refine ref_word e.group.wide hx hd fun a w ea ew => ref_pure ?_
    unfold Session.take_disclosure
    refine spec_bind (place_in _ (by rw [Plan.deref_val]; exact pl) (p2.sublist.nodup (Finset.sort_nodup _ _)) p1 a) fun r k => ?_
    simp only [Session.party, ← ea, ← ew]
    cases q : h.t.partyList.find? (G.point · = a.val) <;> rw [q] at k
    · obtain rfl | ⟨p, rfl, far⟩ := k
      · simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, ss⟩
      obtain ⟨x', ex⟩ := from_end (T := Unit) .NoRun
      simp only [plain, bind_tc_ok, uncurry_apply_pair, hA, show_far e far, ex]
      exact (spec_ok _).2 ⟨rfl, ss.on e ⟨rfl, .inl rfl⟩⟩
    obtain ⟨p, rfl, hp⟩ := k
    simp only [plain, bind_tc_ok, hA, Option.bind_some]
    refine spec_bind (take_show_spec e hp w) ?_
    rintro ⟨r, A'⟩ k
    obtain ⟨e', et, ⟨rfl, y⟩ | ⟨⟨x, rfl⟩, y⟩⟩ := k.done e
    · simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨y.symm, ss.on e' ⟨et.2, .inl et.1⟩⟩
    · obtain ⟨x', ex⟩ := from_end (T := Unit) x
      simp only [plain, bind_tc_ok, uncurry_apply_pair, ex]; exact (spec_ok _).2 ⟨y.symm, ss.on e' ⟨et.2, .inl et.1⟩⟩
  asks := by
    rintro s h ⟨-, A, hA, e, -⟩
    refine ref_pure ?_
    simp only [sessionCalls, Session.asks_disclosure, hA, coordinator.Coordinator.asks_disclosure, spec_ok]
    exact rel_isSome e.inquiry
  owing := by
    rintro s h ⟨rfl, A, hA, e, ⟨P, p1, p2, p3⟩, p4⟩
    refine ref_pure ?_
    simp only [sessionCalls, signer.session.Session.owing, hA, LawfulMonad.bind_assoc]
    exact spec_bind (owing_spec e) fun v ev => spec_bind (parties_at_spec (P := P) _ (by rw [Plan.deref_val]; exact ⟨p3, p4⟩)
      (p2.length_le.trans e.whole.1.few) _ ((owing_sub h).trans p1.sublist) (by
        obtain ⟨u, rfl⟩ := p1
        rw [List.map_congr_left fun a m => List.idxOf_append_of_mem ((owing_sub h).subset m)]
        simpa [alloc.vec.Vec.deref] using ev)) fun u eu => (spec_ok _).2 eu
  finding := by
    intro s h late ss l z rn cl
    obtain ⟨-, A, hA, e, -⟩ := id ss
    simp only [sessionCalls, signer.session.Session.finding, hA, LawfulMonad.bind_assoc]
    refine spec_bind (finding_ref law' e late l z rn cl) ?_
    rintro ⟨y, A'⟩ k
    simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]; exact ⟨k.1, ss.on k.2.1 ⟨k.2.2.1, .inl k.2.2.2⟩⟩
  advance := by
    intro s h ss
    obtain ⟨-, A, hA, e, -⟩ := id ss
    refine ref_map fun l z rn cl => ?_
    simp only [sessionCalls, Session.advance, hA, LawfulMonad.bind_assoc]
    refine spec_bind (turn_ref law e l z rn cl) ?_
    rintro ⟨r, A'⟩ ⟨e', et, k⟩
    replace ss := ss.on e' et
    obtain ⟨_ | _ | u, h'⟩ := z
    · obtain ⟨x, rfl⟩ := k
      obtain ⟨x', ex⟩ := from_end (T := Option Out) x
      simp only [plain, bind_tc_ok, uncurry_apply_pair, ex]; exact (spec_ok _).2 ⟨.none, fun _ => ss⟩
    · cases k; simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨.some .none, fun _ => ss⟩
    · obtain ⟨y, rfl, ty⟩ := k
      have o := hI y u A' h' s.places.deref ty e' ss.1 (by obtain ⟨-, _, -, -, u, -⟩ := ss; rwa [Plan.deref_val])
        (by obtain ⟨-, _, -, -, -, u⟩ := ss; rwa [Plan.deref_val])
      cases y <;> first | exact ty.elim | (cases u <;> exact ty.elim) | skip
      all_goals
        simp only [plain, bind_tc_ok, uncurry_apply_pair, LawfulMonad.bind_assoc]
        refine spec_bind o ?_
        rintro ⟨r, B⟩ k
        simp only [uncurry_apply_pair, Option.bind_some] at k ⊢
        cases q : out u h' <;> rw [q] at k
        · obtain ⟨rfl, x, rfl⟩ := k; simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨.none, fun _ => ss⟩
        · obtain ⟨a, rfl, ra⟩ := k; simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨.some (.some ra), fun n => (n _ rfl).elim⟩
end Refine.MoulinMajorityFull.Coordinator
