import Refine.MoulinMajorityFull.Proof.ReplayCodeRun
open Common Refine.MoulinMajorityFull.Packed MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {B : replay.Inquiry} {I : Inquiry G} {p : Usize} {K : Kem}
namespace Rc
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)

def Parties (t : MoulinMajority.Task G) (B : replay.Inquiry) (I : Inquiry G) (k : ℕ) (l : List (Option replay.Waiting)) (tape : Party G → List Got)
    (own : Party G → Bytes) : Prop := l.length = t.partyList.length ∧ ∀ (q : Usize) j, At t q j → k ≤ q.val →
  ∃ s, l[q.val]? = some (some s) ∧ ReplayIs t B.log I j s.steps (tape j) ∧ bytes s.private.val = own j
def FirstIs (t : MoulinMajority.Task G) (k : ℕ) (f : replay.First) (y : ℕ × List (Party G)) : Prop :=
  f.round.val = y.1 ∧ nats f.places.val = y.2.map t.partyList.idxOf ∧ y.2.Sublist (t.partyList.take k)
theorem note_spec (h : QuorumFits c t) (hp : At t p j) {f y} (e : FirstIs t p.val f y) (o : Option Usize) :
    f.note p o ⦃ f' => FirstIs t (p.val + 1) f' (Inquiry.first y j (o.map (·.val))) ⦄ := by
  have := olds_le h; have := big
  obtain ⟨e1, e2, e3⟩ := e
  have tk := take_succ (at_lt hp); rw [at_get hp] at tk
  have s1 : y.2.Sublist (t.partyList.take (p.val + 1)) := tk ▸ e3.trans (List.sublist_append_left ..)
  have ln : f.places.val.length ≤ 128 := by
    have := congrArg List.length e2; have := e3.length_le; simp at *; omega
  unfold replay.First.note
  cases o with
  | none => exact (spec_ok _).2 ⟨e1, e2, s1⟩
  | some n =>
    simp only [Option.map_some, Inquiry.first, ← e1]
    by_cases a : n.val < f.round.val
    · rw [if_pos ((UScalar.lt_equiv ..).2 a), bind_tc_ok, if_pos ((UScalar.le_equiv ..).2 a.le), if_pos a]
      step as ⟨v, hv⟩
      exact ⟨rfl, by simp [hv, nats, at_idx hp], tk ▸ List.sublist_append_right ..⟩
    · rw [if_neg ((UScalar.lt_equiv ..).not.2 a), bind_tc_ok, if_neg a]
      by_cases b : n.val = f.round.val
      · rw [if_pos ((UScalar.le_equiv ..).2 b.le), if_pos b]
        step as ⟨v, hv⟩
        exact ⟨rfl, by simp [hv, nats, at_idx hp, ← show List.map _ f.places.val = _ from e2], tk ▸ e3.append_right _⟩
      · rw [if_neg ((UScalar.le_equiv ..).not.2 (by omega)), if_neg b]
        exact (spec_ok _).2 ⟨e1, e2, s1⟩
theorem drop_at (h : p.val < t.partyList.length) : t.partyList.drop p.val = t.partyList[p.val] :: t.partyList.drop (p.val + 1) := List.drop_eq_getElem_cons h
theorem Parties.set {k l tape own} (h : Parties t B I k l tape own) (hk : p.val < k) (x) : Parties t B I k (l.set p.val x) tape own :=
  ⟨by simp [h.1], fun q j a b => by rw [List.getElem?_set_ne (by omega)]; exact h.2 q j a b⟩
theorem Parties.mono {k k' l tape own} (h : Parties t B I k l tape own) (hk : k ≤ k') : Parties t B I k' l tape own :=
  ⟨h.1, fun q j a b => h.2 q j a (hk.trans b)⟩
variable [X : MoulinMajority.Rust.Ext]
theorem in_turn_spec (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) (seats : alloc.vec.Vec (Option replay.Waiting))
    {tape own} (hs : Parties t B I 0 seats.val tape own) (pv : ∀ j, (own j).length ≤ 2 ^ 44) {b}
    (y : Yields X.toTables (t.partyList.foldlM (fun y i => Inquiry.first y i <$> I.follow t K i (y.1 - 2) 3 (tape i) (own i)) (I.log.sent.length, [])) b) :
    replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow () B seats ⦃ r => nats r.val = b.2.map t.partyList.idxOf ∧ b.2.Sublist t.partyList ⦄ := by
  have ns := e.log.sent.length_eq
  unfold replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow replay.First.new replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow_loop
  rw [bind_tc_ok]
  refine spec_bind (span_loop (σ := alloc.vec.Vec (Option replay.Waiting) × replay.First) _ (fun k s => Parties t B I k s.1.val tape own ∧ ∃ z, FirstIs t k s.2 z ∧ z.1 ≤ I.log.sent.length ∧
    Yields X.toTables ((t.partyList.drop k).foldlM (fun y i => Inquiry.first y i <$> I.follow t K i (y.1 - 2) 3 (tape i) (own i)) z) b)
    (fun f => FirstIs t t.partyList.length f b) _ _ _ (by simp) ⟨hs, _, ⟨by simp [ns], rfl, by simp⟩, le_rfl, y⟩
    (fun k it it' ⟨s, f⟩ _ hk nx ⟨hs, z, hf, zl, y⟩ => ?_) fun it ⟨s, f⟩ nx ⟨hs', z, hf, _, y⟩ => ?_)
    fun f hf => (spec_ok _).2 ⟨hf.2.1, by simpa using hf.2.2⟩
  · have hk : k.val < t.partyList.length := by simpa [hs.1, ‹Parties t B I 0 seats.val tape own›.1] using hk
    have hp := at_of_lt hk
    rw [drop_at hk, List.foldlM_cons] at y
    generalize t.partyList[k.val] = i at hp y
    obtain ⟨z', u, y⟩ := y.bind
    obtain ⟨o, u', rfl⟩ := u.map
    obtain ⟨x, ex, hr, ho⟩ := hs.2 k i hp le_rfl
    have := hs.1
    dsimp only at *
    simp only [replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow_loop.body, nx, bind_tc_ok]
    step as ⟨o1, back, h1, hb⟩
    obtain rfl : o1 = some x := by rw [h1]; exact (List.getElem?_eq_some_iff.1 ex).2
    dsimp only
    refine spec_bind (follow_spec law h e w hp f.round (hf.1 ▸ zl) x hr (by rw [← bytes_length, ho]; exact pv i) (b := o) (by rw [ho, hf.1]; exact u')) fun d ⟨hd, bd⟩ => ?_
    refine spec_bind (note_spec h hp hf d) fun f' hf' => (spec_ok _).2 ⟨rfl, ?_, _, hd ▸ hf', ?_, y⟩
    · rw [hb, alloc.vec.Vec.set_val_eq]; exact (hs.mono (Nat.le_succ _)).set (Nat.lt_succ_self _) _
    · cases o with
      | none => exact zl
      | some n => simp only [Inquiry.first]; split_ifs <;> omega
  · simp only [replay.InTurn.Insts.Moulin_majority_fullReplaySides.follow_loop.body, nx, bind_tc_ok]
    have n : (seats.len).val = t.partyList.length := by simp [hs.1]
    rw [n] at hf y
    rw [List.drop_length] at y
    obtain rfl := Yields.pure y
    exact (spec_ok _).2 hf
omit X in
theorem spent_out (X : Tables) {α} (p : Prog Query Query.Ans α) : ∀ l : Line, l.out = none → (exec X p l).1 = .spent → (exec X p l).2.out = none := by
  have host (l : Line) (is make) : (l.onHost is make).2.out = l.out := by unfold Line.onHost; split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> rfl
  induction p with
  | ret a => exact fun _ h _ => h
  | draw p k ih => exact fun l => ih _ l
  | ask q k ih =>
    intro l h
    cases q with
    | fn f => exact ih _ _ h
    | ora z => exact ih _ _ h
    | leave m => exact ih _ _ (by unfold Line.leave; split_ifs <;> exact h)
    | spent => exact fun _ => h
    | trade m =>
      simp only [exec]
      have : ∀ r, (l.trade m).1 = some r → (l.trade m).2.out = none := by
        unfold Line.trade; split_ifs <;> (try split) <;> simp [h]
      rcases e : l.trade m with ⟨_ | r, l'⟩ <;> rw [e] at this
      exacts [nofun, ih _ _ (this r rfl)]
    | fresh pu =>
      simp only [exec]
      rcases e : l.fresh pu with ⟨_ | _ | _ | _ | _ | _ | _, l'⟩ <;> first | exact ih _ _ (by rw [Line.fresh] at e; rw [← h, ← host l _ _, e]) | nofun
    | lacks a =>
      simp only [exec]
      rcases e : l.lacks a with ⟨_ | _ | _ | _ | _ | _ | _, l'⟩ <;> first | exact ih _ _ (by rw [Line.lacks] at e; rw [← h, ← host l _ _, e]) | nofun
    | create a x =>
      simp only [exec]
      rcases e : l.create a x with ⟨_ | _ | _ | _ | _ | _ | _, l'⟩ <;> first | exact ih _ _ (by rw [Line.create] at e; rw [← h, ← host l _ _, e]) | nofun
    | filled b =>
      simp only [exec]
      rcases e : l.filled b with ⟨_ | _ | _ | _ | _ | _ | _, l'⟩ <;> first | exact ih _ _ (by rw [Line.filled] at e; rw [← h, ← host l _ _, e]) | nofun
    | dec c =>
      simp only [exec]
      rcases e : l.dec X c with ⟨_ | _ | _ | _ | _ | _ | _, l'⟩ <;> first | exact ih _ _ (by rw [Line.dec] at e; rw [← h, ← host l _ _, e]) | nofun
theorem start_spec (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) (hp : At t p i) {b}
    (y : Yields X.toTables (onTape (I.steps t K i) []) b) (no : b.2.out ≠ none) : B.start p ⦃ r => ReplayIs t B.log I i r [] ⦄ := by
  have hi := mem_olds.1 (at_mem hp)
  obtain ⟨u, v⟩ := show_at e hp
  have l := w i hi
  have l' := l
  rw [← v, bytes_length, disclosureLength] at l'
  obtain ⟨ex, cl⟩ := y.onTape
  have ns : b.1 ≠ .spent := fun z => no (spent_out _ _ _ rfl (ex ▸ z) ▸ ex ▸ rfl)
  have := big
  unfold replay.Inquiry.start
  step as ⟨s, hs⟩
  refine spec_bind (seeds_spec h e.log hp) fun a ha => ?_
  step as ⟨s1, h1, _⟩
  refine spec_bind (Code.to_vec_spec _) fun v1 hv1 => ?_
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_bind (seeds_spec h e.log hp) fun a' ha' => ?_
  step as ⟨s2, h2, _⟩
  refine spec_bind (Code.to_vec_spec _) fun v2 hv2 => spec_bind (nonce_spec h e.log e.whole hp) fun nn ⟨hn, ln⟩ => ?_
  refine spec_bind (Code.to_vec_spec _) fun v3 hv3 => ?_
  have dl : replay.Inquiry.start_loop ⟨0#usize, B.log.deal.len⟩ B.log.deal none ⦃ o =>
      if t.slots = 0 then o = none else ∃ x ∈ o, DealsIs x.val t ⦄ := by
    obtain ⟨st, tb⟩ := e.log.deal e.whole.1
    have two (m) (u : Field.packed m ∈ I.log.deal) : m = 2 := by
      rw [e.whole.2.2.2.2.2] at u
      obtain ⟨S, key, K', rfl⟩ | ⟨S, key, K', k, w, rfl⟩ := Again.kinds h.batch <;> simpa [Task.rounds] using u
    have has : Field.packed 2 ∈ I.log.deal ↔ t.slots ≠ 0 := by
      rw [e.whole.2.2.2.2.2]
      obtain ⟨S, key, K', rfl⟩ | ⟨S, key, K', k, w, rfl⟩ := Again.kinds h.batch <;> simp [Task.rounds, Task.slots]
    have ln := st.length_eq
    unfold replay.Inquiry.start_loop
    refine span_loop _ (fun k o => if Field.packed 2 ∈ I.log.deal.take k then ∃ x ∈ o, DealsIs x.val t else o = none) _ _ _ _ (by simp) (by simp)
      (fun k it it' o _ hk nx hs => ?_) fun it o nx hs => ?_
    · have hk : k.val < B.log.deal.val.length := by simpa using hk
      have s := (List.forall₂_iff_get.1 st).2 k.val hk (by omega)
      have b := (List.forall₂_iff_get.1 tb).2 k.val hk (by omega)
      have m := List.getElem_mem (show k.val < I.log.deal.length by omega)
      simp only [replay.Inquiry.start_loop.body, nx, bind_tc_ok]
      step as ⟨f, hf⟩
      simp only [List.get_eq_getElem, ← hf] at s b
      rw [Cf.route_of s.is, bind_tc_ok, List.take_succ_eq_append_getElem (by omega)]
      generalize I.log.deal[k.val] = x at s b m
      have fo := s.formal
      cases x with
      | packed n =>
        obtain rfl := two n m
        obtain ⟨-, d, hd, dd⟩ := b
        simp only [Cf.routeFor, if_true, bind_tc_ok]
        step as ⟨f1, hf1⟩
        simp only [hf1, ← hf, deref_arc, Option.mem_def.1 hd, core.option.Option.Insts.CoreCloneClone.clone, clone_arc, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, by simpa using dd⟩
      | _ => first | exact fo.elim | (simp only [Cf.routeFor, bind_tc_ok, Bool.false_eq_true, if_false]; exact (spec_ok _).2 ⟨rfl, by simpa using hs⟩)
    · simp only [replay.Inquiry.start_loop.body, nx, bind_tc_ok]
      refine (spec_ok _).2 (?_ : if t.slots = 0 then o = none else ∃ x ∈ o, DealsIs x.val t)
      rw [show (B.log.deal.len).val = I.log.deal.length by simp [ln], List.take_length] at hs
      by_cases z : t.slots = 0
      · rw [if_pos z]; rwa [if_neg (mt has.1 (not_not.2 z))] at hs
      · rw [if_neg z]; rwa [if_pos (has.2 z)] at hs
  refine spec_bind dl fun dls hdl => ?_
  simp only [task_clone, clone_arc, coordinator.channel.Replay.new, bind_tc_ok]
  have n64 : (I.log.nonce t i).length = 64 := by rw [← hn, bytes_length, ln]
  refine spec_bind (run_spec law h e l n64 (tape := []) ⟨rfl, rfl, rfl, hp, by rw [hv3, hn], ?_, ?_, rfl, hdl, fun _ _ _ m => (List.not_mem_nil m).elim⟩ none cl (y := b.1) (l := b.2) ex.symm ns (fun _ => no)
    (fun m u => (start_short X.toTables h n64 (ex ▸ u)).trans (by omega)) nofun) fun ⟨_, r⟩ hr => (spec_ok _).2 hr.1
  · show bytes v1.val = _; rw [hv1, h1, hs, ← v, ← ha, List.slice_zero_j, bytes_take]
  · rw [hv2, h2, hs, ← v, ← ha', bytes_drop]
theorem starts (l : List (Party G)) {f : Party G → Mo (ForInStep PUnit)} {b} (y : Yields X.toTables (forIn l PUnit.unit fun i _ => f i) b)
    (u : ∀ i x, Yields X.toTables (f i) x → x = .yield ()) : ∀ i ∈ l, ∃ x, Yields X.toTables (f i) x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons] at y
    obtain ⟨x, v, y⟩ := y.bind
    obtain rfl := u a x v
    exact List.forall_mem_cons.2 ⟨⟨_, v⟩, ih y⟩
theorem strings_loop (seats : alloc.vec.Vec (Option replay.Waiting)) (strings : alloc.vec.Vec (alloc.vec.Vec U8)) {tape own}
    (hs : Parties t B I 0 seats.val tape fun _ => []) (ho : owned strings.val = t.partyList.map own) :
    replay.Inquiry.replay_loop1_loop0 ⟨0#usize, seats.len⟩ seats strings ⦃ r => Parties t B I 0 r.val tape own ⦄ := by
  unfold replay.Inquiry.replay_loop1_loop0
  refine span_loop (σ := alloc.vec.Vec (Option replay.Waiting) × alloc.vec.Vec (alloc.vec.Vec U8)) _ (fun k s => s.2.val.length = t.partyList.length ∧ s.1.val.length = t.partyList.length ∧
    ∀ (q : Usize) j, At t q j → (∃ x, s.1.val[q.val]? = some (some x) ∧ ReplayIs t B.log I j x.steps (tape j) ∧ (q.val < k → bytes x.private.val = own j)) ∧
      (k ≤ q.val → ∃ v, s.2.val[q.val]? = some v ∧ bytes v.val = own j)) _ _ _ _ (by simp)
    ⟨by simpa [owned] using congrArg List.length ho, hs.1, fun q j a => ⟨(hs.2 q j a (by simp)).imp fun _ z => ⟨z.1, z.2.1, by simp⟩, fun _ => ?_⟩⟩
    (fun k it it' ⟨s, v⟩ _ hk nx ⟨l1, l2, hq⟩ => ?_) fun it ⟨s, v⟩ nx ⟨l1, l2, hq⟩ => ?_
  · obtain ⟨u, z⟩ := map_at (g := fun s : alloc.vec.Vec U8 => bytes s.val) ho a
    exact ⟨_, List.getElem?_eq_getElem u, z⟩
  · have hk : k.val < t.partyList.length := by simpa [hs.1] using hk
    obtain ⟨⟨x, ex, hr, -⟩, hv⟩ := hq k _ (at_of_lt hk)
    obtain ⟨z, ez, hz⟩ := hv le_rfl
    dsimp only at *
    simp only [replay.Inquiry.replay_loop1_loop0.body, nx, bind_tc_ok]
    step as ⟨o1, back, h1, hb⟩
    obtain rfl : o1 = some x := by rw [h1]; exact (List.getElem?_eq_some_iff.1 ex).2
    simp only [core.option.Option.expect, ofOption, bind_tc_ok]
    step as ⟨w1, back1, h2, hb1⟩
    obtain rfl : w1 = z := by rw [h2]; exact (List.getElem?_eq_some_iff.1 ez).2
    subst hb hb1
    step as ⟨_, back2, _, hb2⟩
    subst hb2
    refine ⟨by simp [l1], by simp [l2], fun q j a => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, List.set_set]
    by_cases z : q.val = k.val
    · obtain rfl : q = k := UScalar.eq_of_val_eq z
      obtain rfl : t.partyList[q.val]'hk = j := at_get a
      exact ⟨⟨⟨x.steps, w1⟩, by simp [l2, hk], hr, fun _ => hz⟩, fun _ => by omega⟩
    · rw [List.getElem?_set_ne (Ne.symm z), List.getElem?_set_ne (Ne.symm z)]
      exact ⟨(hq q j a).1.imp fun _ y => ⟨y.1, y.2.1, fun _ => y.2.2 (by omega)⟩, fun _ => (hq q j a).2 (by omega)⟩
  · simp only [replay.Inquiry.replay_loop1_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨l2, fun q j a _ => (hq q j a).1.imp fun _ y => ⟨y.1, y.2.1, y.2.2 (by simpa [hs.1] using at_lt a)⟩⟩
end Rc
end Refine.MoulinMajorityFull.Coordinator
