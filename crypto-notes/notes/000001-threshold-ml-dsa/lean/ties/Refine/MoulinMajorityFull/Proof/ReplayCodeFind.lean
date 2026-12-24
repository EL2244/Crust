import Refine.MoulinMajorityFull.Proof.ReplayCodeShort
import Refine.MoulinMajorityFull.Proof.ReplayCodeTop
open Refine.MoulinMajorityFull.Coordinator.Cf MoulinMajority moulin_majority_full.coordinator
open _root_.Rust moulin_majority_full.coordinator moulin_majority_full.replay.InTurn.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {B : replay.Inquiry} {I : Inquiry G} {p : Usize} {K : Kem}
namespace Rc
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)

abbrev dealOf (I : Inquiry G) : Board G := { fields := I.log.deal, n := 1, word := [], last := false, logged := true }
def afterDeal (t : MoulinMajority.Task G) (K : Kem) (I : Inquiry G) : Option (Round G × List (Party G) × (Party G → List Got)) → Mo (List (Party G))
  | none => pure []
  | some (F, differ, tapes) => if differ ≠ [] then pure differ else
    (·.2) <$> t.partyList.foldlM (fun y i => Inquiry.first y i <$> I.follow t K i (y.1 - 2) 3 (tapes i) (F.b.own t F.m i (· matches .deal _ | .packed _)))
      (I.log.sent.length, [])
theorem dealt_short (h : QuorumFits c t) {F : coordinator.Round} {M : Round G} (e : RoundAt c t F M) (full : M.Full t) :
    (M.b.own t M.m j (· matches .deal _ | .packed _)).length ≤ 2 ^ 44 := by
  rw [Cf.own_eq (Cf.formal_of e)]
  refine Cf.four_short e fun k fl f st u => ?_
  dsimp only
  split_ifs with d
  · exact Cf.ownF_le e full st h u fun w x q => by subst q; simp at d
  · simp
variable [X : MoulinMajority.Rust.Ext]
theorem deal_loop (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) (seats : alloc.vec.Vec (Option replay.Waiting))
    (hs : Parties t B I 0 seats.val (fun _ => []) fun _ => []) (deal : coordinator.Round) {M} (hd : RoundAt c t deal M) (n1 : M.b.n = 1) {b}
    (y : Yields X.toTables (I.dealt t K t.partyList (M, [], fun _ => []) >>= afterDeal t K I) b) :
    replay.Inquiry.replay_loop1 Moulin_majority_fullReplaySides ⟨0#usize, seats.len⟩ B.log.task B.log.quorum B.log.params B.log.sent
      B.log.commons B.log.deal B.log.told B.log.privates B.log.fields B.given B.answered B.disclosures B.found () seats deal (alloc.vec.Vec.new Usize) ⦃ r =>
      nats r.val = b.map t.partyList.idxOf ∧ b.Sublist t.partyList ⦄ := by
  have := olds_le h; have := big
  unfold replay.Inquiry.replay_loop1
  refine span_loop (σ := alloc.vec.Vec (Option replay.Waiting) × coordinator.Round × alloc.vec.Vec Usize) _ (fun k s => ∃ M differ tapes, Parties t B I 0 s.1.val tapes (fun _ => []) ∧
    (∀ j ∈ t.partyList.drop k, tapes j = []) ∧ (RoundAt c t s.2.1 M ∧ M.b.n = 1) ∧ nats s.2.2.val = differ.map t.partyList.idxOf ∧ differ.Sublist (t.partyList.take k) ∧
    (differ = [] → ∀ j ∈ t.partyList.take k, (M.got j).isSome) ∧ Yields X.toTables (I.dealt t K (t.partyList.drop k) (M, differ, tapes) >>= afterDeal t K I) b)
    _ _ _ _ (by simp) ⟨M, [], _, hs, fun _ _ => rfl, ⟨hd, n1⟩, rfl, by simp, by simp, y⟩
    (fun k it it' ⟨s, F, d⟩ _ hk nx ⟨M, differ, tapes, hs', ht, hF, hd, sub, full, y⟩ => ?_)
    fun it ⟨s, F, d⟩ nx ⟨M, differ, tapes, hs', _, hF, hd, sub, full, y⟩ => ?_
  · have hk : k.val < t.partyList.length := by simpa [hs.1] using hk
    have hp := at_of_lt hk
    have tk := take_succ hk
    rw [drop_at hk] at y ht
    have nd : t.partyList[k.val] ∉ t.partyList.drop (k.val + 1) := (List.nodup_cons.1 (drop_at hk ▸ (nodup t).sublist (List.drop_sublist ..))).1
    generalize t.partyList[k.val] = i at hp y ht tk nd
    obtain ⟨x, ex, hr, ho⟩ := hs'.2 k i hp (by simp)
    rw [ht i (by simp)] at hr
    rw [Inquiry.dealt, LawfulMonad.bind_assoc] at y
    obtain ⟨⟨n', tape'⟩, u, y⟩ := y.bind
    have := hs'.1
    have ld : d.val.length ≤ 128 := by have := congrArg List.length hd; have := sub.length_le; simp at *; omega
    have put (x' : replay.Waiting) (a : ReplayIs t B.log I i x'.steps tape') (z : x'.private.val = []) :
        Parties t B I 0 ((s.set k none).set k (some x')).val (Function.update tapes i tape') fun _ => [] := by
      rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq]
      refine ⟨by simp [hs'.1], fun q j aq _ => ?_⟩
      by_cases eq : q = k
      · subst eq
        obtain rfl := (at_inj hp aq).1 rfl
        exact ⟨x', by simp [hs'.1, hk], by rwa [Function.update_self], by simp [z]⟩
      · rw [List.set_set, List.getElem?_set_ne fun v => eq (UScalar.eq_of_val_eq v.symm), Function.update_of_ne fun v => eq ((at_inj aq hp).2 v)]
        exact hs'.2 q j aq (by simp)
    have later (j) (m : j ∈ t.partyList.drop (k.val + 1)) : Function.update tapes i tape' j = [] := by
      rw [Function.update_of_ne fun (v : j = i) => nd (v ▸ m)]; exact ht j (by simp [m])
    dsimp only at *
    simp only [replay.Inquiry.replay_loop1.body, nx, bind_tc_ok]
    step as ⟨o1, back, h1, hb⟩
    obtain rfl : o1 = some x := by rw [h1]; exact (List.getElem?_eq_some_iff.1 ex).2
    simp only [core.option.Option.expect, ofOption, bind_tc_ok]
    refine spec_bind (next_spec (B := B) law h e w hp x hr (by rw [← bytes_length, ho]; simp) 2#usize (by simp) (by simpa using e.whole.1) (by rw [ho]; exact u)) ?_
    rintro ⟨n, x'⟩ ⟨hn, hr', hz⟩
    subst hb
    dsimp only at hn hr' hz ⊢
    cases n <;> cases n' <;> try exact hn.elim
    · rename_i m m'
      obtain rfl : bytes m.val = m' := hn
      refine spec_bind (round_take_spec h hF.1 hp _) ?_
      rintro ⟨r, F'⟩ hr
      rw [Code.deref_val] at hr
      dsimp only at y hr ⊢
      rcases et : M.take t i (bytes m.val) with _ | _ | ⟨pp, M'⟩ <;> rw [et] at y hr
      · exact (Yields.bind y).elim fun _ v => v.1.failure.elim
      · exact (Yields.bind y).elim fun _ v => v.1.failure.elim
      obtain ⟨rfl, hF', -⟩ := hr
      refine spec_bind (show core.result.Result.is_ok (.Ok () : core.result.Result Unit End) ⦃ b => b = true ⦄ from (spec_ok _).2 rfl) fun b hb => ?_
      subst hb
      rw [show massert (true = true) = ok () by simp [massert], bind_tc_ok]
      step as ⟨_, back1, _, hb1⟩
      subst hb1
      have nb : M'.b = M.b := by
        unfold Round.take at et; split_ifs at et
        obtain ⟨_, -, v⟩ := Option.map_eq_some_iff.1 (Option.some.inj et); cases v; rfl
      refine ⟨M', differ, _, put x' hr' hz, later, hF', nb ▸ hF.2, hd, tk ▸ sub.trans (List.sublist_append_left ..), fun z j m => ?_, y⟩
      have : M'.got = Function.update M.got i (some pp) := by
        unfold Round.take at et; split_ifs at et
        obtain ⟨_, -, v⟩ := Option.map_eq_some_iff.1 (Option.some.inj et); cases v; rfl
      rw [this]
      by_cases v : j = i
      · simp [v]
      · rw [Function.update_of_ne v]; exact full z j (by simpa [tk, v] using m)
    · step as ⟨d1, h1⟩
      step as ⟨_, back1, _, hb1⟩
      subst hb1
      exact ⟨M, differ ++ [i], _, put x' hr' hz, later, hF.1, hF.2, by simp [h1, nats, at_idx hp, ← show List.map _ d.val = _ from hd],
        tk ▸ sub.append_right _, by simp, y⟩
    · rw [pure_bind] at y
      obtain rfl := Yields.pure y
      exact (spec_ok _).2 ⟨rfl, by simp⟩
  · have n : (seats.len).val = t.partyList.length := by simp [hs.1]
    rw [n, List.take_length] at sub full
    rw [n, List.drop_length, Inquiry.dealt, pure_bind, afterDeal] at y
    dsimp only at *
    simp only [replay.Inquiry.replay_loop1.body, nx, bind_tc_ok]
    step as ⟨z, hz⟩
    have e0 : d.val = [] ↔ differ = [] := by
      rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, show d.val.length = differ.length by simpa using congrArg List.length hd]
    split
    · have z0 : differ = [] := e0.1 (by simpa [hz] using ‹z = true›)
      rw [if_neg (not_not.2 z0)] at y
      obtain ⟨v, u, rfl⟩ := y.map
      refine spec_bind (Cf.strings_spec h hF.1 (fun j m => full z0 j (mem_olds.2 m)) hF.2) fun st hst => ?_
      refine spec_bind (strings_loop s st hs' hst) fun s1 h1 => ?_
      exact spec_bind (in_turn_spec law h e w s1 h1 (fun _ => dealt_short h hF.1 fun j m => full z0 j (mem_olds.2 m)) u) fun r hr => (spec_ok _).2 hr
    · rw [if_pos fun z0 => ‹¬ z = true› (by simpa [hz] using e0.2 z0)] at y
      obtain rfl := Yields.pure y
      exact (spec_ok _).2 ⟨hd, sub⟩
theorem replay_spec (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) {b} (y : Yields X.toTables (I.replay t K) b) :
    replay.Inquiry.replay Moulin_majority_fullReplaySides B () ⦃ r => nats r.val = b.map t.partyList.idxOf ∧ b.Sublist t.partyList ⦄ := by
  have n := shows_length e; have := olds_le h; have := big
  unfold Inquiry.replay at y
  obtain ⟨_, u, y⟩ := y.bind
  have st := starts t.partyList u fun i x v => by
    obtain ⟨a, -, v⟩ := v.bind
    split at v
    · exact (Yields.bind v).elim fun _ v => v.1.failure.elim
    · exact v.pure
  replace st (i) (hi : i ∈ t.partyList) : ∃ a, Yields X.toTables (onTape (I.steps t K i) []) a ∧ a.2.out ≠ none := by
    obtain ⟨x, v⟩ := st i hi
    obtain ⟨a, u, v⟩ := v.bind
    refine ⟨a, u, fun z => ?_⟩
    rw [if_pos z] at v
    exact (Yields.bind v).elim fun _ v => v.1.failure.elim
  replace y : Yields X.toTables (I.dealt t K t.partyList (.new t (dealOf I), [], fun _ => []) >>= afterDeal t K I) b := by
    convert y using 3
    rename_i o
    rcases o with _ | ⟨_, _, _⟩ <;> rfl
  have loop : replay.Inquiry.replay_loop0 ⟨0#usize, B.disclosures.len⟩ B.log B.given B.answered B.disclosures B.found (alloc.vec.Vec.new _) ⦃ s =>
      Parties t B I 0 s.val (fun _ => []) fun _ => [] ⦄ := by
    unfold replay.Inquiry.replay_loop0
    refine span_loop _ (fun k (s : alloc.vec.Vec (Option replay.Waiting)) => s.val.length = k ∧ ∀ (q : Usize) j, At t q j → q.val < k →
      ∃ x, s.val[q.val]? = some (some x) ∧ ReplayIs t B.log I j x.steps [] ∧ bytes x.private.val = []) _ _ _ _
      (by simp) (by simp) (fun k it it' s _ hk nx ⟨ls, hs⟩ => ?_) fun it s nx ⟨ls, hs⟩ => ?_
    · have hk : k.val < t.partyList.length := by simpa [n] using hk
      obtain ⟨a, u, v⟩ := st _ (List.getElem_mem hk)
      simp only [replay.Inquiry.replay_loop0.body, nx, bind_tc_ok]
      refine spec_bind (start_spec (B := B) law h e w (at_of_lt hk) u v) fun r hr => ?_
      step as ⟨s1, h1⟩
      refine ⟨by simp [h1, ls], fun q j aq lt => ?_⟩
      by_cases z : q.val = k.val
      · obtain rfl : q = k := UScalar.eq_of_val_eq z
        obtain rfl : t.partyList[q.val]'hk = j := at_get aq
        exact ⟨⟨r, alloc.vec.Vec.new U8⟩, by simp [h1, ← ls], hr, rfl⟩
      · rw [h1, List.getElem?_append_left (by omega)]; exact hs q j aq (by omega)
    · simp only [replay.Inquiry.replay_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨by simpa [n] using ls, fun q j aq _ => hs q j aq (by simpa [n] using at_lt aq)⟩
  obtain ⟨w1, -, -, -, -, w5⟩ := e.whole
  obtain ⟨sd, tb⟩ := e.log.deal w1
  have fs : I.log.deal = [.deal false, .deal true, .octets t.partyList, .word 64] ∧ t.slots = 0 ∨ I.log.deal = [.packed 2, .octets t.partyList, .word 64] := by
    rw [w5]; obtain ⟨S, key, K', rfl⟩ | ⟨S, key, K', k, w, rfl⟩ := Again.kinds h.batch
    exacts [.inl ⟨rfl, rfl⟩, .inr rfl]
  unfold replay.Inquiry.replay
  refine spec_bind loop fun s hs => ?_
  simp only [clone_vec wire.Field.Insts.CoreCloneClone Out.field_clone, clone_arc, bind_tc_ok]
  obtain ⟨j, hj⟩ := h.batch.1.2.1
  refine spec_bind (round_new_spec (b := dealOf I) (e.log.group ▸ h) _ _ sd (by rcases fs with ⟨fs, -⟩ | fs <;> simp [fs])
    ⟨j, hj, .octets (Task.partyList _), by rcases fs with ⟨fs, -⟩ | fs <;> simp [fs], mem_olds.2 hj⟩ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) tb
    (fun z => ?_) fun k k' m m' u u' => ?_) fun F hF => deal_loop law h e w s hs F (e.log.group ▸ hF.1.1) rfl y
  · obtain ⟨-, z'⟩ | fs := fs
    · exact (z z').elim
    dsimp only
    rw [fs] at sd ⊢
    generalize B.log.deal.val = l at sd
    cases sd with | cons a _ => ?_
    exact ⟨fun u => (by have := u _ List.mem_cons_self; rw [a.is.2.2.2.2.1] at this; cases this), fun u => by simp at u⟩
  · have one (k : ℕ) (m) (u : I.log.deal[k]? = some (.packed m)) : k = 0 := by
      rcases fs with ⟨fs, -⟩ | fs <;> rw [fs] at u <;> rcases k with _ | _ | _ | _ | k <;> first | rfl | simp at u
    rw [one k m u, one k' m' u']
theorem yields_filter {f : Party G → Mo Bool} {v : Party G → Bool} (u : ∀ i x, Yields X.toTables (f i) x → x = v i) (l : List (Party G)) {b}
    (y : Yields X.toTables (l.filterM f) b) : b = l.filter v := by
  have aux : ∀ (l acc : List (Party G)) b, Yields X.toTables (List.filterAuxM f l acc) b → b = (l.filter v).reverse ++ acc := by
    intro l
    induction l with
    | nil => exact fun _ _ y => y.pure
    | cons a l ih =>
      intro acc b y
      rw [List.filterAuxM] at y
      obtain ⟨x, p, y⟩ := y.bind
      obtain rfl := u a x p
      cases e : v a <;> rw [e] at y <;> simpa [e] using ih _ _ y
  rw [List.filterM] at y
  obtain ⟨x, p, y⟩ := y.bind
  rw [y.pure, aux _ _ _ p]; simp
theorem finding_ref (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) :
    Ref X.toTables (replay.Inquiry.finding Moulin_majority_fullReplaySides B ()) (I.finding t K) fun y z => toldOf y = z ∧ z.silent = [] := by
  refine ref_of fun b y => ?_
  unfold Inquiry.finding at y
  unfold replay.Inquiry.finding
  refine spec_bind (whole_spec e) fun z hz => ?_
  split
  swap
  · rw [if_pos (by simpa [hz] using ‹¬ z = true›)] at y
    obtain rfl := y.pure
    exact (spec_ok _).2 ⟨e.found, e.silent⟩
  have all : ∀ i ∈ t.parties, I.disclosures i ≠ [] := by simpa [hz] using ‹z = true›
  have w : Long t I := fun i hi => (e.long i hi).resolve_left (all i hi)
  rw [if_neg (by simpa using all)] at y
  obtain ⟨l, u, y⟩ := y.bind
  obtain rfl := yields_filter (v := fun i => !meetsAt X.toTables t I.log i (I.disclosures i)) (fun i x v => by
    obtain ⟨a, p, rfl⟩ := v.map; rw [p.compute (computes_meets _ _)]) _ u
  refine spec_bind (misses_spec h e w) fun pl hp => spec_bind (pairs_spec h e w) fun pr hr => ?_
  have fin (v : alloc.vec.Vec Usize) (l : List (Party G)) (hl : l.Sublist t.partyList) (hv : nats v.val = l.map t.partyList.idxOf)
      (y : Yields X.toTables (pure { blamed := l.map G.point, disputes := I.pairs t }) b) : (do
        let names ← replay.Inquiry.finding_loop1 ⟨0#usize, v.len⟩ B.log v (alloc.vec.Vec.new U8)
        ok ({ cheaters := names, pairs := pr, silent := alloc.vec.Vec.new U8, misfit := none } : plan.Finding)) ⦃ y => toldOf y = b ∧ b.silent = [] ⦄ := by
    obtain rfl := y.pure
    exact spec_bind (names_spec h e.log v hl hv) fun a ha => (spec_ok _).2 ⟨by rw [toldOf, ha, hr]; rfl, rfl⟩
  generalize hl : t.partyList.filter (fun i => !meetsAt X.toTables t I.log i (I.disclosures i)) = l at y hp
  have sub : l.Sublist t.partyList := hl ▸ List.filter_sublist
  have e1 : pl.val = [] ↔ l = [] := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, show pl.val.length = l.length by simpa using congrArg List.length hp]
  have e2 : pr.val = [] ↔ I.pairs t = [] := by rw [← hr, List.map_eq_nil_iff]
  step as ⟨b1, h1⟩
  split
  · rw [bind_assoc_eq]
    step as ⟨b2, h2⟩
    split
    · rw [if_pos ⟨e1.1 (by simpa [h1] using ‹b1 = true›), e2.1 (by simpa [h2] using ‹b2 = true›)⟩] at y
      obtain ⟨l', u, y⟩ := y.bind
      exact spec_bind (replay_spec law h e w u) fun r ⟨a, s⟩ => fin r l' s a y
    · rw [if_neg fun v => ‹¬ b2 = true› (by simpa [h2] using e2.2 v.2), pure_bind] at y
      rw [bind_tc_ok]; exact fin pl l sub hp y
  · rw [if_neg fun v => ‹¬ b1 = true› (by simpa [h1] using e1.2 v.1), pure_bind] at y
    rw [bind_tc_ok]; exact fin pl l sub hp y
end Rc
end Refine.MoulinMajorityFull.Coordinator
