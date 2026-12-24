import MoulinMajority.Proof.CallWalkHand
import MoulinMajority.WithoutKeyFile.Proof.GateGather
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' : Road.St G} {m : ByteBlame.CoordRuns G} {l : Link G} {t : Task G} {h : ByteBlame.RoundLog G} {i j : Party G} {key : KeyInfo}

theorem yields_old {p : Party G → ByteBlame.Coordinator G (PartyState G)} {o : Party G → PartyState G} (u : ∀ i, Yields k g (p i) z (o i)) (i : Party G) :
    Yields k g (if i ∈ t.parties then p i else pure ⟨0, 0, 0⟩) z (if i ∈ t.parties then o i else ⟨0, 0, 0⟩) := by
  split_ifs
  exacts [u i, yields_pure _]
theorem ending_rule (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (b : Batch l.task) {y : Road.Flown G} {c L} (two : 2 ≤ h.length)
    (nu : l.ditherSalt ≠ []) (twins : Mated l.task L z) (free : h.length ≠ lockAt l.task)
    (all : ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).party = j ∧ (L j).isOpen ∧ (L j).task = l.task ∧ (L j).sid = l.sid ∧
      (L j).ditherSalt = l.ditherSalt ∧ (L j).n = h.length ∧ (L j).attempts = 0 ∧ Wrote g (sh z.2) (L j) (L j).last (y.2.1 j) ∧ Road.Waits g l.task h j (L j) z) :
    Gives k g (ByteBlame.RoundLog.discloseAndReplay l (h ++ [y]) c) m z fun x m' z' => Good k g z' ∧ Le m m' ∧ Right l.task x m' := by
  rw [Road.ending_eq]
  refine Gives.bind ((gather_rule F ok law hz false (fun j => [c j]) (fun _ => True)
    (fun j z => z.1.links[c j]? = some (L j) ∧ Road.Waits g l.task h j (L j) z) (fun j w _ z => ∃ x x', List.Forall₂ (Shows (sh z.2)) (L j).seeds x ∧
      List.Forall₂ (fun i => Shows (sh z.2) ((L j).runs i)) (l.task.partners j) x' ∧ w = some (x ++ x').flatten)
    (apart_links (fun j hj => ⟨(all j hj).1, (all j hj).2.1, (all j hj).2.2.1⟩) fun _ _ u => (List.mem_singleton.1 u).symm)
    (fun j _ _ _ _ gr sp u => have := sp _ (List.mem_singleton_self _); ⟨(this _ u.1).1, u.2.keep u.1 gr this⟩)
    (fun _ _ _ _ _ _ _ gr _ ⟨x, x', a1, a2, a3⟩ => ⟨x, x', a1.imp fun _ _ => gr.later.shows _ _, a2.imp fun _ _ => gr.later.shows _ _, a3⟩)
    (fun j hj z₁ w z₂ g₁ _ _ _ _ ⟨at', u⟩ mk => ⟨trivial, ?_, nofun⟩)
    (fun j hj _ u => .inr (mutes u.1 (all j hj).2.2.1 ((all j hj).2.2.2.2.1 ▸ b)).2) trivial fun j hj => ⟨(all j hj).2.1, (all j hj).2.2.2.2.2.2.2.2.2.2⟩).mono
    fun w m₁ z₁ ⟨le, g₁, gr, _, said, hd, post⟩ => ?_)
  · obtain ⟨-, -, a1, a2, a3, -, -, a4, -⟩ := all j hj
    obtain ⟨u1, -, a, ha, -, -, -, -, ⟨x, f, -, v2, v3, -⟩, -⟩ := u
    have := F.shown G k g ok law _ _ _ _ _ _ g₁ at' a2 (a3 ▸ b) u1 (by omega) (fun a' e y e' => ?_) mk
    · rwa [a3, a1] at this
    cases ha.symm.trans e; cases v2.symm.trans e'
    exact fun u => free ((List.length_map ..).symm.trans (((F.staged G _ ok.1 b).fly j _ _ f (gots_eq ▸ v3)).2.2.1.1 u))
  have len (j) (hj : j ∈ l.task.parties \ G.corrupt) : (L j).seeds.length = many l.task j := by
    obtain ⟨-, a0, a1, -, a3, -, -, -, -, -, u1, -⟩ := all j hj
    have := (made_early hz (List.mem_of_getElem? a0) u1).2.seeds.2.2
    simpa only [stat, a1, a3, many] using this
  have long {x x' : List Bytes} {j} (a1 : List.Forall₂ (Shows (sh z₁.2)) (L j).seeds x)
      (a2 : List.Forall₂ (fun i => Shows (sh z₁.2) ((L j).runs i)) (l.task.partners j) x') : ∀ e ∈ x ++ x', e.length = 64 := fun e he => by
    rcases List.mem_append.1 he with he | he
    exacts [right_of_forall₂ a1 (fun _ _ v => v.1) e he, right_of_forall₂ a2 (fun _ _ v => v.1) e he]
  dsimp only
  split_ifs with some'
  · refine Gives.pure ⟨g₁, le, taken_right ok b b.over hd fun j hj => (post j hj).1.imp (fun u => ⟨u.1, u.2.1⟩) fun ⟨x, x', a1, a2, a3⟩ => .inr ?_⟩
    have : (x ++ x').flatten.length = 64 * (many l.task j + (l.task.partners j).length) := by
      rw [List.length_flatten, List.map_congr_left (long a1 a2), List.map_const', List.sum_replicate, List.length_append,
        ← a1.length_eq, ← a2.length_eq, len j hj, smul_eq_mul, mul_comm]
    exact ⟨_, a3, by omega, this⟩
  have shown (j) (hj : j ∈ l.task.parties \ G.corrupt) : List.Forall₂ (Shows (sh z₁.2)) (L j).seeds ((cutShow l.task w.1 j).take (many l.task j)) ∧
      ∀ i ∈ l.task.partners j, Shows (sh z₁.2) ((L j).runs i) (keyShown l.task w.1 j i) := by
    obtain ⟨x, x', a1, a2, a3⟩ := (post j hj).1.resolve_left fun u => (taken_honest hd some' hj).2.1 u.1
    have n : x.length = many l.task j := a1.length_eq.symm.trans (len j hj)
    have e : cutShow l.task w.1 j = x ++ x' := by
      rw [cutShow, (taken_honest hd some' hj).1, a3, ← n, a2.length_eq, ← List.length_append]; exact pieces_flatten (long a1 a2)
    refine ⟨by rwa [e, List.take_left' n], fun i hi => ?_⟩
    have := getD_of_forall₂ a2 (List.idxOf_lt_length_of_mem hi) i []
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hi), List.getElem_idxOf] at this
    rwa [keyShown, e, ← n, List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  have hist (j) (hj : j ∈ l.task.parties \ G.corrupt) : ∃ own x f, Hist g l.task (h ++ [y]) j (L j) own (sh z₁.2) ∧ (l.task.plan.party l.task j).after (gots h) = .send x f ∧
      Arcs g (sh z₁.2) (L j) own.1.named ∧ Diths g (sh z₁.2) (L j) own.2 ∧
      ∀ b i e, Filled l.task j h.length b i e → own.1.received b i e = handedAt l.task (h ++ [y]) j b i e := by
    obtain ⟨-, -, a1, -, a3, -, -, a4, a5, a6, -, -, a, -, -, -, -, -, ⟨x, f, -, -, v3, -, v5⟩, u7, u8, u9⟩ := all j hj
    exact ⟨a.own, x, f, (u9.push a1 a3 a4 a5 a6 v3 v5).later gr.later, v3, (u7 (by omega)).later gr.later, (u8.1 two).later gr.later,
      fun q i e fd => by rw [u8.2, handedAt_append, hands_filled fd]⟩
  obtain ⟨names, y1, y2⟩ := yields_filterM' (k := k) (g := g) (z := z₁) (f := unbound l (h ++ [y]) w.1) (fun i => i ∈ l.task.parties → i ∈ G.corrupt) l.task.partyList fun i => by
    obtain ⟨v, v1, v2⟩ := fails_yields (h := h ++ [y]) (l := l) (i := i) F ok law g₁ (((cutShow l.task w.1 i).take (many l.task i)).zipIdx.map .swap)
    refine ⟨_, (yields_mapM _ fun j => (yields_g F ok law g₁ _).map _).bind (v1.bind (yields_pure _)), fun e hi => by_contra fun n => ?_⟩
    have hj := mem_sdiff.2 ⟨hi, n⟩
    obtain ⟨own, -, -, u, -⟩ := hist i hj
    rcases of_decide_eq_true e with e | e
    · rw [v2 fun p hp => ?_] at e; · cases e
      obtain ⟨⟨x, c⟩, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨lt, ex⟩ := List.mem_zipIdx' hq
      have lt' : c < many l.task i := by rw [← len i hj, (shown i hj).1.length_eq]; exact lt
      have r : i ∈ l.task.rounders := by_contra fun r => by simp [many, r] at lt'
      refine seed_meets F g₁.2.2 b hi u (by simp) r (by simpa [many, r] using lt') ?_
      have := getD_of_forall₂ (shown i hj).1 (len i hj ▸ lt') 0 []
      rwa [List.getD_eq_getElem _ [] lt, ← ex] at this
    · exact e ((all i hj).2.2.2.2.2.1 ▸ keys_meet F g₁.2.2 b hi u (by simp; omega) rfl _ (shown i hj).2)
  refine y1.then ?_
  split_ifs
  · refine Gives.pure ⟨g₁, le, fun i hi => ⟨(y2 i hi).1, (y2 i hi).2 (mem_olds.1 (y2 i hi).1)⟩, fun e he => ?_, ⟨List.nodup_nil, nofun⟩, nofun⟩
    obtain ⟨⟨i, j⟩, hm, he⟩ := List.mem_filterMap.1 he
    dsimp only at he
    split_ifs at he with hp
    cases he
    obtain ⟨hi, hj⟩ := List.pair_mem_product.1 hm
    refine ⟨card_pair hp.1.ne, insert_subset (List.mem_toFinset.2 hi) (singleton_subset_iff.2 (List.mem_toFinset.2 hj)), fun hd => ?_⟩
    rw [disjoint_insert_left, disjoint_singleton_left] at hd
    have hi' := mem_sdiff.2 ⟨mem_olds.1 hi, hd.1⟩; have hj' := mem_sdiff.2 ⟨mem_olds.1 hj, hd.2⟩
    obtain ⟨e, e1, e2⟩ := twins.grown gr i hi' j hj' hp.2.1
    exact hp.2.2 (F.showsEq G _ _ _ _ _ g₁.2.2 (e1.trans e2.symm) ((shown i hi').2 j hp.2.1)
      ((shown j hj').2 i (partners_symm b (mem_olds.1 hi) hp.2.1)))
  choose own o1 o2 using fun i => own_yields (h := h ++ [y]) (l := l) (i := i) F ok law g₁ ((cutShow l.task w.1 i).take (many l.task i)) (keyShown l.task w.1 i)
  refine (yields_each (yields_old (t := l.task) o1)).then (Gives.pure ⟨g₁, le, fun i hi => ⟨(List.mem_filter.1 hi).1, by_contra fun n => ?_⟩, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩)
  have hj := mem_sdiff.2 ⟨mem_olds.1 (List.mem_filter.1 hi).1, n⟩
  obtain ⟨x, m', f, u1, u2, u3, u4, u5⟩ := hist i hj
  obtain ⟨-, -, a1, -, a3, a4, a5, -⟩ := all i hj
  exact (differs_old (t := l.task) (mem_sdiff.1 hj).1 ▸ (of_decide_eq_true (List.mem_filter.1 hi).2).1).ne (Road.differs_honest (mem_sdiff.1 hj).1 u1 (o2 i _ x _ a3 a1 a4 a5 nu (fun r => by rw [len i hj, many, if_pos r])
    (shown i hj).1 (shown i hj).2 u3 u4 u5) u2)
variable (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (b : Batch l.task)
include F ok law hz b
theorem ready_of {opens w said} {c : Party G → ℕ} (K : Party G → Link G → Prop) (tr : l.attempts = 0) (hd : Road.Heard l.task opens w said m)
    (held : (∃ j ∈ l.task.parties \ G.corrupt, said j ≠ none) → ∃ j v, (j, key, v) ∈ (lt z.2).stored)
    (all : ∀ j ∈ l.task.parties \ G.corrupt, (said j = none ∧ j ∈ m.2) ∨ Road.Blames l.task j (said j) ∨ c j ∈ m.1 ∧ ∃ l', K j l' ∧ Sent' g l.task h j l (c j) (said j) l' z)
    (n : l.n = h.length) (keys : 2 ≤ l.n → ∀ L : Party G → Link G, (∀ j ∈ l.task.parties \ G.corrupt, K j (L j)) → Mated l.task L z ∧ ∀ i ∈ l.task.parties \ G.corrupt,
      ∀ j ∈ l.task.parties \ G.corrupt, i ≠ j → ∃ c, pairOf (sh z.2) (L i) j = some c ∧ pairOf (sh z.2) (L j) i = some c) :
    let x := ByteBlame.sortMessages l w fun j d => (parts l j d).isSome
    Right l.task x m ∧ (¬ x.Nonempty → ∃ L, Road.Ready g l l.task h key (cutAll l w) c L m z) := by
  have parse {j l' w} (hj : j ∈ l.task.parties \ G.corrupt) (u : Sent' g l.task h j l (c j) w l' z) : ∃ p, w = some (Road.flat p) ∧
      Wrote g (sh z.2) l' l'.last p ∧ parts l j (Road.flat p) = some p ∧ (Road.flat p).length ≠ 1 := by
    obtain ⟨p, a1, -, -, rfl, a5, a6, -⟩ := u
    exact ⟨p, a1, a6, F.parses G g _ l l' _ p ok.1 b a5.t a5.n (fields_early a5 tr) (mem_sdiff.1 hj).1 a6⟩
  refine ⟨taken_right ok b b.over hd fun j hj => (all j hj).imp_right (Or.imp_right fun ⟨_, l', _, u⟩ =>
    let ⟨_, a1, _, a2, a3⟩ := parse hj u; ⟨_, a1, a3, by rw [a2]; rfl⟩), fun none' => ?_⟩
  have went (j) (hj : j ∈ l.task.parties \ G.corrupt) := ((all j hj).resolve_left fun u => (taken_honest hd none' hj).2.1 u.1).resolve_left
    (taken_honest hd none' hj).2.2
  have : ∀ j, ∃ l', j ∈ l.task.parties \ G.corrupt → K j l' ∧ Sent' g l.task h j l (c j) (said j) l' z := fun j => by
    by_cases hj : j ∈ l.task.parties \ G.corrupt
    exacts [(went j hj).2.imp fun _ u _ => u, ⟨l, fun u => absurd u hj⟩]
  choose L hL using this
  obtain ⟨j₀, h₀⟩ := honest_nonempty ok.1 b.1
  have pairs (one : 1 ≤ l.n) : Mated l.task L z ∧ ∀ i ∈ l.task.parties \ G.corrupt, ∀ j ∈ l.task.parties \ G.corrupt, i ≠ j →
      ∃ c, pairOf (sh z.2) (L i) j = some c ∧ pairOf (sh z.2) (L j) i = some c := by
    rcases one.eq_or_lt with one | two
    swap
    · exact keys two L fun j hj => (hL j hj).1
    have mate (i) (hi : i ∈ l.task.parties \ G.corrupt) (j) (hj : j ∈ l.task.parties \ G.corrupt) (ne : i ≠ j) : (∃ c, pairOf (sh z.2) (L i) j = some c ∧
        pairOf (sh z.2) (L j) i = some c) ∧ (j ∈ l.task.partners i → (sh z.2).names[(L i).runs j]? = (sh z.2).names[(L j).runs i]?) := by
      obtain ⟨_, -, a2, a3, a4, a5, -⟩ := (hL i hi).2; obtain ⟨_, -, b2, b3, b4, b5, -⟩ := (hL j hj).2
      have far {x : Link G} (u : Like l x) : ¬ Parted l.task x := fun v => by have := u.n ▸ v.2; unfold lockAt at this; split_ifs at this <;> omega
      have := F.mates G k g ok law z _ _ hz (List.mem_of_getElem? a2) (List.mem_of_getElem? b2) (a3.resolve_right (far a5))
        (b3.resolve_right (far b5)) (a5.t ▸ b) (a5.n.trans one.symm)
        (b5.n.trans one.symm) (b5.t.trans a5.t.symm) (b5.rid.trans a5.rid.symm) (by rwa [a4, b4])
      rw [a4, b4, a5.t] at this
      exact this
    refine ⟨fun i hi j hj p => ?_, fun i hi j hj ne => (mate i hi j hj ne).1⟩
    have ne : i ≠ j := fun e => by
      subst e
      exact ((mem_others_iff (l := { l with party := i }) b.1).1 (Keep.partners_sub (l := { l with party := i }) b.1 p)).1 rfl
    obtain ⟨_, -, -, -, a4, a5, -, -, -, a, -, -, -, -, -, -, arcs, -⟩ := (hL i hi).2
    obtain ⟨x, -, u, -⟩ := arcs (n ▸ one.le) j (by rwa [a4, a5.t])
    obtain ⟨v, ⟨e, he, -⟩, -⟩ := u .rounding nofun false
    exact ⟨e, he, ((mate i hi j hj ne).2 p).symm.trans he⟩
  refine ⟨L, fun j => ?_, ⟨fun j hj => ?_, fun one => (pairs one).2, fun i hi j hj =>
    (hL i hi).2.choose_spec.2.2.2.2.2.2.2.1.2.trans (hL j hj).2.choose_spec.2.2.2.2.2.2.2.1.2.symm⟩, fun one => (pairs (n ▸ one)).1,
    held ⟨j₀, h₀, (taken_honest hd none' h₀).2.1⟩, fun j hj => ?_⟩
  · unfold cutAll
    rcases e : (w j).bind (parts l j) with _ | p
    · refine .inr ⟨fun hj => ?_, rfl⟩
      obtain ⟨d, e1, -, e2⟩ := Road.taken_none none' hj
      rw [e1, Option.bind_some] at e; rw [e] at e2; cases e2
    · obtain ⟨d, -, e⟩ := Option.bind_eq_some_iff.1 e
      exact .inl ⟨d, e⟩
  · obtain ⟨p, a1, a2, a3, -⟩ := parse hj (hL j hj).2
    obtain ⟨_, -, -, -, a4, a5, -⟩ := (hL j hj).2
    exact ⟨a4, a5, fields_early a5 tr, by rwa [cutAll, (taken_honest hd none' hj).1, a1, Option.bind_some, a3]⟩
  · obtain ⟨_, -, a2, a3, -, -, -, a7⟩ := (hL j hj).2
    exact ⟨(went j hj).1, a2, a3, a7⟩
omit b
theorem reply_rule (b : Batch t) {y : Road.Flown G} {word c L m₁ f₁} (H : Holding g t h y word) (R : Road.Ready g y.1 t h key y.2.1 c L m z)
    (fly : (t.plan.party t i).after (gots (h ++ [y])) = .send m₁ f₁) :
    Gives k g (ByteBlame.gather (y.next g) y.2.2.1 false fun j => .reply (c j) y.2.2.1.common (y.2.2.1.own j)) m z fun w m' z' =>
      let x := ByteBlame.sortMessages (y.next g) w.1 fun j d => (parts (y.next g) j d).isSome
      Good k g z' ∧ Le m m' ∧ Right t x m' ∧ (¬ x.Nonempty → ∃ L, Road.Ready g (y.next g) t (h ++ [y]) key (cutAll (y.next g) w.1) c L m' z') := by
  obtain rfl := H.task
  have early : y.1.n ≠ lockAt y.1.task := by
    have := ((F.staged G _ ok.1 b).fly i _ _ _ (gots_eq ▸ fly)).2.1; have := H.n; simp at *; omega
  refine (gather_rule (l := y.next g) (x := fun j => .reply (c j) y.2.2.1.common (y.2.2.1.own j)) F ok law hz false (fun j => [c j]) (fun _ => True)
    (fun j z => z.1.links[c j]? = some (L j) ∧ Road.Waits g y.1.task h j (L j) z)
    (fun j w _ z => Road.Blames y.1.task j w ∨ ∃ l', Road.Kin (L j) l' ∧ Sent' g y.1.task (h ++ [y]) j (y.next g) (c j) w l' z)
    (apart_links (fun j hj => ⟨(R.waits j hj).1, (R.waits j hj).2.1, (R.written.wrote j hj).1⟩) fun _ _ u => (List.mem_singleton.1 u).symm)
    (fun j _ _ _ _ gr sp u => have := sp _ (List.mem_singleton_self _); ⟨(this _ u.1).1, u.2.keep u.1 gr this⟩)
    (fun _ _ _ _ _ _ _ gr sp u => u.imp_right fun ⟨l', a, u⟩ => ⟨l', a, u.keep gr (sp _ (by simp))⟩)
    (fun j hj z₁ w z₂ g₁ _ gr gr' _ u mk => ⟨trivial, seat_step F ok law g₁ gr' b H (R.written.grown gr) hj u.1 (R.open rfl early hj) u.2 fly mk, nofun⟩)
    (fun j hj _ u => .inr ((mutes u.1 (R.written.wrote j hj).1 ((R.written.wrote j hj).2.1.t ▸ b)).1 _ _)) trivial fun j hj => ⟨(R.waits j hj).2.1, (R.waits j hj).2.2.2⟩).mono fun w m' z' ⟨le, g₁, gr, _, said, hd, post⟩ => ⟨g₁, le, ?_⟩
  refine ready_of (l := y.next g) F ok law g₁ b (fun j l' => Road.Kin (L j) l') H.tries hd (fun _ => R.held.imp fun _ u => u.imp fun _ v => gr.recs v)
    (fun j hj => (post j hj).1.imp (fun u => ⟨u.1, u.2.1⟩) (Or.imp_right fun u => ⟨le.1 (R.waits j hj).1, u⟩)) (by simp [next, Road.took, H.n]) fun two L' kin => ?_
  have one : 1 ≤ y.1.n := by simp [next, Road.took] at two; omega
  have runs (j) (hj : j ∈ y.1.task.parties \ G.corrupt) : (L' j).runs = (L j).runs := (kin j hj).runs (by rw [(R.written.wrote j hj).2.1.n]; omega)
  refine ⟨fun i hi j hj p => ?_, fun i hi j hj ne => ?_⟩
  · rw [runs i hi, runs j hj]; exact (R.twins (H.n ▸ one)).grown gr i hi j hj p
  · unfold pairOf; rw [(kin i hi).keys, (kin j hj).keys]; exact (R.written.grown gr).paired one i hi j hj ne
theorem start_rule {S : List (Party G)} {K roster name} (e : l.task = .batch S.toFinset key K) (b : Batch l.task) (sorted : S = S.toFinset.sort (· ≤ ·))
    (one : ∀ key', Keep.Held z.1 key' name key.committee → key'.rho = key.rho → key'.t = key.t → key' = key)
    (p : l.parts = taskOf S K roster name (hashOf g "key" (keyInput g key)))
    (new : l = { stat l with keys := l.keys }) :
    Gives k g (ByteBlame.gather l {} true fun j => .start j (encode l.parts)) m z fun w m' z' =>
      let x := ByteBlame.sortMessages l w.1 fun j d => (parts l j d).isSome
      Good k g z' ∧ (Road.Bad g (key, []) z' ∨ Le m m' ∧ Right l.task x m' ∧ (¬ x.Nonempty → ∃ L, Road.Ready g l l.task [] key (cutAll l w.1) w.2 L m' z')) := by
  refine (gather_rule (l := l) (x := fun j => .start j (encode l.parts)) F ok law hz true (fun _ => []) (fun z₁ => z₁.1.stored = z.1.stored) (fun _ _ => True)
    (fun j w c z => Road.Bad g (key, []) z ∨ w = none ∨ (∃ v, (j, key, v) ∈ (lt z.2).stored) ∧ ∃ l', Sent' g l.task [] j l c w l' z)
    (fun _ _ => ⟨nofun, fun _ u => u.elim, nofun⟩) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ w _ _ _ _ gr sp u => u.imp (·.grown gr) (Or.imp_right fun ⟨⟨v, a⟩, l', u⟩ => ⟨⟨v, gr.recs a⟩, l', u.keep gr (sp _ (by obtain ⟨_, rfl, -⟩ := u; simp))⟩))
    (fun j hj z₁ w z₂ g₁ g₂ _ _ rc _ mk => ?turn) (fun _ _ _ _ => .inl rfl) rfl fun _ _ => trivial).mono fun w m' z' ⟨le, g₁, gr, _, said, hd, post⟩ => ⟨g₁, ?after⟩
  case turn =>
    obtain ⟨r1, ⟨rfl, -⟩ | ⟨l', a1, a2, a3, a4, a5, a6⟩⟩ := F.starts G k g ok law j _ _ _ _ g₁ mk
    · exact ⟨r1.trans rc, .inr (.inl rfl), nofun⟩
    refine ⟨r1.trans rc, ?_, fun _ _ => by omega⟩
    by_cases bad : Clashes g key z₂.2
    · exact .inl (.inl bad)
    have ok' := b.1; rw [e] at ok'
    have hj' : j ∈ S := List.mem_toFinset.1 (by have := (mem_sdiff.1 hj).1; rwa [e] at this)
    obtain ⟨o1, key', o2, o3, o4⟩ := F.opened G k g ok law z₂ _ S key.committee K roster name _ g₂ a5 (by rw [a3]; rfl) sorted ok'.1 (a4 ▸ hj')
      (size_small ok.1 ok') (a1.trans (by rw [p]))
    obtain ⟨q1, q2⟩ := key_same o4 bad
    obtain rfl := one key' ⟨o3.1, by rw [← rc, ← r1]; exact o3.2⟩ q1 q2
    have t' : l'.task = l.task := o2.trans e.symm
    obtain ⟨⟨p1, x, p2, p3⟩, held, a, ha, s, f, b1, b2, b3, b4, b5, b6⟩ := a6 (t' ▸ b)
    have like : Like l l' := by rw [new, a3]; exact ⟨t', o1.trans p.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [t'] at b1 b3
    refine .inr (.inr ⟨held _ _ _ o2, _, x, p3, p1, t' ▸ put_open (t' ▸ b) (by rw [a3]; rfl) (by rw [t', a4]; exact (mem_sdiff.1 hj).1) _, a4,
      like.put _, p2, by rw [a3]; rfl, ⟨by rw [a3]; rfl, by rw [a3]; rfl⟩, a, ha, b2, by rw [b3], by rw [b3]; rfl, by rw [b3]; rfl,
      ⟨s, f, b4, b5, b1, ⟨⟨0, 0, 0⟩, by cases b1; rfl⟩, fun u => absurd rfl u⟩, nofun, ⟨nofun, b6⟩, nofun⟩)
  case after =>
    by_cases bad : Road.Bad g (key, []) z'
    · exact .inl bad
    have went (j) (hj : j ∈ l.task.parties \ G.corrupt) : said j = none ∧ j ∈ m'.2 ∨
        (∃ v, (j, key, v) ∈ (lt z'.2).stored) ∧ ∃ l', Sent' g l.task [] j l (w.2 j) (said j) l' z' := by
      rcases (post j hj).1 with u | u | u | u
      exacts [.inl ⟨u.1, u.2.1⟩, (bad u).elim, .inl ⟨u, (hd j (mem_sdiff.1 hj).1).2 rfl u⟩, .inr u]
    refine .inr ⟨le, ready_of F ok law g₁ b (fun _ _ => True) (by rw [new]; rfl) hd (fun ⟨j, hj, u⟩ => ?_) (fun j hj => ?_) (by rw [new]; rfl)
      fun two => absurd two (by rw [new]; exact Nat.not_succ_le_zero 1)⟩
    · exact ⟨j, ((went j hj).resolve_left fun v => u v.1).1⟩
    · refine (went j hj).imp_right fun ⟨_, l', u⟩ => .inr ⟨(post j hj).2 rfl ?_, l', trivial, u⟩
      obtain ⟨_, e, -⟩ := u; rw [e]; rfl
end MoulinMajority.WithoutKeyFile.Gate
