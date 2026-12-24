import Moulin.Proof.Majority.Roster.LoneKey
import MoulinUnaided.Proof.Whole.Crs.ChainBase
open Moulin.Engine MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open MoulinUnaided.Whole.KeyStore (place_inj)
open MoulinUnaided.Whole.KeyStore.Chain (halfOf Below look_cons look_filter)
variable {G : Setup} {ι : Type} {D : Finset (Fin 256)} {ρ : Rules G} {N : ℕ} {k : Supply D G} {u : Book G ι} {w w' : World G}
  {T T' : Written} {c : ℕ} {j : Party G} {t : Moulin.Engine.Task G} {d : Digest G} {gate : ℕ → ℕ}

theorem at_old (t : Moulin.Engine.Task G) (n) : (t.at n).old = t.old := by obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem at_to (t : Moulin.Engine.Task G) (n) : (t.at n).to = t.to := by obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem at_ok {n} (h : (t.at n).Ok) : t.Ok := by obtain ⟨_ | _ | _⟩ := t <;> exact h
theorem inv_empty (hρ : ρ.Ok) : Inv ρ N k (Book.empty : Book G ι) ⟨[], [], [], []⟩ k.first :=
  ⟨tame_empty hρ, rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩, Nat.zero_le _, ⟨∅, le_rfl, fun _ ⟨_, _, h, _⟩ => nomatch h.lt⟩,
    ⟨List.nodup_nil, fun _ h => nomatch h⟩, fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h),
    fun _ _ _ _ h => (nomatch h), fun _ _ _ h => nomatch h⟩
theorem Level.leader (l : Level w w') : Leader w' c ↔ Leader w c := by simp only [Leader, l.head]
theorem Inv.level (h : Inv ρ N k u w T) (hw : Tame ρ w') (l : Level w w') : Inv ρ N k u w' T := by
  refine ⟨hw, h.first, l.length ▸ h.fresh, h.cap, ?_, ?_, h.kept, ?_, h.gates, ?_, fun i d s e => ?_⟩
  · simpa only [l.leader] using h.leaders
  · simpa only [l.leader] using h.once
  · simpa only [l.head] using h.rings
  · simpa only [l.head] using h.totals
  · simpa only [l.head, Old, l.length] using h.sent i d s e
theorem Inv.count (h : Inv ρ N k u w T) {l : List ℕ} (h1 : l.Nodup) (h2 : ∀ c ∈ l, Leader w c) : l.length ≤ u.leads := by
  obtain ⟨L, hL, m⟩ := h.leaders
  rw [← List.toFinset_card_of_nodup h1]
  exact (card_le_card fun c hc => m c (h2 c (List.mem_toFinset.1 hc))).trans hL
theorem Inv.moments_le (h : Inv ρ N k u w T) : u.moments.length ≤ u.leads := h.count h.once.1 h.once.2
theorem leader {e} (hs : (seenOf w)[c]? = some (j, d, e)) (hj : (honest d.1.old).head? = some j) (ht : d.1.to.isSome) :
    Leader w c := ⟨j, d.1, head_seen hs, hj, ht⟩
theorem Inv.now (h : Inv ρ N k u w T) (hs : (seenOf w)[c]? = some (j, d, some .two)) (hj : (honest d.1.old).head? = some j)
    (ht : d.1.to.isSome) {y} (hy : u.notes.kept.lookup (c, 1) = some y) : u.moments.length < G.R := by
  refine lt_of_lt_of_le ?_ ((h.count (l := c :: u.moments) (List.nodup_cons.2 ⟨(h.kept c 1 y hy).1 rfl, h.once.1⟩) ?_).trans h.cap)
  · exact Nat.lt_succ_self _
  · exact List.forall_mem_cons.2 ⟨leader hs hj ht, h.once.2⟩
theorem Set.mono {s P P'} (h : Set k T s P) (i : P' ⊆ P) : Set k T s P' := let ⟨b, e, h⟩ := h; ⟨b, e, fun j hj => h j (i hj)⟩
theorem Inv.source (h : Inv ρ N k u w T) (hk : Keyed N k) {s} (hs : u.source D gate t = some s) (ht : t.Ok) :
    Below u.moments.length s ∧ (T.2 = false → Below N s → Set k T s t.old) := by
  have held {home no P} (hP : P ⊆ G.on home) (e : ((u.gates[gate no]?.join.filter (·.1 = home)).map
      fun y => Source.string y.2.1 y.2.2) = some s) : Below u.moments.length s ∧ (T.2 = false → Below N s → Set k T s P) := by
    obtain ⟨⟨a, x, n⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨e2, e'⟩ := Option.filter_eq_some_iff.1 e1
    obtain rfl : a = home := of_decide_eq_true e'
    have := h.gates a x n (List.mem_of_getElem? (Option.join_eq_some_iff.1 e2))
    exact ⟨this.1, fun f b => (this.2 f b).mono hP⟩
  obtain ⟨_ | _ | _⟩ := t <;> simp only [Book.source] at hs
  · split_ifs at hs with a
    cases hs
    refine ⟨trivial, fun _ _ => ⟨_, h.first, fun i hi => ⟨?_, rfl⟩⟩⟩
    simp only [Block.keys, halfOf, Source.slot, Store.ring, hk.fixed, (mem_filter.1 hi).2, if_pos a]
  · exact held ht.2.1 hs
  · split_ifs at hs with a
    exact held ht.2.1 hs

theorem rest_eq (h : ∀ i ∈ d.1.old \ G.C, Named w d i) : u.rest (seenOf w) .two d j = others u d j := by
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨n, e, a, ha, e1, e2⟩ := h i (mem_erase.1 hi).2
  change (((nonce d i).filter _).bind _).elim _ _ = _
  rw [e, Option.filter_some, if_pos (decide_eq_true ⟨_, by rw [seenOf, Option.mem_def, List.getElem?_map, ha]; rfl, e1, e2⟩)]; rfl

theorem rest_cons {v : Book G ι} {y} (h : Old w d) (e : v.drawn = (w.runs.length, y) :: u.drawn) (i) : others v d i = others u d i := by
  refine sum_congr rfl fun x _ => congrArg (Option.elim · _ _) ?_
  change (nonce d x).bind _ = (nonce d x).bind _
  rcases e' : nonce d x with _ | n
  · rfl
  · simp only [Option.bind_some, e, look_cons, if_neg (h x n e').ne]
theorem Inv.start (h : Inv ρ N k u w T) (hw : Tame ρ w') (b : Began w w' j t) {leads : Prop} {_ : Decidable leads}
    (hl : leads ↔ (honest t.old).head? = some j ∧ t.to.isSome) (cap : ¬ (leads ∧ G.R ≤ u.leads)) {r : KeyStore.Ring G ι}
    (h1 : Below u.moments.length r.source)
    (h2 : T.2 = false → Below N r.source → ∀ i ∈ t.old, r.two i = (k.1.ring r.source.slot).1 i)
    (o : Fin 4 → Pledge) (made) :
    Inv ρ N k { u with
      notes := { u.notes with made := made, kept := .ofFn (fun e => ((w.runs.length, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
      rings := (w.runs.length, r) :: u.rings, drawn := (w.runs.length, fun e => ((o e).1, (o e).2.1)) :: u.drawn
      leads := if leads then u.leads + 1 else u.leads } w' T := by
  have old {c j t} (a : Head w c j t) : Head w' c j t := (b.head ..).2 (.inl a)
  have back {c j t} (a : Head w' c j t) (e : c ≠ w.runs.length) : Head w c j t := ((b.head ..).1 a).resolve_right fun q => e q.1
  have out : w.runs.length ∉ u.moments := fun m => let ⟨_, _, a, _⟩ := h.once.2 _ m; lt_irrefl _ a.lt
  have kept (c e) (q : c ≠ w.runs.length) : List.lookup (c, e) (.ofFn (fun e => ((w.runs.length, e), (o e).1, (o e).2.2)) ++
      u.notes.kept) = u.notes.kept.lookup (c, e) := by simp [look_cons, q]
  obtain ⟨L, hL, m⟩ := h.leaders
  refine ⟨hw, h.first, fun c hc => ?_, ?_, ⟨if leads then insert w.runs.length L else L, ?_, fun c ⟨j', t', a, e⟩ => ?_⟩,
    ⟨h.once.1, fun c hc => let ⟨j, t, a, e⟩ := h.once.2 c hc; ⟨j, t, old a, e⟩⟩, fun c x y e => ?_, fun c r' e => ?_, h.gates,
    fun c s j t e a => h.totals c s j t e (back a fun q => ?_), fun i d l e => ?_⟩
  · have q : c ≠ w.runs.length := by rw [b.length] at hc; omega
    have := h.fresh c (by rw [b.length] at hc; omega)
    simp only [look_cons, if_neg q, kept c _ q]
    exact this
  · have := h.cap
    show (if leads then _ else _) ≤ _
    split_ifs with q
    exacts [by_contra fun z => cap ⟨q, by omega⟩, this]
  · show _ ≤ if leads then _ else _
    split_ifs
    exacts [(card_insert_le _ _).trans (Nat.succ_le_succ hL), hL]
  · rcases (b.head ..).1 a with a | ⟨rfl, rfl, rfl⟩
    · have := m c ⟨j', t', a, e⟩
      split_ifs
      exacts [mem_insert_of_mem this, this]
    · rw [if_pos (hl.2 e)]; exact mem_insert_self ..
  · by_cases q : c = w.runs.length
    · subst q
      obtain rfl : ((o x).1, (o x).2.2) = y := by fin_cases x <;> simpa [look_cons] using e
      exact ⟨fun _ => out, ⟨_, List.lookup_cons_self, rfl⟩, by simp⟩
    · simp only [look_cons, if_neg q]
      exact h.kept c x y (kept c x q ▸ e)
  · simp only [look_cons] at e
    split_ifs at e with q
    · cases e; subst q
      refine ⟨fun s n e => ?_, fun j' t' a => ?_⟩
      · rw [e] at h1; rwa [List.idxOf_eq_length out]
      · obtain a | ⟨-, rfl, rfl⟩ := (b.head ..).1 a
        exacts [absurd a.lt (lt_irrefl _), h2]
    · exact ⟨(h.rings c r' e).1, fun j t a => (h.rings c r' e).2 j t (back a q)⟩
  · rw [q, (h.fresh _ le_rfl).2.2.2] at e; cases e
  · obtain ⟨h3, c, e1, a, h4⟩ := h.sent i d l e
    refine ⟨h3.mono (by rw [b.length]; omega), c, e1, old a, ?_⟩
    simp only [look_cons, if_neg a.lt.ne]
    rw [rest_cons (u := u) h3 rfl]
    exact h4

theorem Inv.passed (h : Inv ρ N k u w T) {e} (hs : (seenOf w)[c]? = some (j, d, e)) (hj : (honest d.1.old).head? = some j) :
    Inv ρ N k { u with
      gates := u.gates ++ [d.1.to.bind fun x => (u.totals.lookup c).map fun s => (x, s, u.moments.idxOf c)] } w T := by
  refine ⟨h.tame, h.first, h.fresh, h.cap, h.leaders, h.once, h.kept, h.rings, fun home s n m => ?_, h.totals, h.sent⟩
  refine (List.mem_append.1 m).elim (h.gates home s n) fun m => ?_
  obtain ⟨x, e1, m⟩ := Option.bind_eq_some_iff.1 (List.mem_singleton.1 m).symm
  obtain ⟨s', e2, m⟩ := Option.map_eq_some_iff.1 m
  cases m
  have := h.totals c s j d.1 e2 (head_seen hs) hj (by rw [e1]; rfl)
  rw [Task.new, e1] at this
  exact ⟨List.idxOf_lt_length_of_mem this.1, this.2⟩
theorem under_two : d.under .two = d := if_neg nofun
theorem Inv.total (h : Inv ρ N k u w T) (hk : Keyed N k) (hs : (seenOf w)[c]? = some (j, d, some .two)) {x : KeyStore.Ring G ι}
    (hx : u.rings.lookup c = some x) {r} (hp : u.notes.Passes x.two j .two d r) (old : j ∈ d.1.old) :
    Inv ρ N k { u with totals := (c, ∑ i ∈ d.1.old, piece (r.aux i)) :: u.totals } w T := by
  refine ⟨h.tame, h.first, fun n hn => ?_, h.cap, h.leaders, h.once, h.kept, h.rings, h.gates, fun n s j' t e a hj ht => ?_, h.sent⟩
  · simp only [look_cons, if_neg ((head_seen hs).lt.trans_le hn).ne']
    exact h.fresh n hn
  simp only [look_cons] at e
  split_ifs at e with q
  swap
  · exact h.totals n s j' t e a hj ht
  cases e; subst q
  obtain ⟨rfl, rfl⟩ := a.unique (head_seen hs)
  obtain ⟨h1, h2, -⟩ := h.tame.two hs old
  have sent (i) (hi : i ∈ d.1.old \ G.C) : u.notes.sent.lookup (i, .two, d) = some (r.aux i) := by
    obtain ⟨d', q1, q2⟩ := hp.1 i hi
    have t1 : d'.1 = d.1 := Digest.fst_of_near (Digest.near_of_held q1)
    rw [Digest.held, Digest.held, if_pos old, if_pos (t1 ▸ old)] at q1
    rwa [q1, under_two] at q2
  obtain ⟨-, c', e1, -, h3⟩ := h.sent j' d _ (sent j' h1)
  obtain rfl : c' = n := Option.some.inj (e1.symm.trans h2)
  rw [if_pos hj] at h3
  obtain ⟨x', e2, m, h3⟩ := h3 ht
  obtain rfl : x' = x := Option.some.inj (e2.symm.trans hx)
  refine ⟨m, fun f hn => ?_⟩
  have low : Below N x'.source := by
    rcases e : x'.source with _ | ⟨s, n⟩
    exacts [trivial, ((h.rings _ _ hx).1 s n e).trans hn]
  convert h3 f hn using 2
  rw [← sum_sdiff (inter_subset_left (s₂ := G.C)), sdiff_inter_self_left, ← add_sum_erase _ _ h1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => ?_)) (sum_congr rfl fun i hi => ?_)
  · obtain ⟨-, n, e3, -, h4⟩ := h.sent i d _ (sent i (mem_erase.1 hi).2)
    rw [if_neg fun z => (mem_erase.1 hi).1 (Option.some.inj (z.symm.trans hj))] at h4
    obtain ⟨v, h4, h5⟩ := h4
    change _ = ((nonce d i).bind _).elim _ _
    rw [e3, Option.bind_some, h4, ← h5]; rfl
  · obtain ⟨y, k1, k2⟩ := hp.2 (.inr old) i (mem_inter.1 hi).1
    rw [(h.rings _ _ hx).2 _ _ a f low i (mem_inter.1 hi).1] at k2
    rw [← hk.bound _ low i (mem_inter.1 hi).2 _ _ _ k2, piece, piece, k1, List.take_of_length_le (Digits.list_length y).le]

theorem piece_opening (y : Piece × Bits) : piece (LatticeCommit.opening y) = y.1 := piece_digits _ _
def opened (u : Book G ι) (c : ℕ) (j : Party G) (e : Echo) (d : Digest G) (y : Piece × Bits) (l : List ℕ) : Book G ι := { u with
  notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, number e)), sent := ((j, e, d), LatticeCommit.opening y) :: u.notes.sent }
  moments := l }
theorem kept_opened {e y l x z} (h : (opened u c j e d y l).notes.kept.lookup x = some z) :
    x ≠ (c, number e) ∧ u.notes.kept.lookup x = some z := by
  simp only [opened, look_filter] at h
  split_ifs at h with q
  exact ⟨q, h⟩
theorem Inv.opened (h : Inv ρ N k u w T) {e y} (hs : (seenOf w)[c]? = some (j, d, some e))
    (hy : u.notes.kept.lookup (c, number e) = some y) {y'} (hj : j ∈ e.pieces (d.under e).1)
    (hn : ¬ (e = .two ∧ (honest d.1.old).head? = some j ∧ d.1.to.isSome)) (hy' : (honest d.1.old).head? ≠ some j → y' = y) :
    Inv ρ N k (Chain.opened u c j e (d.under e) y' u.moments) w T := by
  refine ⟨h.tame, h.first, fun n hn => ⟨(h.fresh n hn).1, (h.fresh n hn).2.1, fun x => ?_, (h.fresh n hn).2.2.2⟩, h.cap, h.leaders,
    h.once, fun n x z e => h.kept n x z (kept_opened e).2, h.rings, h.gates, h.totals, fun i d' l q => ?_⟩
  · exact Option.eq_none_iff_forall_ne_some.2 fun z q => by cases ((h.fresh n hn).2.2.1 x).symm.trans (kept_opened q).2
  simp only [Chain.opened, look_cons] at q
  split_ifs at q with z
  swap
  · exact h.sent i d' l q
  cases z; cases q
  rw [under_two] at hj ⊢
  obtain ⟨-, h1, h2, -⟩ := h.tame.two hs hj
  refine ⟨h2, c, h1, head_seen hs, ?_⟩
  split_ifs with z
  · exact fun q => absurd ⟨rfl, z, q⟩ hn
  rw [hy' z, piece_opening]
  exact (h.kept c 1 y hy).2.1
theorem rank_inj (hG : G.Ok) {r} {i j : Party G} (hi : i ∈ G.on r) (hj : j ∈ G.on r) (e : rank i = rank j) : i = j := by
  refine place_inj hG false r hi hj (Fin.ext ?_)
  have := congrArg Fin.val e
  have h1 := hG.1 i
  have h2 := hG.1 j
  simp only [rank, place, Fin.val_ofNat, Bool.false_eq_true, if_false, add_zero] at this ⊢
  omega
theorem block_keys (hG : G.Ok) (hk : Keyed N k) (m : Lead G) (b s) {i} (hi : i ∈ m.d.1.new) :
    (k.block m b).keys false i = (k.1.ring (Source.string s m.n).slot).1 i ∧ (k.block m b).2.1 (rank i) = k.wide (.row m.n i) := by
  have e : ∃ j ∈ m.d.1.new, place false j = place false i := ⟨i, hi, rfl⟩
  have e' : ∃ j ∈ m.d.1.new, rank j = rank i := ⟨i, hi, rfl⟩
  simp only [Block.keys, Supply.block, dif_pos e, dif_pos e', hk.cells]
  obtain ⟨h1, h2⟩ := e.choose_spec
  obtain ⟨h3, h4⟩ := e'.choose_spec
  generalize e.choose = x at h1 h2
  generalize e'.choose = x' at h3 h4
  rcases q : m.d.1.to with _ | r <;> rw [Task.new, q] at hi h1 h3
  · cases hi
  · rw [place_inj hG false r h1 hi h2, rank_inj hG h3 hi h4]; exact ⟨rfl, rfl⟩
theorem Inv.lead (h : Inv ρ N k u w T) (hG : G.Ok) (hk : Keyed N k) {y y' r x} (hs : (seenOf w)[c]? = some (j, d, some .two))
    (hy : u.notes.kept.lookup (c, 1) = some y) (hj : (honest d.1.old).head? = some j) (ht : d.1.to.isSome) (hr : u.rings.lookup c = some r)
    (g1 : T'.1 none = T.1 none) (g2 : T'.2 = false → T.2 = false ∧ ∀ s b, T.1 s = some b → T'.1 s = some b)
    (g3 : let m : Lead G := ⟨u.moments.length, .two, d, others u d j, r.source, r.two j, x, y'⟩
      m.n < N → T'.2 = false → ∃ b, T'.1 (some (k.total m)) = some (k.block m b)) :
    Inv ρ N k (Chain.opened u c j .two d y' (u.moments ++ [c])) w T' := by
  have out := (h.kept c 1 y hy).1 rfl
  have set {s P} (f : T'.2 = false) (a : Set k T s P) : Set k T' s P := let ⟨b, e, a⟩ := a; ⟨b, (g2 f).2 _ _ e, a⟩
  have mark {n s P} (a : Marked N k u T n s P) : Marked N k (Chain.opened u c j .two d y' (u.moments ++ [c])) T' n s P := by
    refine ⟨List.mem_append_left _ a.1, ?_⟩
    simp only [Chain.opened, List.idxOf_append_of_mem a.1]
    exact fun f l => set f (a.2 (g2 f).1 l)
  refine ⟨h.tame, g1.trans h.first, fun n hn => ⟨(h.fresh n hn).1, (h.fresh n hn).2.1, fun x => ?_, (h.fresh n hn).2.2.2⟩, h.cap,
    h.leaders, ⟨?_, fun n hn => ?_⟩, fun n x z e => ?_, fun n r' e => ⟨fun s m q => ((h.rings n r' e).1 s m q).trans_le ?_,
      fun j t a f => (h.rings n r' e).2 j t a (g2 f).1⟩, fun home s n m => ?_,
    fun n s j t e a b b' => mark (h.totals n s j t e a b b'), fun i d' l q => ?_⟩
  · exact Option.eq_none_iff_forall_ne_some.2 fun z q => by cases ((h.fresh n hn).2.2.1 x).symm.trans (kept_opened q).2
  · exact List.nodup_append.2 ⟨h.once.1, List.nodup_singleton _, fun a ha b hb e => out (List.mem_singleton.1 hb ▸ e ▸ ha)⟩
  · exact (List.mem_append.1 hn).elim (h.once.2 n) fun e => List.mem_singleton.1 e ▸ leader hs hj ht
  · obtain ⟨e1, e2⟩ := kept_opened e
    refine ⟨fun hx m => (List.mem_append.1 m).elim ((h.kept n x z e2).1 hx) fun q => e1 ?_, (h.kept n x z e2).2⟩
    rw [List.mem_singleton.1 q, hx]; rfl
  · show _ ≤ List.idxOf n (u.moments ++ [c])
    rw [List.idxOf_append]
    split_ifs with q
    exacts [le_rfl, List.idxOf_le_length.trans (Nat.le_add_left _ _)]
  · exact ⟨(h.gates home s n m).1.trans_le (by simp [Chain.opened]), fun f l => set f ((h.gates home s n m).2 (g2 f).1 l)⟩
  simp only [Chain.opened, look_cons] at q
  split_ifs at q with z
  swap
  · obtain ⟨h1, n, h2, h3, h4⟩ := h.sent i d' l q
    refine ⟨h1, n, h2, h3, ?_⟩
    split_ifs at h4 ⊢
    exacts [fun q => let ⟨r, a, b⟩ := h4 q; ⟨r, a, mark b⟩, h4]
  cases z; cases q
  obtain ⟨-, h1, h2, -⟩ := h.tame.two hs (mem_sdiff.1 (mem_of_head_honest hj)).1
  refine ⟨h2, c, h1, head_seen hs, ?_⟩
  rw [if_pos hj, piece_opening]
  have e : (u.moments ++ [c]).idxOf c = u.moments.length := by simp [List.idxOf_append, out]
  refine fun _ => ⟨r, hr, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  simp only [Chain.opened, e]
  intro f l
  obtain ⟨b, q⟩ := g3 l f
  exact ⟨_, q, fun i hi => block_keys hG hk _ b _ hi⟩
end MoulinUnaided.Whole.CrsLayer.Chain
