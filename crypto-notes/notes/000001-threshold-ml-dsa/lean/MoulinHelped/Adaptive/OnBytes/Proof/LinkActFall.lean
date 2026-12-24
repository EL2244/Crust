import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepCall
/-! # The fall of a host keeps the invariant -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G}

/-- What the falls of the places L leave of the steps. -/
structure Dropped (L : List (Party G)) (z z' : Stand G) : Prop where
  falls : z'.falls = z.falls ++ L
  early : z'.w.tags = z.w.tags
  passed : z'.w.committed = z.w.committed
  late : z'.s.tags = z.s.tags
  prep : ∀ (e : ℕ) a, z.w.runs[e]? = some a → ∃ a' ∈ z'.w.runs[e]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.log = a.log ∧
    a'.own.2 = a.own.2 ∧ (a.party ∉ L → a'.wait = a.wait)
  online : ∀ (e : ℕ) a, z.s.runs[e]? = some a → z'.s.runs[e]? = some (if a.party ∈ L then { a with wait := none, result := none } else a)
  waits : ∀ (e : ℕ) a, z.s.runs[e]? = some a → a.party ∉ L → z'.s.fast.waits.lookup e = z.s.fast.waits.lookup e
theorem bears_mono {F F' : Finset (Party G)} (h : G.Bears F') (u : F ⊆ F') : G.Bears F :=
  fun ρ => (card_le_card (inter_subset_inter_left u)).trans (h ρ)
theorem lookup_filter_keep {β : Type} (l : List (ℕ × β)) (p : ℕ × β → Bool) (e : ℕ) (h : ∀ y ∈ l, y.1 = e → p y) :
    (l.filter p).lookup e = l.lookup e := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have t := ih fun y' m => h y' (List.mem_cons_of_mem _ m)
    by_cases c : y.1 = e
    · obtain ⟨a, b⟩ := y; simp only at c; subst c
      simp [List.filter_cons, h _ List.mem_cons_self rfl, List.lookup_cons]
    · obtain ⟨a, b⟩ := y
      have ne : (e == a) = false := by simpa using Ne.symm c
      by_cases q : p (a, b) <;> simp [List.filter_cons, q, List.lookup_cons, ne, t]
theorem dropped (L : List (Party G)) : ∀ z : Stand G, L.Nodup → (∀ j ∈ L, j ∉ z.fallen) → G.Bears (z.fallen ∪ L.toFinset) →
    Dropped L z (dropAll z L) := by
  induction L with
  | nil => exact fun z _ _ _ => ⟨by simp [dropAll], rfl, rfl, rfl, fun _ a m => ⟨a, m, rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ a m => by simpa [dropAll] using m,
      fun _ _ _ _ => rfl⟩
  | cons j L ih =>
    intro z nd out b
    have may : z.May j := ⟨out j List.mem_cons_self, bears_mono b fun i m => by
      simp only [mem_insert, mem_union, List.mem_toFinset, List.mem_cons] at m ⊢; tauto⟩
    have e : dropAll z (j :: L) = dropAll (z.without j) L := by simp only [dropAll, List.foldl_cons, if_pos may]
    have f : (z.without j).fallen = z.fallen ∪ {j} := by simp [Stand.fallen, Stand.without]
    have nj := (List.nodup_cons.1 nd).1
    have d := ih (z.without j) (List.nodup_cons.1 nd).2 (fun i m u => by
      rw [f, mem_union, mem_singleton] at u
      exact u.elim (out i (List.mem_cons_of_mem _ m)) fun e => nj (e ▸ m)) (bears_mono b fun i m => by
      simp only [f, mem_union, mem_singleton, List.mem_toFinset, List.mem_cons] at m ⊢; tauto)
    rw [e]
    refine ⟨d.falls.trans (by simp [Stand.without]), d.early, d.passed, d.late, fun n a m => ?_, fun n a m => ?_, fun n a m u => ?_⟩
    · obtain ⟨a', m', e1, e2, e3, e4, e5⟩ := d.prep n _ (by simp only [Stand.without, List.getElem?_map, m]; rfl)
      refine ⟨a', m', e1, e2, e3, e4, fun u => (e5 fun v => u (List.mem_cons_of_mem _ v)).trans ?_⟩
      exact if_neg fun v : a.party = j => u (v ▸ List.mem_cons_self)
    · rw [d.online n _ (by simp only [Stand.without, List.getElem?_map, m]; rfl)]
      by_cases c : a.party = j
      · simp [c]
      · simp [c]
    · have nj' : a.party ≠ j := fun v => u (v ▸ List.mem_cons_self)
      have m' : (z.without j).s.runs[n]? = some a := by simp only [Stand.without, List.getElem?_map, m, Option.map_some, if_neg nj']
      rw [d.waits n a m' fun v => u (List.mem_cons_of_mem _ v)]
      exact lookup_filter_keep _ _ n fun y _ e => decide_eq_true fun b mb => by rw [e, m] at mb; obtain rfl := Option.some.inj mb; exact nj'
theorem Dropped.fallen {L} {z z' : Stand G} (d : Dropped L z z') : z'.fallen = z.fallen ∪ L.toFinset := by
  simp [Stand.fallen, d.falls]

theorem mem_falling {t : HiddenStore G} (len : t.caps.length = t.cts.length) {c h} : c ∈ t.falling h ↔ c ∉ t.shownKems ∧ Ends t c h := by
  simp only [HiddenStore.falling, List.mem_filter, List.mem_range, decide_eq_true_eq, Ends]
  refine ⟨fun u => u.2, fun u => ⟨?_, u⟩⟩
  rcases u.2 with ⟨x, m, -⟩ | ⟨x, m, -⟩
  exacts [len ▸ (List.getElem?_eq_some_iff.1 m).1, (List.getElem?_eq_some_iff.1 m).1]
theorem mem_ownedBy {β : Type} {l : List β} {o : List (Option (Party G))} {h x} (m : x ∈ ownedBy l o h) :
    ∃ n : ℕ, l[n]? = some x ∧ o[n]? = some (some h) := by
  obtain ⟨y, my, e⟩ := List.mem_filterMap.1 m
  split_ifs at e with c
  obtain ⟨n, u⟩ := List.getElem?_of_mem my
  obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 u
  exact ⟨n, Option.some.inj e ▸ a, c ▸ b⟩
theorem mem_naming (F : Firm k g s σ) (b : (sh σ).sources = []) {c h} (m : c ∈ (sh σ).naming h) :
    c ∈ σ.2.seeded ∧ (sh σ).namesOf[c]? = some (some h) ∨ ∃ x ∈ (sh σ).made, x.2 = c ∧ Ends (sh σ) x.1.1 h := by
  simp only [HiddenStore.naming, HiddenStore.unopened, b, List.zipIdx_nil, List.filter_nil, List.flatMap_nil, List.nil_append,
    List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_filterMap] at m
  rcases m with ⟨x, ⟨mx, u⟩, e⟩ | ⟨y, my, e⟩
  · exact .inr ⟨x, mx, e, ((mem_falling F.fell.lens.1).1 u).2⟩
  · obtain rfl := Sum.getLeft?_eq_some_iff.1 e
    obtain ⟨n, u, v⟩ := mem_ownedBy my
    exact (F.fell.names n c h u v).imp_left fun ⟨w1, w2⟩ => ⟨w1, w2 ▸ v⟩
theorem mem_places {h j} : j ∈ k.places h ↔ k.host j = h := by simp [Kit.places]
theorem lookup_mem {β : Type} {l : List (ℕ × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; rw [e]; simp

theorem signers_sub {t : Task G} {j} (h : j ∈ t.signers) : j ∈ t.parties := by
  rcases t with _ | ⟨S, _, K⟩ | _ <;> simp only [Task.signers, Finset.notMem_empty, mem_filter] at h
  exact h.1
/-- A link of a step of four rounds holds hidden pair keys with the signers that stand, which the fall of h does not show. -/
theorem pads_far (F : Firm k g s σ) {h} (y) (m : y ∈ σ.2.pads) (p : y.1.party ∉ s.fallen ∪ ((k.places h).sort (· ≤ ·)).toFinset)
    {j} (mj : j ∈ mates (s.fallen ∪ ((k.places h).sort (· ≤ ·)).toFinset) y.1) {c} (n : c ∈ (sh σ).falling h)
    (e : pairOf (sh σ) y.1 j = some (.inl c)) : False := by
  obtain ⟨S, -, -, -, -⟩ := F.pads y m
  obtain ⟨y₀, my, b1, b2, -, b4, -, -, b7⟩ := S
  obtain ⟨-, -, ⟨r, -, d⟩, -⟩ := F.firsts.1 y₀ my
  simp only [mates, mem_erase, mem_sdiff, sort_toFinset, mem_union, not_or, mem_places, F.fell.wire] at mj p
  have pj : y₀.2.2.party = y.1.party := congrArg (·.party) b2
  have jo : j ∈ others y₀.2.2 := b7.others pj (by
    simp only [Linking.others, Link.others]
    exact (List.mem_erase_of_ne mj.1).2 (List.mem_append_left _ (by rw [Task.partyList, mem_sort]; exact signers_sub mj.2.1)))
  have ke : pairOf (sh σ) y₀.2.2 j = pairOf (sh σ) y.1 j := by unfold pairOf; rw [b4]
  rcases d.keys.2 j jo with u | ⟨c', c1, c2, -⟩
  · exact mj.2.2.1 u.1
  · obtain rfl : c' = c := Sum.inl.inj (Option.some.inj (c1.symm.trans (ke.trans e)))
    rcases (c2.ends F h).1 ((mem_falling F.fell.lens.1).1 n).2 with v | v
    · exact p.2 (by rw [pj] at v; exact v.symm)
    · exact mj.2.2.2 v.symm
/-- The call of a fall, as the wire makes it. -/
abbrev fallCall (k : Kit G) (s : Wires G) (h : Party G) : Vault G :=
  .fall h ((k.places h).sort (· ≤ ·)) s.fallen (s.links.filter (·.attempts = 0)) s.rounds
theorem fall_places (F : Firm k g s σ) (t : Lat s σ) (b : (sh σ).sources = []) (h y) : σ.2.Places σ.1.1 (sh σ) (fallCall k s h) y := by
  refine ⟨t.1, fun y m p j mj c n e => ?_, fun y m => ?_, fun l m u => ?_, fun y m => ?_⟩
  · exact pads_far F y m p mj n e
  · obtain ⟨l, ml, a, c⟩ := t.2.2.1 y m; exact ⟨l, List.mem_filter.2 ⟨ml, decide_eq_true a⟩, c⟩
  · exact t.2.2.2.1 l (List.mem_filter.1 m).1 (of_decide_eq_true (List.mem_filter.1 m).2) u
  have out {j} (u : j ∉ s.fallen ∪ ((k.places h).sort (· ≤ ·)).toFinset) : j ∉ fl σ ∧ h ≠ k.host j := by
    simp only [sort_toFinset, mem_union, not_or, mem_places, F.fell.wire] at u; exact ⟨u.1, Ne.symm u.2⟩
  obtain ⟨-, -, ⟨r, -, d⟩, -⟩ := F.firsts.1 y m
  have seedOut {c} (sd : c ∈ σ.2.seeded) (o : (sh σ).namesOf[c]? = some (some (k.host y.2.2.party))) (ne : h ≠ k.host y.2.2.party) :
      c ∉ (sh σ).naming h := fun n => by
    rcases mem_naming F b n with ⟨-, u⟩ | ⟨x, mx, e, -⟩
    · exact ne (Option.some.inj (Option.some.inj (u.symm.trans o)))
    · exact (F.names.1 x mx).2.1 (e ▸ sd)
  refine ⟨fun j mj p => ?_, fun u c n => ⟨fun v => ?_, fun w v e => ?_⟩⟩
  · obtain ⟨j1, j2⟩ := out p.2.1; obtain ⟨-, i2⟩ := out p.2.2
    obtain ⟨c, c1, c2, -, -, c5⟩ := (d.keys.2 j mj).resolve_left fun u => j1 u.1
    have far : ¬ Ends (sh σ) c h := fun u => ((c2.ends F h).1 u).elim i2 j2
    refine ⟨fun c' n e => ?_, fun c' n e => ?_⟩
    · obtain rfl : c = c' := Sum.inl.inj (Option.some.inj (c1.symm.trans e))
      exact far ((mem_falling F.fell.lens.1).1 n).2
    · have pa : j ∈ y.2.2.task.partners y.2.2.party := by
        by_contra q; unfold runOf at e; rw [if_neg q] at e; cases e
      obtain ⟨c'', e', mx⟩ := c5 pa
      obtain rfl : c'' = c' := Sum.inl.inj (Option.some.inj (e'.symm.trans e))
      rcases mem_naming F b n with ⟨u, -⟩ | ⟨x, mx', e1, e2⟩
      · exact (F.names.1 _ mx).2.1 u
      · have := ((F.names.1 x mx').2.2 _ mx).2 e1
        rw [this] at e2; exact far e2
  · have M := (F.made _ d.origin).1
    exact seedOut (M.seeds.2.1 v) (M.owner c v) (out u).2 n
  · obtain ⟨a1, -, y', my', a2, a3⟩ := F.fell.wides _ (lookup_mem v)
    obtain rfl := F.firsts.2 y' my' y m a2
    exact seedOut a1 a3 (out u).2 (e ▸ n)
theorem places_stand (F : Firm k g s σ) {h} (e : k.host h = h) (n : h ∉ s.fallen) : ∀ j ∈ (k.places h).sort (· ≤ ·), j ∉ s.fallen := fun j m u => by
  rw [mem_sort, mem_places] at m
  rw [F.fell.wire, ← F.fell.down] at u n
  exact n (by rw [e, ← m]; exact u)
theorem fall_steps (F : Firm k g s σ) (t : Lat s σ) {h} (e : k.host h = h) (n : h ∉ s.fallen) (c : G.Bears (s.fallen ∪ k.places h)) :
    σ.2.Steps σ.1.1 (fallCall k s h) := by
  refine ⟨t.1, F.fell.wire, sort_nodup .., places_stand F e n, by rwa [sort_toFinset], fun l m I u => ?_⟩
  obtain ⟨y, my, a1, a2, a3, a4, -, -, -, a5, -⟩ := t.2.2.2.1 l (List.mem_filter.1 m).1 (of_decide_eq_true (List.mem_filter.1 m).2) (by rw [u]; rfl)
  obtain rfl : I = y.2.1 := Option.some.inj (u.symm.trans a2)
  obtain ⟨b1, -, ⟨r, -, d⟩, a, ma, sa⟩ := F.firsts.1 y my
  have M := (F.made _ d.origin).1
  obtain ⟨a', ma', p, -⟩ := M.run
  obtain rfl : a' = a := Option.some.inj (ma'.symm.trans (by rw [show (stat y.2.2).first = y.1 from b1]; exact ma))
  refine ⟨a', a1 ▸ ma, p.trans a4.symm, sa, ?_⟩
  rw [a5, a3, p]; exact M.seeds.2.2

/-- The link after the fall of the places P. -/
def shut' (P : Finset (Party G)) (l : Link G) : Link G := if l.party ∈ P then { l with isOpen := false } else l
/-- The wire after the fall of host h. -/
abbrev afterFall (k : Kit G) (s : Wires G) (h : Party G) : Wires G :=
  { s with fallen := s.fallen ∪ k.places h, links := s.links.map (shut' (k.places h)) }
theorem shut_eq (P : Finset (Party G)) (l : Link G) : shut' P l = { l with isOpen := (shut' P l).isOpen } := by
  unfold shut'; split_ifs <;> rfl
theorem origins_fall (h) : origins (afterFall k s h) = origins s := by
  simp only [origins, List.map_map]
  exact List.map_congr_left fun l _ => by simp only [comp]; rw [shut_eq]; rfl
theorem lat_fall (t : Lat s σ) (h) (f : σ'.2.firsts = σ.2.firsts) (e : σ'.2.seconds = σ.2.seconds) (w : σ'.2.wides = σ.2.wides)
    (sl : σ'.2.seals = σ.2.seals) (pd : σ'.2.pads = σ.2.pads) :
    Lat (afterFall k s h) σ' := by
  have lt (y l) : σ'.2.Later y (shut' (k.places h) l) ↔ σ.2.Later y l := by rw [shut_eq]; unfold Watch.Later; rw [e, w, sl]
  have at' (l) : (shut' (k.places h) l).attempts = l.attempts ∧ (shut' (k.places h) l).rid = l.rid ∧ (shut' (k.places h) l).first = l.first := by
    rw [shut_eq]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨by rw [pd]; exact t.1, fun l₀ m₀ l' m a q => ?_, fun y m => ?_, fun l' m a r => ?_, fun c c' l l' u v a a' q => ?_⟩
  · obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
    rw [shut_eq] at a q ⊢
    exact t.2.1 l₀ (sl ▸ m₀) l ml a q
  · obtain ⟨l, ml, a, c⟩ := t.2.2.1 y (f ▸ m)
    exact ⟨_, List.mem_map_of_mem ml, (at' l).1.trans a, (lt y l).2 c⟩
  · obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
    obtain ⟨y, my, c⟩ := t.2.2.2.1 l ml ((at' l).1 ▸ a) ((at' l).2.1 ▸ r)
    exact ⟨y, f ▸ my, (lt y l).2 c⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at u v
    obtain ⟨x, u, rfl⟩ := u; obtain ⟨x', v, rfl⟩ := v
    exact t.2.2.2.2 c c' x x' u v ((at' x).1 ▸ a) ((at' x').1 ▸ a') ((at' x).2.2 ▸ (at' x').2.2 ▸ q)
theorem rides_fall (i : Inv k g s σ) {h} (gr : Grows s σ (afterFall k s h) σ') (d : Dropped ((k.places h).sort (· ≤ ·)) σ.1.1 σ'.1.1)
    (e : σ'.2.seconds = σ.2.seconds) (w : σ'.2.wides = σ.2.wides) {l} (m : l ∈ s.links) :
    Rides g (afterFall k s h) σ' (shut' (k.places h) l) := by
  have R := i.2 l m
  have F := i.1
  unfold shut'; split_ifs with c
  · refine ⟨nofun, ?_⟩
    replace R := R.2
    rcases ha : l.runBelow with e' | e' <;> simp only [ha, Sum.elim] at R ⊢
    · exact ⟨R.1, R.2.1, nofun⟩
    · obtain ⟨a, ma, b1, b2, b3, b4, b5, b6, -, b8, -⟩ := R
      have := d.online e' a ma
      rw [if_pos (by rw [mem_sort, b1]; exact c)] at this
      exact ⟨_, this, b1, by rw [← ha]; exact b2.mono gr, b3.mono gr, (b4.mono F gr b2 : Agreed σ' l), b5, b6, nofun, b8, nofun⟩
  · have st (u : l.party ∉ fl σ) : l.party ∉ fl σ' := by
      rw [show fl σ' = _ from d.fallen, sort_toFinset, mem_union, not_or]; exact ⟨u, c⟩
    refine ⟨fun o => ⟨(R.1 o).1, (R.1 o).2.1, st (R.1 o).2.2⟩, ?_⟩
    replace R := R.2
    rcases ha : l.runBelow with e' | e' <;> rw [ha] at R <;> dsimp only [Sum.elim] at R ⊢
    · refine ⟨R.1, R.2.1, fun o => ?_⟩
      obtain ⟨a, ma, b1, b2, b3, b4, b5, b6⟩ := R.2.2 o
      obtain ⟨a', ma', e1, e2, e3, e4, e5⟩ := d.prep e' a ma
      have e6 := e5 (by rw [mem_sort, b1.2.1]; exact c)
      refine ⟨a', ma', ?_, b2, fun n => ⟨(b3 n).1.mono gr, (b3 n).2⟩, fun n => ⟨(b4 n).1.mono gr, e2 ▸ (b4 n).2.mono gr⟩,
        fun n z => (b5 n z).mono F gr (b4 (by omega)).1, by rw [e, w, e2]; exact b6⟩
      unfold WaitsEarly at b1 ⊢; rw [e1, e2, e3, e4, e6]; exact b1
    · obtain ⟨a, ma, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := R
      have nc : a.party ∉ (k.places h).sort (· ≤ ·) := by rw [mem_sort, b1]; exact c
      have := d.online e' a ma
      rw [if_neg nc] at this
      refine ⟨a, this, b1, b2.mono gr, b3.mono gr, b4.mono F gr b2, b5, b6,
        fun p => ⟨(b7 p).1, (b7 p).2.1, (b7 p).2.2.1, st (b7 p).2.2.2⟩, b8, fun o => ?_⟩
      have q := b9 o
      split_ifs at q ⊢
      · obtain ⟨⟨⟨f, f1, f2⟩, f3⟩, f4⟩ := q
        exact ⟨⟨⟨f, (d.waits e' a ma nc).trans f1, f2⟩, f3⟩, f4⟩
      · exact q.mono gr
theorem inv_fall (i : Inv k g s σ) (t : Lat s σ) (b : (sh σ).sources = []) {h} (e : k.host h = h) (n : h ∉ s.fallen)
    (c : G.Bears (s.fallen ∪ k.places h)) {y} (d : Does k g (fallCall k s h) σ y σ') :
    Inv k g (afterFall k s h) σ' ∧ Lat (afterFall k s h) σ' := by
  have F := i.1
  have calm := note_calm (y := y) F.calm (fall_places F t b h y) (fall_steps F t e n c)
  obtain ⟨⟨a1, ⟨P, a2, hP⟩, a3⟩, a4⟩ := d
  have D : Dropped ((k.places h).sort (· ≤ ·)) σ.1.1 σ'.1.1 := a1 ▸ dropped _ _ (sort_nodup ..)
    (fun j m => by have := places_stand F e n j m; rwa [F.fell.wire] at this) (by rw [sort_toFinset]; have := c; rwa [F.fell.wire] at this)
  have fl' : fl σ' = fl σ ∪ k.places h := by rw [show fl σ' = _ from D.fallen, sort_toFinset]
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := a2; obtain rfl := a3; obtain rfl := a4
  have o := origins_fall (k := k) (s := s) h
  have gr : Grows s σ (afterFall k s h) ((z', { σ.1.2.1 with
      down := σ.1.2.1.down ++ [h], shownKems := σ.1.2.1.shownKems ++ σ.1.2.1.falling h, shownPairs := P }, σ.1.2.2),
      σ.2.note σ.1.1 σ.1.2.1 (fallCall k s h) y) := by
    refine ⟨fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => o ▸ m, fun _ m => .inl (o ▸ m), fun e' _ r l' m a b => ?_,
      List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => m,
      fun _ m => D.early ▸ m, fun _ m => D.late ▸ m, D.passed ▸ List.prefix_rfl, fun e' a m => ?_, fun _ m => fl' ▸ mem_union_left _ m,
      List.prefix_rfl, List.prefix_rfl, fun _ m => m⟩
    · obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
      unfold shut' at *; split_ifs at * with u
      exacts [rfl, r l ml a b]
    · obtain ⟨a', ma', e1, e2, -⟩ := D.prep e' a m
      exact ⟨a', ma', e1, by rw [e2], fun I u => e2 ▸ u⟩
  have sh' (c) : c ∈ (sh σ).shownKems ++ (sh σ).falling h ↔ ∃ h' ∈ (sh σ).down ++ [h], Ends (sh σ) c h' := by
    rw [List.mem_append, mem_falling F.fell.lens.1]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← F.fell.shown]
    tauto
  refine ⟨⟨F.grow gr ⟨F.calm.1, calm⟩ (made := fun _ m => .inl (o ▸ m)) (zero := .inl D.passed) (places := .inr fun c c' l l' u v q => ?_)
    (brief := .inr fun l m => ?_) (fell := .inr ⟨?_, ?_, fun j => ?_, F.fell.lens, sh', fun c => ?_, F.fell.pairs, F.fell.names, fun c m => ?_, fun w m => ?_⟩),
    fun l m => ?_⟩, lat_fall t h rfl rfl rfl rfl rfl⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at u v
    obtain ⟨x, u, rfl⟩ := u; obtain ⟨x', v, rfl⟩ := v
    rw [shut_eq, shut_eq _ x'] at q
    exact F.places c c' x x' u v q
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    rw [shut_eq]; exact F.brief x mx
  · rw [fl', ← F.fell.wire]
  · rw [fl', ← F.fell.wire]; exact c
  · rw [fl', mem_union, mem_places, ← F.fell.down]; exact List.mem_append.trans (or_congr_right List.mem_singleton)
  · refine (hP c).trans ?_
    rw [show c ∈ σ.1.2.1.shownPairs.map (·.1) ↔ _ from F.fell.told c]
    show _ ↔ c ∈ (sh σ).shownKems ++ (sh σ).falling h ∧ _
    rw [List.mem_append]; exact or_and_right.symm
  · rcases m with m | m
    · obtain ⟨u1, u2, u3⟩ := F.fell.out c m
      exact ⟨u1, fun v => (u2 v).imp fun _ w => ⟨List.mem_append_left _ w.1, w.2⟩, fun x mx v => List.mem_append_left _ (u3 x mx v)⟩
    · rcases mem_naming F b m with ⟨u, v⟩ | ⟨x, mx, rfl, v⟩
      · exact ⟨F.names.2 c u, fun _ => ⟨h, by simp, v⟩, fun x mx w => ((F.names.1 x mx).2.1 (w ▸ u)).elim⟩
      · refine ⟨(F.names.1 x mx).1, fun u => ((F.names.1 x mx).2.1 u).elim, fun x' mx' w => ?_⟩
        rw [((F.names.1 x' mx').2.2 x mx).2 w]
        exact (sh' _).2 ⟨h, by simp, v⟩
  · obtain ⟨u1, u2, u3⟩ := F.fell.wides w m
    exact ⟨u1, fun x mx => u2 x (o ▸ mx), u3⟩
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    exact rides_fall i gr D rfl rfl mx
theorem fall_step (i : Inv k g s σ) (t : Lat s σ) (b : (sh σ).sources = []) (h : Party G) :
    Runs k g (fun y σ' => Inv k g y.2 σ' ∧ Lat y.2 σ') (Wires.answer k (.fall h) s) σ := by
  by_cases c : k.host h = h ∧ h ∉ s.fallen ∧ G.Bears (s.fallen ∪ k.places h)
  · have e : Wires.answer k (.fall h) s = .ask (fallCall k s h) fun y => .ret (some y, afterFall k s h) := by
      show (need' _ >>= _ : W G (Exposed G)) s = _
      rw [need', if_pos c]; rfl
    rw [e]
    exact ⟨by rintro ⟨_, _, ⟨⟩⟩, fun y σ' d _ => inv_fall i t b c.1 c.2.1 c.2.2 d⟩
  · have e : Wires.answer k (.fall h) s = .ret (none, s) := by
      show (need' _ >>= _ : W G (Exposed G)) s = _
      rw [need', if_neg c]; rfl
    rw [e]; exact ⟨i, t⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
