import MoulinHelped.Adaptive.OnBytes.Witness.HandWalk
import MoulinHelped.Adaptive.OnBytes.Witness.Spec
import MoulinHelped.Adaptive.Witness.Falls
/-! # A fall is served or refused -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Witness (afterAll afterAll_falls afterAll_stored bears_mono without_fallen)
variable {G : Setup}

theorem fall_no (k : Kit G) (w : Wires G) (h : Party G) (u : ¬ (k.host h = h ∧ h ∉ w.fallen ∧ G.Bears (w.fallen ∪ k.places h))) :
    fallHost k h w = .ret (none, w) := by
  show Prog.bind _ _ = _
  change (Prog.bind (Prog.ret ((some w, w) : Option (Wires G) × Wires G)) _) = _
  dsimp only [Prog.bind, need']
  rw [if_neg u]
  rfl
/-- The wire after the fall of h. -/
def fell (k : Kit G) (w : Wires G) (h : Party G) : Wires G :=
  { w with fallen := w.fallen ∪ k.places h, links := w.links.map fun l : Link G => if l.party ∈ k.places h then { l with isOpen := false } else l }
theorem fall_yes (k : Kit G) (w : Wires G) (h : Party G) (u : k.host h = h ∧ h ∉ w.fallen ∧ G.Bears (w.fallen ∪ k.places h)) :
    fallHost k h w = .ask (.fall h ((k.places h).sort (· ≤ ·)) w.fallen (w.links.filter (·.attempts = 0)) w.rounds) fun y => .ret (some y, fell k w h) := by
  show Prog.bind _ _ = _
  change (Prog.bind (Prog.ret ((some w, w) : Option (Wires G) × Wires G)) _) = _
  dsimp only [Prog.bind, need']
  rw [if_pos u]
  rfl
theorem refused : Refused := fun G k g s h u => by
  have e : (Γ k).host (.fall h) s = .ret (none, s) := by
    rw [host_serve, show Wires.answer k (.fall h) s.1.1 = _ from fall_no k s.1.1 h (by tauto)]; rfl
  rw [e]; rfl

/-- What the steps show as the parties of l fall in turn. -/
def heldAll : Stand G → List (Party G) → List (Party G × Held G)
  | _, [] => []
  | z, j :: l => (j, held z j) :: heldAll (z.without j) l
theorem serve_places (k : Kit G) (lo : (Lows k).σ) : ∀ (l : List (Party G)) (z : Stand G), l.Nodup → (∀ j ∈ l, j ∉ z.fallen) → G.Bears (z.fallen ∪ l.toFinset) →
    (l.mapM fun j => (j, ·) <$> bare (.fall j) : Low G _).serve (lowH k) (z, lo) = .ret (heldAll z l, afterAll z l, lo)
  | [], _, _, _, _ => rfl
  | j :: l, z, hn, ho, hb => by
    have m : z.May j := ⟨ho j List.mem_cons_self, bears_mono hb fun i hi => by simp only [mem_insert, mem_union, List.mem_toFinset, List.mem_cons] at hi ⊢; tauto⟩
    have e : lowH k (.inl (.fall j)) (z, lo) = .ret (held z j, z.without j, lo) := by
      show _ <$> oraLift k (pure (if z.May j then _ else _)) = _
      rw [if_pos m]; rfl
    have ih := serve_places k lo l (z.without j) (List.nodup_cons.1 hn).2 (fun i mi c => by
        rw [without_fallen, mem_insert] at c
        exact c.elim (fun e => (List.nodup_cons.1 hn).1 (e ▸ mi)) (ho i (List.mem_cons_of_mem _ mi)))
      (by rw [without_fallen, insert_union, ← union_insert, ← List.toFinset_cons]; exact hb)
    rw [List.mapM_cons]
    show lowH k (.inl (.fall j)) (z, lo) >>= _ = _
    rw [e]
    show Prog.serve (lowH k) ((l.mapM fun j => (j, ·) <$> bare (.fall j) : Low G _) >>= fun r => pure ((j, held z j) :: r)) (z.without j, lo) = _
    rw [serve_bind_, ih]
    rfl
theorem reveal_all (coins) (s : Safe G) (u : s.sources.all (·.coin.isSome)) : ∀ l : List ℕ, l.foldlM (Safe.reveal coins) s = pure s
  | [] => rfl
  | n :: l => by
    have e : Safe.reveal coins s n = pure s := by
      unfold Safe.reveal
      rcases hx : s.sources[n]? with _ | x
      · rfl
      · have := List.all_eq_true.1 u x (List.mem_of_getElem? hx)
        rw [Option.filter_some, if_neg (by simpa [Option.isSome_iff_ne_none] using this)]; rfl
    rw [List.foldlM_cons, e, pure_bind, reveal_all coins s u l]
/-- ML-KEM after the fall of h. -/
def ringFell (r : Ring G) (h : Party G) : Ring G := { r with
  down := r.down ++ [h]
  shown := r.shown ++ (List.range r.made.length).filter fun n => n ∉ r.shown ∧ ∃ c ∈ r.made[n]?, c.sender = h ∨ c.host = h }
theorem lows_fall (k : Kit G) (s : Safe G) (r : Ring G) (h set pads) (u : s.sources.all (·.coin.isSome)) :
    (Lows k).host (.fall h set pads) (s, r) = .ret (⟨r.seeds h, coinsOf s.sources h, ownedBy s.pairs s.pairsOf h, ownedBy s.names s.namesOf h⟩,
      { s with pos := 2 ^ 25 }, ringFell r h) := by
  show _ <$> Prog.serve _ (s.answer k true (.fall h set pads)) r = _
  simp only [Safe.answer, reveal_all _ s u, pure_bind]
  rfl
theorem heldAll_fst : ∀ (l : List (Party G)) (z : Stand G), (heldAll z l).map (·.1) = l
  | [], _ => rfl
  | j :: l, _ => congrArg (j :: ·) (heldAll_fst l _)
theorem own_without (z : Stand G) (i j : Party G) :
    ((z.without i).s.runs.filter (·.party = j)).map (·.own) = (z.s.runs.filter (·.party = j)).map (·.own) := by
  show ((z.s.runs.map _).filter _).map _ = _
  induction z.s.runs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons]
    have e : (if a.party = i then ({ a with wait := none, result := none } : OnlineRun G) else a).party = a.party := by split_ifs <;> rfl
    rw [e]
    split_ifs <;> simp [ih]
theorem heldAll_mem : ∀ (l : List (Party G)) (z : Stand G), ∀ x ∈ heldAll z l, (∀ key v, (key, v) ∈ x.2.stored ↔ (x.1, key, v) ∈ z.s.stored) ∧
    x.2.online = (z.s.runs.filter (·.party = x.1)).map (·.own)
  | j :: l, z, x, m => by
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨fun key v => ?_, rfl⟩
      show (key, v) ∈ (z.s.stored.filter (·.1 = j)).map (·.2) ↔ _
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨y, ⟨a, b⟩, c⟩ => by rw [← b, ← c]; exact a, fun a => ⟨_, ⟨a, rfl⟩, rfl⟩⟩
    · exact ⟨(heldAll_mem l _ x m).1, (heldAll_mem l _ x m).2.trans (own_without ..)⟩
theorem ended : ∀ (l : List (Party G)) (z : Stand G) (P : Party G → Prop), (∀ a ∈ z.w.runs, P a.party → a.party ∈ l ∨ a.wait = none) →
    (∀ a ∈ z.s.runs, P a.party → a.party ∈ l ∨ a.wait = none) →
    (∀ a ∈ (afterAll z l).w.runs, P a.party → a.wait = none) ∧ ∀ a ∈ (afterAll z l).s.runs, P a.party → a.wait = none
  | [], _, _, u, v => ⟨fun a m p => (u a m p).resolve_left List.not_mem_nil, fun a m p => (v a m p).resolve_left List.not_mem_nil⟩
  | j :: l, z, P, u, v => by
    refine ended l (z.without j) P (fun a m p => ?_) fun a m p => ?_
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
      by_cases e : b.party = j
      · exact .inr (if_pos e)
      · exact (u b mb p).imp (fun c => (List.mem_cons.1 c).resolve_left e) fun c => (if_neg e).trans c
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
      by_cases e : b.party = j
      · rw [if_pos e]; exact .inr rfl
      · rw [if_neg e] at p ⊢; exact (v b mb p).imp_left fun c => (List.mem_cons.1 c).resolve_left e
theorem mem_places {k : Kit G} {h j : Party G} : j ∈ k.places h ↔ k.host j = h := by simp [Kit.places]
/-- The state after the fall of h. -/
def fellAll {k : Kit G} (s : St k) (h : Party G) : St k :=
  ((fell k s.wire h, (), afterAll s.steps ((k.places h).sort (· ≤ ·))), { s.safe with pos := 2 ^ 25 }, ringFell s.ring h)
theorem hand_fall (k : Kit G) (z : Stand G) (sf : Safe G) (r : Ring G) (h : Party G) (P F links rounds) (n : P.Nodup) (o : ∀ j ∈ P, j ∉ z.fallen)
    (b : G.Bears (z.fallen ∪ P.toFinset)) (u : sf.sources.all (·.coin.isSome)) : handler k (.fall h P F links rounds) (((), z), sf, r) =
      .ret ((⟨r.seeds h, coinsOf sf.sources h, ownedBy sf.pairs sf.pairsOf h, ownedBy sf.names sf.namesOf h⟩,
        (heldAll z P).map fun y => (y.1, y.2.online, y.2.stored)), ((), afterAll z P), { sf with pos := 2 ^ 25 }, ringFell r h) := by
  refine (hand_vault k _ z (sf, r)).trans ?_
  show _ <$> Prog.serve (lowH k) ((P.mapM fun j => (j, ·) <$> bare (.fall j) : Low G _) >>= _) _ = _
  erw [serve_bind_, serve_places k (sf, r) _ z n o b]
  show _ <$> (lowH k (.inr (.fall h [] [])) (afterAll z P, sf, r) >>= _) = _
  have e : lowH k (.inr (.fall h [] [])) (afterAll z P, sf, r) = .ret (⟨r.seeds h, coinsOf sf.sources h, ownedBy sf.pairs sf.pairsOf h,
      ownedBy sf.names sf.namesOf h⟩, afterAll z P, { sf with pos := 2 ^ 25 }, ringFell r h) := by
    show _ <$> (right ((Lows k).host (.fall h [] []) (sf, r)) >>= _) = _
    rw [lows_fall k sf r h _ _ u]; rfl
  rw [e]; rfl
theorem host_fall (k : Kit G) (s : St k) (h : Party G) (a : Agree s) (u : s.safe.sources.all (·.coin.isSome)) (h1 : k.host h = h)
    (h2 : h ∉ s.wire.fallen) (h3 : G.Bears (s.wire.fallen ∪ k.places h)) : (Γ k).host (.fall h) s =
      .ret (some (⟨s.ring.seeds h, coinsOf s.safe.sources h, ownedBy s.safe.pairs s.safe.pairsOf h, ownedBy s.safe.names s.safe.namesOf h⟩,
        (heldAll s.steps ((k.places h).sort (· ≤ ·))).map fun y => (y.1, y.2.online, y.2.stored)), fellAll s h) := by
  have e := hand_fall k s.steps s.safe s.ring h ((k.places h).sort (· ≤ ·)) s.wire.fallen (s.wire.links.filter (·.attempts = 0)) s.wire.rounds (sort_nodup ..)
    (fun j m c => h2 (mem_places.1 ((mem_sort _).1 m) ▸ a.2 j (a.1 ▸ c))) (by rw [sort_toFinset, a.1]; exact h3) u
  rw [host_serve, show Wires.answer k (.fall h) s.1.1 = _ from fall_yes k s.wire h ⟨h1, h2, h3⟩]
  show _ <$> (handler k _ (((), s.steps), s.safe, s.ring) >>= _) = _
  rw [e]; rfl
theorem afterAll_fallen (z : Stand G) (l : List (Party G)) : (afterAll z l).fallen = z.fallen ∪ l.toFinset := by
  rw [Stand.fallen, afterAll_falls, List.toFinset_append]; rfl
theorem agree_fell {k : Kit G} {s : St k} {h} (a : Agree s) (h1 : k.host h = h) : Agree (fellAll s h) :=
  ⟨(afterAll_fallen ..).trans (by rw [sort_toFinset, a.1]; rfl), fun j m => (mem_union.1 m).elim (fun c => mem_union_left _ (a.2 j c))
    fun c => mem_union_right _ (mem_places.2 (by rw [mem_places.1 c, h1]))⟩
theorem served : Served := fun G k g s h a u h1 h2 h3 => by
  have en := ended ((k.places h).sort (· ≤ ·)) s.steps (k.host · = h) (fun _ _ p => .inl ((mem_sort _).2 (mem_places.2 p)))
    fun _ _ p => .inl ((mem_sort _).2 (mem_places.2 p))
  refine ⟨_, fellAll s h, by rw [host_fall k s h a u h1 h2 h3]; rfl, rfl, fun j => ?_, fun x m => ?_, agree_fell a h1, rfl, fun l m p => ?_, en.1, en.2,
    afterAll_stored ..⟩
  · rw [List.map_map]; exact (show j ∈ (heldAll _ _).map (·.1) ↔ _ by rw [heldAll_fst, mem_sort, mem_places])
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m; exact heldAll_mem _ _ y my
  · obtain ⟨l', -, rfl⟩ := List.mem_map.1 m
    by_cases c : l'.party ∈ k.places h
    · rw [if_pos c]
    · rw [if_neg c] at p; exact absurd (mem_places.2 p) c

theorem changedEnds : ChangedEnds := fun G k l x w f j ct hr m hj u w' => by
  have no : ¬ (l.task.receivers = ∅ ∨ ∀ i ∈ (x.ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ x.peerLink w j, b.parts = l.parts ∧ (b.sent l.party).1 = ct).map (·.1.2),
      i ∈ w.fallen) := fun c => c.elim hr fun c => hj (c j (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m, by simpa using u⟩, rfl⟩))
  unfold Link.keyed
  simp only [if_neg hr, need', if_neg no]
  exact fun _ => rfl
end MoulinHelped.Adaptive.OnBytes.Witness
