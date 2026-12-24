import Refine.Yedoma.Proof.Coordinator.Blocks
/-! # The order that the coordinator plans fits -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Rust yedoma Classical
open Planning
open profile (Kind)
variable {p : Profile} {B : Books} {s : Shares} {size : ℕ}

def madeOf (s : Shares) : Kind → List ℕ
  | .Kept => s.kept
  | _ => s.fresh
def chosen (p : Profile) (B : Books) (s : Shares) (x : (ℕ × ℕ) × Kind) : Named × Kind :=
  (B.pick (B.free p x.2) (madeOf s x.2) x.1.1 x.1.2, x.2)
/-- The order of these shares. -/
def planned (p : Profile) (B : Books) (s : Shares) (gates : ℕ) : Order :=
  ⟨if p.fixed ∧ p.t < p.m then B.online else 0#u32, blocks s.kept fun c _ => inClass p c, blocks s.fresh fun c _ => inClass p c,
    blocks s.load fun c i => ((chosen p B s ((c, i), .Kept)).1, (chosen p B s ((c, i), .Fresh)).1), gates⟩
/-- The places of all named parts. -/
def places (s : Shares) : List ((ℕ × ℕ) × Kind) := (blocks s.load Prod.mk).flatMap fun x => [(x, .Kept), (x, .Fresh)]

theorem free_length (k : Kind) : (B.free p k).length = classes p := by simp [Books.free]
theorem free_at (k : Kind) {c : ℕ} (hc : c < classes p) : (B.free p k)[c]! = (List.range B.parts.length).filter fun i =>
    B.parts[i]!.kind = k ∧ B.parts[i]!.state = .free ∧ classOf p B.parts[i]!.new = c := by
  rw [getElem!_pos _ c (by rwa [free_length])]; simp [Books.free]
theorem free_nodup (k : Kind) {c : ℕ} (hc : c < classes p) : ((B.free p k)[c]!).Nodup := by
  rw [free_at k hc]; exact List.nodup_range.filter _
theorem of_free {k : Kind} {c i j : ℕ} (hc : c < classes p) (h : ((B.free p k)[c]!)[i]? = some j) :
    j < B.parts.length ∧ B.parts[j]! ∈ B.parts ∧ B.parts[j]!.kind = k ∧ classOf p B.parts[j]!.new = c := by
  have := List.mem_of_getElem? h
  rw [free_at k hc] at this
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at this
  exact ⟨this.1, by rw [getElem!_pos B.parts j this.1]; exact List.getElem_mem _, this.2.1, this.2.2.2⟩
theorem plan_books (size : ℕ) : ∃ turn parts, parts.map core = B.parts.map core ∧
    (B.plan p size).2 = { B with turn := turn, parts := parts } := by
  refine ⟨_, _, ?_, rfl⟩
  exact core_mapIdx _ _ fun _ _ => (apply_ite core ..).trans (ite_self _)
theorem plan_fair (hp : p.Valid) (hs : p.slots ∣ size) (h1 : 0 < size) (h64 : size ≤ 64) (ht : B.turn ≤ 32) :
    ∃ s, Fair p size (B.free p .Kept) (B.free p .Fresh) s ∧ 0 < s.load.sum + s.kept.sum + s.fresh.sum ∧
      (B.plan p size).1 = planned p B s 0 ∧ (B.plan p size).2.turn = s.turn := by
  obtain ⟨a, -⟩ := shares_fair hp hs h64 (free_length (B := B) .Kept) (free_length (B := B) .Fresh) B.ahead ht
  obtain ⟨b, c⟩ := shares_fair hp hs h64 (free_length (B := B) .Kept) (free_length (B := B) .Fresh) false a.turn
  unfold Books.plan
  dsimp only
  generalize shares p size (B.free p .Kept) (B.free p .Fresh) B.ahead B.turn = first at a b c ⊢
  generalize hs : (if first.load.sum + first.kept.sum + first.fresh.sum = 0 then
    shares p size (B.free p .Kept) (B.free p .Fresh) false first.turn else first) = s
  have f : Fair p size (B.free p .Kept) (B.free p .Fresh) s ∧ 0 < s.load.sum + s.kept.sum + s.fresh.sum := by
    rw [← hs]; split
    · exact ⟨b, by have := c rfl; omega⟩
    · exact ⟨a, by omega⟩
  refine ⟨s, f.1, f.2, ?_, rfl⟩
  unfold planned
  rw [← replicate_blocks, ← replicate_blocks, f.1.kept.length, f.1.fresh.length, blocks, f.1.load.length]
  rfl
theorem named_eq (g : ℕ) : (planned p B s g).named = (places s).map (chosen p B s) := by
  have : (planned p B s g).attempts = (blocks s.load Prod.mk).map fun x => ((chosen p B s (x, .Kept)).1, (chosen p B s (x, .Fresh)).1) := by
    rw [blocks_map]; rfl
  rw [Order.named, this]
  simp [places, List.flatMap_map, List.map_flatMap, chosen]
theorem mem_places {x : (ℕ × ℕ) × Kind} (h : x ∈ places s) : x.1.1 < s.load.length ∧ x.1.2 < s.load[x.1.1]! ∧ (x.2 = .Kept ∨ x.2 = .Fresh) := by
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨c, hc, r, hr, rfl⟩ := mem_blocks.1 hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hc, hr, .inl rfl⟩
  · exact ⟨hc, hr, .inr rfl⟩
theorem places_nodup (s : Shares) : (places s).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => by simp, (blocks_nodup s.load).imp fun {a b} h => ?_⟩
  simp [Function.onFun, h.symm]
theorem news_eq (g : ℕ) (k : Kind) : (planned p B s g).news k = blocks (madeOf s k) fun c _ => inClass p c := by
  cases k <;> simp [Order.news, madeOf, planned]
variable (f : Fair p size (B.free p .Kept) (B.free p .Fresh) s)
include f
theorem enough {k : Kind} (hk : k = .Kept ∨ k = .Fresh) : Enough p s.load (B.free p k) (madeOf s k) := by
  rcases hk with rfl | rfl
  · exact f.kept
  · exact f.fresh
/-- A named part is new and lies in its class, or it is a free part of its class. -/
theorem chosen_cases {x : (ℕ × ℕ) × Kind} (h : x ∈ places s) : x.1.1 < classes p ∧
    ((∃ r < (madeOf s x.2)[x.1.1]!, x.1.2 = ((B.free p x.2)[x.1.1]!).length + r ∧
      (chosen p B s x).1 = .new (((madeOf s x.2).take x.1.1).sum + r)) ∨
    ∃ j, ((B.free p x.2)[x.1.1]!)[x.1.2]? = some j ∧ (chosen p B s x).1 = .carried B.parts[j]!.name) := by
  obtain ⟨h1, h2, h3⟩ := mem_places h
  rw [f.load.length] at h1
  have e := (enough f h3).serve _ h1
  refine ⟨h1, ?_⟩
  unfold chosen Books.pick
  dsimp only
  cases g : ((B.free p x.2)[x.1.1]!)[x.1.2]? with
  | none =>
    have := List.getElem?_eq_none_iff.1 g
    exact .inl ⟨x.1.2 - ((B.free p x.2)[x.1.1]!).length, by omega, by omega, by simp only [Option.elim_none]; congr 1; omega⟩
  | some j => exact .inr ⟨j, rfl, rfl⟩
omit f in
theorem inClass_fits {c : ℕ} (hc : c < classes p) : (inClass p c).Fits p := by
  unfold classes at hc; unfold inClass New.Fits
  split <;> simp_all
omit f in
theorem eq_inClass {x : New} (h : x.Fits p) : x = inClass p (classOf p x) := by
  unfold New.Fits at h; unfold inClass classOf
  cases x; split <;> simp_all
theorem planned_sized (h64 : size ≤ 64) (good : Good p B.parts) {g : ℕ} (hg : g ≤ 64) : (planned p B s g).Sized p := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · have := f.load.sum; have := f.kept.sum; have := f.fresh.sum
    simp only [planned, blocks_length]; omega
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨c, hc, -, -, rfl⟩ := mem_blocks.1 hx
    · exact inClass_fits (f.kept.length ▸ hc)
    · exact inClass_fits (f.fresh.length ▸ hc)
  · rw [named_eq] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hc, ⟨r, hr, -, e⟩ | ⟨j, hj, e⟩⟩ := chosen_cases f hy <;> rw [e]
    · show _ < ((planned p B s g).news y.2).length
      rw [news_eq, blocks_length]
      exact place_lt _ ((enough f (mem_places hy).2.2).length ▸ hc) hr
    · exact (good _ (of_free hc hj).2.1).2.2
omit f in
theorem name_inj (ha : B.Apart) {i j : ℕ} (hi : i < B.parts.length) (hj : j < B.parts.length) (e : B.parts[i]!.name = B.parts[j]!.name) :
    i = j := by
  rw [getElem!_pos B.parts i hi, getElem!_pos B.parts j hj] at e
  exact (List.Nodup.getElem_inj_iff ha (hi := by simpa using hi) (hj := by simpa using hj)).1 (by simpa using e)
theorem planned_once (ha : B.Apart) (g : ℕ) : (planned p B s g).named.Nodup ∧ ((planned p B s g).carried.map (·.1)).Nodup := by
  have key : (planned p B s g).named.Pairwise fun x y => x ≠ y ∧ ∀ a, x.1 = .carried a → y.1 ≠ .carried a := by
    rw [named_eq, List.pairwise_map]
    refine (places_nodup s).imp_of_mem fun {x y} hx hy ne => ?_
    have same : ∀ a, (chosen p B s x).1 = .carried a → (chosen p B s y).1 ≠ .carried a := by
      intro a e1 e2
      obtain ⟨hc, ⟨r, -, -, e⟩ | ⟨i, hi, e⟩⟩ := chosen_cases f hx
      · rw [e] at e1; cases e1
      obtain ⟨hc', ⟨r, -, -, e'⟩ | ⟨j, hj, e'⟩⟩ := chosen_cases f hy
      · rw [e'] at e2; cases e2
      obtain ⟨a1, -, a2, a3⟩ := of_free hc hi
      obtain ⟨b1, -, b2, b3⟩ := of_free hc' hj
      obtain rfl := name_inj ha a1 b1 (Named.carried.inj (e.symm.trans (e1.trans (e2.symm.trans e'))))
      have k : x.2 = y.2 := a2.symm.trans b2
      have c : x.1.1 = y.1.1 := a3.symm.trans b3
      rw [← k, ← c] at hj
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hj
      exact ne (Prod.ext (Prod.ext c (((free_nodup x.2 hc).getElem_inj_iff).1 (h2.trans h4.symm))) k)
    refine ⟨fun e => ?_, same⟩
    have k : x.2 = y.2 := congrArg (·.2) e
    have e1 := congrArg (·.1) e
    obtain ⟨hc, ⟨r, hr, a, b⟩ | ⟨i, -, b⟩⟩ := chosen_cases f hx
    · obtain ⟨hc', ⟨r', hr', a', b'⟩ | ⟨j, -, b'⟩⟩ := chosen_cases f hy
      · have l := (enough f (mem_places hx).2.2).length
        rw [← k] at hr' a' b'
        obtain ⟨c, rfl⟩ := place_inj _ (l ▸ hc) hr (l ▸ hc') hr' (Named.new.inj (b.symm.trans (e1.trans b')))
        exact ne (Prod.ext (Prod.ext c (by rw [a, a', c])) k)
      · cases b.symm.trans (e1.trans b')
    · exact same _ b (e1.symm.trans b)
  refine ⟨key.imp fun h => h.1, ?_⟩
  rw [List.Nodup, List.pairwise_map, Order.carried, List.pairwise_filterMap]
  refine key.imp ?_
  rintro ⟨a, k⟩ ⟨b, k'⟩ h x hx y hy e
  cases a <;> cases b <;> simp only [reduceCtorEq, Option.some.injEq] at hx hy
  subst hx hy
  exact h.2 _ rfl (congrArg _ (Eq.symm e))

omit f in
/-- What all know of named parts, if each is there. -/
theorem known_eq (o : Order) (look : Name → Option New) (v : Named × Kind → New) (l : List (Named × Kind))
    (c : Named × Kind → Option (Name × Kind)) (c1 : ∀ x k, c (.carried x, k) = some (x, k)) (c2 : ∀ i k, c (.new i, k) = none) (h : ∀ x ∈ l, match x.1 with | .new i => (o.news x.2)[i]? = some (v x) | .carried y => look y = some (v x)) :
    o.known l ((l.filterMap c).filterMap (look ·.1)) = some (l.map v) := by
  induction l with
  | nil => simp [Order.known]
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    obtain ⟨a, k⟩ := x
    cases a <;> simp only at hx <;> simp [Order.known, hx, this, c1, c2]
theorem planned_fits (hp : p.Valid) (good : Good p B.parts) (ha : B.Apart) (g : ℕ) {B' : Books} (e : B'.parts.map core = B.parts.map core) :
    (planned p B s g).Fits p ((B'.carried (planned p B s g)).map (·.2)) := by
  have len : B'.parts.length = B.parts.length := by simpa using congrArg List.length e
  have at' : ∀ j < B.parts.length, core B'.parts[j]! = core B.parts[j]! := fun j hj => by
    rw [getElem!_pos B.parts j hj, getElem!_pos B'.parts j (len ▸ hj)]
    simpa [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (len ▸ hj)] using congrArg (·[j]?) e
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨c, hc, -, -, rfl⟩ := mem_blocks.1 hx
    · exact inClass_fits (f.kept.length ▸ hc)
    · exact inClass_fits (f.fresh.length ▸ hc)
  let look (y : Name) : Option New := (B'.find y).map fun i => B'.parts[i]!.new
  let v (x : Named × Kind) : New := match x.1 with
    | .new i => ((planned p B s g).news x.2)[i]!
    | .carried y => (look y).getD default
  have val : ∀ y ∈ places s, v (chosen p B s y) = inClass p y.1.1 ∧ match (chosen p B s y).1 with
      | .new i => ((planned p B s g).news y.2)[i]? = some (v (chosen p B s y)) | .carried z => look z = some (v (chosen p B s y)) := by
    intro y hy
    obtain ⟨hc, ⟨r, hr, -, b⟩ | ⟨j, hj, b⟩⟩ := chosen_cases f hy
    · have := blocks_at (madeOf s y.2) (fun c _ => inClass p c) ((enough f (mem_places hy).2.2).length ▸ hc) hr
      rw [← news_eq (B := B) g] at this
      have k : (chosen p B s y).2 = y.2 := rfl
      simp only [v, b, k, getElem!_def, this, and_self]
    · obtain ⟨a1, a2, -, a3⟩ := of_free hc hj
      have : look B.parts[j]!.name = some (inClass p y.1.1) := by
        cases h : B'.find B.parts[j]!.name with
        | none =>
          refine (lastWith_none.1 h B'.parts[j]! ?_ (congrArg (·.1) (at' j a1))).elim
          rw [getElem!_pos B'.parts j (len ▸ a1)]; exact List.getElem_mem _
        | some i =>
          obtain ⟨h1, -, h2⟩ := find_some h
          obtain rfl := name_inj ha (len ▸ h1) a1 ((congrArg (·.1) (at' i (len ▸ h1))).symm.trans h2)
          simp only [look, h, Option.map_some]
          rw [← a3, ← eq_inClass (good _ a2).1]
          exact congrArg (some ·.2.1) (at' i a1)
      simp only [v, b, this, Option.getD_some, and_self]
  have known : (planned p B s g).known _ ((planned p B s g).carried.filterMap (look ·.1)) = _ :=
    known_eq (planned p B s g) look v (planned p B s g).named _ (fun _ _ => rfl) (fun _ _ => rfl) (by
    rw [named_eq]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (val y hy).2)
  refine ⟨_, by rw [Option.mem_def, ← known]; simp [Books.carried, List.map_filterMap, look, Function.comp_def], fun k hk => ?_⟩
  have hl : (planned p B s g).attempts.length = s.load.sum := blocks_length ..
  rw [hl] at hk ⊢
  obtain ⟨c, hc, r, hr, rfl⟩ := blocks_place s.load hk
  obtain ⟨a, b⟩ := pair_at (blocks s.load Prod.mk) (·, Kind.Kept) (·, Kind.Fresh) (blocks_at s.load Prod.mk hc hr)
  have a' := (val _ (List.mem_of_getElem? a)).1
  have b' := (val _ (List.mem_of_getElem? b)).1
  simp only [named_eq, getElem!_def, List.getElem?_map, places, a, b, Option.map_some, a', b', true_and]
  by_cases h : 0 < p.leaders
  · exact .inl h
  · obtain ⟨n, hn⟩ := f.load.even h
    have hs := slots_pos hp
    rw [hn] at hc hr ⊢
    simp only [List.length_replicate] at hc
    rw [bang_lt (by simpa using hc), List.getElem_replicate] at hr
    have : p.bitSlot (((List.replicate p.slots n).take c).sum + r) (List.replicate p.slots n).sum = c := by
      simp only [Profile.bitSlot, upTo, List.take_replicate, List.sum_replicate, smul_eq_mul, min_eq_left hc.le]
      rw [show p.slots * n + p.slots - 1 = p.slots - 1 + p.slots * n by omega, Nat.add_mul_div_left _ _ hs,
        Nat.div_eq_of_lt (show p.slots - 1 < p.slots by omega), Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [this]; simp [inClass, h]

end Refine.Yedoma.Proof.Coordinator
