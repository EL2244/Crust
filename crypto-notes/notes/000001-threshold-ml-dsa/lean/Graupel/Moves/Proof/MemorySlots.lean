import Graupel.Moves.Proof.MemoryGrows
/-! # Across resharing: invariants of the rules' memory: batches and attempts -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} (P : Setting E)

/-- The number of blocks of a slot. -/
def Memory.size (m : Memory E L) (p : Party × Seed) : ℕ := (m.slot p.1 p.2).elim 0 (·.t.extra.val + 1)
structure Slots (m : Memory E L) : Prop where
  fit : ∀ {j s y}, m.slot j s = some y → j ∈ y.t.signers ∧ L.t y.t.c ≤ #y.t.signers ∧ y.no + y.t.extra < m.next ∧ y.t ∈ m.tasks
  list : ∀ {j s y l}, m.slot j s = some y → y.l = some l → (y.t, l) ∈ m.listed ∧ On (· ∈ y.t.signers) l ∧ l j = some y.c
  toss : ∀ {j s y B}, m.slot j s = some y → y.B = some B → B.t = y.t ∧ y.l = some B.l ∧ B.blocks.length = y.t.extra.val + 1
  cap : m.next ≤ caps.blocks
  apart : ∀ {j s y j' s' y'}, m.slot j s = some y → m.slot j' s' = some y' →
    (j = j' ∧ s = s') ∨ y.no + y.t.extra < y'.no ∨ y'.no + y'.t.extra < y.no
  bound : ∀ {j B s}, m.bound j B = some s → (∃ y, m.slot j s = some y ∧ y.B = some B) ∧ ∀ b ∈ B.blocks, E.passes b
  rid : ∀ {j B B'}, (m.bound j B).isSome → (m.bound j B').isSome → B.rid P = B'.rid P → B = B'
  tasks : ¬ m.bad → ∀ t ∈ m.tasks, ∀ t' ∈ m.tasks, P.tid t = P.tid t' → t = t'
  listed : ∀ y ∈ m.listed, ∃ j s z, m.slot j s = some z ∧ z.t = y.1 ∧ z.l = some y.2
  budget : ∃ U : Finset (Party × Seed), (∀ j s y, m.slot j s = some y → y.l = none → (j, s) ∈ U) ∧ (∀ p ∈ U, (m.slot p.1 p.2).isSome) ∧
    (m.listed.map (·.1.extra.val + 1)).sum + ∑ p ∈ U, m.size p ≤ m.next
  held : ∀ {j s y}, m.slot j s = some y → m.held (y.t.c, j) = some y.t.name
  rids : ¬ m.bad → ∀ {j B k B'}, (m.bound j B).isSome → (m.bound k B').isSome → B.rid P = B'.rid P → B = B'
structure Chain (m : Memory E L) : Prop where
  fixed : ∀ {j B a f}, (m.tries j B a).fixed = some f → (m.bound j B).isSome ∧ B.blocks[a.val / 7]? = some f.1
  asked : ∀ {j B a w}, (m.tries j B a).asked = some w → w.1.toFixed = B ∧ a ∈ w.1.I ∧ On (· ∈ B.t.signers) (w.1.x a).2 ∧
    (∃ u, m.at' j B a = some u ∧ (w.1.x a).2 j = some u.2.2) ∧ ∀ a' ∈ w.1.I, (m.tries j B a').asked = some w
  sent : ∀ {j B a}, (m.tries j B a).sent → (m.tries j B a).asked.isSome
  steered : ∀ {j B a}, (m.tries j B a).steered.isSome → (m.tries j B a).sent
  told : ∀ {j B a}, (m.tries j B a).told → (m.live j B a).isSome
  closed : ∀ {j B a v}, (m.tries j B a).closed = some v → (m.tries j B a).told ∧ v.1 a = some v.2
variable {P} {m m' : Memory E L}
theorem slots_start : Slots P (.start : Memory E L) :=
  ⟨nofun, nofun, nofun, zero_le, nofun, nofun, nofun, nofun, nofun, ⟨∅, nofun, nofun, le_rfl⟩, nofun, fun _ => nofun⟩
theorem chain_start : Chain (.start : Memory E L) := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
theorem slot_cases {j s y k s' z} (h : (m.setSlot j s y).slot k s' = some z) :
    (k = j ∧ s' = s ∧ z = y) ∨ (¬ (k = j ∧ s' = s) ∧ m.slot k s' = some z) := by
  rw [Memory.setSlot_slot] at h; split_ifs at h with c
  exacts [.inl ⟨c.1, c.2, (Option.some.inj h).symm⟩, .inr ⟨c, h⟩]
/-- A slot gets its list or its batch. -/
theorem Slots.fill (g : Slots P m) {j s y y'} (e : m.slot j s = some y) (t : y'.t = y.t) (no : y'.no = y.no) {l} (sub : m.listed ⊆ l)
    (u : ∀ u ∈ y.l, u ∈ y'.l) (B : ∀ B ∈ y.B, B ∈ y'.B) (list : ∀ u, y'.l = some u → (y.t, u) ∈ l ∧ On (· ∈ y.t.signers) u ∧ u j = some y'.c)
    (toss : ∀ B, y'.B = some B → B.t = y.t ∧ y'.l = some B.l ∧ B.blocks.length = y.t.extra.val + 1)
    (new : ∀ x ∈ l, x ∈ m.listed ∨ y.t = x.1 ∧ y'.l = some x.2) {o o'}
    (budget : ∃ U : Finset (Party × Seed), (∀ k s' z, ¬ (k = j ∧ s' = s) → m.slot k s' = some z → z.l = none → (k, s') ∈ U) ∧
      (y'.l = none → (j, s) ∈ U) ∧ (∀ p ∈ U, (m.slot p.1 p.2).isSome) ∧ (l.map (·.1.extra.val + 1)).sum + ∑ p ∈ U, m.size p ≤ m.next) :
    Slots P { m.setSlot j s y' with listed := l, opener := o, opened := o' } := by
  have old {k s' z} (h : (m.setSlot j s y').slot k s' = some z) : ∃ z', m.slot k s' = some z' ∧ z.t = z'.t ∧ z.no = z'.no := by
    rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩; exacts [⟨y, e, t, no⟩, ⟨z, h, rfl, rfl⟩]
  have keep {k s' z} (h : m.slot k s' = some z) : ∃ z', (m.setSlot j s y').slot k s' = some z' ∧ z'.t = z.t ∧ (∀ u ∈ z.l, u ∈ z'.l) ∧
      ∀ B ∈ z.B, B ∈ z'.B := by
    rw [Memory.setSlot_slot]; split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; obtain rfl : y = z := Option.some.inj (e.symm.trans h); exact ⟨_, rfl, t, u, B⟩
    · exact ⟨z, h, rfl, fun _ => id, fun _ => id⟩
  refine ⟨fun h => ?_, fun h q => ?_, fun h q => ?_, g.cap, fun h h' => ?_, fun h => ?_, g.rid, g.tasks, fun x hx => ?_, ?_,
    fun h => let ⟨_, a, b, _⟩ := old h; b ▸ g.held a, g.rids⟩
  · obtain ⟨z, a, b, c⟩ := old h; rw [b, c]; exact g.fit a
  · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩
    · rw [t]; exact list _ q
    · exact (g.list h q).imp_left (@sub _)
  · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩
    · rw [t]; exact toss _ q
    · exact g.toss h q
  · obtain ⟨z, a, b, c⟩ := old h; obtain ⟨z', a', b', c'⟩ := old h'; rw [b, c, b', c']; exact g.apart a a'
  · obtain ⟨⟨z, a, b⟩, c⟩ := g.bound h; obtain ⟨z', a', -, -, d⟩ := keep a; exact ⟨⟨z', a', d _ b⟩, c⟩
  · rcases new x hx with h | h
    · obtain ⟨k, s', z, a, b, c⟩ := g.listed x h; obtain ⟨z', a', b', c', -⟩ := keep a; exact ⟨k, s', z', a', b'.trans b, c' _ c⟩
    · exact ⟨j, s, y', by simp [Memory.setSlot_slot], t.trans h.1, h.2⟩
  · obtain ⟨U, u1, u2, u3, u4⟩ := budget
    refine ⟨U, fun k s' z h q => ?_, fun p h => ?_, le_trans (le_of_eq (congrArg _ (sum_congr rfl fun p h => ?_))) u4⟩
    · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨c, h⟩; exacts [u2 q, u1 _ _ _ c h q]
    · obtain ⟨z, h⟩ := Option.isSome_iff_exists.1 (u3 p h); obtain ⟨z', a, -⟩ := keep h; exact Option.isSome_of_mem a
    · obtain ⟨z, h⟩ := Option.isSome_iff_exists.1 (u3 p h); obtain ⟨z', a, b, -⟩ := keep h
      simp only [Memory.size, a, h, Option.elim_some, b]
theorem Slots.step (g : Slots P m) (s : Step P m m') : Slots P m' := by
  cases s with
  | give | look => exact { g with tasks := fun n => g.tasks fun q => n (by simp [q]), rids := fun n => g.rids fun q => n (by simp [q]) }
  | hold f h => exact { g with held := fun e => h _ _ (g.held e) }
  | @coin j s t h c _ _ e in' n cap own =>
    have keep {k s' z} (h : m.slot k s' = some z) : (m.setSlot j s ⟨t, m.next, c, none, none⟩).slot k s' = some z := by
      rw [Memory.setSlot_slot, if_neg fun q => by simp [q.1, q.2, e] at h]; exact h
    refine ⟨fun h => ?_, fun h q => ?_, fun h q => ?_, cap, fun h h' => ?_, fun h => ?_, g.rid, fun b => ?_, fun x hx => ?_, ?_,
      fun h => ?_, fun n => g.rids fun q => n (by simp [q])⟩
    · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨in', n, Nat.lt_succ_self _, List.mem_cons_self⟩
      · have := g.fit h; exact ⟨this.1, this.2.1, by dsimp only; omega, List.mem_cons_of_mem _ this.2.2.2⟩
    · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩; exacts [(nomatch q), g.list h q]
    · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩; exacts [(nomatch q), g.toss h q]
    · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩ <;> rcases slot_cases h' with ⟨rfl, rfl, rfl⟩ | ⟨-, u'⟩
      exacts [.inl ⟨rfl, rfl⟩, .inr (.inr (g.fit u').2.2.1), .inr (.inl (g.fit u).2.2.1), g.apart u u']
    · exact (g.bound h).imp_left fun ⟨z, a, b⟩ => ⟨z, keep a, b⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_exists, not_and] at b
      intro x hx y hy q
      rcases List.mem_cons.1 hx with rfl | ux <;> rcases List.mem_cons.1 hy with rfl | uy
      exacts [rfl, by_contra fun c => b.2 y uy (Ne.symm c) q.symm, by_contra fun c => b.2 x ux c q, g.tasks b.1 x ux y uy q]
    · obtain ⟨k, s', z, a, b⟩ := g.listed x hx; exact ⟨k, s', z, keep a, b⟩
    · obtain ⟨U, u1, u2, u3⟩ := g.budget
      have out : (j, s) ∉ U := fun q => by simpa [e] using u2 _ q
      refine ⟨insert (j, s) U, fun k s' z h q => ?_, fun p h => ?_, ?_⟩
      · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩; exacts [mem_insert_self .., mem_insert_of_mem (u1 _ _ _ h q)]
      · rcases mem_insert.1 h with rfl | h
        · exact Option.isSome_of_mem ((Memory.setSlot_slot ..).trans (if_pos ⟨rfl, rfl⟩))
        · obtain ⟨z, h⟩ := Option.isSome_iff_exists.1 (u2 p h); exact Option.isSome_of_mem (keep h)
      · rw [sum_insert out, sum_congr rfl (g := m.size) fun p h => ?_]
        · have : (m.setSlot j s ⟨t, m.next, c, none, none⟩).slot j s = _ := (Memory.setSlot_slot ..).trans (if_pos ⟨rfl, rfl⟩)
          rw [Memory.size, this]; simp only [Option.elim_some, Memory.setSlot]
          change _ + U.sum m.size ≤ _ at u3; omega
        · obtain ⟨z, h⟩ := Option.isSome_iff_exists.1 (u2 p h); simp only [Memory.size, keep h, h]
    · rcases slot_cases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩; exacts [own, g.held h]
  | @reveal j s y h l o e _ _ n _ hon own =>
    obtain ⟨U, u1, u2, u3⟩ := g.budget
    refine g.fill (y' := { y with l := some l }) (l := (y.t, l) :: m.listed) (o := update m.opener h (some o)) (o' := update m.opened h true)
      e rfl rfl (List.subset_cons_self ..) (by simp [n]) (fun _ => id) (fun _ q => ?_) (fun B q => ?_) (fun x hx => ?_)
      ⟨U.erase (j, s), fun k s' z c h q => mem_erase.2 ⟨fun d => c (Prod.mk.inj d), u1 _ _ _ h q⟩, nofun,
        fun p h => u2 p (mem_of_mem_erase h), ?_⟩
    · cases q; exact ⟨List.mem_cons_self, hon, own⟩
    · simpa [n] using (g.toss e q).2.1
    · rcases List.mem_cons.1 hx with rfl | hx; exacts [.inr ⟨rfl, rfl⟩, .inl hx]
    · have := add_sum_erase U m.size (u1 _ _ _ e n)
      rw [Memory.size, e] at this; simp only [Option.elim_some, List.map_cons, List.sum_cons] at this ⊢; omega
  | @toss j s t no own u coin blocks e _ l =>
    obtain ⟨U, u1, u2, u3⟩ := g.budget
    exact g.fill (y' := ⟨t, no, own, some u, some ⟨t, u, coin, blocks⟩⟩) (o := m.opener) (o' := m.opened) e rfl rfl (List.Subset.refl _)
      (fun _ => id) nofun (fun _ q => g.list e q) (fun _ q => by cases q; exact ⟨rfl, rfl, l⟩)
      (fun _ => .inl) ⟨U, fun _ _ _ _ => u1 _ _ _, nofun, u2, u3⟩
  | @bind j s B e _ pass new =>
    have at' {k B' s'} (h : update m.bound j (update (m.bound j) B (some s)) k B' = some s') :
        (k = j ∧ B' = B ∧ s' = s) ∨ m.bound k B' = some s' := by
      by_cases c : k = j <;> by_cases c' : B' = B <;> simp_all
    refine { g with
      bound := fun h => ?_, rid := fun h h' q => ?_, tasks := fun n => g.tasks fun q => n (by simp [q]), rids := fun n _ _ _ _ h h' q => ?_ }
    · rcases at' h with ⟨rfl, rfl, rfl⟩ | h; exacts [⟨Option.bind_eq_some_iff.1 e, pass⟩, g.bound h]
    · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h; obtain ⟨_, h'⟩ := Option.isSome_iff_exists.1 h'
      rcases at' h with ⟨rfl, rfl, rfl⟩ | u <;> rcases at' h' with ⟨c, rfl, rfl⟩ | u'
      exacts [rfl, absurd q.symm (new _ (Option.isSome_of_mem u')), absurd q (new _ (Option.isSome_of_mem (c ▸ u))),
        g.rid (Option.isSome_of_mem u) (Option.isSome_of_mem u') q]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_exists, not_and] at n
      obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h; obtain ⟨_, h'⟩ := Option.isSome_iff_exists.1 h'
      rcases at' h with ⟨-, rfl, -⟩ | u <;> rcases at' h' with ⟨-, rfl, -⟩ | u'
      exacts [rfl, by_contra fun c => n.2 _ _ (Option.isSome_of_mem u') (Ne.symm c) q.symm,
        by_contra fun c => n.2 _ _ (Option.isSome_of_mem u) c q, g.rids n.1 (Option.isSome_of_mem u) (Option.isSome_of_mem u') q]
  | _ => exact { g with }
/-- The invariants on attempts pass to a memory that grows, where each record is the old one or meets them itself. -/
theorem Chain.of (g : Chain m) (w : Grows m m') (h : ∀ j B a, m'.tries j B a = m.tries j B a ∨
    (∀ f, (m'.tries j B a).fixed = some f → (m.tries j B a).fixed = some f ∨ (m.bound j B).isSome ∧ B.blocks[a.val / 7]? = some f.1) ∧
    (∀ v, (m'.tries j B a).asked = some v → (m.tries j B a).asked = some v ∨ v.1.toFixed = B ∧ a ∈ v.1.I ∧ On (· ∈ B.t.signers) (v.1.x a).2 ∧
      (∃ u, m.at' j B a = some u ∧ (v.1.x a).2 j = some u.2.2) ∧ ∀ a' ∈ v.1.I, (m'.tries j B a').asked = some v) ∧
    ((m'.tries j B a).sent → (m.tries j B a).sent ∨ (m.tries j B a).asked.isSome) ∧
    ((m'.tries j B a).steered.isSome → (m.tries j B a).steered.isSome ∨ (m.tries j B a).sent) ∧
    ((m'.tries j B a).told → (m.tries j B a).told ∨ (m.live j B a).isSome) ∧
    ∀ v, (m'.tries j B a).closed = some v → (m.tries j B a).closed = some v ∨ (m.tries j B a).told ∧ v.1 a = some v.2) : Chain m' := by
  have some' {α : Type} {o o' : Option α} (l : ∀ v ∈ o, v ∈ o') (h : o.isSome) : o'.isSome :=
    let ⟨v, e⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (l v e)
  refine ⟨fun {j B a f} q => ?_, fun {j B a v} q => ?_, fun {j B a} q => ?_, fun {j B a} q => ?_, fun {j B a} q => ?_, fun {j B a v} q => ?_⟩
  · exact (((h j B a).elim (fun e => .inl (e ▸ q)) fun e => e.1 f q).elim g.fixed id).imp_left (some' (w.bound _ _))
  · rcases (h j B a).elim (fun e => .inl (e ▸ q)) fun e => e.2.1 v q with e | e
    · obtain ⟨a1, a2, a3, ⟨u, a4, a5⟩, a6⟩ := g.asked e
      exact ⟨a1, a2, a3, ⟨u, w.at' a4, a5⟩, fun a' l => (w.tries ..).asked _ (a6 a' l)⟩
    · obtain ⟨a1, a2, a3, ⟨u, a4, a5⟩, a6⟩ := e; exact ⟨a1, a2, a3, ⟨u, w.at' a4, a5⟩, a6⟩
  · exact some' (w.tries ..).asked (((h j B a).elim (fun e => .inl (e ▸ q)) fun e => e.2.2.1 q).elim g.sent id)
  · exact (w.tries ..).sent (((h j B a).elim (fun e => .inl (e ▸ q)) fun e => e.2.2.2.1 q).elim g.steered id)
  · exact some' (fun _ => w.live) (((h j B a).elim (fun e => .inl (e ▸ q)) fun e => e.2.2.2.2.1 q).elim g.told id)
  · exact (((h j B a).elim (fun e => .inl (e ▸ q)) fun e => e.2.2.2.2.2 v q).elim g.closed id).imp_left (w.tries ..).told
theorem Chain.step (g : Chain m) (s : Step P m m') (w : Grows m m') : Chain m' := by
  refine g.of w fun k B' a' => ?_
  cases s with
  | fix c e _ b =>
    rw [Memory.put_tries]; split_ifs with q
    · obtain ⟨rfl, rfl, rfl⟩ := q
      exact .inr ⟨fun f h => by cases h; exact .inr ⟨Option.isSome_of_mem e, b⟩, fun _ => .inl, .inl, .inl, .inl, fun _ => .inl⟩
    · exact .inl rfl
  | @ask j B x I msg μ _ _ n =>
    by_cases q : k = j ∧ B' = B ∧ a' ∈ I
    · rw [Memory.many_tries, if_pos q]
      obtain ⟨rfl, rfl, q⟩ := q
      refine .inr ⟨fun _ => .inl, fun v h => .inr ?_, .inl, .inl, .inl, fun _ => .inl⟩
      cases h
      exact ⟨rfl, q, (n _ q).2.1, (n _ q).2.2, fun a l => by rw [Memory.many_tries, if_pos ⟨rfl, rfl, l⟩]⟩
    · exact .inl ((Memory.many_tries ..).trans (if_neg q))
  | emit _ _ n =>
    rw [Memory.many_tries]; split_ifs with q
    · obtain ⟨rfl, rfl, q⟩ := q
      refine .inr ⟨fun _ => .inl, fun _ => .inl, fun _ => .inr ?_, .inl, .inl, fun _ => .inl⟩
      simpa using congrArg Option.isSome (n _ q).1
    · exact .inl rfl
  | steer _ o p _ _ _ n =>
    rw [Memory.put_tries]; split_ifs with q
    · obtain ⟨rfl, rfl, rfl⟩ := q; exact .inr ⟨fun _ => .inl, fun _ => .inl, .inl, fun _ => .inr n, .inl, fun _ => .inl⟩
    · exact .inl rfl
  | tell e =>
    dsimp only; rw [Memory.put_tries]; split_ifs with q
    · obtain ⟨rfl, rfl, rfl⟩ := q
      exact .inr ⟨fun _ => .inl, fun _ => .inl, .inl, .inl, fun _ => .inr (Option.isSome_of_mem e), fun _ => .inl⟩
    · exact .inl rfl
  | close f _ e _ n =>
    dsimp only; rw [Memory.put_tries]; split_ifs with q
    · obtain ⟨rfl, rfl, rfl⟩ := q
      exact .inr ⟨fun _ => .inl, fun _ => .inl, .inl, .inl, .inl, fun _ h => by cases h; exact .inr ⟨n, e⟩⟩
    · exact .inl rfl
  | _ => exact .inl rfl
end Graupel.Reshare.Moves.Wide
