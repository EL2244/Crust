import Graupel.Flat.Proof.Agree.Same
/-! # Flat Graupel, from pads to sums: one step in which a party sends masked values -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common
variable {E : Evaluator} {G : Ground E} {w w' : World E} {s : Record E} {j k : Party} {S S' : Story E} {m : Masked}
  {c : Context} {τ : Name} {P : Finset Party} {p : Masked → Pads}

/-- The story S' goes on from the story S. -/
structure Ext (G : Ground E) (S S' : Story E) : Prop where
  (rank : S'.rank = S.rank + 1) (n : S'.n = S.n) (t : S'.t = S.t) (L : S'.L = S.L) (x : S'.x = S.x)
  ctx : ∀ m, m.rank ≤ S.rank → S'.ctx m = S.ctx m ∧ ∀ k, G.val k S' m = G.val k S m
  (first : 2 ≤ S.rank → S'.μ = S.μ ∧ S'.W = S.W) (second : 3 ≤ S.rank → S'.r = S.r ∧ S'.o = S.o) (low : S.rank < 4)
/-- Party j is about to reach the story S, and the record becomes s. -/
structure Next (G : Ground E) (w : World E) (s : Record E) (j : Party) (S : Story E) : Prop where
  inv : G.Inv w
  old : ∀ S₀, w.story j S.x.name = some S₀ → G.Ext S₀ S
  new : w.story j S.x.name = none → S.rank = 1
  (good : G.Good s j S) (grows : w.log.Grows s) (listed : s.listed = w.log.listed)
  lot : ∀ n k t L d, w.log.lot n = .bound k t L d → s.lot n = .bound k t L d
theorem Good.grow {s' : Record E} (a : G.Good s k S) (u : s.Grows s') (l : s'.lot S.n = .bound k S.t S.L S.x.name.1) :
    G.Good s' k S := by
  refine ⟨a.pos, l, u.named a.named, a.born.mono u, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (a.first h).imp_right (.imp_right (.mono u))
  · exact (a.second h).imp_right (.imp (.mono u) (.mono u))
  · obtain ⟨a1, a2, a3, v, d, b1, b2, b3, b4, b5, b6, b7, b8, b9, f, c1, c2⟩ := a.third h
    exact ⟨a1, a2, a3, v, d, b1, b2, b3.mono u, b4.mono u, b5, b6, b7, b8, b9.mono u, f, c1.mono u, fun n => (c2 n).mono u⟩
theorem read_rest (m : Masked) (P : Finset Party) (f : Party → Pads) : m.read (-∑ k ∈ P, f k) = -∑ k ∈ P, m.read (f k) := by
  cases m <;> simp [Masked.read, Prod.fst_sum, Prod.snd_sum]
theorem Staged.full {Y} (a : G.Staged w k S Y) (n : Y ≠ .new) : G.Full w .w S.x.first S.x.signers := by
  cases Y
  exacts [(n rfl).elim, a.1.2.2, a.1.2.2, a.1.2.2, a.2]
theorem mem_cells {x : Sums.Fix} {z} (u : z ∈ G.cells x m c) : ∃ k, z = noiseCell k (x.strings k) m c := by
  obtain ⟨b, e⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 u)
  exact ⟨_, e.symm⟩
theorem cells_nodup (x : Sums.Fix) : (G.cells x m c).Nodup :=
  List.nodup_reverse.2 (List.nodup_ofFn.2 fun _ _ e => (orderEmbOfFin _ rfl).injective (congrArg (·.1.1) e))

namespace Next
variable (z : G.Next w s j S)
include z
theorem apart : Apart G.F s.listed := z.listed ▸ z.inv.alive.1
theorem other (e : w.story k τ = some S') : S'.x.name = τ ∧ G.Good s k S' :=
  let ⟨a, b⟩ := z.inv.padded.good k τ S' e; ⟨a, b.grow z.grows (z.lot _ _ _ _ _ b.lot)⟩
/-- A party that has sent on an input of S has a story on the same attempt. -/
theorem peer (h : m.rank ≤ S.rank) (u : (w.sent m (S.ctx m) k).isSome) : ∃ S' q, w.story k S.x.name = some S' ∧
    m.rank ≤ S'.rank ∧ S'.ctx m = S.ctx m ∧ w.memo ((m, S.ctx m), S.x.signers) k = some q ∧
    w.sent m (S.ctx m) k = some (S'.x.string, G.val k S' m + m.read q) := by
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨τ, S', q, a, b, c, d, rfl⟩ := z.inv.padded.sent _ _ _ _ e
  obtain ⟨rfl, g⟩ := z.other a
  have n := g.name z.apart z.good b h c.symm
  exact ⟨S', q, n ▸ a, b, c.symm, (g.same z.apart z.good n).2.2.1 ▸ d, e⟩
theorem fresh (h : m.rank = S.rank) : ¬ (w.sent m (S.ctx m) j).isSome := fun u => by
  obtain ⟨S', -, a, b, -⟩ := z.peer h.le u
  have := (z.old _ a).rank; omega
theorem due (h : m.rank = S.rank) : G.Due w j S.x m (S.ctx m) := by
  refine ⟨z.good.mem, ?_, fun k _ => ⟨z.inv.padded.memo _ _ _ _, fun u => ?_⟩⟩
  · exact Option.not_isSome_iff_eq_none.1 fun u => z.fresh h (z.inv.padded.memo _ _ _ _ u)
  · obtain ⟨_, _, -, -, -, e, -⟩ := z.peer h.le u; rw [e]; rfl
theorem fits (h : m.rank = S.rank) (l : G.Last w j S.x m (S.ctx m)) (f : Party → m.Pad) (own : G.val j S m = f j)
    (e : ∀ k S', w.story k S.x.name = some S' → m.rank ≤ S'.rank → S'.ctx m = S.ctx m → G.val k S' m = f k) :
    G.Fits w j S.x m (S.ctx m) (G.val j S m) (∑ k ∈ S.x.signers \ G.C, f k) := by
  have : ∑ k ∈ (S.x.signers \ G.C).erase j, ((w.sent m (S.ctx m) k).getD 0).2 =
      ∑ k ∈ (S.x.signers \ G.C).erase j, (f k + m.read ((w.memo ((m, S.ctx m), S.x.signers) k).getD 0)) :=
    sum_congr rfl fun k o => by
      obtain ⟨S', q, a, b, c, d, u⟩ := z.peer h.le (l k o)
      rw [u, d, ← e k S' a b c]; rfl
  rw [Fits, rest, read_rest, this, own, ← add_sum_erase _ f z.good.mem, sum_add_distrib]; abel
/-- All honest signers have sent on an earlier input, if each other one has a story with that input. -/
theorem full {m' : Masked} (h : m.rank ≤ S.rank) (l : G.Last w j S.x m (S.ctx m)) (h' : m'.rank < S.rank) (low : m'.rank ≤ m.rank)
    (e : ∀ k S', G.Good s k S' → S'.x.name = S.x.name → m.rank ≤ S'.rank → S'.ctx m = S.ctx m → S'.ctx m' = S.ctx m') :
    G.Full w m' (S.ctx m') S.x.signers := fun k o => by
  by_cases d : k = j
  · subst d
    rcases u : w.story k S.x.name with _ | S₀
    · have := z.new u; cases m' <;> simp [Masked.rank] at h' <;> omega
    · have v := z.old _ u; have := v.rank
      rw [(v.ctx m' (by omega)).1]; exact z.inv.padded.did _ _ _ _ u (by omega)
  · obtain ⟨S', -, a, b, c, -⟩ := z.peer h (l k (mem_erase.2 ⟨d, o⟩))
    rw [← e k S' (z.other a).2 (z.other a).1 b c]; exact z.inv.padded.did _ _ _ _ a (low.trans b)
omit z in
theorem ctx_w (g : S'.x.name = S.x.name) : S'.ctx .w = S.ctx .w := by simp only [Story.ctx, Place.first, g]
theorem full_w (h : m.rank ≤ S.rank) (l : G.Last w j S.x m (S.ctx m)) (h' : 1 < S.rank) : G.Full w .w S.x.first S.x.signers :=
  z.full (m' := .w) h l h' (by cases m <;> decide) fun _ _ _ g _ _ => ctx_w g
end Next

/-- The step itself: party j sends the values of the rank of S under the pads p. -/
structure Sends (G : Ground E) (w w' : World E) (j : Party) (S : Story E) (p : Masked → Pads) : Prop
    extends G.Next w w'.log j S where
  phase : ∀ k τ, w'.log.phase k τ = if k = j ∧ τ = S.x.name then S.phase else w.log.phase k τ
  story : ∀ k τ, w'.story k τ = if k = j ∧ τ = S.x.name then some S else w.story k τ
  sent : ∀ m c k, w'.sent m c k = if m.rank = S.rank ∧ c = S.ctx m ∧ k = j then
    some (S.x.string, G.val j S m + m.read (p m)) else w.sent m c k
  memo : ∀ m c P k, w'.memo ((m, c), P) k = if m.rank = S.rank ∧ c = S.ctx m ∧ P = S.x.signers ∧ k = j then
    some (p m) else w.memo ((m, c), P) k
  closed : w.closed ⊆ w'.closed ∧ (4 ≤ S.rank → (j, S.x.signers, S.m) ∈ w'.closed)
  (lots : w'.lots = w.lots) (shown : w'.shown = w.shown) (base : w'.base = w.base) (made : w'.made = w.made)
  (blocks : w'.t.blocks = w.t.blocks) (next : w'.log.next = w.log.next) (passed : w'.log.passed = w.log.passed)
  held : ∀ n, w'.log.lot n = w.log.lot n ∨ ∃ k t L d, w.log.lot n = .shown k t L ∧ w'.log.lot n = .bound k t L d
namespace Sends
variable (z : G.Sends w w' j S p)
include z
theorem agreed {t L} : G.Agreed w' t L ↔ G.Agreed w t L := by simp only [Agreed, z.shown]
theorem sealed : G.Sealed w' := by
  have a := z.inv.sealed
  refine ⟨z.lots ▸ a.apart, z.lots ▸ a.sealed, z.lots ▸ a.opened, fun n h e => ?_, z.lots ▸ z.shown ▸ a.shown,
    z.lots ▸ z.passed ▸ a.passed, z.next ▸ a.cap, ?_, z.made ▸ z.blocks ▸ a.made, ?_, ?_⟩
  · have := a.lots n h e
    rcases z.held n with u | ⟨k, t, L, d, u, v⟩
    · rw [u]; revert this; cases w.log.lot n <;> simp only [Holds, z.lots, z.shown] <;> exact id
    · rw [u] at this; rw [v]; simpa only [Holds, z.lots, z.shown] using this
  · rw [z.made, z.next]
    refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun n _ => ?_)) a.room
    rcases z.held n with u | ⟨k, t, L, d, u, v⟩
    exacts [by rw [u], by rw [u, v]; rfl]
  · simp only [z.agreed, z.base, z.blocks, z.lots]; exact a.base
  · simp only [z.agreed, z.base]; exact a.bases
theorem mine : w'.story j S.x.name = some S := (z.story ..).trans (if_pos ⟨rfl, rfl⟩)
theorem cases (e : w'.story k τ = some S') : (k = j ∧ τ = S.x.name ∧ S' = S) ∨ ¬ (k = j ∧ τ = S.x.name) ∧ w.story k τ = some S' := by
  rw [z.story] at e; split_ifs at e with d
  exacts [.inl ⟨d.1, d.2, (Option.some.inj e).symm⟩, .inr ⟨d, e⟩]
/-- Each old story stays or goes on. -/
theorem later (e : w.story k τ = some S') : w'.story k τ = some S' ∨ k = j ∧ τ = S.x.name ∧ G.Ext S' S := by
  by_cases d : k = j ∧ τ = S.x.name
  · obtain ⟨rfl, rfl⟩ := d; exact .inr ⟨rfl, rfl, z.old _ e⟩
  · exact .inl ((z.story ..).trans ((if_neg d).trans e))
theorem now (e : w'.story k τ = some S') : S'.x.name = τ ∧ G.Good w'.log k S' := by
  rcases z.cases e with ⟨rfl, rfl, rfl⟩ | ⟨-, e⟩
  exacts [⟨rfl, z.good⟩, z.toNext.other e]
theorem kept (u : (w.sent m c k).isSome) : (w'.sent m c k).isSome := by
  rw [z.sent]; split_ifs; exacts [rfl, u]
theorem own (h : m.rank = S.rank) : (w'.sent m (S.ctx m) j).isSome := by rw [z.sent, if_pos ⟨h, rfl, rfl⟩]; rfl
theorem padded : G.Padded w' := by
  have a := z.inv.padded
  refine ⟨fun k τ => ?_, fun k τ S' => z.now, fun k τ S' m e h => ?_, fun m c k u e => ?_, fun m c P k u => ?_, fun k τ S' e h => ?_⟩
  · rw [z.phase, z.story]; split_ifs; exacts [rfl, a.phase k τ]
  · rcases z.cases e with ⟨rfl, rfl, rfl⟩ | ⟨-, e⟩
    · rcases h.eq_or_lt with h | h
      · exact z.own h
      · rcases u : w.story k S'.x.name with _ | S₀
        · have := z.new u; cases m <;> simp [Masked.rank] at h <;> omega
        · have v := z.old _ u; have := v.rank
          rw [(v.ctx m (by omega)).1]; exact z.kept (a.did _ _ _ _ u (by omega))
    · exact z.kept (a.did _ _ _ _ e h)
  · rw [z.sent] at e; split_ifs at e with d
    · obtain ⟨h, rfl, rfl⟩ := d
      exact ⟨_, S, _, z.mine, h.le, rfl, (z.memo ..).trans (if_pos ⟨h, rfl, rfl, rfl⟩), (Option.some.inj e).symm⟩
    · obtain ⟨τ, S', q, b1, b2, b3, b4, b5⟩ := a.sent _ _ _ _ e
      have q' := (z.memo m c S'.x.signers k).trans ((if_neg fun v => d ⟨v.1, v.2.1, v.2.2.2⟩).trans b4)
      rcases z.later b1 with v | ⟨rfl, rfl, v⟩
      · exact ⟨τ, S', q, v, b2, b3, q', b5⟩
      · have := v.rank
        exact ⟨_, S, q, z.mine, by omega, b3.trans (v.ctx m b2).1.symm, v.x ▸ q', by rw [v.x, (v.ctx m b2).2, b5]⟩
  · rw [z.memo] at u; split_ifs at u with d
    · obtain ⟨h, rfl, -, rfl⟩ := d; exact z.own h
    · exact z.kept (a.memo _ _ _ _ u)
  · rcases z.cases e with ⟨rfl, rfl, rfl⟩ | ⟨-, e⟩
    exacts [z.closed.2 h, z.closed.1 (a.closed _ _ _ e h)]
theorem full (u : G.Full w m c P) : G.Full w' m c P := fun k o => z.kept (u k o)
theorem full_last (h : m.rank = S.rank) (l : G.Last w j S.x m (S.ctx m)) : G.Full w' m (S.ctx m) S.x.signers := fun k o => by
  by_cases d : k = j
  exacts [d ▸ z.own h, z.kept (l k (mem_erase.2 ⟨d, o⟩))]
/-- An input of a story becomes full only at the last honest message on it. -/
theorem still (e : w'.story k τ = some S') (h : m.rank ≤ S'.rank) (n : ¬ G.Full w m (S'.ctx m) S'.x.signers)
    (q : τ = S.x.name → m.rank = S.rank → ¬ G.Last w j S.x m (S.ctx m)) : ¬ G.Full w' m (S'.ctx m) S'.x.signers := fun u => by
  by_cases d : m.rank = S.rank ∧ S'.ctx m = S.ctx m
  · obtain ⟨rfl, g⟩ := z.now e
    have v := g.name z.toNext.apart z.good h d.1.le d.2
    refine q v d.1 fun i o => ?_
    have := u i ((g.same z.toNext.apart z.good v).2.2.1 ▸ mem_of_mem_erase o)
    rwa [z.sent, if_neg fun x => ne_of_mem_erase o x.2.2, d.2] at this
  · exact n fun i o => by have := u i o; rwa [z.sent, if_neg fun x => d ⟨x.1, x.2.1⟩] at this
/-- At the last honest message on an input, each story on the attempt holds that input. -/
theorem loud (h : m.rank = S.rank) (l : G.Last w j S.x m (S.ctx m)) (e : w'.story k S.x.name = some S') :
    m.rank ≤ S'.rank ∧ S'.ctx m = S.ctx m := by
  rcases z.cases e with ⟨-, -, rfl⟩ | ⟨d, e⟩
  · exact ⟨h.le, rfl⟩
  · obtain ⟨n, g⟩ := z.toNext.other e
    obtain ⟨S'', -, a, b, c, -⟩ := z.toNext.peer h.le (l k (mem_erase.2 ⟨fun v => d ⟨v, rfl⟩,
      (g.same z.toNext.apart z.good n).2.2.1 ▸ g.mem⟩))
    obtain rfl := Option.some.inj (a.symm.trans e)
    exact ⟨b, c⟩
theorem matched {h} (u : G.Matches w k S' h) : G.Matches w' k S' h := ⟨u.1, u.2.1, z.full u.2.2⟩
/-- A stage that does not move still fits each story. -/
theorem staged (e : w'.story k τ = some S')
    (q : τ = S.x.name → ∀ m : Masked, m.rank = S.rank → m.rank ≤ 3 → ¬ G.Last w j S.x m (S.ctx m)) :
    G.Staged w' k S' (w.t.stage τ) := by
  have pos := (z.now e).2.pos
  have still (m : Masked) (h : m.rank ≤ S'.rank) (l : m.rank ≤ 3) (n) := z.still e h n fun v u => q v m u l
  rcases z.cases e with ⟨rfl, rfl, rfl⟩ | ⟨-, e⟩
  · have fresh (m : Masked) (h : m.rank = S'.rank) : ¬ G.Full w m (S'.ctx m) S'.x.signers :=
      fun u => z.toNext.fresh h (u k z.good.mem)
    rcases u : w.story k S'.x.name with _ | S₀
    · have one := z.new u
      by_cases n : w.t.stage S'.x.name = .new
      · rw [n]; exact still .w pos (by decide) (fresh .w one.symm)
      · obtain ⟨i, S₁, v⟩ := z.inv.boxed.begun _ n
        obtain ⟨a, g⟩ := z.toNext.other v
        have := z.inv.boxed.staged _ _ _ v
        refine (fresh .w one.symm ?_).elim
        rw [← Next.ctx_w a, ← (g.same z.toNext.apart z.good a).2.2.1]
        exact this.full n
    · have v := z.old _ u; have r := v.rank; have low := v.low
      have same (m : Masked) (l : m.rank ≤ 3) (n : m.rank ≤ S₀.rank → ¬ G.Full w m (S₀.ctx m) S₀.x.signers)
          (h : m.rank ≤ S'.rank) : ¬ G.Full w' m (S'.ctx m) S'.x.signers := still m h l <| by
        rcases h.eq_or_lt with h | h
        · exact fresh m h
        · rw [(v.ctx m (by omega)).1, v.x]; exact n (by omega)
      have fit {h} (u : G.Matches w k S₀ h) : G.Matches w' k S' h := by
        have := z.matched u; unfold Matches at this ⊢; rwa [v.x]
      have := z.inv.boxed.staged _ _ _ u
      revert this; cases w.t.stage S'.x.name
      · exact fun t => same .w (by decide) (fun _ => t) pos
      · exact fun t => ⟨fit t.1, same .key (by decide) t.2⟩
      · exact fun ⟨a, b, c, d, f⟩ => ⟨fit a, by omega, c.trans (v.first b).1.symm, d.trans (v.first b).2.symm,
          same .value (by decide) f⟩
      · exact fun ⟨a, b, c, d, f⟩ => ⟨fit a, by omega, c.trans (v.first (by omega)).1.symm, d.trans (v.second b).1.symm,
          f.trans (v.second b).2.symm⟩
      · exact fun t => by have := t.1; omega
  · have := z.inv.boxed.staged _ _ _ e
    revert this; cases w.t.stage τ
    · exact still .w pos (by decide)
    · exact fun t => ⟨z.matched t.1, fun h => still .key h (by decide) (t.2 h)⟩
    · exact fun ⟨a, b, c, d, f⟩ => ⟨z.matched a, b, c, d, fun h => still .value h (by decide) (f h)⟩
    · exact fun t => ⟨z.matched t.1, t.2⟩
    · exact fun t => ⟨t.1, z.full t.2⟩
/-- The state below after the step, from what changes at the attempt of S. -/
theorem boxed (far : ∀ τ ≠ S.x.name, w'.t.stage τ = w.t.stage τ)
    (near : ∀ k S', w'.story k S.x.name = some S' → G.Staged w' k S' (w'.t.stage S.x.name))
    (keep : w.t.stage S.x.name ≠ .new → w'.t.stage S.x.name ≠ .new)
    (used : w'.t.used = w.t.used ∨ w.t.stage S.x.name = .new ∧ w'.t.stage S.x.name ≠ .new ∧ G.Agreed w S.t S.L ∧
      w'.t.used = (w.base S.t S.L + S.x.name.2 / 7, S.x.name.2.position) :: w.t.used)
    (closed : ∀ m ∈ w'.t.closed, m ∈ w.t.closed ∨ ∀ k ∈ insert j (S.x.signers \ G.C), (k, S.x.signers, m) ∈ w'.closed)
    (l : List PrfCall) (read : w'.read = l ++ w.read) (once : l.Nodup)
    (cells : ∀ z ∈ l, ∃ k u m, m.rank = S.rank ∧ z = noiseCell k u m (S.ctx m) ∧ G.Last w j S.x m (S.ctx m)) : G.Boxed w' := by
  have a := z.inv.boxed
  have keeps (τ) (n : w.t.stage τ ≠ .new) : w'.t.stage τ ≠ .new := by
    by_cases d : τ = S.x.name
    exacts [d ▸ keep (d ▸ n), far τ d ▸ n]
  refine ⟨fun k τ S' e => ?_, fun τ n => ?_, fun u o => ?_, ?_, fun m o => ?_, ?_, fun y o => ?_⟩
  · by_cases d : τ = S.x.name
    · subst d; exact near k S' e
    · rw [far τ d]; exact z.staged e fun v => (d v).elim
  · by_cases d : τ = S.x.name
    · exact ⟨j, S, d ▸ z.mine⟩
    · obtain ⟨k, S', e⟩ := a.begun τ (far τ d ▸ n)
      exact ⟨k, S', (z.later e).resolve_right fun v => d v.2.1⟩
  · have old (o : u ∈ w.t.used) : ∃ k τ S, w'.story k τ = some S ∧ w'.t.stage τ ≠ .new ∧ G.Agreed w' S.t S.L ∧
        u = (w'.base S.t S.L + τ.2 / 7, τ.2.position) := by
      obtain ⟨k, τ, S', e, n, b, rfl⟩ := a.used u o
      rcases z.later e with v | ⟨rfl, rfl, v⟩
      · exact ⟨k, τ, S', v, keeps τ n, z.agreed.2 b, z.base ▸ rfl⟩
      · exact ⟨k, _, S, z.mine, keeps _ n, z.agreed.2 (v.t ▸ v.L ▸ b), by rw [z.base, v.t, v.L]⟩
    rcases used with e | ⟨-, n, b, e⟩ <;> rw [e] at o
    · exact old o
    · exact (List.mem_cons.1 o).elim (fun v => ⟨j, _, S, z.mine, n, z.agreed.2 b, z.base ▸ v⟩) old
  · have sub : w.log.named.filter (w.t.stage · ≠ .new) ⊆ w'.log.named.filter (w'.t.stage · ≠ .new) := fun τ o =>
      mem_filter.2 ⟨z.grows.named (mem_filter.1 o).1, keeps τ (mem_filter.1 o).2⟩
    rcases used with e | ⟨n, n', -, e⟩ <;> rw [e]
    · exact a.count.trans (card_le_card sub)
    · exact (Nat.succ_le_succ a.count).trans (card_lt_card ⟨sub, fun v =>
        (mem_filter.1 (v (mem_filter.2 ⟨z.good.named, n'⟩))).2 n⟩)
  · rcases closed m o with o | o
    · obtain ⟨k, P, b, d⟩ := a.closed m o
      exact ⟨k, P, z.closed.1 b, fun i v => z.closed.1 (d i v)⟩
    · exact ⟨j, _, o j (mem_insert_self ..), fun i v => o i (mem_insert_of_mem v)⟩
  · rw [read]
    refine List.Nodup.append once a.once fun y o o' => ?_
    obtain ⟨k, u, m, h, rfl, -⟩ := cells y o
    obtain ⟨k', u', m', i, τ, S', e, h', v, f⟩ := a.read _ o'
    obtain ⟨-, -, v1, v2⟩ := PrfInput.coins.inj (congrArg Prod.snd v)
    obtain rfl := Use.noise.inj v1
    obtain ⟨-, g⟩ := z.toNext.other e
    have n := g.name z.toNext.apart z.good h' h.le v2.symm
    exact z.toNext.fresh h (v2 ▸ f j ((g.same z.toNext.apart z.good n).2.2.1 ▸ z.good.mem))
  · rcases List.mem_append.1 (read ▸ o) with o | o
    · obtain ⟨k, u, m, h, rfl, f⟩ := cells y o
      exact ⟨k, u, m, j, _, S, z.mine, h.le, rfl, z.full_last h f⟩
    · obtain ⟨k, u, m, i, τ, S', e, h, rfl, f⟩ := a.read _ o
      rcases z.later e with v | ⟨rfl, rfl, v⟩
      · exact ⟨k, u, m, i, τ, S', v, h, rfl, z.full f⟩
      · have := v.rank
        exact ⟨k, u, m, i, _, S, z.mine, by omega, by rw [(v.ctx m h).1], by rw [(v.ctx m h).1, v.x]; exact z.full f⟩
/-- A step at which nothing is asked below. -/
theorem quiet (t : w'.t = w.t) (read : w'.read = w.read)
    (q : ∀ m : Masked, m.rank = S.rank → m.rank ≤ 3 → ¬ G.Last w j S.x m (S.ctx m)) : G.Boxed w' :=
  z.boxed (fun _ _ => t ▸ rfl) (fun _ _ e => t ▸ z.staged e fun _ => q) (t ▸ id) (.inl (t ▸ rfl)) (fun _ o => .inl (t ▸ o))
    [] read .nil nofun
theorem inv' (a : G.Alive w') (u : w'.log.Sound G.F G.T G.N G.C G.top G.table) (b : G.Boxed w') : G.Inv w' :=
  ⟨a, u, z.sealed, z.padded, b⟩
end Sends
end Graupel.Flat.Agree.Ground
