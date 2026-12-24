-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPureKeys`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPlan
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPurePair
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G} (ok : k.Ok) (F : Firm k g s σ) (ne : ¬ Excused σ)
variable {l l' : Link G} {j j' : Party G} {r r' : Broadcast G} {c : ℕ} {x x' : Party G × Bytes × KeyInfo × (Party G → ℕ)}

theorem stat_eq (h : stat l = stat l') : l.party = l'.party ∧ l.task = l'.task ∧ l.parts = l'.parts ∧ l.sent = l'.sent ∧ l.first = l'.first :=
  ⟨congrArg (·.party) h, congrArg (·.task) h, congrArg (·.parts) h, congrArg (·.sent) h, congrArg (·.first) h⟩
theorem numbers_same {w : World G} {d : Transcript G} {key key' : KeyInfo} (h : Numbers w d key) (h' : Numbers w d key') :
    key.runNo = key'.runNo ∧ key.keyNo = key'.keyNo ∧ key.committee = key'.committee := by
  obtain ⟨I, m, -, a, b⟩ := h; obtain ⟨I', m', -, a', b'⟩ := h'
  obtain rfl : I = I' := Option.some.inj (m.symm.trans m')
  have e := a.trans a'.symm
  refine ⟨e, ?_⟩
  cases ht : d.task <;> rw [ht] at b b' <;> simp only at b b'
  · exact ⟨by rw [b.1, b'.1, e], b.2.trans b'.2.symm⟩
  · rw [b, b']; exact ⟨rfl, rfl⟩
theorem numbers_plain {w : World G} {d : Transcript G} {key : KeyInfo} (h : Numbers w d key) : d.task.slots = 0 := by
  obtain ⟨I, -, -, -, b⟩ := h
  cases ht : d.task <;> rw [ht] at b
  exacts [rfl, b.elim, rfl]
theorem numbers_on {w : World G} {d : Transcript G} {key : KeyInfo} (h : Numbers w d key) (m : j ∈ G.members key.committee) : j ∈ d.task.parties ∪ d.task.receivers := by
  obtain ⟨I, -, -, -, b⟩ := h
  cases ht : d.task <;> rw [ht] at b <;> simp only at b
  · exact mem_union_left _ (b.2 ▸ m)
  · rw [b] at m; exact mem_union_right _ m
theorem held_of (m : Made k s σ l) (h : j ∈ others l) (n : j ∉ targets l) :
    j ∈ l.task.parties ∧ ∃ x ∈ s.stored, x.2.1 = l.parts.getD 5 [] ∧ x.2.2.1.committee = l.task.committee := by
  rw [mem_others m.ok] at h; rw [mem_targets m.ok] at n
  have z := m.seat
  obtain ⟨-, v, kind, K, y, seats, name, more, ρ, e, hm, u⟩ := m.reads
  rw [e]
  cases ht : l.task <;> rw [ht] at u h n z <;> simp only [mem_union] at u h n z
  · simp [Task.receivers] at h z; exact absurd ⟨h.2, z, h.1⟩ n
  · obtain ⟨-, -, -, ⟨-, x, a, b, c⟩, -⟩ := u
    exact ⟨by simpa [Task.receivers] using h.1, x, a, b, by rw [c]; rfl⟩
  · obtain ⟨-, -, ⟨-, x, a, b, c⟩, -⟩ := u
    exact ⟨by tauto, x, a, b, by rw [c]; rfl⟩
include F
theorem keys_any (h : Snap σ l) (m : j ∈ others l) :
    ∃ e, pairOf (sh σ) l j = some e ∧ (∀ c, e = .inl c → Belongs s σ c l.party j) ∧ (j ∉ fl σ → e.isLeft) := by
  obtain ⟨y, -, -, e, -, ek, r, -, u⟩ := snap_ready F h
  have e1 := e.1
  rcases u.keys.2 j (e.2.2.others e1 m) with ⟨a, -, ⟨x, b, c⟩, -⟩ | ⟨c, a, b, -⟩
  · unfold pairOf at b ⊢; rw [ek] at b; rw [e1] at c
    exact ⟨x, b, c, fun n => (n a).elim⟩
  · unfold pairOf at a ⊢; rw [ek] at a; rw [e1] at b
    exact ⟨_, a, fun _ e => Sum.inl.inj e ▸ b, fun _ => rfl⟩
theorem keys_of (h : Snap σ l) (m : j ∈ others l) (n : j ∉ fl σ) : ∃ c, pairOf (sh σ) l j = some (.inl c) ∧ Belongs s σ c l.party j := by
  obtain ⟨e, a, b, c⟩ := keys_any F h m
  obtain ⟨x, rfl⟩ := Sum.isLeft_iff.1 (c n)
  exact ⟨x, a, b x rfl⟩
theorem first_eq {y y'} (h : y ∈ σ.2.firsts) (h' : y' ∈ σ.2.firsts) (e : y.2.1 = y'.2.1) (u : y.2.2.party = y'.2.2.party) : y = y' := by
  obtain ⟨a, -, ⟨r, b, c⟩, -⟩ := F.firsts.1 y h; obtain ⟨a', -, ⟨r', b', c'⟩, -⟩ := F.firsts.1 y' h'
  exact F.firsts.2 y h y' h' (a.symm.trans ((same_first F c c' (b.symm.trans (e.trans b')) u).trans a'))
include ne
theorem first_rid {y y'} (h : y ∈ σ.2.firsts) (h' : y' ∈ σ.2.firsts) (e : y.2.2.sid = y'.2.2.sid) : y.2.1 = y'.2.1 := by
  obtain ⟨-, -, ⟨r, b, c⟩, -⟩ := F.firsts.1 y h; obtain ⟨-, -, ⟨r', b', c'⟩, -⟩ := F.firsts.1 y' h'
  exact b.trans ((ready_rid F ne c c' e).2.2.trans b'.symm)
theorem rec_same (h : RecOk g s σ x) (h' : RecOk g s σ x') (e : x.2.1 = x'.2.1) :
    x.2.2.1.runNo = x'.2.2.1.runNo ∧ x.2.2.1.keyNo = x'.2.2.1.keyNo ∧ x.2.2.1.committee = x'.2.2.1.committee := by
  obtain ⟨l, d, a1, a2, -, -, a3, -, a4⟩ := h; obtain ⟨l', d', b1, b2, -, -, b3, -, b4⟩ := h'
  obtain ⟨rfl, -⟩ := digests_inj F ne (absurd (a2.1 ▸ numbers_plain a4)) (absurd (b2.1 ▸ numbers_plain b4)) a2 b2 (a3.trans (e.trans b3.symm))
  exact numbers_same a4 b4
theorem rec_link (m : Made k s σ l) (i : Inherits s l) (h : j ∈ others l) (n : j ∉ targets l) : ∃ l₀ d, Snap σ l₀ ∧ Digests g s σ l₀ d ∧
    Agreed σ l₀ ∧ l₀.party = l.party ∧ l₀.digest = l.parts.getD 5 [] ∧ l₀.keys j = l.keys j ∧ j ∈ others l₀ ∧ l₀.task.slots = 0 := by
  obtain ⟨x, mx, a, b, c⟩ := i j h n
  obtain ⟨u, x', mx', b', c'⟩ := held_of m h n
  have e := (rec_same F ne (F.recs x mx).1 (F.recs x' mx').1 (b.trans b'.symm)).2.2
  obtain ⟨l₀, d, a1, a2, a3, a4, a5, a6, a7⟩ := (F.recs x mx).1
  refine ⟨l₀, d, a1, a2, a3, a4.trans a, a5.trans b, by rw [a6, c], (mem_others (a1.here F).1).2 ⟨?_, ?_⟩, a2.1 ▸ numbers_plain a7⟩
  · exact a2.1 ▸ numbers_on a7 (by rw [e, c']; exact m.ok.1 u)
  · rw [a4, a]; exact ((mem_others m.ok).1 h).2
theorem inherited (o : stat l ∈ origins s) (i : Inherits s l) (h : j ∈ others l) (n : j ∉ targets l) :
    ∃ e, pairOf (sh σ) l j = some e ∧ (∀ c, e = .inl c → Belongs s σ c l.party j) ∧ (j ∉ fl σ → e.isLeft) := by
  obtain ⟨l₀, d, a, -, -, e, -, e', m, -⟩ := rec_link F ne (made_stat F o) i h n
  have := keys_any F a m
  unfold pairOf at this ⊢; rwa [e, e'] at this
omit F ne in
theorem other_symm (m : Made k s σ l) (e : l'.task = l.task) (h : l'.party ∈ others l) : l.party ∈ others l' :=
  (mem_others (e ▸ m.ok)).2 ⟨e ▸ m.seat, ((mem_others m.ok).1 h).2.symm⟩
theorem rec_pair (h : Ready g s σ l r) (h' : Ready g s σ l' r') (t : l.task = l'.task) (p : l.parts = l'.parts) (m : l'.party ∈ others l)
    (n : l'.party ∉ targets l) (up : l'.party ∉ fl σ) : pairOf (sh σ) l l'.party = pairOf (sh σ) l' l.party := by
  have M := made_stat F h.origin; have M' := made_stat F h'.origin
  obtain ⟨l₀, d, a1, a2, a3, a4, a5, a6, a7, a8⟩ := rec_link F ne M h.inherits m n
  obtain ⟨l₁, d', b1, b2, -, b4, b5, b6, -, b8⟩ := rec_link F ne M' h'.inherits (other_symm M t.symm m) fun u => n (target_symm M'.ok t u)
  have e := (digests_inj F ne (absurd a8) (absurd b8) a2 b2 (by rw [a5, b5, p])).2.2.1
  obtain ⟨y, my, c1, c2, c3⟩ := a3 _ a7 up
  obtain ⟨y', my', -, d1, d2, d3, -⟩ := b1
  obtain rfl := first_eq F my my' (first_rid F ne my my' (c2.trans (e.trans d2.symm))) (c1.trans ((stat_eq d1).1.trans b4).symm)
  unfold pairOf at c3 ⊢; rw [← a6, c3, a4, d3, b6]
include ok
theorem mutual_pair (h : Ready g s σ l r) (h' : Ready g s σ l' r') (e : ridOf l.task r = ridOf l'.task r') (m : l'.party ∈ others l)
    (p : Placed (fl σ) l l'.party) (p' : Placed (fl σ) l' l.party) : pairOf (sh σ) l l'.party = pairOf (sh σ) l' l.party := by
  have M := made_stat F h.origin; have M' := made_stat F h'.origin
  obtain ⟨t, rid, nn⟩ := ridOf_inj F h h' e
  have pp := (ready_rid F ne h h' rid).2.1
  by_cases n : l'.party ∈ targets l
  swap; · exact rec_pair F ne h h' t pp m n p.2.1
  have n' := target_symm M.ok t.symm n
  have k1 := (h.keys.2 _ m).resolve_left fun u => p.2.1 u.1
  have k2 := (h'.keys.2 _ (other_symm M t.symm m)).resolve_left fun u => p'.2.1 u.1
  obtain ⟨c, e1, -, k1, -⟩ := k1; obtain ⟨c', e2, -, k2, -⟩ := k2
  obtain ⟨y, ct, a, x1, x2, x3, x4, x5⟩ := k1 n; obtain ⟨y', ct', a', z1, z2, z3, z4, z5⟩ := k2 n'
  obtain rfl := ctx_fun F pp t x1 z1
  obtain ⟨b, mb, b1, -, -, rfl⟩ := not_not.1 (mt x5.2 p.1); obtain ⟨b', mb', b1', -, -, rfl⟩ := not_not.1 (mt z5.2 p'.1)
  rw [nn _ ((mem_others M.ok).1 m).1, h'.own] at b1; rw [← nn _ M.seat, h.own] at b1'
  obtain rfl := origin_eq F h'.origin mb (Sum.inl.inj b1); obtain rfl := origin_eq F h.origin mb' (Sum.inl.inj b1')
  have nu : l.task.number l.party ≠ l.task.number l'.party := fun u => ((mem_others M.ok).1 m).2
    (number_inj ok.1 M.ok M.seat ((mem_others M.ok).1 m).1 u).symm
  have w : Keep.both l' l.party (l.sent l'.party).1 = Keep.both l l'.party (l'.sent l.party).1 := by
    unfold Keep.both; rw [← t]; split_ifs <;> first | omega | rfl
  have w1 : xOf l' l.party y ((stat l).sent l'.party).1 = yOf l l'.party y ((stat l').sent l.party).1 := by
    unfold xOf yOf; rw [← t]; exact congrArg _ w
  have w2 : yOf l' l.party y ((stat l).sent l'.party).1 = xOf l l'.party y ((stat l').sent l.party).1 := by
    unfold xOf yOf; rw [← t]; exact congrArg _ w
  have ca := (sent_honest M n x3).2; have ca' := (sent_honest M' n' z3).2
  have left {l : Link G} {j y ct a a' b} (o : stat l ∈ origins s) (n : j ∈ targets l) (x1 : Ctx σ l y) (x2 : ct.length = 1568)
      (x3 : (sh σ).kems[(l.sent j).2]? = some (.inl a)) (ca : (sh σ).cts[a']? = some (k.host l.party, ct))
      (me : ((a, encode (xOf l j y ct)), b, encode (yOf l j y ct)) ∈ (sh σ).edges) (lb : b.isLeft) : b = .inl a' := by
    obtain ⟨o', mo, j', mj, kc, -, y', ct', -, -, f1, -, f3, -⟩ := F.edges.2 _ me
    obtain ⟨u, rfl⟩ := kem_same F o (o' := o') (by obtain ⟨l, -, rfl⟩ := List.mem_map.1 mo; exact mo) n mj x3 kc
    obtain rfl : o' = stat l := by rw [u]; obtain ⟨l, -, rfl⟩ := List.mem_map.1 mo; rfl
    obtain ⟨-, rfl⟩ := xx_eq F (made_stat F o) n x1 x2 f1
    obtain ⟨c, rfl⟩ := Sum.isLeft_iff.1 lb
    rw [cts_same ne (f3 c rfl) ca]
  rw [e1, e2]; congr 2
  rw [w1, w2] at z4
  rcases x4 with ⟨rfl, b, x4, lb⟩ | x4 <;> rcases z4 with ⟨rfl, b', z4, lb'⟩ | z4
  · obtain rfl := left h.origin n x1 x2 x3 ca' x4 (lb p.1)
    obtain rfl := left h'.origin n' z1 z2 z3 ca (w1 ▸ w2 ▸ z4) (lb' p'.1)
    exact absurd z4 (F.once _ _ _ _ x4)
  · exact cts_same ne ca (edge_mate ok F ne M' n' z1 z2 (w1 ▸ z4)).2.1
  · exact cts_same ne (edge_mate ok F ne M n x1 x2 x4).2.1 ca'
  · obtain rfl := cts_same ne (edge_mate ok F ne M n x1 x2 x4).2.1 ca'
    obtain rfl := cts_same ne ca (edge_mate ok F ne M' n' z1 z2 (w1 ▸ z4)).2.1
    exact absurd z4 (F.once _ _ _ _ x4)
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
