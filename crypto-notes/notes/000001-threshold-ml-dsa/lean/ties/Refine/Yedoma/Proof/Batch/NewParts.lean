import Refine.Yedoma.Proof.Batch.Base
/-! # The code forms the residues of a new part -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open Deal (secret secrets)
open _root_.seed_engine.program (Public)

/-- The names and the own number of the code are those of b. -/
structure Names (c : batch.Batch) (b : Mind) : Prop where
  layout : IsLayout c.layout b.layout
  me : c.me.val = b.me ∧ b.me < 32
  formed : b.layout.Formed
theorem Is.names {c : batch.Batch} {b : Mind} (h : Is c b) : Names c b := ⟨h.is.2.1, ⟨h.is.2.2.1, h.small.1⟩, h.formed⟩
def IsLined (x : batch.Lined) (s : List ℕ × List (List ℕ) × List ℕ) : Prop :=
  secret x.mixed = s.1 ∧ secrets x.words.val = s.2.1 ∧ secret x.own = s.2.2

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem look_eq {α : Type} {x : Plays α} {s t a} : Mind.look x s = some (a, t) ↔ (∃ u, x s = some (a, u)) ∧ s = t := by
  rw [run_look, eq_comm (a := s)]
theorem may_eq {σ α : Type} {o : Option α} {s t : σ} {a} : may o s = some (a, t) ↔ o = some a ∧ s = t := by rw [run_may, eq_comm (a := s)]
theorem few_leaders {k : Code} (h : k.Known) : k.leadersOf ≤ 3 ∧ k.nonceConstant < q := by
  refine ⟨?_, Nat.mod_lt _ q_pos⟩
  obtain ⟨f, m, h⟩ | h := h
  swap
  · simp only [Code.further, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Code.leadersOf]
  unfold Code.of at h
  split at h
  · cases h; simp [Code.leadersOf]; omega
  · split at h <;> cases h <;> simp [Code.leadersOf]

variable (B : Below)
include B

theorem lined_follows {b : Mind} {d : deal.Dealing} (hd : Deal.IsDealing d b.d) (run : X.Run) (l : deal.Lines) (f : Usize)
    (hf : f.val = b.p.leaders) (h3 : f.val ≤ 3) {s r} (e : b.lined (.of l) run = some (s, r)) :
    r = run ∧ batch.lined d run l f ⦃ x => IsLined x s ⦄ := by
  have P := B.plays B.words d _ hd run l 0#usize (slice [])
  replace e := run_bind.1 e
  obtain ⟨mixed, _, e9, e⟩ := e
  obtain ⟨⟨t, e0⟩, rfl⟩ := look_eq.1 e9
  have := usize_big
  unfold batch.lined
  rw [← hf] at e
  split at e
  · next z =>
    cases e
    refine ⟨rfl, ?_⟩
    step with P.2.1 _ e0 as ⟨m, hm⟩
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok]
    step with zeros_spec as ⟨v, hv⟩
    step as ⟨own, ho⟩
    unfold batch.lined_loop
    apply spec_bind (index_loop _ (fun _ x => x = (alloc.vec.Vec.new _, own)) (fun x => x = (alloc.vec.Vec.new _, own)) _ _ _ le_rfl rfl
      (fun i _ _ _ hi => by simp at hi) fun it it' x e hx => by simp [batch.lined_loop.body, e, hx])
    rintro _ rfl
    exact (spec_ok _).2 ⟨hm, rfl, by simp [secret, ho, hv, nats]⟩
  · next z =>
    obtain ⟨y, r', e1, e⟩ := run_bind.1 e
    cases e
    refine ⟨foldlM_keeps (fun _ _ t => t = run) e1 rfl fun i _ a s a' t hs e => ?_, ?_⟩
    · simp only [run_bind, look_eq, may_eq, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, -, rfl⟩ := e
      exact hs
    step with P.2.1 _ e0 as ⟨m, hm⟩
    rw [if_pos (by scalar_tac)]
    step as ⟨n, hn⟩
    step as ⟨v, hv⟩
    step with zeros_spec as ⟨w, hw⟩
    step as ⟨own, ho⟩
    unfold batch.lined_loop
    apply spec_bind (range_follows _ _ (fun k x y t => run = t ∧ secrets x.1.val = y.1 ∧ x.1.val.length = k ∧ secret x.2 = y.2)
      (fun x => secrets x.1.val = y.1 ∧ secret x.2 = y.2) n _ hn e1 ⟨rfl, rfl, rfl, ?_⟩ ?_ ?_)
    · rintro ⟨words, own'⟩ ⟨h1, h2⟩
      exact (spec_ok _).2 ⟨hm, h1, h2⟩
    · have : mixed = nats m.val.val := hm.symm
      simp [secret, ho, hw, hv, this, nats]
    · rintro i it it' ⟨words, own'⟩ y t z u hi en ⟨rfl, h1, h2, h3⟩ e
      simp only [run_bind, look_eq, may_eq, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨a, _, ⟨⟨_, ea⟩, rfl⟩, o, _, ⟨eo, rfl⟩, w', _, ⟨⟨_, ew⟩, rfl⟩, rfl, rfl⟩ := e
      simp only [batch.lined_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
        alloc.vec.Vec.deref_mut]
      step with P.1 i true _ ea as ⟨k, hk⟩
      step as ⟨v1, hv1⟩
      step with merge_spec (l := o) own'.val.slice v1.deref (by rw [← eo, ← h3, hv1, deref_val, ← show secret k = a from hk]; rfl) as ⟨s2, hs2⟩
      step with P.1 i false _ ew as ⟨z1, hz1⟩
      step as ⟨words1, hw1⟩
      refine ⟨_, rfl, ?_, by simpa [hw1] using h2, ?_⟩
      · simp only [secrets] at h1 ⊢
        rw [hw1, List.map_append, h1, List.map_singleton, show secret z1 = w' from hz1]
      · exact hs2
    · rintro it it' ⟨words, own'⟩ en ⟨-, h1, -, h3⟩
      simp only [batch.lined_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩

theorem shifts_follows (run : X.Run) (top : Slice Public) (lines : Slice U32) (k : U32) (ht : top.val.length ≤ 3) (hk : k.val < 2 * q) {s}
    (e : ((nats lines.val).mapM fun n => if n = noLane then some 0 else
      (fun h => (k.val + q - h * 2 ^ 20) % q) <$> Pieces.number (replies run) top.val n) = some s) :
    batch.shifts run top lines k ⦃ r => nats r.val = s ⦄ := by
  obtain ⟨h4, h5⟩ := mapM_some e
  simp only [nats_length] at h4 h5
  have hq := Mldsa.Q_val
  have hq' := q_eq
  unfold batch.shifts batch.shifts_loop
  step with zeros_spec as ⟨out, ho⟩
  have len : out.val.length = lines.val.length := by simp [ho]
  refine spec_mono (set_loop (·.val) _ (s[·]!) _ out (by simp [len]) ?_ fun it it' y e => by simp [batch.shifts_loop.body, e])
    fun r hr => by rw [hr, len, ← h4, ← as_range]
  intro i it it' y hi hi' en hy
  have := h5 i.val (by omega)
  rw [nats_get _ _ (by omega)] at this
  simp only [batch.shifts_loop.body, en, bind_tc_ok]
  step as ⟨n, hn⟩
  rw [← hn] at this
  split
  · next c =>
    rw [if_neg ((none_ne n).1 c)] at this
    obtain ⟨a, ea, this⟩ := Option.map_eq_some_iff.1 this
    step as ⟨i1, h1⟩
    step as ⟨n', hn'⟩
    step as ⟨j, hj⟩
    have hj : j.val = n.val := by rw [hj, hn', hn]; simp
    step with (B.pieces B.words).2.2.2 _ seed_engine.run.Run.Insts.YedomaSignShown run top j a (by rw [hj]; exact ea) as ⟨i4, h4', h8⟩
    have h8 : a < 8 := h8.trans_le (Nat.pow_le_pow_right (by decide) ht)
    step as ⟨i5, h5', _⟩
    have h5' : i5.val = a * 2 ^ 20 := by
      rw [h5', h4', Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
    step as ⟨i6, h6⟩
    step as ⟨sh, hsh⟩
    step as ⟨w, back, _, hback⟩
    exact ⟨_, rfl, sh, by simp [hback], by rw [← this, hsh, h6, h1, h5', hq, hq']⟩
  · next c =>
    rw [if_pos (by by_contra d; exact c ((none_ne n).2 d))] at this
    exact (spec_ok _).2 ⟨_, rfl, y.val[i.val], by simp, by rw [← Option.some.inj this, hy]; simp [ho]⟩

theorem residues_follows {x : batch.Lined} {s} (hx : IsLined x s) (lines shifts : Slice U32) (f : Usize) (outside : U32) (h3 : f.val ≤ 3)
    {y summands own} (e1 : gathered s.1 (nats lines.val) (nats shifts.val) 1 = some y)
    (e2 : ((List.range f.val).mapM fun w => do gathered (← s.2.1[w]?) (nats lines.val) (nats shifts.val) 0) = some summands)
    (e3 : (if f.val = 0 then some [] else gathered s.2.2 (nats lines.val) (nats shifts.val) outside.val) = some own) :
    batch.residues x lines shifts f outside ⦃ h => Held.of h = ⟨y, summands, own⟩ ⦄ := by
  obtain ⟨h1, h2, h4⟩ := hx
  obtain ⟨len, each⟩ := mapM_some e2
  have := usize_big
  unfold batch.residues
  step as ⟨v, hv⟩
  step with gather_shifted_spec (l := y) v.deref lines shifts 1#u32 (by rw [← e1, ← h1, hv, deref_val]; rfl) as ⟨v1, hv1⟩
  step as ⟨y', hy⟩
  step as ⟨sums, hs⟩
  step as ⟨own0, ho⟩
  unfold batch.residues_loop
  apply spec_bind (index_loop _ (fun k z => natLists z.val.val = summands.take k) (fun z => natLists z.val.val = summands) _ _ _
    (by simp) (by simp [hs]) ?_ ?_)
  · intro sums' hs'
    split
    · rw [if_neg (by scalar_tac)] at e3
      step as ⟨v3, hv3⟩
      step with gather_shifted_spec (l := own) v3.deref lines shifts outside (by rw [← e3, ← h4, hv3, deref_val]; rfl) as ⟨v4, hv4⟩
      step as ⟨own1, ho1⟩
      simp [Held.of, secret, hy, hv1, hs', ho1, hv4]
    · rw [if_pos (by scalar_tac)] at e3
      cases e3
      simp [Held.of, secret, hy, hv1, hs', ho, show nats [] = [] from rfl]
  · intro i it it' z hi en hz
    have := each i.val (by simpa using hi)
    simp only [List.length_range] at len
    rw [getElem!_pos (List.range f.val) _ (by simpa using hi), List.getElem_range] at this
    obtain ⟨w, hw, this⟩ := Option.bind_eq_some_iff.1 this
    rw [← h2] at hw
    obtain ⟨hi2, hw⟩ := List.getElem?_eq_some_iff.1 hw
    have hi2 : i.val < x.words.val.length := by simpa [secrets] using hi2
    have hl : z.val.val.length = i.val := by simpa [len, hi.le] using congrArg List.length hz
    simp only [batch.residues_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨v2, hv2⟩
    step with gather_spec (l := summands[i.val]!) (s := nats shifts.val) v2.deref lines
      (by rw [← this, ← hw, hv2, ha, deref_val]; simp [secrets, secret]) as ⟨v3, hv3⟩
    step as ⟨v4, hv4⟩
    refine ⟨_, rfl, ?_⟩
    simp only [natLists] at hz ⊢
    rw [hv4, List.map_append, hz, List.take_succ_eq_append_getElem (by omega)]
    simp [hv3, show i.val < summands.length by omega]
  · intro it it' z en hz
    simp only [batch.residues_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hz, List.take_of_length_le (by simp [len])]⟩

theorem in_lanes_follows (x : layout.Sort) (places : Slice U32) (hc : x.count.val ≤ 64) {l} (hl : places.val.length ≤ x.count.val * (Lot.of x).size)
    (e : spread (nats places.val) (fun i => (shape x.kind).lane x.count.val (i % (Lot.of x).size) (i / (Lot.of x).size)) = some l) :
    batch.in_lanes x places ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨h1, rfl⟩ := given_eq.1 e
  have size : (Lot.of x).size = (shape x.kind).places := rfl
  have pos : 0 < (shape x.kind).places := by cases x.kind <;> decide
  simp only [nats_length, size] at h1 hl ⊢
  unfold batch.in_lanes batch.in_lanes_loop
  step with B.shapes x.kind as ⟨s, hs, lane⟩
  have hp : s.places.val = (shape x.kind).places := by rw [← hs]; rfl
  step as ⟨out, ho⟩
  refine index_loop _ (fun k z => z.val.length = places.val.length ∧ nats z.val = (List.range k).foldl (fun out i => out.set
    ((shape x.kind).lane x.count.val (i % (shape x.kind).places) (i / (shape x.kind).places)) (nats places.val)[i]!)
    (.replicate places.val.length noLane)) _ _ _ _ (by simp) ⟨by simp [ho], ?_⟩ ?_ ?_
  · have : seed_engine.program.NONE.val = noLane := by unfold seed_engine.program.NONE; rfl
    simp [ho, nats, this]
  · rintro i it it' z hi en ⟨h2, h3⟩
    have hi : i.val < places.val.length := by simpa using hi
    simp only [batch.in_lanes_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i3, h3'⟩
    step as ⟨i4, h4⟩
    step with lane x.count i3 i4 (by omega) (by rw [h3', hp]; exact Nat.mod_lt _ pos)
      (by rw [h4, hp]; exact (Nat.div_lt_iff_lt_mul pos).2 (by omega)) as ⟨i5, h5⟩
    rw [h3', h4, hp] at h5
    have := h1 _ hi
    step as ⟨w, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, h2], ?_⟩
    rw [List.range_succ, List.foldl_append, ← h3, List.foldl_cons, List.foldl_nil, ← h5, nats_get _ _ hi, ← ha]
    simp [hback, nats, List.map_set]
  · rintro it it' z en ⟨-, h3⟩
    simp only [batch.in_lanes_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h3⟩

end Refine.Yedoma.Proof.Batch
