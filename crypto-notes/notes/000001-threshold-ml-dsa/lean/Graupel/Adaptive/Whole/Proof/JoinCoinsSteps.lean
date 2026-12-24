import Graupel.Adaptive.Whole.Proof.JoinCoins
/-! # The join: the toss of a coin and the pick of a challenge -/
noncomputable section
namespace Graupel.Falls.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} {G : Scene E} {m m' : Memory E} {w : Left E} {s : Store E} {t : Low}

theorem refused {ρ : Type} (z : G.Inv m w s t) (r : ρ) (l) : G.J t (pure (r, m, w)) (pure (r, { m with freed := l }, s)) G.Post :=
  .ret (.inr ⟨rfl, ⟨l, rfl⟩, z⟩)
/-- A step that leaves the record on pads, the commitments and the counts alone. -/
theorem Inv.unmoved (z : G.Inv m w s t) (st : Step G.P m m') (b : m'.book = m.book) (c : m'.count = m.count)
    (k : Sealing G.P G.gs m' w.seals w.stream w.kept) (bl : G.Blocks m' s.tossed s.made t.1.blocks)
    (p : G.Picks m' w.seals w.stream t.1.kept) : G.Inv m' w s t :=
  have r := z.good.grows st
  have q : Same m.book m'.book := b ▸ ⟨rfl, rfl, rfl, rfl⟩
  ⟨z.good.step st, k, { z.tied with book := b ▸ z.tied.book, share := b ▸ z.tied.share, inner := z.tied.inner_of z.good r q }, bl, p,
    z.flags.grows r (fun _ _ => id) c q.marked fun _ _ => q.closed⟩
theorem passed {stem L o} {S : Finset Party} {v : Seals'} (a : Commit.Apart v)
    (h : ∀ k ∈ S, ((testedAll G.seals stem L o S.sort v).1 k).isSome) {k} (l : k ∈ S) :
    Stays G.gs v (stem k) ((L k).getD 0) (((testedAll G.seals stem L o S.sort v).1 k).getD 0) := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (h k l); rw [e]; exact testedAll_some a e

theorem goal_toss (j string o) : G.Goal (.toss j string o) := by
  intro m w s t l z d
  simp only [Code.serve]
  split
  swap; · exact refused z _ l
  rename_i x no own L e
  by_cases f : m.Free j
  swap; · rw [if_neg f, if_neg (show ¬ Memory.Free { m with freed := l } j from f)]; exact refused z _ l
  rw [if_pos f, if_pos (show Memory.Free { m with freed := l } j from f)]
  refine .left (left_tests ..) (.right (right_tests ..) ?_)
  rw [z.tied.seals]
  have more := (testedAll_more G.seals (.coin (G.P.tid x)) L o x.signers.sort w.seals).1
  have z' := z.tested more
  dsimp only
  split_ifs with a
  swap; · exact refused z' _ l
  refine (coin_step z' (fun b => d (.inl b)) l _ _ _).bind ?_
  rintro ⟨c, w'⟩ ⟨_, s'⟩ t' ⟨rfl, z'', key⟩
  obtain ⟨r, r1, r2⟩ := key x rfl (z.good.slots.list e rfl).1 ⟨fun k u => (more.stays.2 (passed z.sealed.apart a u)).1,
    List.map_congr_left fun k u => by rw [(more.stays.2 (passed z.sealed.apart a ((mem_sort _).1 u))).2]⟩
  refine .left (run_streams G.left_top ..) (.right (run_streams (r := G.R t') (fun z _ => G.right_top t' z) ..) (.ret (.inr ⟨rfl, ⟨l, rfl⟩, ?_⟩)))
  have st := Step.toss (P := G.P) c (List.ofFn fun b : Fin (x.extra + 1) => E.eval G.P.T (streamsV G.top c (b.castLE x.extra.2))) e f
    (List.length_ofFn ..)
  have g := z.good.grows st
  refine z''.unmoved st rfl rfl (z''.sealed.calm g (fun k s' y u => ?_) (fun _ _ _ _ u => (at'_slot e (by rfl)).symm.trans u) rfl rfl rfl rfl)
    (z''.blocks.grows g fun u v => ?_) (z''.picks.grows z.good g rfl (fun _ _ _ _ _ _ => id) (fun _ _ _ => rfl) .inl)
  · rcases slot_cases u with ⟨rfl, rfl, -⟩ | ⟨-, u⟩; exacts [⟨_, e⟩, ⟨_, u⟩]
  · rcases slot_cases u with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩
    · cases v; exact .inr ⟨r, r1, r2, rfl⟩
    · exact .inl ⟨_, u, v⟩

/-- If all tests of an attempt pass at an honest party, w was fixed, and the streams are those that were fixed with it. -/
theorem Inv.streams (z : G.Inv m w s t) {j B a u W msg} (e : m.at' j B a = some u) (e' : (m.tries j B a).asked = some (W, msg))
    (f : m.Free j) {v : Party → Stream} (h : ∀ k ∈ B.t.signers, Stays G.gs w.seals (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) (v k)) :
    m.opened u.2.1 ∧ j ∈ (m.settled B a).getD ∅ ∧ ∀ {kp H W' x α d}, m.settled B a = some H →
      G.Fix m w.seals w.stream kp B a H W' x α d → W' = W ∧ ∑ k ∈ B.t.signers, (v k).2 = ∑ k ∈ B.t.signers, d k := by
  have view : (m.tries j B a).asked.map (·.1) = some W := by rw [e']; rfl
  have opened {k u} (l : k ∈ B.t.signers) (e : m.at' k B a = some u) (q : (W.x a).2 k = some u.2.2) : m.opened u.2.1 :=
    z.sealed.own e (by simpa only [q, Option.getD_some] using (h k l).1)
  obtain ⟨u', d, q⟩ := asked_at z.good view
  cases e.symm.trans d
  have o := opened (z.good.slots.signer (at'_data e).2.2.2.1).1 e q
  have l := (z.good.seals.w e o).resolve_right f.2
  refine ⟨o, l, fun {kp H W' x α d} st p => ?_⟩
  rw [st] at l
  cases (p.view j l).symm.trans view
  refine ⟨rfl, sum_congr rfl fun k i => ?_⟩
  by_cases c : k ∈ H
  · obtain ⟨y, d, q⟩ := asked_at z.good (p.view k c)
    obtain ⟨r, r1, r2⟩ := (if_pos (opened i d q)).mp (z.sealed.w d).2
    obtain ⟨r', p1, p2⟩ := p.own k c y d
    have := (h k i).2
    rw [q, Option.getD_some, back_opened z.sealed.apart r1] at this
    rw [← this, ← r2 r' p1, p2]
  · obtain ⟨-, r, p1, p2⟩ := p.other k (mem_sdiff.2 ⟨i, c⟩)
    rw [← (h k i).2, p1.2, p2]
theorem goal_steer (j B a o) : G.Goal (.steer j B a o) := by
  intro m w s t l z d
  simp only [Code.serve, show Memory.at' { m with freed := l } = m.at' from rfl]
  split
  swap; · exact refused z _ l
  rename_i u h own W msg e e'
  by_cases f : m.Free j ∧ (m.tries j B a).sent ∧ (m.tries j B a).steered = none
  swap; · rw [if_neg f, if_neg (show ¬ (Memory.Free { m with freed := l } j ∧ _) from f)]; exact refused z _ l
  rw [if_pos f, if_pos (show Memory.Free { m with freed := l } j ∧ _ from f)]
  refine .left (left_tests ..) (.right (right_tests ..) ?_)
  rw [z.tied.seals]
  have more := (testedAll_more G.seals (.w (B.rid G.P) a) (W.x a).2 (o a) B.t.signers.sort w.seals).1
  have z' := z.tested more
  dsimp only
  by_cases c : ∀ k ∈ B.t.signers, ((testedAll G.seals (.w (B.rid G.P) a) (W.x a).2 (o a) B.t.signers.sort w.seals).1 k).isSome
  swap; · rw [if_neg c, if_neg c]; exact refused z' _ l
  rw [if_pos c, if_pos c]
  obtain ⟨op, mem, fix⟩ := z'.streams e e' f.1 fun k u => more.stays.2 (passed z.sealed.apart c u)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (z.good.seals.opened _ op)
  have hr : m.opener h = some r := hr
  have same : update m.opener h (some r) = m.opener := hr ▸ update_eq_self ..
  simp only [hr, Option.elim_some, pure_bind, same]
  split_ifs
  swap; · exact refused z' _ l
  refine .both (G.L.map _ (run_steer G.left_top ..)) ((G.R t).map _ (run_steer (fun z _ => G.right_top t z) ..)) (.inr ⟨rfl, ⟨l, rfl⟩, ?_⟩)
  generalize hp : steerV G.top G.P.T.A W.μ _ = p
  have st := Step.steer (P := G.P) r o p e f.1 (fun _ q => Option.some.inj (hr.symm.trans q)) f.2.1 f.2.2
  rw [same] at st
  have g := z.good.grows st
  have put {k B' a'} : ((m.put j B a { m.tries j B a with steered := some (o, p) }).tries k B' a') =
      if k = j ∧ B' = B ∧ a' = a then { m.tries j B a with steered := some (o, p) } else m.tries k B' a' := Memory.put_tries ..
  refine z'.unmoved st rfl rfl (z'.sealed.calm g (fun _ _ y u => ⟨y, u⟩) (fun _ _ _ _ u => (at'_put (by rfl)).symm.trans u) rfl rfl rfl rfl)
    (z'.blocks.grows g fun u v => .inl ⟨_, u, v⟩) ⟨fun {B' a' H} q => ?_, fun {k B' a'} q => ?_, fun {k B' a' v} q => ?_⟩
  · obtain ⟨W', x, α, n, y⟩ := z'.picks.fix q
    refine ⟨W', x, α, n, y.grows z.good g (fun _ _ _ _ => id) (fun _ _ => id) fun k o' p' i => ?_⟩
    rw [put] at i; split_ifs at i with b
    · obtain ⟨rfl, rfl, rfl⟩ := b
      obtain ⟨rfl, b⟩ := fix q y
      cases i; exact .inr (b ▸ hp.symm)
    · exact .inl i
  · rw [put] at q; split_ifs at q with b
    · obtain ⟨rfl, rfl, rfl⟩ := b; exact mem
    · exact z'.picks.steered q
  · rw [put] at q; split_ifs at q with b; exacts [z'.picks.mu q, z'.picks.mu q]
end Graupel.Falls.Wide.Scene
