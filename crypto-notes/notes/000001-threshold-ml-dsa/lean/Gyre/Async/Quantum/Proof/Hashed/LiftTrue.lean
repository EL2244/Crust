import Gyre.Async.Quantum.Proof.Hashed.LiftAct
open Gyre.Async.Dealing Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {S : Scene L} {σ : State ℕ (V L)} {x : Proc ℕ (V L)} {h : In (V L) → Ans L}
def inner : In (V L) → Prop | .leaf .. | .vec .. => False | _ => True
theorem link_inner : ∀ (v : List (V L)) y k, ∀ z ∈ linkPts h y k v, inner z
  | [], _, _ | [_], _, _ => nofun
  | _ :: _ :: v, _, _ => List.forall_mem_cons.2 ⟨trivial, link_inner v _ _⟩
theorem node_inner {p} : ∀ d ds, ∀ z ∈ nodePts p h d ds, inner z
  | 0, _ => nofun
  | d + 1, _ => List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨node_inner d _, node_inner d _⟩, List.forall_mem_singleton.2 trivial⟩
theorem path_inner : ∀ ws v n, ∀ z ∈ pathPts h v n ws, inner z
  | [], _, _ => nofun
  | _ :: ws, _, _ => List.forall_mem_cons.2 ⟨by split <;> trivial, path_inner ws _ _⟩
theorem ptsD_inner (s i H) : ∀ z ∈ ptsD h s i H, inner z :=
  List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, link_inner _ _ _⟩⟩
theorem ptsM_inner (s ds st j pf) : ∀ z ∈ ptsM h s ds st j pf, inner z :=
  List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, link_inner _ _ _⟩⟩
theorem ptsK_inner (s st j pf) : ∀ z ∈ ptsK h s st j pf, inner z := by
  unfold ptsK
  cases pf.dg with
  | none => exact nofun
  | some dg => exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, link_inner _ _ _⟩⟩
theorem msg_inner (m) : ∀ z ∈ msgPts h m, inner z := by
  unfold msgPts
  split
  exacts [ptsK_inner _ _ _ _, nofun]
theorem getD_inner {o : Option (List (In (V L)))} (k : ∀ l, o = some l → ∀ z ∈ l, inner z) : ∀ z ∈ o.getD [], inner z := by
  cases o
  exacts [nofun, k _ rfl]
theorem chain_inner {p c b} : ∀ z ∈ chainPts p h c x b, inner z := by
  unfold chainPts
  split
  any_goals refine getD_inner fun l e => ?_
  any_goals simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  · obtain ⟨_, -, _, -, rfl⟩ := e; exact ptsD_inner _ _ _
  · exact ptsD_inner _ _ _
  iterate 4 obtain ⟨_, -, rfl⟩ := e; exact ptsD_inner _ _ _
  · obtain ⟨_, -, _, -, _, -, rfl⟩ := e; exact ptsK_inner _ _ _ _
  · intro z hz
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hz)
    trivial
  · obtain ⟨_, -, rfl⟩ := e; exact ptsK_inner _ _ _ _
  · obtain ⟨_, -, _, -, e⟩ := e
    obtain ⟨y, -, e⟩ := List.exists_of_findSome?_eq_some e
    split at e <;> cases e
    exact ptsM_inner _ _ _ _ _
  · obtain ⟨_, -, _, -, rfl⟩ := e; exact ptsM_inner _ _ _ _ _
  · exact nofun
def True' (S : Scene L) (σ : State ℕ (V L)) : In (V L) → Prop
  | .leaf z d => Digests.Hidden S.p z → ∃ lf, Dealt S σ lf ∧ z = { lf with frag := [] } ∧
      d = if lf.h = 0 then 0 else S.dig.list { lf with part := 0 }
  | .vec (s, st, j, k) e => S.p.pair s j k → e.2 = S.ς (s, st, j, k) ∧
      ∃ pf, σ.Had (.proved s st 2 j pf) ∧ pf.hashes[k - 1]? = some ([], S.dig.vec s st j k e)
  | _ => True
theorem true_inner {z} (h : inner z) : True' S σ z := by cases z <;> trivial
theorem True'.mono {σ'} (hg : ∀ x ∈ σ.procs, ∃ x' ∈ σ'.procs, x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem) {z} (h : True' S σ z) :
    True' S σ' z := by
  cases z <;> try trivial
  · exact fun k => (h k).imp fun _ e => e.imp_left (·.mono hg)
  · exact fun k => (h k).imp_right fun ⟨pf, ⟨w, hw, hm⟩, e⟩ => let ⟨w', h1, _, h2⟩ := hg w hw; ⟨pf, ⟨w', h1, h2 _ hm⟩, e⟩
theorem root_names {c : Ctx Fq (V L) ℕ} {s i prev N l key item lf} (h : lf ∈ c.mkRoot s i prev N l key item) :
    lf.sid = s ∧ lf.b = prev.length + 1 ∧ lf.i = i ∧ lf.l = l ∧
      lf.part = if lf.h = 0 then key.headD 0 else c.evalAt s.f key lf.h := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, rfl, rfl, rfl, (if_neg (Nat.ne_of_gt (Dealing.members_bounds hz).1)).symm⟩
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem dealt_of {w s} {H : Header ℕ (V L)} {i l key item lf} (hw : w ∈ σ.procs) (e : Mv.position w.party s = i)
    (hm : .made s l (.deal H key item) ∈ w.mem) (h : lf ∈ S.c.mkRoot s i H.prev H.N l key item) : Dealt S σ lf := by
  obtain ⟨rfl, -, -, rfl, -⟩ := root_names h
  exact ⟨w, hw, H, key, item, hm, e ▸ h⟩
theorem stub_true {lf} (h : Placed S σ lf) : True' S σ (stubIn (stub S.dig lf)) := fun k =>
  ⟨lf, (h k).1, congrArg (fun n : ℕ × ℕ => ({ lf with b := n.1, frag := [] } : Leaf ℕ (V L))) (Nat.unpair_pair lf.b _),
    (congrArg Prod.snd (Nat.unpair_pair lf.b _)).trans (if_neg (h k).2).symm⟩
theorem root_true {s i prev N l key item} (h : S.p.pair s i l → ∀ lf ∈ S.c.mkRoot s i prev N l key item, Dealt S σ lf) :
    ∀ z ∈ rootPts S.p S.h s (S.c.mkRoot s i prev N l key item), True' S σ z := fun z hz => by
  simp only [rootPts, mkRoot, List.dropLast_concat, List.getLast?_concat, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap, List.mem_map, leafPts, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with (⟨_, ⟨j, hj, rfl⟩, rfl | rfl⟩ | hz) | rfl | rfl
  · trivial
  · exact stub_true fun k => ⟨h k.1 _ (List.mem_append_left _ (List.mem_map_of_mem hj)), Nat.ne_of_gt (Dealing.members_bounds hj).1⟩
  · exact true_inner (node_inner _ _ _ hz)
  · exact fun k => ⟨_, h k.1 _ (List.mem_append_right _ (.head _)), rfl, (if_pos rfl).symm⟩
  · trivial
theorem positionOf_eq (U : Pull S.c σ) (hx : x ∈ σ.procs) {s j sh} (h : .joined s j sh ∈ x.mem) : positionOf x s = j := by
  unfold positionOf
  cases e : x.joinedAt s with
  | none => simpa using List.findSome?_eq_none_iff.1 e _ h
  | some y => exact (U.position x hx _ _ _ (joinedAt_some e)).1.symm.trans (U.position x hx _ _ _ h).1
variable (hS : S.Ok) {k : ℕ} {y : Act ℕ (V L) × Way (V L)} (hy : S.l[k]? = some y) (I : Inv S (S.at' k).1) (U : Pull S.c (S.at' k).1)
include hS hy I U
theorem act_true {pid b} (ha : named S.p S.τ S.ς (S.at' k).1 y.1 = some (.loc pid b)) (hx : (S.at' k).1.running pid = some x) :
    ∀ z ∈ actPts S.p S.h S.c x y.2 b, True' S (S.at' (k + 1)).1 z := by
  have hk := (List.getElem?_eq_some_iff.1 hy).1
  have hm := Dealing.running_mem hx
  have G := grows_at (S := S) k.le_succ hk
  have pts {z} (h : z ∈ actPts S.p S.h S.c x y.2 b) : (z, S.h z) ∈ S.D :=
    mem_D.2 ⟨record_mono hk le_rfl (by rw [S.at_succ hy, reads_loc ha hx]; exact List.mem_append_left _ h), rfl⟩
  obtain ⟨o1, -, o3, -⟩ := (opens S.p S.c S.h S.D tabled).2 hS.apart
  have dealer {s n i H l} (k1 : countedHere .none x s n i = some H) (hp : S.c.honest s i = true) (h1 : l ∈ s.members) (h2 : l ≠ i) :
      ∃ w ∈ (S.at' k).1.procs, ∃ ks sh sh', .joined s i sh ∈ w.mem ∧ Mv.position w.party s = i ∧ .first s i H ∈ w.mem ∧
        .made s l (.deal H (keyOf ks l) (S.c.mkItem s i H.prev H.N ks sh' l)) ∈ w.mem := by
    obtain ⟨w, hw, ks, sh, k6, k7⟩ := (U.counted x hm _ _ _ _ k1).2 hp (Opening.pair_position (pair_iff.2 ⟨hp, hp⟩)).1
    obtain ⟨e, -⟩ := U.position w hw _ _ _ k6
    obtain ⟨k0, sh', -, k8⟩ := I.facts w hw _ k7
    rw [e] at k0 k8
    exact ⟨w, hw, ks, sh, sh', k6, e, k0, k8 l h1 h2⟩
  intro z hz
  rcases (mem_actPts ..).1 hz with hz | hz | hz | hz | hz
  · simp only [wayPts, List.mem_append, List.mem_flatMap] at hz
    rcases hz with (⟨⟨s, i, H, l, lf⟩, h1, h2⟩ | ⟨⟨s, i, H, l, w⟩, h1, h2⟩) | ⟨⟨s, i, H, l⟩, -, h2⟩
    · simp only [List.mem_ite_nil_right, List.mem_append, leafPts, List.mem_cons, List.not_mem_nil, or_false] at h2
      obtain ⟨n, (rfl | rfl) | h2⟩ := h2
      · trivial
      · exact (stub_true (tested_dealt I U hm h1 ⟨n.1, n.2.2.1, n.2.2.2⟩)).mono G
      · exact true_inner (path_inner _ _ _ _ h2)
    · simp only [List.mem_ite_nil_right, List.mem_cons] at h2
      obtain ⟨⟨rfl, -, rfl, rfl⟩, rfl | h2⟩ := h2
      · obtain ⟨_, _, k1⟩ := stubs_got h1
        exact fun hh => absurd hh.1 (blamed I U hm k1 (.inl ⟨_, rfl⟩))
      · exact true_inner (path_inner _ _ _ _ h2)
    · rcases List.mem_cons.1 h2 with rfl | h2
      exacts [trivial, true_inner (path_inner _ _ _ _ h2)]
  · obtain ⟨g, hz⟩ := List.mem_ite_nil_right.1 hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨⟨s, i, H, l, j, κ⟩, h1, rfl⟩ := List.mem_map.1 hz
      intro hh
      have hp := pair_iff.1 (show S.p.pair s i l from hh.1)
      rcases keyed_cases h1 with ⟨lf₀, h0, -, ⟨m, k1, k2, k3, rfl⟩ | ⟨m, k1⟩⟩ | ⟨w, h0, -⟩
      rotate_left
      · exact absurd hh.1 (blamed I U hm k1 (.inr ⟨_, _, rfl⟩))
      · obtain ⟨_, _, k1⟩ := stubs_got h0
        exact absurd hh.1 (blamed I U hm k1 (.inl ⟨_, rfl⟩))
      have ro := (U.counted x hm _ _ _ _ k1).1
      have v := Turn.valid_names (g.1 _ h0)
      obtain ⟨w, hw, ks, sh, sh', k6, e, -, k9⟩ := dealer k1 hp.1 v.1.1 v.1.2.1
      obtain ⟨p1, -, -, p3, -⟩ := I.facts w hw _ k9
      rw [e] at p1 p3
      have k4' := (S.met hS.ok k).made w hw _ _ _ _ _ k9
      rw [show positionOf w s = i from positionOf_eq U hw k6] at k4'
      have root : rootOf ((opn S.D).hd H) l = _ := (Keep.rootOf_hd rfl H l).trans ((congrArg _ p3).trans
        (o1 _ _ _ _ _ _ _ (small ro) v.1.1 (cols_lt U hw hS k6 _) fun z hz => mem_D.2 ⟨record_mono hk.le le_rfl (k4' z hz), rfl⟩))
      simp only [placesOk, none_apply, Bool.false_or, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at k3
      have r1 := Dealing.keyFrom_parts (c := S.c) (key := keyOf ks l) ro
        (p1.symm ▸ Dealing.keyOf_len (keys := keys S.τ s H.b i) ⟨by simp [keys, positions_length], by simp [keys]⟩
          (members_positions v.1.1) : (keyOf ks l).length = _) k3.1
        (fun lf hl => (Turn.valid_names (g.1 _ (k2 lf hl))).1.2.2) k3.2 fun lf hl => by
          have hv := g.1 _ (k2 lf hl)
          have all := fun w hw => pts ((mem_actPts ..).2 (.inl (way_leaf (k2 lf hl) hv (small ro) w hw)))
          have q := (o3 y.2 s i H l (stub S.dig lf) (small ro) (Turn.valid_spec hv).2.1
            (all _ (List.mem_append_left _ (.tail _ (.head _)))) fun w hw => all w (List.mem_append_right _ hw)).1.symm.trans
              (Dealing.leafAt_root (Turn.valid_names hv).1.2.2 root)
          exact congrArg (·.part) (Option.some.inj q)
      rw [r1]
      exact ⟨_, (dealt_of hw e k9 (List.mem_append_right _ (.head _))).mono G, rfl, (if_pos rfl).symm⟩
    obtain ⟨⟨s, n, i, l, r⟩, h1, h2⟩ := List.mem_flatMap.1 hz
    rcases trees_cases h1 with ⟨m, ks, N, z, prev, rfl, k1, k2, k3, rfl, rfl, k4, k5, rfl⟩ |
      ⟨H, z, H', key, item, rfl, k1, rfl, k2, rfl, rfl⟩ <;> refine root_true (fun hp lf h2 => ?_) _ h2
    · simp only [Ctx.actDeal, k1, k3, Option.bind_some, none_apply, Bool.false_or, Bool.false_and, Bool.or_false,
        Option.isSome_ite] at k2
      obtain ⟨r, hr, h3, h4⟩ : ∃ r, act S.dig S.c .none (S.c.auth (S.at' k).1) x y.2 (.deal (.deal s m ks N)) = some r ∧
          (∀ s st run pub, .used s st run pub ∈ r.facts → ∃ i, st = .pre i) ∧ .made s l (.deal (header S.dig S.c s z.1 prev N ks z.2)
            (keyOf ks l) (S.c.mkItem s z.1 prev N ks z.2 l)) ∈ r.facts := by
        simp only [act, dealing, k1, k3, Option.bind_some]
        exact ⟨_, if_pos k2, by simp, List.mem_append_right _ (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨k4, by simpa using k5⟩, rfl⟩)⟩
      exact dealt_of (accepted hy I.cap ha hx hr h3) (position_live U hm k1).1 (List.mem_append_left _ h4) h2
    · obtain ⟨f1, f2⟩ := Opening.frame_mem k2
      obtain ⟨w, hw, e, ⟨-, -, p1, -, ⟨sh, p2⟩, p3⟩, k3⟩ := got_ok I U hm f1 nofun (pair_iff.1 hp).1 (live_some k1).2
      obtain rfl : H = H' := (g.2.2.2.2 _ _ _ _ _ _ _ rfl k1 k2).1.elim id fun hc => by
        rw [e] at p2 p3
        obtain ⟨w', hw', -, sh', -, q1, -, q2, -⟩ := dealer hc (pair_iff.1 hp).1 p1 fun e' => by
          have := ((I.facts x hm _ f1).1 (e'.symm.trans (position_live U hm k1).1.symm)).2
          simp [payKind] at this
        obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hw
        obtain ⟨a', ha'⟩ := List.mem_iff_getElem?.1 hw'
        obtain ⟨rfl, -⟩ := U.one a a' w w' ha ha' s _ _ _ _ p2 q1 (.inl rfl)
        cases ha.symm.trans ha'
        exact U.once w hw s i _ _ q2 (e ▸ (I.facts w hw _ p3).1) (by simpa [Pay.name] using f2.symm)
      exact (dealt_of hw e (k3 rfl) h2).mono G
  · obtain ⟨w, -, hz⟩ := List.mem_flatMap.1 hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
      trivial
    · exact true_inner (node_inner _ _ _ hz)
  · obtain ⟨⟨s, st, j, i, e⟩, h1, rfl⟩ := List.mem_map.1 hz
    intro hp
    rcases vecs_cases h1 with ⟨salts, z, pub, rfl, k1, k2, k3, rfl, k4, rfl⟩ | ⟨z, k1, rfl, k2⟩
    · have hr : (mulSend S.dig S.c x s st salts).isSome := by
        simpa only [Ctx.actMulSend, mulSend, k1, k3, Option.bind_some, none_apply, Bool.false_or, Option.isSome_ite] using k2
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr
      obtain ⟨z', pub', ts, ms, e1, e2, -, e3, -⟩ := mulSend_some hr
      cases k1.symm.trans e1
      cases k3.symm.trans e2
      refine ⟨?_, _, ⟨_, accepted hy I.cap ha hx hr (mulSend_pre hr), List.mem_append_left _ e3⟩, positions_map_get _ k4⟩
      show salts.getD _ 0 = _
      rw [drawn ha x hx, (position_live U hm k1).2, List.getD_eq_getElem?_getD, positions_map_get _ k4]
      rfl
    · obtain ⟨w, hw, e, ⟨p1, pf, p2, p3⟩, -⟩ := got_ok I U hm k2 nofun (pair_iff.1 hp).1 (live_some k1).2
      rw [e] at p1 p2 p3
      obtain ⟨w', h1, -, h2⟩ := G w hw
      exact ⟨p1, pf, ⟨w', h1, h2 _ p2⟩, p3⟩
  · exact true_inner (chain_inner _ hz)
theorem reads_true : ∀ z ∈ reads S.p S.u S.H S.h S.τ S.ς S.π (.act y.1 y.2) (S.at' k).1, True' S (S.at' (k + 1)).1 z := by
  simp only [reads]
  split
  · rename_i pid b ha
    cases hx : (S.at' k).1.running pid with
    | none => exact nofun
    | some x => exact act_true hS hy I U ha hx
  · rename_i n _
    cases (S.at' k).1.net[n]? with
    | none => exact nofun
    | some m => exact fun z hz => true_inner (msg_inner _ z hz)
  · exact fun z hz => true_inner (msg_inner _ z hz)
  · exact nofun
end Gyre.Async.Hashed.Lifts
