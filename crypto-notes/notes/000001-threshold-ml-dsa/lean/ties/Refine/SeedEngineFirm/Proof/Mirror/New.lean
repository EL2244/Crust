import Refine.SeedEngineFirm.Proof.Mirror.Bent
import Refine.SeedEngineFirm.Proof.Mirror.Clone
/-! # New mirrors -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word vec)
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {P : Plan} {b : Bool}

theorem doubled_spec (v : alloc.vec.Vec Shown) (n : Usize) (h : n.val ≤ v.val.length) (h' : v.val.length + n.val ≤ Usize.max) :
    firm.mirror.doubled v n ⦃ r => r.val = v.val ++ (v.val.take n.val).map fun u => { u with given := true } ⦄ := by
  unfold firm.mirror.doubled firm.mirror.doubled_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Shown) => r.val = v.val ++ (v.val.take k).map fun u => { u with given := true })
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have : r.val.length = v.val.length + i.val := by rw [hr]; simp; omega
    simp only [firm.mirror.doubled_loop.body, e, bind_tc_ok, Clone.shown]
    step as ⟨s, hs⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr', hs, List.take_succ_eq_append_getElem (show i.val < v.val.length by omega), List.map_append, ← List.append_assoc, ← hr]
    simp [hr, List.getElem_append_left (show i.val < v.val.length by omega)]
  · intro it it' r e hr
    simp only [firm.mirror.doubled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem one_vec {T : Type} (x : T) : alloc.slice.Slice.into_vec (Array.make 1#usize [x]).to_slice = vec [x] :=
  vec_eq (by simp [alloc.slice.Slice.into_vec])
theorem bend_spec (n : Node) (a : Usize) (h : ∀ u p, n.op = .And u p → p.val + a.val ≤ Usize.max) :
    firm.mirror.bend n b a ⦃ r => r = bentNode b a.val n ⦄ := by
  unfold firm.mirror.bend bentNode bentOp
  cases b
  · obtain ⟨_, _, _, _, _, _, _, op⟩ := n
    cases op <;> simp only [Clone.op, firm.mirror.linear, lift, bind_tc_ok, Bool.false_eq_true, if_false, one_vec, bind_assoc]
    case And u p =>
      have := h u p rfl
      step as ⟨i, hi⟩
      simp [word_eq (x := i) (n := p.val + a.val) (by omega)]
    all_goals simp
  · simp
theorem bend_all_spec (s : Slice Node) (a : Usize) (h : ∀ n ∈ s.val, ∀ u p, n.op = .And u p → p.val + a.val ≤ Usize.max) :
    firm.mirror.bend_all s b a ⦃ r => r.val = s.val.map (bentNode b a.val) ⦄ := by
  unfold firm.mirror.bend_all firm.mirror.bend_all_loop
  refine spec_mono (set_loop (·.val) _ (fun j v => v = bentNode b a.val s.val[j]!) (fun _ => True) _ _ s (by simp) (by simp) trivial ?_ ?_) ?_
  · intro i it it' x _ hi e hl _ hx
    have hi : i.val < s.val.length := by simpa using hi
    simp only [firm.mirror.bend_all_loop.body, e, bind_tc_ok]
    step as ⟨n, back, hn, hb⟩
    have en : n = s.val[i.val]! := by rw [← hx, hn, getElem!_pos x.val]
    step with bend_spec (b := b) n a (h n (by rw [en, getElem!_pos s.val _ hi]; simp)) as ⟨n', hn'⟩
    exact ⟨_, n', rfl, by simp [hb], en ▸ hn'⟩
  · intro it it' x e
    simp [firm.mirror.bend_all_loop.body, e]
  · rintro r ⟨h1, -, h2, -⟩
    rw [← List.map_id r.val, map_of_get (f := id) h1 fun j hj => h2 j (by simp) (by simpa using hj),
      map_of_get (g := fun j => bentNode b a.val s.val[j]!) rfl fun _ _ => rfl]
/-- What a new mirror holds for a public vector. -/
def fresh (b : Bool) (u : Shown) : Vec := if b = false ∧ u.given = false then .zero u.ring u.count.val else .none
theorem replies_spec (W : Words64) (m : ℕ) (s : Slice Shown) (h : ∀ u ∈ s.val, RingOk u.ring ∧ Served u.ring ∧ u.count.val < cap) :
    firm.mirror.replies s b ⦃ r => r.val.length = s.val.length ∧ ∀ p (h : p < r.val.length), IsPublic m s.val[p]! r.val[p] (fresh b s.val[p]!) ⦄ := by
  unfold firm.mirror.replies firm.mirror.replies_loop
  refine spec_mono (push_loop (·.val) _ (fun j v => IsPublic m s.val[j]! v (fresh b s.val[j]!)) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) ?_
  · intro i it it' x _ hi e hl _
    have hi : i.val < s.val.length := by simpa using hi
    have hl : x.val.length = i.val := by simpa using hl
    simp only [firm.mirror.replies_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    obtain ⟨k1, k2, k3⟩ := h u (hu ▸ List.getElem_mem hi)
    have : firm.mirror.reply u b ⦃ d => IsPublic m u d (fresh b u) ⦄ := by
      unfold firm.mirror.reply fresh
      cases b
      · cases c : u.given
        · rw [cap_eq] at k3
          exact spec_mono (zeros_spec W _ _ _ m (by simp) k1 k2 (by omega)) fun d hd => by
            simpa using IsVec.isPublic hd.1 (by simp [IsPicks, c])
        · simp
      · simp
    step with this as ⟨d, hd⟩
    step as ⟨y, hy⟩
    exact ⟨_, d, rfl, hy, by rwa [getElem!_pos s.val _ hi, ← hu]⟩
  · intro it it' x e
    simp [firm.mirror.replies_loop.body, e]
  · rintro r ⟨-, l, h1, h2⟩
    obtain rfl : l = r.val := by simpa using h1.symm
    have := h2.length_eq
    exact ⟨by simpa using this, fun p hp => by simpa using (List.forall₂_iff_get.1 h2).2 p hp (this ▸ hp)⟩

/-! ## Kept wires -/
/-- The last place and mask of w in a list of places, wires and masks. -/
def lastOf (l : List (ℕ × ℕ × ℕ)) (w : ℕ) : Option (ℕ × ℕ) := (l.filter (·.2.1 = w)).getLast?.map fun a => (a.1, a.2.2)
def Notes (n : ℕ) (s : List (Option (Usize × Wire))) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  s.map (·.map fun a => (a.1.val, a.2.val)) = (List.range n).map (lastOf l)
theorem Notes.length {n s l} (h : Notes n s l) : s.length = n := by simpa using congrArg List.length h
theorem Notes.set {n s l} (h : Notes n s l) (i o a : Usize) : Notes n (s.set o.val (some (i, a))) (l ++ [(i.val, o.val, a.val)]) := by
  unfold Notes at *
  rw [List.map_set, h]
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  by_cases c : o.val = j <;> simp [lastOf, c, List.filter_append]
theorem show_spec {n l} (t : Step) (i : Usize) (s : Slice (Option (Usize × Wire))) (h : Notes n s.val l) (ht : ∀ a ∈ keptBy t, a.1 < n) :
    firm.mirror.show t i s ⦃ r => Notes n r.val (l ++ (keptBy t).map (i.val, ·)) ⦄ := by
  have first : firm.mirror.show_one t.mask t.out i s ⦃ r => Notes n r.val
      (l ++ (t.out.bind fun o => t.mask.map fun a => (o.val, a.val)).toList.map (i.val, ·)) ⦄ := by
    unfold firm.mirror.show_one
    have := h.length
    cases e : t.mask <;> cases e' : t.out <;> try simpa using h
    rename_i a o
    have := ht (o.val, a.val) (by simp [keptBy, e, e'])
    dsimp only
    step as ⟨r, hr⟩
    simpa [hr] using h.set i o a
  unfold firm.mirror.show firm.mirror.show_loop
  step with first as ⟨s1, h1⟩
  rw [keptBy, List.map_append, ← List.append_assoc]
  generalize l ++ _ = l' at h1 ⊢
  refine Batch.Proof.list_loop t.also.val _ (fun k (r : Slice _) => Notes n r.val (l' ++ (k.map fun a => (a.2.val, a.1.val)).map (i.val, ·)))
    _ _ _ (by simp) (by simpa using h1) ?_ ?_
  · intro j it it' r hj e hr _
    simp only [firm.mirror.show_loop.body, e, bind_tc_ok]
    step as ⟨a, o, ha⟩
    have := ht (o.val, a.val) (List.mem_append_right _ (List.mem_map.2 ⟨(a, o), ha ▸ List.getElem_mem hj, rfl⟩))
    have := hr.length
    step as ⟨r', hr'⟩
    exact ⟨_, rfl, by simpa [hr', ← ha] using hr.set i o a⟩
  · intro it it' r e hr
    simp only [firm.mirror.show_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem kept_lt (h : Framed P) {p} (hp : p < P.steps.val.length) : ∀ a ∈ keptBy (step P p), a.1 < P.nodes.val.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, also, -, out, -⟩ := h.steps _ hp
  intro a m
  rcases List.mem_append.1 m with m | m
  · simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at m
    obtain ⟨o, eo, c, -, rfl⟩ := m
    exact (out o eo).1
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 m
    exact (also.2 c hc).2.2.2.1.1
theorem shown_spec (h : Framed P) : firm.mirror.shown (bent P b) ⦃ r =>
    r.val.map (·.map fun a => (a.1.val, a.2.val)) = (List.range P.nodes.val.length).map (keptAs P) ⦄ := by
  unfold firm.mirror.shown firm.mirror.shown_loop
  refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => ?_
  rw [bent_steps]
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Notes P.nodes.val.length r.val
    ((List.range k).flatMap fun p => (keptBy (step P p)).map (p, ·))) _ _ _ _ (by simp) (by simp [Notes, hv, bent_len, show lastOf [] = fun _ => none from rfl]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < P.steps.val.length := by simpa using hi
    simp only [firm.mirror.shown_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with step_at i hi as ⟨t, ht⟩
    step with show_spec t i r.slice hr (ht ▸ kept_lt h hi) as ⟨s, hs⟩
    exact ⟨_, rfl, by simpa [List.range_succ, ht] using hs⟩
  · intro it it' r e hr
    simp only [firm.mirror.shown_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

/-! ## The calls -/
theorem empty_of {n : ℕ} {R : ℕ → store.Data → Vec → Prop} {l : List store.Data} (h : l = List.replicate n .None) (hR : ∀ w, R w .None .none) :
    l.length = n ∧ ∀ w (h : w < l.length), R w l[w] (noVecs w) := by
  subst h; exact ⟨by simp, fun w _ => by simpa [noVecs] using hR w⟩
theorem new_spec (W : Words64) (h : Mirrored P) : firm.mirror.Mirror.new P b ⦃ M => M.provers.val = 0 ∧ M.words.val = [] ∧
    IsMirror M ⟨P, b, ⟨noVecs, noVecs, fun p => fresh b (shown (bent P b) p), noVecs, []⟩⟩ ⦄ := by
  have two := twice h
  have ands : ∀ n ∈ P.nodes.val, ∀ u p, n.op = .And u p → p.val + P.publics.len.val ≤ Usize.max := fun n hn u p e => by
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hn
    have := (h.framed.nodes w hw).2.2.2.2
    rw [← node_eq hw, e] at this
    have := this.2.2.1.1
    simp; omega
  have pubs : ∀ u ∈ (bent P b).publics.val, RingOk u.ring ∧ Served u.ring ∧ u.count.val < cap := by
    have : ∀ u ∈ P.publics.val, RingOk u.ring ∧ Served u.ring ∧ u.count.val < cap := fun u hu => by
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hu
      have := h.framed.publics p hp
      exact ⟨shown_eq hp ▸ this.1, h.served.2.1 _ hu, shown_eq hp ▸ this.2⟩
    rw [bent_publics h]
    cases b <;> simpa [or_imp, forall_and] using this
  have main (n : Usize) (hn : n.val = if b then 0 else P.publics.val.length) : (do
      let v ← firm.mirror.doubled P.publics n
      let (s, back) ← lift (alloc.vec.Vec.deref_mut P.nodes)
      let s1 ← firm.mirror.bend_all s b P.publics.len
      let v2 ← firm.probe.nothing (back s1).len
      let v3 ← firm.probe.nothing (back s1).len
      let v4 ← firm.mirror.replies v.deref b
      let v5 ← firm.probe.nothing P.steps.len
      let shown ← firm.mirror.shown { P with nodes := back s1, publics := v }
      ok (⟨{ P with nodes := back s1, publics := v }, ⟨v2, v3, v4, v5, .new _⟩, shown, b, 0#u32, .new _⟩ : Mirror)) ⦃ M =>
      M.provers.val = 0 ∧ M.words.val = [] ∧ IsMirror M ⟨P, b, ⟨noVecs, noVecs, fun p => fresh b (shown (bent P b) p), noVecs, []⟩⟩ ⦄ := by
    step with doubled_spec P.publics n (by split at hn <;> omega) (by split at hn <;> omega) as ⟨v, hv⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step with bend_all_spec (b := b) P.nodes.slice P.publics.len ands as ⟨s, hs⟩
    have e1 : (⟨s⟩ : alloc.vec.Vec Node) = (bent P b).nodes := alloc.vec.Vec.ext _ _ (by rw [bent_nodes]; exact hs)
    have e2 : v = (bent P b).publics := alloc.vec.Vec.ext _ _ (by rw [bent_publics h, hv, hn]; cases b <;> simp)
    have e3 : { P with nodes := (bent P b).nodes, publics := (bent P b).publics } = bent P b := by cases b <;> rfl
    rw [e1, e2, e3]
    step with nothing_spec as ⟨v2, h2⟩
    step with nothing_spec as ⟨v3, h3⟩
    step with replies_spec (b := b) W (deg P) (bent P b).publics.deref (by simpa using pubs) as ⟨v4, h4, h4'⟩
    step with nothing_spec as ⟨v5, h5⟩
    step with shown_spec (b := b) h.framed as ⟨v6, h6⟩
    refine ⟨rfl, rfl, ⟨rfl, rfl⟩, h6, empty_of h2 (by simp), empty_of h3 (by simp), ⟨by simpa [Glass.bent] using h4, fun p hp => ?_⟩,
      empty_of (by simpa [Glass.bent] using h5) (by simp), .nil, by simp [noVecs]⟩
    simpa [Glass.bent, shown] using h4' p hp
  unfold firm.mirror.Mirror.new
  cases b
  · exact main _ (by simp)
  · exact main _ (by simp)
/-- A mirror reads no public vector past the last. -/
theorem publics_congr {M : Mirror} {x u} (h : IsMirror M ⟨P, b, x⟩) (e : ∀ p < (bent P b).publics.val.length, x.publics p = u p) :
    IsMirror M ⟨P, b, { x with publics := u }⟩ :=
  ⟨h.plan, h.kept, { h.store with publics := ⟨h.store.publics.1, fun p hp => by
    have := h.store.publics.2 p hp
    rwa [show Mem.publics _ p = u p from e p (h.store.publics.1 ▸ hp)] at this⟩ }⟩
theorem holder_spec (W : Words64) (h : Mirrored P) :
    firm.mirror.Mirror.holder P ⦃ M => IsMirror M (.holder P) ∧ M.provers.val = 0 ∧ M.words.val = [] ⦄ := by
  refine spec_mono (new_spec W h) fun M ⟨h1, h2, h3⟩ => ⟨publics_congr h3 fun p hp => ?_, h1, h2⟩
  by_cases c : p < P.publics.val.length
  · simp [fresh, (bent_shownLow h c).2, c]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + P.publics.val.length := ⟨p - P.publics.val.length, by omega⟩
    have : q < P.publics.val.length := by rw [bent_publics h] at hp; simpa using hp
    simp [fresh, (bent_shownHigh h this).2]
theorem not_six {m n ring c d v} (h : IsVec m n ring c d v) (hs : Served ring) (l) : d ≠ .Six l := by
  rintro rfl
  cases v <;> first | exact h | exact hs.2 h.1
theorem shadow_spec (W : Words64) (h : Mirrored P) (s : Slice store.Data) {u} (hu : Shows P s.val u) :
    firm.mirror.Mirror.impl.shadow P s ⦃ M => IsMirror M (.onReplies P u) ∧ M.provers.val = 0 ∧ M.words.val = [] ⦄ := by
  have copies (x : Slice store.Data) (n : Usize) (hx : x.val.length = s.val.length) (hn : n.val = s.val.length) :
      firm.mirror.copy_all x s n ⦃ r => r.val = s.val ⦄ := by
    unfold firm.mirror.copy_all firm.mirror.copy_all_loop
    refine spec_mono (set_loop (·.val) _ (fun j v => v = s.val[j]!) (fun _ => True) _ _ x (by simp) (by omega) trivial ?_ ?_) ?_
    · intro i it it' y _ hi e hl _ _
      simp only [firm.mirror.copy_all_loop.body, e, bind_tc_ok]
      step as ⟨d, hd⟩
      have := hu.1
      have p := hd ▸ hu.2 i.val (by omega)
      have : ∀ l, d ≠ .Six l := by
        obtain p | ⟨-, _, rfl, -⟩ := p
        · exact not_six p (h.served.2.1 _ (shown_eq (P := P) (p := i.val) (by omega) ▸ List.getElem_mem _))
        · simp
      rw [copy_same this, bind_tc_ok]
      step as ⟨d2, back, _, hb⟩
      have : (back d2).length = y.length := by simp [hb]
      step as ⟨z, hz⟩
      exact ⟨_, d, rfl, by simp [hz, hb], by rw [hd, getElem!_pos]⟩
    · intro it it' x e
      simp [firm.mirror.copy_all_loop.body, e]
    · rintro r ⟨h1, -, h2, -⟩
      rw [← List.map_id r.val, map_of_get (f := id) (h1.trans hx) fun j hj => h2 j (by simp) (by omega),
        ← map_of_get (f := id) (g := fun j => s.val[j]!) rfl fun _ _ => rfl, List.map_id]
  unfold firm.mirror.Mirror.impl.shadow
  step with new_spec (b := true) W h as ⟨M, h1, h2, h3⟩
  have l : M.store.publics.val.length = s.val.length := h3.store.publics.1.trans hu.1.symm
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  rw [if_neg (by scalar_tac)]
  step with copies M.store.publics.slice M.store.publics.len l (by simpa using l) as ⟨r, hr⟩
  exact ⟨⟨h3.plan, h3.kept, { h3.store with publics := by rw [vec_mk_val, hr]; exact hu }⟩, h1, h2⟩

end Mirror

theorem mirrors_holds : Mirrors := by
  refine fun W P h => ⟨Mirror.holder_spec W h, fun r u e hu => ?_, fun c u e hu => ?_, fun M U => ?_⟩
  · simp only [firm.mirror.Mirror.of_run, Clone.plan, bind_tc_ok, e]
    exact Mirror.shadow_spec W h _ (by simpa using hu)
  · simp only [firm.mirror.Mirror.of_relay, relay.Relay.impl.plan, relay.Relay.impl.publics, Clone.plan, bind_tc_ok, e]
    exact Mirror.shadow_spec W h _ (by simpa using hu)
  · simp [firm.mirror.Mirror.serve, lift, alloc.vec.Vec.clear]

end Refine.SeedEngineFirm.Proof
