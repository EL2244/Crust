import Refine.Yedoma.Proof.Coordinator.Others
import Refine.Yedoma.Proof.Coordinator.Order
import Refine.Yedoma.Proof.Coordinator.Runs
import Refine.Yedoma.Proof.Coordinator.Keeps
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Sets
import Refine.Mldsa.Main
import Refine.SeedEngine.Proof.Name
/-! # The calls outside runs follow their steps -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)
variable [Engine] {x y : coordinator.Coordinator} {c : Yedoma.Coordinator}

theorem prof_eq (h : IsCoordinator x c) : prof x = c.p := by
  have := h.key.1.2; simp only [prof, Coordinator.p, ← this, Group.of]
theorem holds_of (h : IsCoordinator x c) {B : Books} (hy : Holds y x B) : IsCoordinator y { c with books := B } := by
  obtain ⟨hb, hr⟩ := hy
  simp only [rest, Prod.mk.injEq] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  exact ⟨by rw [h1, h2]; exact h.key, by rw [h3, h4, h5]; exact h.fixed, hb, by rw [h6]; exact h.work, by rw [h7]; exact h.live⟩
theorem no_work (h : IsCoordinator x c) : IsCoordinator { x with work := none } { c with work := none } :=
  ⟨h.key, h.fixed, h.books, .none, h.live⟩
theorem no_live (h : IsCoordinator x c) : IsCoordinator { x with live := none } { c with live := none } :=
  ⟨h.key, h.fixed, h.books, h.work, rfl⟩
theorem work_some (h : IsCoordinator x c) : x.work.isSome = c.work.isSome := by have := h.work; generalize x.work = a, c.work = b at this; cases this <;> rfl
theorem live_some (h : IsCoordinator x c) : x.live.isSome = c.live.isSome := by rw [← h.live]; simp

theorem fail_follows (hw : Words64) (h : IsCoordinator x c) (he : ∀ e ∈ c.books.ended, e.2.Sized c.p) (hl : Loose c.books) :
    x.fail ⦃ y => IsCoordinator y c.fail ⦄ := by
  refine spec_mono (fail_spec hw x (by rw [h.books, prof_eq h]; exact he) (by rw [h.books]; exact hl)) fun y hy => ?_
  have := holds_of (no_work h) hy
  rwa [h.books] at this
theorem discard_follows (h : IsCoordinator x c) : x.discard ⦃ y => IsCoordinator y c.discard ⦄ := by
  refine spec_mono (discard_spec x) fun y hy => ?_
  have := holds_of (no_live (no_work h)) hy
  rwa [h.books] at this
theorem ask_follows (hw : Words64) (h : IsCoordinator x c) : Follows x.ask (some c.ask) (owned ·.val = ·) IsCoordinator := by
  rintro b t ⟨⟩
  refine spec_mono (ask_spec hw x) fun ⟨r, y⟩ ⟨h1, h2⟩ => ?_
  have := holds_of h h2
  rw [h.books] at this h1
  exact ⟨h1, this⟩
theorem close_follows (hw : Words64) (h : IsCoordinator x c) (fault : Bool) (hl : Loose c.books)
    (ht : ∀ l ∈ c.live, l.request.attempts.length ≤ 16 ∧ l.request.gates.length ≤ 2 ∧ l.kept.length ≤ 16) :
    x.close fault ⦃ y => IsCoordinator y (c.close fault) ⦄ := by
  have e := h.live
  cases hx : x.live with
  | none =>
    rw [hx] at e
    unfold coordinator.Coordinator.close
    simp only [hx, core.option.Option.take, Coordinator.close, ← e, Option.map_none, Option.elim_none]
    exact spec_of_eq rfl ⟨h.key, h.fixed, h.books, h.work, by simp [← e]⟩
  | some l =>
    rw [hx] at e
    obtain ⟨h1, h2, h3⟩ := ht (.of l) (by simp [← e])
    refine spec_mono (close_spec hw x l fault hx (by rw [h.books]; exact hl) (by simpa [Live.of, Request.of] using h1)
      (by simpa [Live.of, Request.of] using h2) (by simpa [Live.of] using h3)) fun y hy => ?_
    have := holds_of (no_live h) hy
    rw [h.books] at this
    simpa [Coordinator.close, ← e, Live.of] using this

theorem choose_follows (hw : Words64) (h : IsCoordinator x c) (hs : c.books.Small) (a b : U32) :
    Follows (x.choose a b) (some (c.choose a b)) (Matches Eq) IsCoordinator := by
  rintro r t e
  have hb := h.books
  have l1 : x.parts.val.length = c.books.parts.length := by simp [← hb, Books.of]
  have l2 : x.gates.val.length = c.books.gates.length := by simp [← hb, Books.of]
  have l3 : x.ready.val.length = c.books.ready.length := by simp [← hb, Books.of]
  have s1 := hs.1 c.books.parts.length (by simp)
  have s2 := hs.1 c.books.gates.length (by simp)
  have s3 := hs.1 c.books.ready.length (by simp)
  have big := max64 hw
  unfold coordinator.Coordinator.choose
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  step with fit_spec hw as ⟨f, hf⟩
  have e1 : x.preparers = c.books.preparers := by simp [← hb, Books.of]
  have e2 : x.online = c.books.online := by simp [← hb, Books.of]
  have e3 : x.group.profile.fixed = c.p.fixed := by rw [← prof_eq h]; rfl
  have e4 := live_some h
  have e5 := work_some h
  rw [show Profile.of x.group.profile = c.p from prof_eq h, e1] at hf
  have e6 : (n > 0#usize) ↔ 0 < c.books.parts.length + c.books.gates.length + c.books.ready.length := by scalar_tac
  simp only [Coordinator.choose, Option.some.injEq] at e
  refine ite_spec (fun hh => ?_) (fun hh => ?_) <;> simp only [e4, e5, e3, e2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e6, hf, bne_iff_ne] at hh
  · rw [if_neg (by rintro ⟨h1, h2, h3, h4⟩; simp_all)] at e
    obtain ⟨rfl, rfl⟩ := e
    exact spec_of_eq rfl ⟨rfl, h⟩
  · simp only [not_or, not_not, Option.not_isSome_iff_eq_none] at hh
    rw [if_pos ⟨hh.1.1.1, hh.1.2, hh.2, fun k => hh.1.1.2 ⟨⟨k.1, k.2.1⟩, k.2.2⟩⟩] at e
    obtain ⟨rfl, rfl⟩ := e
    exact spec_of_eq rfl ⟨rfl, h.key, h.fixed, by simp [← hb, Books.of], h.work, h.live⟩

omit [Engine] in
theorem clone_group (g : key.Group) : key.Group.Insts.CoreCloneClone.clone g ⦃ r => r = g ⦄ := by
  unfold key.Group.Insts.CoreCloneClone.clone
  have := Mldsa.refines.2.2.2.2.2.2.2.2.2.1.1 g.a
  have e : ∀ a : Array U32 256#usize, (core.clone.CloneArray 256#usize core.clone.CloneU32).clone a = ok a := arr_clone fun _ => rfl
  simp only [profile.Profile.Insts.CoreCloneClone.clone, bind_tc_ok, array_clone, arr_clone e]
  step with vec_clone (I := core.clone.CloneU8) (fun _ => rfl) g.pk as ⟨v, hv⟩
  step with this as ⟨m, hm⟩
  rw [hv, hm]

theorem new_follows (hw : Words64) {g G} (t setup U online approvers) (hg : IsGroup g G) :
    coordinator.Coordinator.new g t setup U online approvers ⦃ r => Matches IsCoordinator r (Coordinator.new G t setup U online approvers) ⦄ := by
  unfold coordinator.Coordinator.new
  step as ⟨k, hk, hk'⟩
  obtain ⟨p1, p2, p3⟩ := pk_facts hg
  have e := hg.2
  have hm := hg.1.matrix.1
  have hpk := hg.1.key
  rw [e] at hm hpk
  have hl : g.pk.val.length = 1952 := by rw [← p1, ← hpk.1]; simp [bytes]
  obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (hk.2 ⟨by rw [deref_val, hl]; decide, hm.1, hm.2.1⟩)
  obtain ⟨k1, -, k2⟩ := hk' key rfl
  have k3 := k2 G.A hm
  have ep : Profile.of g.profile = G.profile := by rw [← e]; rfl
  step with count_ones_spec U as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hj' : j.val = card U := by have := card_le U; simp_scalar
  have em : g.profile.m.val = G.profile.m := by rw [← ep]; rfl
  have hsets : (if j = g.profile.m then coordinator.fit g.profile U online approvers else ok false) ⦃ b =>
      (b = true ↔ card U = G.profile.m ∧ Books.Admits G.profile U online approvers) ⦄ := by
    split
    · exact spec_mono (fit_spec hw _ _ _ _) fun b hb => by rw [hb, ep]; have : card U = G.profile.m := by scalar_tac
                                                           simp [this]
    · exact spec_of_eq rfl (by have : card U ≠ G.profile.m := by scalar_tac
                               simp [this])
  step with hsets as ⟨s, hs⟩
  step with ((onProfiles hw).2.2 g.profile).1 as ⟨v, hv⟩
  rw [ep] at hv
  unfold Coordinator.new
  split
  · step with ((onProfiles hw).2.2 g.profile).2.2.1 t as ⟨f, hf⟩
    rw [ep] at hf
    have hn : g.profile.n.val = G.profile.n := by rw [← ep]; rfl
    have := (hv.1 ‹_›).sizes
    split
    · split
      · step as ⟨z, hz⟩
        have hz' : z = 0#u32 ↔ U.val < 2 ^ G.profile.n := by
          rw [← hn, ← Nat.div_eq_zero_iff_lt (by positivity), ← Nat.shiftRight_eq_div_pow, ← hz]; scalar_tac
        split
        · exact spec_of_eq rfl (by rw [if_neg (by simp_all)]; rfl)
        · step with clone_group as ⟨g', hg'⟩
          subst hg'
          simp only [coordinator.Counts.Insts.CoreDefaultDefault.default, bind_tc_ok]
          refine spec_of_eq rfl ?_
          rw [if_pos (by simp_all)]
          exact ⟨⟨hg, k1, by rw [← hpk.1, ← hpk.2]; exact deref_val _ ▸ k3⟩, ⟨rfl, rfl, rfl⟩, by simp [Books.of, Books.empty, Used.of]; rfl, .none, rfl⟩
      · exact spec_of_eq rfl (by rw [if_neg (by simp_all)]; rfl)
    · exact spec_of_eq rfl (by rw [if_neg (by simp_all)]; rfl)
  · exact spec_of_eq rfl (by rw [if_neg (by simp_all)]; rfl)

omit [Engine] in
theorem bytes_short {o : Order} (h : o.Formed) : o.bytes.length < 2 ^ 16 := by
  have l1 : o.named.length = 2 * o.attempts.length := by simp [Order.named, List.length_flatMap, mul_comm]
  have l2 : o.batches.length ≤ o.named.length := by
    refine le_trans (b := o.carried.length) ?_ (List.length_filterMap_le _ _)
    suffices ∀ (l : List (Name × profile.Kind)) (a : List Tag),
        (l.foldl (fun l x => if x.1.batch ∈ l then l else l ++ [x.1.batch]) a).length ≤ a.length + l.length by simpa [Order.batches] using this o.carried []
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro a; refine (ih _).trans ?_; dsimp only; split <;> (simp; try omega)
  have l3 (x : Named) : (o.entry x).length = 3 := by cases x <;> simp [Order.entry]
  have := h.counts
  simp [Order.bytes, List.length_flatMap, l3, bytes]
  omega
omit [Engine] in
theorem order_salts {p : Profile} {B : Books} {busy n salts o} (h : (B.order p busy n salts).1 = .ok o) : salts.length = p.m := by
  unfold Books.order at h
  simp only at h
  by_contra hn
  split_ifs at h with h1 h2 <;> exact h2 (.inr hn)

theorem request_follows (watchFollows : WatchFollows) (hw : Words64) (h : IsCoordinator x c) (ht : c.Tidy) (n : Usize) (m : Coordinator.Messages) :
    Follows (x.request n m) (Coordinator.request n.val (owned m.val) c) (Matches (bytes ·.val = ·)) IsCoordinator := by
  rintro r t e
  obtain ⟨hp, hs, hsm⟩ := ht.books
  unfold coordinator.Coordinator.request
  step with order_spec hw x n m (by rw [prof_eq h]; exact hp) (by rw [prof_eq h, h.books]; exact hs) (by rw [h.books]; exact loose_of_small hsm) as ⟨o, y, ho, hy⟩
  rw [prof_eq h, h.books, work_some h] at ho hy
  simp only [Coordinator.request, get_bind, set_bind] at e
  have hy := holds_of h hy
  have hsm' := order_small (p := c.p) (busy := c.work.isSome) (n := n.val) (salts := owned m.val) hsm
  have hs' := order_sound (busy := c.work.isSome) (n := n.val) (salts := owned m.val) hp hs
  have hf := plansFit c.p c.books c.work.isSome n.val (owned m.val)
  have hm := @order_salts c.p c.books c.work.isSome n.val (owned m.val)
  generalize Books.order c.p c.books c.work.isSome n.val (owned m.val) = z at *
  obtain ⟨z, B⟩ := z
  rcases matches_cases ho with ⟨⟨a, q⟩, b, rfl, rfl, rfl, hq⟩ | ⟨a, rfl, rfl⟩
  · simp only [branch_ok, bind_tc_ok]
    simp only [need_bind, reply_bind] at e
    obtain ⟨hfo, w, hw', e⟩ := e
    have hz := (hf _ _ hp hs rfl).2.1
    step with carried_spec hw y a (by rw [prof_eq hy]; exact hz) as ⟨v, hv, hv'⟩
    have big := max64 hw
    have l1 := bytes_short hfo
    have l2 := hm rfl
    have l3 := hp.sizes
    have kid : x.group.kid = c.group.kid := by rw [← h.key.1.2]; rfl
    simp only [kid, h.fixed.2.1] at hq
    have q1 : q.body.val.length = (Order.of a).bytes.length := by rw [hq, Books.call, vec_val (by simp [unbytes]; omega)]; simp [unbytes]
    have q2 : q.salts.val.length = c.p.m := by rw [hq, Books.call, vec_val (by simp; omega)]; simpa using l2
    have := (watchFollows hw).1 y.group y.terms q a v.deref hfo (by simp [lanes]; scalar_tac) (by omega) (by omega) w (by
      rw [hy.key.1.2, hy.fixed.1, deref_val, hv, hy.books, hq]; exact hw')
    step with this as ⟨r1, hr⟩
    rcases matches_cases hr with ⟨a1, b1, rfl, rfl, hr⟩ | ⟨a1, rfl, rfl⟩
    · simp only [modify_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      step as ⟨v1, hv1⟩
      exact ⟨by rw [← hq]; exact hv1, hy.key, hy.fixed, hy.books, .some ⟨.some hr, rfl⟩, hy.live⟩
    · simp only [modify_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      step with fail_follows hw hy hs'.ended (loose_of_small hsm') as ⟨y', hy'⟩
      exact ⟨rfl, hy'⟩
  · simp only [branch_err, bind_tc_ok, residual_err]
    obtain ⟨rfl, rfl⟩ := e
    exact spec_of_eq rfl ⟨rfl, hy⟩

theorem any_within_spec (l : Slice items.Name) (g : Tag) :
    coordinator.any_within l (some g) ⦃ b => (b = true ↔ ∃ y ∈ l.val, y.batch = g) ⦄ := by
  have within (n : items.Name) : coordinator.within n (some g) ⦃ b => (b = true ↔ n.batch = g) ⦄ := by
    rw [within_eq]; simp [eq_comm]
  unfold coordinator.any_within coordinator.any_within_loop
  refine index_loop _ (fun k b => (b = true ↔ ∃ y ∈ l.val.take k, y.batch = g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' b hi e hb
    simp only [coordinator.any_within_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step with within as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    simp only [Bool.or_eq_true, hb, hc, hy, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · rintro it it' b e hb
    simp only [coordinator.any_within_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa using hb⟩

theorem knows_spec (h : IsCoordinator x c) (g : Tag) : x.knows (some g) ⦃ b => (b = true ↔ c.Knows g) ⦄ := by
  have within (n : items.Name) : coordinator.within n (some g) ⦃ b => (b = true ↔ n.batch = g) ⦄ := by
    rw [within_eq]; simp [eq_comm]
  have live : x.runs_on (some g) ⦃ b => (b = true ↔ ∃ l ∈ c.live, ∃ y ∈ l.request.attempts ++ l.request.gates, y.batch = g) ⦄ := by
    unfold coordinator.Coordinator.runs_on
    rw [← h.live]
    cases x.live with
    | none => simp
    | some l =>
      dsimp only
      step with any_within_spec as ⟨a, ha⟩
      step with any_within_spec as ⟨b, hb⟩
      simp [ha, hb, Live.of, Request.of, Name.of, or_and_right, exists_or]
  unfold coordinator.Coordinator.knows
  step with any_within_spec as ⟨b0, hb0⟩
  step with live as ⟨b1, hb1⟩
  have h0 (o : Bool) : coordinator.Coordinator.knows_loop0 ⟨0#usize, x.parts.len⟩ x.parts (some g) o ⦃ b =>
      (b = true ↔ o = true ∨ ∃ y ∈ x.parts.val, y.name.batch = g) ⦄ := by
    unfold coordinator.Coordinator.knows_loop0
    refine index_loop _ (fun k b => (b = true ↔ o = true ∨ ∃ y ∈ x.parts.val.take k, y.name.batch = g)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' b hi e hb
      simp only [coordinator.Coordinator.knows_loop0.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      step with within as ⟨c, hc⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]
      simp only [Bool.or_eq_true, hb, hc, hy, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc]
    · rintro it it' b e hb
      simp only [coordinator.Coordinator.knows_loop0.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by simpa using hb⟩
  step with h0 as ⟨a, ha⟩
  unfold coordinator.Coordinator.knows_loop1
  refine index_loop _ (fun k b => (b = true ↔ a = true ∨ ∃ y ∈ x.ready.val.take k, y.name.batch = g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' b hi e hb
    simp only [coordinator.Coordinator.knows_loop1.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step with within as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    simp only [Bool.or_eq_true, hb, hc, hy, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc]
  · rintro it it' b e hb
    simp only [coordinator.Coordinator.knows_loop1.body, e, bind_tc_ok]
    refine spec_of_eq rfl ⟨_, rfl, ?_⟩
    rw [Coordinator.Knows, ← hb1, ← h.books]
    simp only [hb, ha, Bool.or_eq_true, hb0, Books.Knows, Books.of, List.mem_append, List.mem_map, or_and_right, exists_or]
    simp [Known.of, Ready.of, Name.of]
    generalize (∃ y ∈ x.gates.val, _) = p, (∃ y ∈ x.parts.val, _) = q, (∃ y ∈ x.ready.val, _) = r
    tauto

theorem batch_follows (watchFollows : WatchFollows) (hw : Words64) (h : IsCoordinator x c) (ht : c.Tidy) (m : Coordinator.Messages) :
    Follows (x.batch m) (Coordinator.batch m c) (Matches fun a b => (owned a.1.val, a.2) = b) IsCoordinator := by
  rintro r t e
  obtain ⟨hp, hs, hsm⟩ := ht.books
  unfold coordinator.Coordinator.batch
  simp only [Coordinator.batch, get_bind] at e
  have hk := h.work
  have hz := ht.work
  generalize hx : x.work = xw at hk
  generalize hc : c.work = cw at hk e hz
  rcases hk with @⟨w, ⟨ow, o⟩, h1, h2⟩ | _
  · dsimp only at h1 h2 ⊢
    subst h2
    generalize hx' : w.watch = xw at h1
    rcases h1 with @⟨a, b, h1⟩ | _
    · simp only [reply_bind] at e
      obtain ⟨⟨r1, b1⟩, hr, e⟩ := e
      step with ((watchFollows hw).2 a b h1).2 m r1 b1 hr as ⟨s1, a1, hs1, ha⟩
      have hy : IsCoordinator { x with work := some { w with watch := some a1 } } { c with work := some (some b1, .of w.order) } :=
        ⟨h.key, h.fixed, h.books, .some ⟨.some ha, rfl⟩, h.live⟩
      rcases matches_cases hs1 with ⟨l, l', rfl, rfl, rfl⟩ | ⟨a2, rfl, rfl⟩
      · simp only [reply_bind] at e
        obtain ⟨s, hs2, e⟩ := e
        step with ((watchFollows hw).2 a1 b1 ha).1 s hs2 as ⟨o, ho⟩
        subst ho
        cases o with
        | none => obtain ⟨rfl, rfl⟩ := e; exact spec_of_eq rfl ⟨rfl, hy⟩
        | some s =>
          simp only [Option.map_some] at e
          unfold coordinator.Coordinator.end
          step with knows_spec hy as ⟨known, hk⟩
          replace hk : known = true ↔ c.Knows (Outcomes.of s).digest := hk
          refine ite_spec (fun k => ?_) fun k => ?_
          · rw [if_pos (hk.1 k)] at e
            obtain ⟨rfl, rfl⟩ := e
            step with fail_follows hw hy hs.ended (loose_of_small hsm) as ⟨y', hy'⟩
            exact ⟨rfl, hy'⟩
          rw [if_neg (mt hk.2 k)] at e
          simp only [need_bind, set_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨⟨k1, k2, k3⟩, rfl, rfl⟩ := e
          step with pass_spec hw _ { w with watch := some a1 } s (by rw [prof_eq hy]; exact hp) rfl (by rw [prof_eq hy]; exact hz _ rfl)
            (by rw [hy.books]; exact loose_of_small hsm) (by simpa [Outcomes.of, Order.of] using k1) (by simpa [Outcomes.of, Order.of] using k2)
            (by simpa [Outcomes.of, Order.of] using k3) as ⟨y, hy'⟩
          have := holds_of (no_work hy) hy'
          rw [prof_eq hy, hy.books] at this
          exact ⟨rfl, this⟩
      · obtain ⟨rfl, rfl⟩ := e
        step with fail_follows hw hy hs.ended (loose_of_small hsm) as ⟨y', hy'⟩
        exact ⟨rfl, hy'⟩
    · obtain ⟨rfl, rfl⟩ := e; exact spec_of_eq rfl ⟨rfl, h⟩
  · obtain ⟨rfl, rfl⟩ := e; exact spec_of_eq rfl ⟨rfl, h⟩

end Refine.Yedoma.Proof.Coordinator
