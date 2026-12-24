import Refine.Yedoma.Proof.Batch.Base
/-! # Carried parts, and the places of named parts -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
open Classical
set_option linter.unusedSectionVars false
variable [X : Engine]

omit X in
theorem clone_eq {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => hc x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
omit X in
theorem kind_eq (a b : profile.Kind) : profile.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, profile.Kind.read_discriminant]

omit X in
theorem forall₂_of_mapM {α β : Type} {f : α → Option β} {l : List α} {m : List β} (h : l.mapM f = some m) :
    List.Forall₂ (fun a b => f a = some b) l m := by
  induction l generalizing m with
  | nil => cases h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, e, m', e', rfl⟩ := h
    exact .cons e (ih e')

section
variable {α β : Type} (e : seed_engine.Abort) (a : α)
omit X
@[simp] theorem branch_err : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Outcome α) = ok (.Break (.Err e)) := rfl
@[simp] theorem branch_ok : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : Outcome α) = ok (.Continue a) := rfl
@[simp] theorem residual_err : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β
    (core.convert.FromSame seed_engine.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end

def heldOf (c : Part) : Held := ⟨c.y, c.summands, c.own⟩
/-- The copies are those of the parts l. -/
def Carries (c : batch.Carried) (l : List Part) : Prop :=
  c.known.val.map (fun a => (Origin.of a.1, New.of a.2)) = l.map (fun x => (x.origin, x.new)) ∧ c.kinds.val = l.map (·.kind) ∧
    c.held.val.map Held.of = l.map heldOf
theorem push_spec {c l} (h : Carries c l) (hl : l.length < 2 ^ 16) (x : items.Part) :
    batch.Carried.push c x ⦃ c' => Carries c' (l ++ [.of x]) ⦄ := by
  have := usize_big
  have h1 := congrArg List.length h.1; have h2 := congrArg List.length h.2.1; have h3 := congrArg List.length h.2.2
  simp only [List.length_map] at h1 h2 h3
  unfold batch.Carried.push
  rw [clone_eq _ (fun _ => rfl), clone_eq _ (fun _ => rfl), clone_eq _ (clone_eq _ fun _ => rfl)]
  simp only [bind_tc_ok]
  step as ⟨y, hy⟩; step as ⟨own, ho⟩; step as ⟨v2, e2⟩; step as ⟨v3, e3⟩; step as ⟨z, hz⟩; step as ⟨v5, e5⟩
  simp [Carries, e2, e3, e5, h.1, h.2.1, h.2.2, Held.of, heldOf, Deal.secret, hy, ho, hz, Part.of]

theorem start_loop_spec (parts : Slice (pool.Held items.Part)) (places : Slice Usize) {l} (hp : places.val.length < 2 ^ 16)
    (e : places.val.mapM (fun i => parts.val[i.val]?.map (Part.of ·.item)) = some l) (c) (h : Carries c []) :
    batch.Batch.start_loop ⟨0#usize, places.len⟩ parts places c ⦃ c' => Carries c' l ⦄ := by
  have hall := forall₂_of_mapM e
  have len := hall.length_eq
  refine index_loop _ (fun k c => Carries c (l.take k)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' s hi en hs
    have hi' : i.val < places.val.length := by simpa using hi
    have := List.forall₂_iff_get.1 hall |>.2 i.val hi' (len ▸ hi')
    obtain ⟨x, ex, el⟩ := Option.map_eq_some_iff.1 this
    obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.1 ex
    simp only [batch.Batch.start_loop.body, en, bind_tc_ok]
    step as ⟨k, hk⟩
    have hk' : k.val < parts.val.length := by rw [hk]; exact hx
    step as ⟨y, hy⟩
    apply spec_bind (push_spec hs (by simp; omega) _)
    intro c' hc
    refine spec_ok _ |>.2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (len ▸ hi')]
    simpa [hy, hk, ← show _ = l[i.val] from el] using hc
  · intro it it' s en hs
    simpa [batch.Batch.start_loop.body, en, len] using hs

theorem fits_spec (S : Shapes) (h : batch.Held) (k) (leaders : Usize) {x : Part} (e : Held.of h = heldOf x) (hk : x.kind = k) :
    batch.fits h k leaders ⦃ b => (b = true ↔ x.Serves k leaders.val) ⦄ := by
  simp only [Held.of, heldOf, Held.mk.injEq, Deal.secret] at e
  obtain ⟨e1, e2, e3⟩ := e
  unfold batch.fits
  apply spec_bind (S k); intro s ⟨hs, _⟩
  have hp : s.places.val = (shape k).places := by rw [← hs]; rfl
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have l1 : h.y.val.val.length = x.y.length := by rw [← e1]; simp
  have l2 : h.summands.val.val.length = x.summands.length := by rw [← e2]; simp
  have l3 : h.own.val.val.length = x.own.length := by rw [← e3]; simp
  have good : (if h.y.val.len = s.places then ok (decide (h.summands.val.len = leaders)) else ok false : Result Bool) ⦃ g =>
      (g = true ↔ x.y.length = (shape k).places ∧ x.summands.length = leaders.val) ⦄ := by
    split <;> simp [← l1, ← l2, ← hp] <;> scalar_tac
  apply spec_bind good; intro g hg
  have all : batch.fits_loop ⟨0#usize, h.summands.val.len⟩ h.summands s.places g ⦃ r =>
      (r = true ↔ g = true ∧ ∀ j, (0#usize).val ≤ j → j < h.summands.val.len.val → x.summands[j]!.length = (shape k).places) ⦄ := by
    refine all_loop _ _ _ _ _ (by simp) ?_ ?_
    · intro i it it' y _ hi en
      have hi' : i.val < h.summands.val.val.length := by simpa using hi
      simp only [batch.fits_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨v, hv⟩
      simp [← e2, hi', hv, ← hp]
      intro _; scalar_tac
    · intro it it' y en; simp [batch.fits_loop.body, en]
  apply spec_bind all; intro r hr
  have hall : (∀ j, (0#usize).val ≤ j → j < h.summands.val.len.val → x.summands[j]!.length = (shape k).places) ↔
      ∀ l ∈ x.summands, l.length = (shape k).places := by
    simp only [List.forall_mem_iff_forall_getElem, alloc.vec.Vec.len_val, alloc.vec.Vec.length, l2]
    exact ⟨fun H j hj => by simpa [hj] using H j (by simp) hj, fun H j _ hj => by simpa [hj] using H j hj⟩
  rw [hall, hg] at hr
  have own : (if leaders > 0#usize then ok s.places else ok 0#usize : Result Usize) ⦃ w =>
      w.val = if 0 < leaders.val then (shape k).places else 0 ⦄ := by
    split <;> rename_i hl <;> simp at hl <;> simp [hl, hp]
  apply spec_bind own; intro w hw
  have last : h.own.val.len = w ↔ x.own.length = if 0 < leaders.val then (shape k).places else 0 := by
    rw [← hw, ← l3]; constructor <;> intro <;> scalar_tac
  cases r
  · simp only [Bool.false_eq_true, if_false, spec_ok, false_iff, Part.Serves] at hr ⊢; tauto
  · simp only [if_true, spec_ok, decide_eq_true_eq, last, true_iff, Part.Serves] at hr ⊢; tauto

theorem serve_step (B : Below) {c l} (h : Carries c l) (named : alloc.vec.Vec (items.Name × profile.Kind)) (leaders i : Usize)
    (hi : i.val < named.val.length) (it it' y) (en : nextOf it = ok (some i, it')) :
    batch.Carried.serve_loop.body c.kinds c.held leaders named it y ⦃ r => ∃ y', r = cont (it', y') ∧
      (y' = true ↔ y = true ∧ ∃ x ∈ l[i.val]?, x.Serves named.val[i.val].2 leaders.val) ⦄ := by
  have h2 := congrArg List.length h.2.1; have h3 := congrArg List.length h.2.2
  simp only [List.length_map] at h2 h3
  unfold batch.Carried.serve_loop.body
  simp only [en, bind_tc_ok, uncurry_apply_pair]
  split
  · have hl' : i.val < l.length := by scalar_tac
    simp only [bind_assoc]
    step as ⟨k, hk⟩
    step as ⟨n, hk1⟩
    obtain ⟨n1, k1⟩ := n
    simp only [uncurry_apply_pair, bind_assoc]
    have ek1 : k1 = named.val[i.val].2 := by rw [← hk1]
    have ekk : k = l[i.val].kind := by simp [hk, h.2.1]
    rw [kind_eq]
    by_cases same : k = k1
    · simp only [same, decide_true, bind_tc_ok, if_true, bind_assoc]
      step as ⟨z, hz⟩
      step as ⟨n, hk2⟩
      obtain ⟨n2, k2⟩ := n
      simp only [uncurry_apply_pair, bind_assoc]
      have ek2 : k2 = named.val[i.val].2 := by rw [← hk2]
      have ez : Held.of z = heldOf l[i.val] := by
        have := congrArg (·[i.val]?) h.2.2
        simpa [hz, hl', h3 ▸ hl'] using this
      apply spec_bind (fits_spec B.shapes z k2 leaders ez (by rw [← ekk, same, ek1, ek2]))
      intro b hb
      simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simp [hb, hl', ek2]⟩
    · simp [same, hl', Part.Serves, ← ekk, ← ek1]
  · have hl' : l.length ≤ i.val := by scalar_tac
    simp [hl']

theorem serve_spec (B : Below) {c l} (h : Carries c l) (o : items.Order) (hs : (Order.of o).Small) (leaders : Usize) :
    batch.Carried.serve c o leaders ⦃ r => r = (if ¬ ((Order.of o).carried.length ≤ l.length ∧
      ∀ x ∈ l.zip (Order.of o).carried, x.1.Serves x.2.2 leaders.val) then .Err .Used
      else if (Order.of o).carried.length ≠ l.length then .Err .Order else .Ok () : Outcome Unit) ⦄ := by
  have h3 := congrArg List.length h.2.2
  simp only [List.length_map] at h3
  unfold batch.Carried.serve batch.Carried.serve_loop
  apply spec_bind ((B.orders B.words).2.2 o hs).2.1; intro named hn
  have ln := congrArg List.length hn
  simp only [List.length_map] at ln
  apply spec_bind (all_loop _ (fun j => ∃ x ∈ l[j]?, x.Serves (named.val[j]?.elim .Low (·.2)) leaders.val) 0#usize named.len _ (by simp)
    (fun i it it' y _ hi en => by simpa [show i.val < named.val.length by simpa using hi] using serve_step B h named leaders i (by simpa using hi) it it' y en)
    fun it it' y en => by simp [batch.Carried.serve_loop.body, en])
  intro r hr
  have key : r = true ↔ (Order.of o).carried.length ≤ l.length ∧ ∀ x ∈ l.zip (Order.of o).carried, x.1.Serves x.2.2 leaders.val := by
    rw [hr, ← ln, ← hn, ← h3]
    simp only [decide_eq_true_eq, List.forall_mem_iff_forall_getElem, List.length_zip, List.length_map, List.getElem_zip, List.getElem_map]
    refine ⟨fun a => ⟨by have := a.1; scalar_tac, fun j hj => ?_⟩, fun a => ⟨by have := a.1; scalar_tac, fun j _ hj => ?_⟩⟩
    · have := a.2 j (by simp) (by simp; omega)
      simpa [show j < l.length by omega, show j < named.val.length by omega] using this
    · have hj : j < named.val.length := by simpa using hj
      have := a.1
      have := a.2 j (by omega)
      simpa [show j < l.length by omega, hj] using this
  cases r
  · simp only [Bool.false_eq_true, false_iff] at key; rw [if_pos key]; simp
  · simp only [true_iff] at key
    rw [if_neg (not_not.2 key)]
    simp only [if_true, ← ln, ← h3]
    split <;> rename_i hne <;> simp at hne <;> simp [hne]

omit X in
theorem seconds (l : List (items.Origin × items.New)) (k) (h : k < l.length) :
    (l.take k).map (·.2) ++ [l[k].2] = (l.take (k + 1)).map (·.2) := by
  rw [List.take_succ_eq_append_getElem h, List.map_append]; rfl
theorem news_spec (c : batch.Carried) : batch.Carried.news c ⦃ v => v.val = c.known.val.map (·.2) ⦄ := by
  unfold batch.Carried.news batch.Carried.news_loop
  refine index_loop _ (fun k v => v.val = (c.known.val.take k).map (·.2)) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s hi en hs
    have hi' : i.val < c.known.val.length := by simpa using hi
    have := c.known.property
    simp only [batch.Carried.news_loop.body, en, bind_tc_ok]
    step as ⟨a, n, hn⟩
    step as ⟨v, hv⟩
    · simp [hs]; omega
    simp [hv, hs, ← seconds _ _ hi', ← hn]
  · intro it it' s en hs
    simpa [batch.Carried.news_loop.body, en] using hs
theorem watch_loop_spec (l : Slice (items.Origin × items.New)) (v : alloc.vec.Vec items.New) (h : v.val = []) :
    batch.Watch.begin_loop ⟨0#usize, l.len⟩ l v ⦃ v => v.val = l.val.map (·.2) ⦄ := by
  refine index_loop _ (fun k v => v.val = (l.val.take k).map (·.2)) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro i it it' s hi en hs
    have hi' : i.val < l.val.length := by simpa using hi
    have := l.property
    simp only [batch.Watch.begin_loop.body, en, bind_tc_ok]
    step as ⟨a, n, hn⟩
    step as ⟨v, hv⟩
    · simp [hs]; omega
    simp [hv, hs, ← seconds _ _ hi', ← hn]
  · intro it it' s en hs
    simpa [batch.Watch.begin_loop.body, en] using hs

theorem empty_spec (n : Usize) : batch.empty n ⦃ v => v.val.map Held.of = .replicate n.val ⟨[], [], []⟩ ⦄ := by
  unfold batch.empty batch.empty_loop
  refine index_loop _ (fun k v => v.val.map Held.of = .replicate k ⟨[], [], []⟩) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s hi en hs
    have len := congrArg List.length hs
    simp only [List.length_map, List.length_replicate] at len
    simp only [batch.empty_loop.body, en, bind_tc_ok, batch.Held.Insts.CoreDefaultDefault.default,
      zeroize.Zeroizing.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step as ⟨v, hv⟩
    simp [hv, hs, List.replicate_succ', Held.of, Deal.secret, nats]
  · intro it it' s en hs
    simpa [batch.empty_loop.body, en] using hs

def pairOf (a : Array items.Named 2#usize) : Named × Named := (.of a.val[0]!, .of a.val[1]!)
def kinds (a : Named × Named) : List (Named × profile.Kind) := [(a.1, .Kept), (a.2, .Fresh)]
def file (x : List (ℕ × ℕ) × ℕ) (y : Named × profile.Kind) : List (ℕ × ℕ) × ℕ := match y.1 with
  | .new i => (x.1 ++ [(side y.2, i)], x.2)
  | .carried _ => (x.1 ++ [(2, x.2)], x.2 + 1)
theorem both_spec (v : alloc.vec.Vec (Array items.Named 2#usize)) (u a : Usize) (b) (ha : a.val < v.val.length) (hu : u.val < 2 ^ 30) (l) :
    batch.named_loop0_loop0 ⟨0#usize, 2#usize⟩ v u a b ⦃ u' b' => u'.val ≤ u.val + 2 ∧
      (l ++ Deal.pairs b'.val, u'.val) = (kinds (pairOf v.val[a.val])).foldl file (l, u.val) ⦄ := by
  have := usize_big
  refine index_loop _ (fun k x => x.1.val ≤ u.val + k ∧
    (l ++ (Deal.pairs x.2.val).take k, x.1.val) = ((kinds (pairOf v.val[a.val])).take k).foldl file (l, u.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨u', b'⟩ hi en ⟨h1, h2⟩
    dsimp only at h1 h2
    have hi' : i.val < 2 := by simpa using hi
    have hb : b'.val.length = 2 := b'.property
    have hv : v.val[a.val].val.length = 2 := v.val[a.val].property
    unfold batch.named_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ey : (kinds (pairOf v.val[a.val]))[i.val]'(by simp [kinds]; omega) = (.of y, if i.val = 0 then .Kept else .Fresh) := by
      obtain h | h : i.val = 0 ∨ i.val = 1 := by omega
      all_goals simp [kinds, pairOf, hy, hx, h, hv]
    rw [List.take_succ_eq_append_getElem (by simp [kinds]; omega), List.foldl_append, ← h2, ey]
    have side : side (if i.val = 0 then .Kept else .Fresh) = i.val := by split <;> simp [side] <;> omega
    have tk (z : Usize × Usize) : (Deal.pairs (b'.val.set i.val z)).take (i.val + 1) = (Deal.pairs b'.val).take i.val ++ [(z.1.val, z.2.val)] := by
      rw [List.take_succ_eq_append_getElem (by simp [Deal.pairs]; omega)]; simp [Deal.pairs, List.take_set_of_le]
    cases y with
    | New k => step as ⟨b2, h⟩; simp [h, tk, file, Named.of, side]; omega
    | Carried k => step as ⟨b2, h⟩; step as ⟨u2, hu2⟩; simp [h, tk, file, Named.of, hu2]; omega
  · rintro it it' ⟨u', b'⟩ en ⟨h1, h2⟩
    have hb : (Deal.pairs b'.val).length = 2 := by simp [Deal.pairs]
    simp only [batch.named_loop0_loop0.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1, ?_⟩
    rwa [List.take_of_length_le (by simp [hb]), List.take_of_length_le (by simp [kinds])] at h2
theorem named_spec (o : items.Order) (hs : (Order.of o).Small) :
    batch.named o ⦃ v => v.val.flatMap (Deal.pairs ·.val) = (Order.of o).places ⦄ := by
  have := usize_big
  have hl : o.attempts.val.length < lanes := by simpa [Order.of] using hs.2.2
  simp only [lanes] at hl
  unfold batch.named batch.named_loop0
  refine index_loop _ (fun k x => x.1.val.length = k ∧ x.2.val ≤ 2 * k ∧
    (x.1.val.flatMap (Deal.pairs ·.val), x.2.val) = (((o.attempts.val.take k).map pairOf).flatMap kinds).foldl file ([], 0)) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' ⟨v, u⟩ hi en ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi' : i.val < o.attempts.val.length := by simpa using hi
    simp only [batch.named_loop0.body, en, bind_tc_ok]
    apply spec_bind (both_spec o.attempts u i _ hi' (by omega) (v.val.flatMap (Deal.pairs ·.val)))
    rintro ⟨u', b⟩ ⟨hu, hb⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, h1], by simp only; omega, ?_⟩
    rw [List.take_succ_eq_append_getElem hi', List.map_append, List.flatMap_append, List.foldl_append, ← h3]
    simpa [hv] using hb
  · rintro it it' ⟨v, u⟩ en ⟨h1, h2, h3⟩
    simp only [batch.named_loop0.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have := congrArg Prod.fst h3
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length] at this
    exact this

end Refine.Yedoma.Proof.Batch
