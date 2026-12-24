import Refine.MoulinHelped.Core.Proof.Shamir.SpecMixAll
import Refine.MoulinHelped.Core.Proof.Shamir.SpecSymbols
import Refine.MoulinHelped.Proof.Wire.Group
import Rust.MoulinMajority.Funs.Wire
open Common Refine.Moulin MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # The fields of wire.rs -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinHelped.Task G} {g : group.Group} {l : Link G} {c : wire.Field} {f : MoulinHelped.Field G} {j : Party G}

theorem route_eq (a b : wire.Route) : wire.Route.Insts.CoreCmpPartialEqRoute.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [wire.Route.Insts.CoreCmpPartialEqRoute.eq, read_discriminant, Discriminant.read_discriminant, wire.Route.read_discriminant]
theorem vector_clone (v : pack.Vector) : pack.Vector.Insts.CoreCloneClone.clone v = ok v := rfl
theorem forms_clone (v : alloc.vec.Vec pack.Vector) : alloc.vec.CloneVec.clone pack.Vector.Insts.CoreCloneClone v = ok v :=
  vec_clone' _ vector_clone v
theorem forms_extend (v : alloc.vec.Vec pack.Vector) (s : Slice pack.Vector) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice pack.Vector.Insts.CoreCloneClone v s ⦃ r => r.val = v.val ++ s.val ⦄ := extend_spec' _ vector_clone v s h
theorem field_clone (c : wire.Field) : wire.Field.Insts.CoreCloneClone.clone c = ok c := by
  simp [wire.Field.Insts.CoreCloneClone.clone, wire.Route.Insts.CoreCloneClone.clone, vec_clone, vec_clone' core.clone.CloneUsize fun _ => rfl,
    vec_clone' (core.clone.CloneallocvecVec pack.Vector.Insts.CoreCloneClone) forms_clone,
    vec_clone' (core.clone.CloneallocvecVec core.clone.CloneUsize) (vec_clone' core.clone.CloneUsize fun _ => rfl)]
/-- A new field, part by part. -/
structure Fresh (size : ℕ) (route : wire.Route) (called : List U8) («from» «to» : List Usize) (form : List pack.Vector) (c : wire.Field) : Prop where
  (route : c.route = route) (called : c.name.val = called) (senders : c.from.val = «from»)
  (entry : c.entry.val.map (·.val) = List.replicate size form)
  (targets : c.to.val.map (nats ·.val) = (List.range size).map fun i => (nats «to»).filter (· ≠ i))
  (given : c.given.val.map (·.val) = List.replicate size [])
theorem new_spec (h : GroupIs g t) (route : wire.Route) (called : Slice U8) («from» «to» : Slice Usize) (form : Slice pack.Vector) :
    wire.Field.new g route called «from» «to» form ⦃ Fresh (partyList t).length route called.val «from».val «to».val form.val ⦄ := by
  have := h.sound.size_le; have := h.sound.max
  unfold wire.Field.new wire.Field.new_loop
  refine spec_bind h.size_spec fun n hn => ?_
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec pack.Vector) × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      alloc.vec.Vec (alloc.vec.Vec pack.Vector)) => s.1.val.map (·.val) = List.replicate k form.val ∧
      s.2.1.val.map (nats ·.val) = (List.range k).map (fun i => (nats «to».val).filter (· ≠ i)) ∧ s.2.2.val.map (·.val) = List.replicate k [])
    (fun s => s.1.val.map (·.val) = List.replicate n.val form.val ∧
      s.2.1.val.map (nats ·.val) = (List.range n.val).map (fun i => (nats «to».val).filter (· ≠ i)) ∧ s.2.2.val.map (·.val) = List.replicate n.val [])
    0#usize n _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a, b, c⟩ hi e ⟨h1, h2, h3⟩
    have l1 := congrArg List.length h1; have l2 := congrArg List.length h2; have l3 := congrArg List.length h3
    simp at l1 l2 l3
    simp only [wire.Field.new_loop.body, e, bind_tc_ok]
    refine spec_bind (to_vec' _ vector_clone form) fun v hv => ?_
    step as ⟨a', ha⟩
    step as ⟨w, hw⟩
    step as ⟨b', hb⟩
    step as ⟨c', hc⟩
    exact ⟨_, rfl, by simp [ha, hv, h1, List.replicate_succ'], by simp [hb, hw, h2, List.range_succ], by simp [hc, h3, List.replicate_succ']⟩
  · rintro it it' ⟨a, b, c⟩ e hs
    simp only [wire.Field.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3⟩
    step as ⟨v, hv⟩
    refine spec_bind (to_vec' _ (fun _ => rfl) «from») fun w hw => (spec_ok _).2 ?_
    exact ⟨rfl, hv, hw, hn ▸ h1, hn ▸ h2, hn ▸ h3⟩
theorem forall₂_of_map {α β γ : Type} {R : α → β → Prop} {φ : α → γ} {ψ : ℕ → γ} {l : List α} {m : List β}
    (e : l.map φ = (List.range m.length).map ψ) (h : ∀ a i (hi : i < m.length), φ a = ψ i → R a m[i]) : List.Forall₂ R l m := by
  have n : l.length = m.length := by simpa using congrArg List.length e
  refine List.forall₂_of_length_eq_of_get n fun i h1 h2 => h _ i h2 ?_
  have := congrArg (·[i]?) e
  simpa [h1, h2] using this
theorem forall₂_at {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) {i : ℕ} {b : β} (e : m[i]? = some b) :
    ∃ hi : i < l.length, R l[i] b := by
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact ⟨h.length_eq ▸ h2, h.get _ h2⟩
/-- A new field is the field f, if f has these senders, these receivers for each sender, and this form for each party. -/
theorem Fresh.is {route called «from» «to» form} (h : Fresh (partyList l.task).length route called «from» «to» form c) (s : Sound l.task)
    (hr : route = routeOf f) (hn : match f with | .echo w .. | .batched w _ => bytes called = text w ++ l.picks | _ => True)
    (hf : nats «from» = placesOf l.task (f.senders l.task)) {ls : List (Party G)} (hl : ls ⊆ partyList l.task) (hd : ls.Nodup)
    (ht : nats «to» = placesOf l.task ls) (he : ∀ i ∈ partyList l.task, f.targets l.task i = ls.erase i)
    (hs : ∀ j ∈ partyList l.task, ShapesAre form (entryShape l.task l.n j f)) (hp : ∀ m, f ≠ .packed m) : FieldIs l c f := by
  have rep {γ : Type} (x : γ) : List.replicate (partyList l.task).length x = (List.range (partyList l.task).length).map fun _ => x := by simp
  refine ⟨h.route.trans hr, ?_, h.senders ▸ hf, forall₂_of_map (h.entry.trans (rep _)) fun a i hi e => e ▸ hs _ (List.getElem_mem hi),
    forall₂_of_map h.targets fun a i hi e => ?_, forall₂_of_map (h.given.trans (rep _)) fun a i hi e => ?_⟩
  · cases f <;> first | trivial | exact h.called ▸ hn
  · rw [e, he _ (List.getElem_mem hi), ← placesOf_erase hl hd (List.getElem_mem hi), ht, s.placeOf_at hi]
  · rw [e]; cases f <;> first | exact .nil | exact absurd rfl (hp _)
theorem plain_fresh (h : GroupIs g t) (route : wire.Route) («from» : Slice Usize) (form : Slice pack.Vector) :
    wire.Field.plain g route «from» form ⦃ Fresh (partyList t).length route [] «from».val [] form.val ⦄ := by
  unfold wire.Field.plain
  simp only [Std.lift, bind_tc_ok]
  exact new_spec h ..
/-- A field with no private part and no tag. -/
theorem plain_spec (h : GroupIs g l.task) {route : wire.Route} {«from» : Slice Usize} {form : Slice pack.Vector} (hr : route = routeOf f)
    (hk : f matches .nonces | .sum .. | .list _ | .toCoordinator .. | .octets _ | .word _ | .image _ | .clear _)
    (hf : nats «from».val = placesOf l.task (f.senders l.task)) (hs : ∀ j ∈ partyList l.task, ShapesAre form.val (entryShape l.task l.n j f)) :
    wire.Field.plain g route «from» form ⦃ c => FieldIs l c f ⦄ := by
  refine spec_mono (plain_fresh h ..) fun c e => e.is h.sound hr ?_ hf (ls := []) (by simp) .nil rfl ?_ hs ?_
  · cases f <;> trivial
  · intro i _; cases f <;> first | rfl | cases hk
  · rintro m rfl; cases hk
theorem shapes_form {v : List pack.Vector} {F : Form} : ShapesAre v (F.map .inl) ↔ List.Forall₂ FormIs v F := by
  unfold ShapesAre; rw [List.forall₂_map_right_iff]; rfl
/-- An echo with one form for all senders. -/
theorem new_echo (h : GroupIs g l.task) {w : String} {by' to' : List (Party G)} {F : Form} {called : Slice U8} {«from» «to» : Slice Usize}
    {form : Slice pack.Vector} (hn : bytes called.val = text w ++ l.picks) (hf : nats «from».val = placesOf l.task by')
    (hl : to' ⊆ partyList l.task) (hd : to'.Nodup) (ht : nats «to».val = placesOf l.task to') (hs : List.Forall₂ FormIs form.val F) :
    wire.Field.new g .Echo called «from» «to» form ⦃ c => FieldIs l c (.echo w by' to' F []) ⦄ :=
  spec_mono (new_spec h ..) fun c e => e.is h.sound rfl hn hf hl hd ht (fun _ _ => rfl)
    (fun j _ => shapes_form.2 (by simpa [Field.entry] using hs)) (fun _ u => by cases u)
theorem echo_spec (h : GroupIs g l.task) {w : String} {F : Form} {called : Slice U8} {form : Slice pack.Vector}
    (hn : bytes called.val = text w ++ l.picks) (hs : List.Forall₂ FormIs form.val F) :
    wire.Field.echo g called form ⦃ c => FieldIs l c (.echo w l.task.partyList (l.task.holders.sort (· ≤ ·)) F []) ⦄ := by
  unfold wire.Field.echo
  refine spec_bind h.olds_spec fun v hv => new_echo h hn (by simpa using hv) ?_ (Finset.sort_nodup ..) (by simpa using h.holders) hs
  exact fun x hx => List.mem_append_left _ (holders_olds _ hx)
/-- The further vectors of the dealers, or of the holders of a packed batch. -/
theorem and_spec (s : Sound l.task) {w by' to' F more} (h : FieldIs l c (.echo w by' to' F [])) (hF : F.length ≤ 8) {places : Slice Usize}
    {v : Slice pack.Vector} (hp : nats places.val = placesOf l.task (if l.task.slots = 0 then l.task.dealers else dealtTo l.task true))
    (hv : List.Forall₂ FormIs v.val more) (hm : more.length ≤ 8) : wire.Field.and c places v ⦃ c' => FieldIs l c' (.echo w by' to' F more) ⦄ := by
  set ls := if l.task.slots = 0 then l.task.dealers else dealtTo l.task true with hls
  have sub : ls ⊆ partyList l.task := by
    rw [hls]; split
    · exact dealers_sub
    · exact good_keepers.2
  have nd : ls.Nodup := by rw [hls]; split; exacts [dealers_nodup _, Finset.sort_nodup ..]
  have n : places.val.length = ls.length := by simpa [placesOf] using congrArg List.length hp
  have := s.max
  unfold wire.Field.and wire.Field.and_loop
  refine index_loop _ (fun k (c' : wire.Field) => c' = { c with entry := c'.entry } ∧ List.Forall₂ (fun (e : alloc.vec.Vec pack.Vector) j =>
    List.Forall₂ FormIs e.val (F ++ if j ∈ ls.take k then more else [])) c'.entry.val (partyList l.task)) _ 0#usize places.len _ (by simp)
    ⟨rfl, h.entry.imp fun e j u => by simpa [Field.entry] using shapes_form.1 u⟩ ?_ ?_
  · rintro i it it' c' hi e ⟨h1, h2⟩
    have hi' : i.val < places.val.length := by simpa using hi
    have ey : places.val[i.val].val = placeOf l.task ls[i.val] := by
      have := congrArg (·[i.val]?) hp
      simpa only [nats_at hi', placesOf, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hi'), Option.map_some, Option.some.injEq] using this
    have m := sub (List.getElem_mem (n ▸ hi'))
    obtain ⟨hq, eq⟩ := forall₂_at h2 (ey ▸ party_at m)
    have out : ls[i.val] ∉ ls.take i.val := fun u => by
      obtain ⟨k, hk, ek⟩ := List.getElem_of_mem u
      rw [List.getElem_take] at ek
      have := (nd.getElem_inj_iff).1 ek; simp at hk; omega
    rw [if_neg out, List.append_nil] at eq
    have a := eq.length_eq; have b := hv.length_eq
    simp only [wire.Field.and_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    subst hy
    step as ⟨u, back, hu, hb⟩
    refine spec_bind (forms_extend _ _ (by rw [hu]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, by rw [h1], ?_⟩
    rw [hb]
    refine List.forall₂_of_length_eq_of_get (by simpa using h2.length_eq) fun k k1 k2 => ?_
    simp only [alloc.vec.Vec.set_val_eq, List.get_eq_getElem, List.getElem_set, List.take_succ_eq_append_getElem (n ▸ hi'), List.mem_append,
      List.mem_singleton]
    split
    · rename_i ek
      have : (partyList l.task)[k] = ls[i.val] := placeOf_inj (List.getElem_mem _) (by rw [s.placeOf_at, ← ey, ek])
      rw [if_pos (.inr this), ho, hu]; exact List.rel_append eq hv
    · rename_i ek
      have : (partyList l.task)[k] ≠ ls[i.val] := fun u => ek (by rw [ey, ← u, s.placeOf_at])
      simpa [this] using h2.get (by simpa using k1) k2
  · rintro it it' c' e ⟨h1, h2⟩
    simp only [wire.Field.and_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [n])] at h2
    rw [h1]
    exact ⟨h.route, h.called, h.senders, h2.imp fun e j u => shapes_form.2 u, h.targets, h.given⟩
/-- FieldIs reads the task, the count of replies (for entries of bytes alone) and the challenges. -/
theorem FieldIs.congr {l' : Link G} (h : FieldIs l c f) (ht : l'.task = l.task) (hp : l'.picks = l.picks)
    (hn : l'.n = l.n ∨ ∀ s, f ≠ .octets s) : FieldIs l' c f := by
  have e : ∀ j, entryShape l'.task l'.n j f = entryShape l.task l.n j f := fun j => by
    rw [ht]
    rcases hn with hn | hn
    · rw [hn]
    · cases f <;> first | rfl | exact absurd rfl (hn _)
  exact ⟨h.route, by have := h.called; cases f <;> first | trivial | exact hp ▸ this, ht ▸ h.senders,
    by simp only [e]; exact ht ▸ h.entry, ht ▸ h.targets, ht ▸ h.given⟩

theorem ShapesAre.lenAll {v : List pack.Vector} {s : List Shape} (h : ShapesAre v s) : Bits.lenAll v = shapeSize s := by
  induction h with
  | nil => rfl
  | @cons a x _ _ e _ ih =>
    show Bits.lenOf a + Bits.lenAll _ = _
    rw [ih]; cases x
    · rw [Bits.lenOf_form e]; rfl
    · rw [octets_lenOf e]; rfl
theorem ShapesAre.plain {v : List pack.Vector} {s : List Shape} (h : ShapesAre v s) : ∀ a ∈ v, Plain a := fun a ha => by
  obtain ⟨x, -, e⟩ := forall₂_left h a ha
  cases x; exacts [.inl ⟨_, e⟩, .inr ⟨_, e⟩]
theorem ShapesAre.len_spec {v : Slice pack.Vector} {s : List Shape} (h : ShapesAre v.val s) (hl : 8 * shapeSize s ≤ Usize.max) :
    pack.len v ⦃ r => r.val = shapeSize s ⦄ := by
  have F := formsAre_self h.plain
  rw [← h.lenAll, F.lenAll] at hl ⊢; exact F.len_spec hl
theorem shapeSize_form (F : Form) : shapeSize (F.map .inl) = F.size := by
  induction F with
  | nil => rfl
  | cons x F ih => rw [Byte.size_cons, ← ih]; rfl
theorem shapeSize_append (a b : List Shape) : shapeSize (a ++ b) = shapeSize a + shapeSize b := by simp [shapeSize]
theorem shaped_one {v : List pack.Vector} {n : ℕ} (h : ShapesAre v [.inr n]) : Shaped v [([], n)] := by
  cases h with | cons e r => cases r; exact shaped_octets e
theorem shaped_flat {α : Type} {vs : α → List pack.Vector} {φ : α → Form × ℕ} : ∀ {l : List α}, (∀ a ∈ l, Shaped (vs a) [φ a]) →
    Shaped (l.flatMap vs) (l.map φ)
  | [], _ => shaped_nil
  | a :: l, h => (h a (by simp)).append (shaped_flat fun b hb => h b (by simp [hb]))
/-- The piece of a listed entry. -/
def listedForm (t : MoulinHelped.Task G) (f : MoulinHelped.Field G) (j : Party G) : Form × ℕ := match f with | .nonces => ([], 64) | f => (f.entry t j, 0)
theorem common_listed (hl : isListed f) : f.common t = (f.senders t).map (listedForm t f) := by cases f <;> first | rfl | cases hl
theorem shaped_listed (hl : isListed f) {v : List pack.Vector} {n} (h : ShapesAre v (entryShape t n j f)) : Shaped v [listedForm t f j] := by
  cases f <;> first | exact shaped_one h | exact shaped_form (shapes_form.1 h) | cases hl
theorem sources_plain (hp : ∀ m, f ≠ .packed m) : f.sources t j = (f.senders t).filter (j ∈ f.targets t ·) := by
  cases f <;> first | exact absurd rfl (hp _) | rfl

namespace FieldIs
variable {fs : List (MoulinHelped.Field G)} (ok : Fit l fs) (hf : f ∈ fs) (h : FieldIs l c f)
include ok hf h
omit ok hf in
theorem entry_at {p : ℕ} (hj : j ∈ partyList l.task) (e : p = placeOf l.task j) :
    ∃ hp : p < c.entry.val.length, ShapesAre c.entry.val[p].val (entryShape l.task l.n j f) := forall₂_at h.entry (e ▸ party_at hj)
omit ok hf in
theorem to_at {p : ℕ} (hj : j ∈ partyList l.task) (e : p = placeOf l.task j) :
    ∃ hp : p < c.to.val.length, nats c.to.val[p].val = placesOf l.task (f.targets l.task j) := forall₂_at h.targets (e ▸ party_at hj)
omit ok hf in
theorem entry_zero (ok : Sound l.task) : ∃ j ∈ partyList l.task, ∃ hp : 0 < c.entry.val.length, ShapesAre c.entry.val[0].val (entryShape l.task l.n j f) := by
  have := ok.olds_pos
  have hp : 0 < (partyList l.task).length := by simp [partyList]; omega
  exact ⟨_, List.getElem_mem hp, h.entry_at (List.getElem_mem hp) (ok.placeOf_at hp).symm⟩
theorem from_at {i : ℕ} (hi : i < c.from.val.length) :
    ∃ hi' : i < (f.senders l.task).length, (f.senders l.task)[i] ∈ partyList l.task ∧ c.from.val[i].val = placeOf l.task (f.senders l.task)[i] := by
  have n : c.from.val.length = (f.senders l.task).length := by simpa [placesOf] using congrArg List.length h.senders
  refine ⟨n ▸ hi, (ok.senders f hf).2 (List.getElem_mem _), ?_⟩
  have := congrArg (·[i]?) h.senders
  simpa only [nats_at hi, placesOf, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hi), Option.map_some, Option.some.injEq] using this
theorem from_length : c.from.val.length = (f.senders l.task).length ∧ (f.senders l.task).length ≤ 256 :=
  ⟨by simpa [placesOf] using congrArg List.length h.senders,
    ((List.subperm_of_subset (ok.senders f hf).1 (ok.senders f hf).2).length_le).trans ok.sound.size_le⟩
omit h in
theorem targets_fit (i : Party G) : (f.targets l.task i).length ≤ 256 :=
  ((List.subperm_of_subset (ok.targets f hf i).1 (ok.targets f hf i).2.1).length_le).trans ok.sound.size_le
omit ok hf h in
theorem targets_le (ok : RoundOk l) (hf : f ∈ l.fields) (i : Party G) : (f.targets l.task i).length ≤ 256 := targets_fit ok.toFit hf i
omit ok hf in
theorem tagged_spec : c.tagged ⦃ r => r = isTagged f ⦄ := by
  unfold wire.Field.tagged
  rw [route_eq, route_eq, h.route]
  cases f <;> simp [routeOf, isTagged]
theorem sources_val (p : Usize) : c.sources p ⦃ r => nats r.val =
    placesOf l.task ((f.senders l.task).filter fun i => p.val ∈ placesOf l.task (f.targets l.task i)) ⦄ := by
  obtain ⟨n, n'⟩ := h.from_length ok hf
  have := ok.sound.max
  unfold wire.Field.sources wire.Field.sources_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => r.val.length ≤ k ∧ nats r.val =
    placesOf l.task (((f.senders l.task).take k).filter fun i => p.val ∈ placesOf l.task (f.targets l.task i))) _ 0#usize c.from.len _ (by simp)
    (by simp [nats, placesOf]) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi' : i.val < c.from.val.length := by simpa using hi
    obtain ⟨hi2, m, ei⟩ := h.from_at ok hf hi'
    obtain ⟨hp, et⟩ := h.to_at m ei
    simp only [wire.Field.sources_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    subst hy
    step as ⟨v, hv⟩
    step as ⟨b, hb⟩
    rw [deref_val, hv, et] at hb
    rw [List.take_succ_eq_append_getElem hi2, List.filter_append]
    split
    · step as ⟨z, hz⟩
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by simp [ho]; omega, ?_⟩
      rw [ho, nats_append, h2, List.filter_cons_of_pos (by simpa using hb.1 ‹_›)]; simp [nats, placesOf, hz, ei]
    · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [h2, List.filter_cons_of_neg (by simpa using mt hb.2 ‹_›)]; simp
  · rintro it it' s e ⟨-, h2⟩
    simp only [wire.Field.sources_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp [n])]⟩
theorem sources_spec {p : Usize} (hj : j ∈ partyList l.task) (e : p.val = placeOf l.task j) (hp : ∀ m, f ≠ .packed m) :
    c.sources p ⦃ r => nats r.val = placesOf l.task (f.sources l.task j) ⦄ := by
  refine spec_mono (h.sources_val ok hf p) fun r u => ?_
  rw [u, sources_plain hp]
  simp only [e, placeOf_mem hj]
theorem sources_none {p : Usize} (e : p.val = (partyList l.task).length) : c.sources p ⦃ r => r.val = [] ⦄ := by
  refine spec_mono (h.sources_val ok hf p) fun r u => ?_
  rw [List.filter_eq_nil_iff.2 fun i _ => by simpa [e] using size_not_mem (ok.targets f hf i).2.1] at u
  simpa [nats, placesOf] using u
/-- The forms of the message of party j in the field f: its entry, and the length of its tags. -/
theorem sent_spec {p : Usize} (hj : j ∈ partyList l.task) (e : p.val = placeOf l.task j) : c.sent p ⦃ r => ShapesAre r.val
    (if j ∈ f.senders l.task then (List.replicate (if routeOf f = .Hand then (f.targets l.task j).length else 1) (entryShape l.task l.n j f)).flatten
      else []) ⦄ := by
  obtain ⟨hp, ee⟩ := h.entry_at hj e
  obtain ⟨hq, et⟩ := h.to_at hj e
  have t1 := targets_fit ok hf j; have := ok.sound.max; have s1 := (ok.small f hf j).1
  have lt : c.to.val[p.val].val.length = (f.targets l.task j).length := by simpa [placesOf] using congrArg List.length et
  have loop (n : Usize) (hn : n.val ≤ 256) : wire.Field.sent_loop ⟨0#usize, n⟩ c.entry p (alloc.vec.Vec.new _) ⦃ r =>
      ShapesAre r.val (List.replicate n.val (entryShape l.task l.n j f)).flatten ⦄ := by
    unfold wire.Field.sent_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec pack.Vector) => ShapesAre r.val (List.replicate k (entryShape l.task l.n j f)).flatten)
      _ 0#usize n _ (by simp) .nil ?_ ?_
    · intro i it it' s hi u h2
      have a : s.val.length = i.val * (entryShape l.task l.n j f).length := by simpa using h2.length_eq
      have b := ee.length_eq
      have : i.val * (entryShape l.task l.n j f).length ≤ 256 * 8 := Nat.mul_le_mul (by omega) s1
      simp only [wire.Field.sent_loop.body, u, bind_tc_ok]
      step as ⟨v, hv⟩
      refine spec_bind (forms_extend _ _ (by rw [deref_val, hv]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ho, deref_val, hv, List.replicate_succ', List.flatten_append]
      exact List.rel_append h2 (by rw [List.flatten_singleton]; exact ee)
    · intro it it' s u h2
      simp only [wire.Field.sent_loop.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h2⟩
  unfold wire.Field.sent
  rw [route_eq, h.route, bind_tc_ok]
  refine spec_bind (Pₘ := fun n : Usize => n.val = if routeOf f = .Hand then (f.targets l.task j).length else 1) ?_ fun n hn => ?_
  · by_cases c' : routeOf f = .Hand
    · simp only [c', decide_true, if_true]; step as ⟨v, hv⟩; simp [hv, lt]
    · simp [c']
  refine spec_bind (has_spec _ _) fun b hb => ?_
  rw [deref_val, h.senders, e, placeOf_mem hj] at hb
  by_cases c' : b = true
  · simp only [c', if_true, bind_tc_ok]
    rw [if_pos (hb.1 c'), ← hn]; exact loop n (by rw [hn]; split <;> omega)
  · simp only [c', Bool.false_eq_true, if_false, bind_tc_ok]
    rw [if_neg (mt hb.2 c')]; exact loop 0#usize (by simp)
theorem tags_spec {p : Usize} (hj : j ∈ partyList l.task) (e : p.val = placeOf l.task j) :
    c.tags p ⦃ r => r.val = if isTagged f ∧ j ∈ f.senders l.task then 32 * (f.targets l.task j).length else 0 ⦄ := by
  obtain ⟨hq, et⟩ := h.to_at hj e
  have t1 := targets_fit ok hf j; have := ok.sound.max
  have lt : c.to.val[p.val].val.length = (f.targets l.task j).length := by simpa [placesOf] using congrArg List.length et
  unfold wire.Field.tags
  refine spec_bind h.tagged_spec fun b hb => ?_
  split
  · refine spec_bind (has_spec _ _) fun b' hb' => ?_
    rw [deref_val, h.senders, e, placeOf_mem hj] at hb'
    split
    · step as ⟨v, hv⟩
      have : wire.TAG.val = 32 := by simp [wire.TAG]
      step as ⟨r, hr⟩
      rw [if_pos ⟨hb ▸ ‹_›, hb'.1 ‹_›⟩, hr, this]; simp [hv, lt]
    · rw [spec_ok, if_neg fun u => ‹¬ _› (hb'.2 u.2)]; rfl
  · rw [spec_ok, if_neg fun u => ‹¬ _› (hb ▸ u.1)]; rfl
theorem common_spec : c.common ⦃ r => Shaped r.val (f.common l.task) ∧ r.val.length ≤ 2048 ⦄ := by
  obtain ⟨n, n'⟩ := h.from_length ok hf
  have := ok.sound.max
  have listed (hl : isListed f) : wire.Field.common_loop0 ⟨0#usize, c.from.len⟩ c.from c.entry (alloc.vec.Vec.new pack.Vector) ⦃ r =>
      Shaped r.val (f.common l.task) ∧ r.val.length ≤ 2048 ⦄ := by
    unfold wire.Field.common_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec pack.Vector) => Shaped r.val (((f.senders l.task).take k).map (listedForm l.task f)) ∧
      r.val.length ≤ 8 * k) _ 0#usize c.from.len _ (by simp) ⟨shaped_nil, by simp⟩ ?_ ?_
    · rintro i it it' s hi e ⟨h1, h2⟩
      have hi' : i.val < c.from.val.length := by simpa using hi
      obtain ⟨hi2, m, ei⟩ := h.from_at ok hf hi'
      obtain ⟨hp, ee⟩ := h.entry_at m ei
      have a := ee.length_eq; have b := (ok.small f hf (f.senders l.task)[i.val]).1
      simp only [wire.Field.common_loop0.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      subst hy
      step as ⟨v, hv⟩
      refine spec_bind (forms_extend _ _ (by rw [deref_val, hv]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [ho, deref_val, hv, List.take_succ_eq_append_getElem hi2, List.map_append]; exact h1.append (shaped_listed hl ee)
      · rw [ho, deref_val, hv, List.length_append]; omega
    · rintro it it' s e ⟨h1, h2⟩
      simp only [wire.Field.common_loop0.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [n])] at h1
      exact (spec_ok _).2 ⟨_, rfl, common_listed hl ▸ h1, by simp at h2; omega⟩
  obtain ⟨j, hj, hp, ee⟩ := h.entry_zero ok
  have first (x) (hx : Shaped c.entry.val[0].val x) : (do
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec pack.Vector)) c.entry 0#usize
      alloc.vec.Vec.extend_from_slice pack.Vector.Insts.CoreCloneClone (alloc.vec.Vec.new pack.Vector) v.deref) ⦃ r =>
        Shaped r.val x ∧ r.val.length ≤ 2048 ⦄ := by
    have a := ee.length_eq; have b := (ok.small f hf j).1
    step as ⟨v, hv⟩
    have hv : v = c.entry.val[0] := hv
    refine spec_mono (forms_extend _ _ (by rw [deref_val, hv]; simp)) fun o ho => ?_
    rw [ho, deref_val, hv]; exact ⟨hx, by simp; omega⟩
  unfold wire.Field.common
  simp only [route_eq, h.route, bind_tc_ok]
  cases f <;> simp only [routeOf, reduceCtorEq, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  case nonces => exact listed rfl
  case list => exact listed rfl
  case echo => exact listed rfl
  case sum => exact first _ (shaped_form (shapes_form.1 ee))
  case word => exact first _ (shaped_one ee)
  case image => exact first _ (shaped_form (shapes_form.1 ee))
  case clear => exact first _ (shaped_form (shapes_form.1 ee))
  all_goals exact (spec_ok _).2 ⟨shaped_nil, by simp⟩
omit ok hf h in
theorem symbols_spec (ok : Sound l.task) (hg : GroupIs g l.task) {w y} (h : FieldIs l c (.batched w y)) : c.symbols g ⦃ r => FormIs r (y.1, l.task.groups y.2) ⦄ := by
  obtain ⟨j, hj, hp, ee⟩ := h.entry_zero ok
  obtain ⟨h0, e0⟩ := forall₂_at ee (i := 0) rfl
  have a := ok.olds_pos; have b := ok.olds_le; have := ok.max; have := hg.f
  unfold wire.Field.symbols
  step as ⟨v, hv⟩
  have hv : v = c.entry.val[0] := hv
  subst hv
  step as ⟨x, hx⟩
  have hx : x = c.entry.val[0].val[0] := hx
  subst hx
  step as ⟨i, hi⟩
  exact ⟨by rw [hi, hg.f, e0.1, groupsN_eq_per]; rfl, e0.2⟩
theorem piece_spec (hg : GroupIs g l.task) : c.piece g ⦃ r => r.val.length ≤ 8 ∧ ((∀ m, f ≠ .packed m) → Shaped r.val [f.piece l.task]) ∧
    (routeOf f = .Give → r.val = []) ⦄ := by
  obtain ⟨j, hj, hp, ee⟩ := h.entry_zero ok
  have a := ee.length_eq; have b := (ok.small f hf j).1
  have tag : wire.TAG.val = 32 := by simp [wire.TAG]
  have hand (hx : Shaped c.entry.val[0].val [f.piece l.task]) (hr : routeOf f ≠ .Give) : (do
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec pack.Vector)) c.entry 0#usize
      alloc.vec.CloneVec.clone pack.Vector.Insts.CoreCloneClone v) ⦃ r => r.val.length ≤ 8 ∧ ((∀ m, f ≠ .packed m) → Shaped r.val [f.piece l.task]) ∧
        (routeOf f = .Give → r.val = []) ⦄ := by
    step as ⟨v, hv⟩
    have hv : v = c.entry.val[0] := hv
    rw [forms_clone, spec_ok, hv]; exact ⟨by omega, fun _ => hx, fun u => absurd u hr⟩
  unfold wire.Field.piece
  rw [h.route]
  cases f <;> simp only [routeOf]
  case ciphertexts => exact hand (shaped_one ee) (by simp [routeOf])
  case deal => exact hand (shaped_form (shapes_form.1 ee)) (by simp [routeOf])
  case echo =>
    step as ⟨v, hv⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (to_vec' _ vector_clone _) fun r e => ?_
    rw [e]; exact ⟨by simp, fun _ => shaped_octets (tag ▸ hv), by simp⟩
  case batched =>
    refine spec_bind (symbols_spec ok hg h) fun u hu => ?_
    step as ⟨v, hv⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (to_vec' _ vector_clone _) fun r e => ?_
    rw [e]; exact ⟨by simp, fun _ => shaped_piece (vs := [u]) (.cons hu .nil) (tag ▸ hv), by simp⟩
  all_goals exact (spec_ok _).2 ⟨by simp, fun _ => shaped_form .nil, fun _ => rfl⟩
theorem private_spec (hg : GroupIs g l.task) {p : Usize} (hj : j ∈ partyList l.task) (e : p.val = placeOf l.task j) :
    c.private g p ⦃ r => Shaped r.val ((f.sources l.task j).map (f.pieceAt l.task ·)) ∧ r.val.length ≤ 4096 ⦄ := by
  obtain ⟨hq, eg⟩ := forall₂_at h.given (i := p.val) (by rw [e]; exact party_at hj)
  obtain ⟨n, n'⟩ := h.from_length ok hf
  have := ok.sound.max
  have g8 : c.given.val[p.val].val.length ≤ 8 := by
    have a := eg.length_eq; have b := (ok.small f hf j).2.2.1
    rw [a]; cases f <;> first | exact Nat.zero_le _ | simpa using b
  unfold wire.Field.private wire.Field.private_loop
  step as ⟨v, hv⟩
  rw [forms_clone, bind_tc_ok]
  refine spec_bind (h.piece_spec ok hf hg) fun u ⟨u8, hu, hu'⟩ => spec_bind (h.sources_val ok hf p) fun s hs => ?_
  have sl : s.val.length ≤ 256 := by
    have := congrArg List.length hs
    simp only [nats_length, placesOf, List.length_map] at this
    exact this ▸ (List.length_filter_le ..).trans n'
  refine index_loop _ (fun k (r : alloc.vec.Vec pack.Vector) => r.val = v.val ++ (List.replicate k u.val).flatten) _ 0#usize s.len _
    (by simp) (by simp) ?_ ?_
  · intro i it it' r hi w h1
    have : i.val < 256 := by scalar_tac
    simp only [wire.Field.private_loop.body, w, bind_tc_ok]
    refine spec_bind (forms_extend _ _ (by
      have : i.val * u.val.length ≤ 256 * 8 := Nat.mul_le_mul (by omega) u8
      rw [h1, deref_val, hv]; simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, h1, deref_val, List.replicate_succ']; simp
  · intro it it' r w h1
    simp only [wire.Field.private_loop.body, w, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by
      have : s.val.length * u.val.length ≤ 256 * 8 := Nat.mul_le_mul sl u8
      rw [h1, hv]; simp; omega⟩
    rw [h1, hv]
    by_cases hp : ∃ m, f = .packed m
    · obtain ⟨m, rfl⟩ := hp
      rw [hu' rfl]
      rw [show (List.replicate s.len.val ([] : List pack.Vector)).flatten = [] by simp, List.append_nil]
      exact shaped_form (shapes_form.1 eg)
    · have hp : ∀ m, f ≠ .packed m := fun m u => hp ⟨m, u⟩
      have e0 : c.given.val[p.val].val = [] := by cases f <;> first | exact absurd rfl (hp _) | simpa [ShapesAre] using eg
      have e1 : s.val.length = (f.sources l.task j).length := by
        have := congrArg List.length hs
        rw [sources_plain hp]
        simp only [e, placeOf_mem (t := l.task) hj] at this
        simpa only [nats_length, placesOf, List.length_map] using this
      have e2 : (fun i => f.pieceAt l.task i) = fun _ => f.piece l.task := by cases f <;> first | exact absurd rfl (hp _) | rfl
      rw [e0, List.nil_append, alloc.vec.Vec.len_val, alloc.vec.Vec.length, e1, e2, ← List.map_const', ← List.flatMap_def]
      exact shaped_flat fun _ _ => hu hp
end FieldIs
section
variable {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)}
/-- Row i of rows of n values. -/
theorem holds_row {rows : List F} {ls : List (Party G)} {n : ℕ} {w : Party G → Vals} (hg : Goods L rows) (e : rows.map L.val = rowsL b ls n w)
    {i : ℕ} (hi : i < ls.length) : HoldsIn L b (rows.slice (n * i) (n * (i + 1))) n (w ls[i]) := by
  have len : rows.length = n * ls.length := by rw [← rowsL_length, ← e, List.length_map]
  have : n * (i + 1) ≤ n * ls.length := Nat.mul_le_mul_left _ hi
  refine holdsIn_iff.2 ⟨fun x hx => hg x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), ?_⟩
  refine List.ext_getElem (by simp [List.slice]; rw [Nat.mul_succ] at *; omega) fun k k1 k2 => ?_
  have hk : k < n := by simpa using k2
  have := rowsL_getD (h := b) (w := w) ls hi hk
  rw [← e, List.getD_eq_getElem _ _ (by rw [List.length_map, len]; rw [Nat.mul_succ] at *; omega)] at this
  simpa [List.slice] using this
instance modulus_prime (b : Bool) : Fact (modulus b).Prime := by cases b; exacts [inferInstanceAs (Fact Moulin.P.Prime), inferInstanceAs (Fact q.Prime)]
theorem rows_spec (S : Side L b) (hg : GroupIs g t) {form : pack.Vector} {n : ℕ} (hf : FormIs form (b, t.groups n))
    (hn : Form.size [(b, n)] ≤ 2 ^ 32) {v : Slice U8} {z : Vals} (hv : bytes v.val = MoulinHelped.pack [(b, n)] z) :
    wire.rows I g form v ⦃ r => bytes (show alloc.vec.Vec U8 from r).val =
      t.partyList.flatMap fun j => MoulinHelped.pack [(b, t.groups n)] (codeword t.f (cut (span (b, n)) z) (G.point j)) ⦄ := by
  have mx := hg.sound.max; have o1 := hg.sound.olds_le; have o2 := hg.sound.olds_pos; have ol := hg.old_length
  have w := width_le b
  have ge : t.groups n = groupsN n t.f := (groupsN_eq_per ..).symm
  have n32 : n ≤ 2 ^ 35 := by have : n * MoulinHelped.width b ≥ n := Nat.le_mul_of_pos_right _ w.1; simp [Form.size] at hn; omega
  have gl : t.groups n ≤ n := by
    rw [ge]; by_contra a
    have := PointsSym.lt_groupsN.1 (show n < groupsN n t.f by omega); nlinarith
  have vl : v.val.length = Form.size [(b, n)] := by rw [← bytes_length, hv, Byte.pack_length]
  have sz : Form.size [(b, t.groups n)] ≤ 2 ^ 41 := by simp [Form.size]; have : t.groups n * MoulinHelped.width b ≤ 2 ^ 35 * 44 := Nat.mul_le_mul (by omega) w.2; omega
  unfold wire.rows wire.rows_loop
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok]
  refine spec_bind (S.into_spec v vl _ (by omega) (by simp; omega)) fun x ⟨y, ey, hy⟩ => ?_
  obtain ⟨g1, g2⟩ := holdsIn_iff.1 hy
  have ex : x.deref.val = y := by simpa using ey
  refine spec_bind (points_symbols_spec (X := ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0⟩) L x.deref g.old.deref g.f (ex ▸ g1) (by rw [hg.f]; omega)
    (by rw [ex, hy.length, hg.f, ← ge, deref_val, ol]; exact (Nat.mul_le_mul o1 (gl.trans n32)).trans (by omega))) fun r ⟨r1, r2⟩ => ?_
  have r3 : r.val.map L.val = rowsL b t.partyList (t.groups n) fun j => codeword t.f (cut (span (b, n)) z) (G.point j) := by
    rw [r2, ex, g2, hg.f, deref_val, show g.old.val.map (·.val) = _ from hg.old]
    simp only [symbolsL, List.length_map, List.length_range, ← ge, numL, List.map_map, List.flatMap_map, rowsL]
    refine List.flatMap_congr fun j _ => List.map_congr_left fun k _ => ?_
    rw [weighL_take_drop_pow, codeword, half_curve]
    refine sum_congr rfl fun e _ => ?_
    rw [hv, Byte.unpack_pack, half_cut, show (if b = true then (span (b, n)).2 else (span (b, n)).1) = n by cases b <;> rfl]
    split_ifs with a
    · rw [List.getD_eq_getElem _ _ (by simpa using a), List.getElem_map, List.getElem_range, half_cut,
        if_pos (by cases b <;> simpa [Form.span, span] using a)]; rfl
    · rw [List.getD_eq_default _ _ (by simpa using a)]; rfl
  have rl : r.val.length = t.groups n * t.partyList.length := by rw [← rowsL_length, ← r3, List.length_map]
  refine spec_bind (Bits.form_len_spec hf (by omega)) fun m hm => ?_
  have km : g.old.len.val * m.val ≤ Usize.max := by
    rw [hm, vec_len_val, ol]; exact (Nat.mul_le_mul o1 sz).trans (by omega)
  step as ⟨k, hk⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val =
    (t.partyList.take k).flatMap fun j => MoulinHelped.pack [(b, t.groups n)] (codeword t.f (cut (span (b, n)) z) (G.point j))) _ 0#usize g.old.len _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e h1
    have hi' : i.val < t.partyList.length := by scalar_tac
    have c : form.count.val = t.groups n := hf.1
    have lo : o.val.length ≤ 128 * 2 ^ 41 := by
      rw [← bytes_length, h1, List.length_flatMap]
      simp only [Byte.pack_length _ _, List.map_const', List.sum_replicate, List.length_take, smul_eq_mul]
      exact Nat.mul_le_mul (by omega) sz
    have : t.groups n * (i.val + 1) ≤ t.groups n * t.partyList.length := Nat.mul_le_mul_left _ hi'
    have : t.groups n * t.partyList.length ≤ 2 ^ 35 * 128 := Nat.mul_le_mul (by omega) o1
    simp only [wire.rows_loop.body, e, secret_deref, secret_deref_mut, bind_tc_ok]
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    have b1 : a1.val ≤ a3.val := by rw [ha1, ha3, ha2]; exact Nat.mul_le_mul_left _ (by omega)
    have b2 : a3.val ≤ r.val.length := by rw [ha3, ha2, c, rl]; assumption
    step as ⟨s, hs, _⟩
    refine spec_bind (Side.append_spec hf o (s := s) (z := codeword t.f (cut (span (b, n)) z) (G.point t.partyList[i.val]))
      (by rw [hs, ha1, ha3, ha2, c]; exact holds_row r1 r3 hi') (by omega) (by omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi', List.flatMap_append, ← h1]; simpa using ho
  · intro it it' o e h1
    simp only [wire.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp [ol])] at h1; exact h1⟩
end
/-- The symbols of all parties for a vector that is spread. -/
theorem field_spread_spec (ok : RoundOk l) {w y} (hf : .batched w y ∈ l.fields) (h : FieldIs l c (.batched w y)) (hg : GroupIs g l.task)
    {v : Slice U8} {z : Vals} (hv : bytes v.val = MoulinHelped.pack [y] z) : c.spread g v ⦃ r => bytes (show alloc.vec.Vec U8 from r).val =
      l.task.partyList.flatMap fun j => MoulinHelped.pack [(y.1, l.task.groups y.2)] (codeword l.task.f (cut (span y) z) (G.point j)) ⦄ := by
  obtain ⟨j, hj, -⟩ := h.entry_zero ok
  have sz : Form.size [y] ≤ 2 ^ 32 := by simpa [entryShape, shapeSize] using (ok.small _ hf j).2.1
  unfold wire.Field.spread
  refine spec_bind (FieldIs.symbols_spec ok hg h) fun u hu => spec_bind fpLaws.modulus fun m hm => ?_
  obtain ⟨b, n⟩ := y
  have e : u.modulus.val = modulus b := hu.2.2
  cases b
  · rw [if_pos (UScalar.eq_of_val_eq (e.trans hm.symm))]
    exact rows_spec (b := false) (L := fpLaws) side_p hg hu sz hv
  · rw [if_neg fun w => by rw [w, hm] at e; revert e; decide]
    exact rows_spec (b := true) (L := fqLaws) side_q hg hu sz hv
end Refine.Helped
