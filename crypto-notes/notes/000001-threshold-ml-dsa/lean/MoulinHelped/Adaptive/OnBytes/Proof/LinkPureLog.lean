-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPureLog`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepField
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPlan
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureChain
open MoulinHelped.Adaptive.Packed
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}
variable {l : Link G} {j : Party G} {f : Field G} {x : Cut G} {common private' : Bytes}

theorem zip_mem {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {u} (m : u ∈ a) :
    ∃ v, (u, v) ∈ a.zip b := by
  induction h with
  | nil => cases m
  | cons _ _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨_, List.mem_cons_self ..⟩, (ih m).imp fun _ => List.mem_cons_of_mem _]
theorem zip_rel {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {u v} (m : (u, v) ∈ a.zip b) : R u v :=
  (List.forall₂_iff_zip.1 h).2 m
theorem zip_senders {α β : Type} (a : List α) (e : α → β) : (a.map some ++ [none]).zip (a.map e) = a.map fun j => (some j, e j) := by
  induction a <;> simp_all
theorem lists_of {t : Task G} {v} (n : ¬ (f matches .sum ..) = true) (m : (some j, v) ∈ ((f.senders t).map some ++ [none]).zip (f.common t)) :
    Lists f := by
  cases f
  case nonces | list | echo => trivial
  case sum => exact absurd rfl n
  case word | image | clear => exact absurd (List.of_mem_zip m).1 (by simp [Field.senders])
  all_goals exact absurd (List.of_mem_zip m).2 (List.not_mem_nil)
theorem cut_ps (h : l.cut common private' = some x) : (∀ f ∈ l.fields, ∀ j ∈ f.sources l.task l.party, ∃ y, ((f, j), y) ∈ x.ps) ∧
    ∀ z ∈ x.ps, z.1.1 ∈ l.fields ∧ z.2.length = (z.1.1.pieceAt l.task z.1.2).1.size + (z.1.1.pieceAt l.task z.1.2).2 ∧
      z.2 = pack (z.1.1.pieceAt l.task z.1.2).1 (unpack (z.1.1.pieceAt l.task z.1.2).1 z.2) ++ z.2.drop (z.1.1.pieceAt l.task z.1.2).1.size := by
  simp only [Link.cut, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, p, e, rfl⟩ := h
  have u := List.forall₂_map_left_iff.1 (cut_sound _ _ _ e).2
  refine ⟨fun f m j n => zip_mem u (List.mem_flatMap.2 ⟨f, m, List.mem_map.2 ⟨j, n, rfl⟩⟩), fun z m => ⟨?_, zip_rel u m⟩⟩
  obtain ⟨f, a, b⟩ := List.mem_flatMap.1 (List.of_mem_zip m).1
  obtain ⟨_, -, c⟩ := List.mem_map.1 b; rw [← c]; exact a
theorem cut_listed {name by' to' a b} (h : l.cut common private' = some x) (e : f = .echo name by' to' a b) (m : f ∈ l.fields)
    (one : ∀ f' ∈ l.fields, Lists f' → f' = f) (n : j ∈ f.senders l.task) :
    ∃ y, x.listed j = some (f, y) ∧ y.length = (f.entry l.task j).size := by
  simp only [Link.cut, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, c, _, -, rfl⟩ := h
  have u := List.forall₂_map_left_iff.1 (cut_sound _ _ _ c).2
  have co : f.common l.task = (f.senders l.task).map fun j => (f.entry l.task j, 0) := by rw [e]; rfl
  obtain ⟨y₀, m₀⟩ := zip_mem u (u := (f, some j, f.entry l.task j, 0))
    (List.mem_flatMap.2 ⟨f, m, List.mem_map.2 ⟨_, by rw [co, zip_senders]; exact List.mem_map.2 ⟨j, n, rfl⟩, rfl⟩⟩)
  unfold Cut.listed; simp only [List.zip_map_left]
  cases w : List.find? _ (List.map _ _) with
  | none => exact absurd (List.find?_eq_none.1 w _ (List.mem_map.2 ⟨_, m₀, rfl⟩)) (by simp [e])
  | some z =>
    obtain ⟨⟨⟨f', o, form⟩, y⟩, mz, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some w)
    have t := List.find?_some w
    simp only [Prod.map, id, decide_eq_true_eq] at t
    obtain ⟨rfl, t⟩ := t
    obtain ⟨f'', a', b'⟩ := List.mem_flatMap.1 (List.of_mem_zip mz).1
    obtain ⟨v, b', c'⟩ := List.mem_map.1 b'
    cases c'
    obtain rfl : f' = f := one f' a' (lists_of t b')
    rw [co, zip_senders] at b'
    obtain ⟨_, -, c'⟩ := List.mem_map.1 b'; cases c'
    exact ⟨y, rfl, zip_rel u mz |>.1⟩
theorem tags_early {d : Transcript G} (D : Digests g s σ l d) (e : l.fields.find? Field.Tags = some f) (hk : l.task.slots ≠ 0) : l.n < 18 := by
  obtain ⟨-, -, _, c⟩ := D
  by_contra n
  rw [Link.fields, if_pos (chain_packed c hk), List.getD_eq_default _ _ ?_] at e
  · cases e
  · obtain ⟨S, key, K, k, w, T, ht⟩ := Task.packed hk; rw [ht]; simpa [Task.rounds] using n
theorem packed_echo {d : Transcript G} (D : Digests g s σ l d) (hk : l.task.slots ≠ 0) (m : f ∈ l.fields) :
    (∀ name by' to' a b, f = .echo name by' to' a b → to' = dealtTo l.task true) ∧ ∀ name v, f ≠ .batched name v := by
  obtain ⟨-, -, _, c⟩ := D
  rw [Link.fields, if_pos (chain_packed c hk)] at m
  obtain ⟨S, key, K, k, w, T, ht⟩ := Task.packed hk
  rw [ht] at m ⊢
  refine mem_getD (P := fun F => f ∈ F → _) (fun F u => ?_) (by simp) m
  simp only [Task.rounds, List.mem_cons, List.not_mem_nil, or_false] at u
  rcases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;> rintro (rfl | rfl | rfl | rfl) <;> simp +contextual [eq_comm]
theorem named_small {a : Bytes} (h : Small a) (hp : Brief l) : (a ++ l.picks).length < 2 ^ 200 := by
  have : l.picks.length ≤ 8192 := hp; have : a.length < 2 ^ 100 := h
  rw [List.length_append]; omega
variable (ok : k.Ok) (F : Firm k g s σ) (ne : ¬ Excused σ)
include ok F ne
omit ok ne in
theorem hidden_pair (S : Snap σ l) (m : j ∈ others l) (hj : j ∉ fl σ) (up : l.party ∉ fl σ) :
    ∃ c, pairOf (sh σ) l j = some (.inl c) ∧ c ∉ (sh σ).shownPairs.map (·.1) := by
  obtain ⟨y, -, -, e, -, ek, r, -, u⟩ := snap_ready F S
  have e1 := e.1
  obtain ⟨c, a, b, -⟩ := (u.keys.2 j (e.2.2.others e1 m)).resolve_left fun v => hj v.1
  unfold pairOf at a ⊢; rw [ek] at a; rw [e1] at b
  exact ⟨c, a, fun v => ((b.shown F).1 ((F.fell.told c).1 v).1).elim up hj⟩
theorem tag_found {d : Transcript G} {c y} (S : Snap σ l) (D : Digests g s σ l d) (e : l.fields.find? Field.Tags = some f) (m : j ∈ others l)
    (p : pairOf (sh σ) l j = some (.inl c)) (n : y.length = (formOf l.task j f).size)
    (hp : Brief l) (h : (c, encode (l.tagged (nameOf' f) j l.party y)) ∈ (sh σ).tagged) :
    Mate σ l j ∧ ∃ τ ∈ tagsAt σ d, τ.1 = j ∧ τ.2.1 = d ∧ τ.2.2 l.party = unpack (formOf l.task j f) y := by
  obtain ⟨l', d', f', j', y', entry, S', D', e', m', u, p', mt, n', v, hp'⟩ := F.tagged _ h
  have M := S.here F; have M' := S'.here F
  have φ := fine_at (t := l.task) l.n l.attempts l.start l.live l.taken f e
  have φ' := fine_at (t := l'.task) l'.n l'.attempts l'.start l'.live l'.taken f' e'
  obtain ⟨-, u⟩ := enc_cons' (named_small φ.1 hp) (named_small φ'.1 hp') u
  obtain ⟨u1, u⟩ := enc_cons part_small part_small u
  obtain ⟨u2, u⟩ := enc_cons part_small part_small u
  obtain ⟨u3, u⟩ := enc_cons (let ⟨_, c⟩ := D.2.2; small_of (chain_length F c)) (let ⟨_, c⟩ := D'.2.2; small_of (chain_length F c)) u
  obtain rfl := enc_one u
  have e4 := digests_short F ne (tags_early D e) (tags_early D' e') D D' u3
  obtain ⟨rfl, t, rid, e1, e2, e3⟩ := digests_inj F ne (tags_early D e) (tags_early D' e') D D' u3
  rw [← t] at u1 u2
  obtain rfl := part_inj ok.1 M.1 ((mem_others M.1).1 m).1 (t ▸ M'.2) u1
  obtain rfl := part_inj ok.1 M.1 M.2 (t ▸ mem_all.1 (φ'.2.2.1 _ _ m')) u2
  obtain rfl : f = f' := form_same (j := l'.party) e (show (fieldsAt l.task l.n l.attempts l.start l'.live l'.taken l.fast).find? _ = _ by
    rw [t, e1, e2, e3, e4]; exact e') (by rw [← n, n', t])
  obtain ⟨z, mz, -, z1, z2, z3, -⟩ := S'
  exact ⟨⟨z, mz, congrArg (·.party) z1, z2.trans rid.symm, by unfold pairOf at p p' ⊢; rw [z3, p, p']⟩, _, mt, rfl, rfl, by rw [t, v]⟩
theorem logs {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {l' : Link G} {bad tidy u} (S : Snap σ l) (D : Digests g s σ l a.transcript)
    (es : a.party = l.party) (h : l.cut common private' = some x) (C : Checked σ l x bad) (hears : Hears l) (hp : Brief l)
    (sh' : ∀ y ∈ a.log.head?, Shaped l.task l.party tidy l.fields y.1) (t : l'.task = l.task) (e : l'.party = l.party)
    (up : l.party ∉ fl σ) : letI := Bad.of (fl σ); Logged a (tagsAt σ a.transcript) (Mate σ l) (l'.common x s u common) ⟨fun _ => none, l'.received x, bad⟩ := by
  intro y my j mj nb hj
  rw [corrupt_of] at hj
  have M := S.here F
  have w := sh' y my; unfold Shaped at w
  cases ef : l.fields.find? Field.Tags with
  | none => rw [ef] at w; simp [show y.1.echo = ∅ from w] at mj
  | some f =>
  rw [ef] at w; obtain ⟨w1, w2, -⟩ := w
  have nh : ¬ Leaver l.task l.party := fun u => by simp [w1, es, echoOf, u] at mj
  rw [w1, es, echoOf, if_neg nh, mem_erase, List.mem_toFinset] at mj
  have φ := fine_at (t := l.task) l.n l.attempts l.start l.live l.taken f ef
  have mf := List.mem_of_find?_eq_some ef; have tf := List.find?_some ef
  have m : j ∈ others l := (mem_others M.1).2 ⟨mem_all.1 (φ.2.1 j mj.2), mj.1⟩
  obtain ⟨c, p, hid⟩ := hidden_pair F S m hj up
  obtain ⟨c1, c2⟩ := cut_ps h
  rw [es, w2]
  cases f <;> simp only [Field.Tags, Bool.false_eq_true] at tf
  · rename_i name by' to' f more
    have hr : l.party ∈ to' := (hears _ _ _ _ _ mf).elim id fun u => by
      have := M.2
      rw [(packed_echo D u.1 mf).1 _ _ _ _ _ rfl]
      simp only [Leaver, mem_sdiff, Task.new_packed u.1, union_empty] at nh this
      simp only [dealtTo, if_true, mem_sort]; tauto
    obtain ⟨z, mz⟩ := c1 _ mf j (List.mem_filter.2 ⟨mj.2, by simpa [Field.targets, List.mem_erase_of_ne mj.1.symm] using hr⟩)
    obtain ⟨b, e1, e2⟩ := cut_listed h rfl mf φ.2.2.2 mj.2
    have := tag_found ok F ne S D ef m p (y := b) e2 hp (by simpa [Cut.bytes, e1] using C _ mz rfl nb c p hid)
    simpa [Link.common, e1, formOf, t] using this
  · rename_i name v
    have one : l.fields = [.batched name v] := φ.2.2.2.1
    have nw : l.task.receivers = ∅ := φ.2.2.2.2.elim (fun w => let ⟨_, c⟩ := D.2.2; chain_new c (by simpa using w)) id
    have so : l.party ∈ l.task.partyList := by simpa [Task.partyList, nw] using M.2
    have k0 : l.task.slots = 0 := not_not.1 fun u => (packed_echo D u mf).2 _ _ rfl
    obtain ⟨z₀, mz₀⟩ := c1 _ mf j (List.mem_filter.2 ⟨mj.2, by simpa [Field.targets, List.mem_erase_of_ne mj.1.symm] using so⟩)
    simp only [Link.received, e, if_neg mj.1, if_true, t, k0, ne_eq, not_true, if_false]
    cases w : x.ps.find? _ with
    | none => exact absurd (List.find?_eq_none.1 w _ mz₀) (by simp)
    | some z =>
      have mz := List.mem_of_find?_eq_some w; have tz := List.find?_some w
      obtain ⟨⟨f', j'⟩, b⟩ := z
      obtain ⟨d1, d2, d3⟩ := c2 _ mz
      dsimp only at d1 d2 d3
      obtain rfl : f' = .batched name v := by simpa [one] using d1
      obtain rfl : j' = j := by simp only [decide_eq_true_eq] at tz; exact tz.1
      rw [show Field.pieceAt l.task j' (.batched name v) = Field.piece l.task (.batched name v) from rfl] at d2 d3
      have e1 : b.take (b.length - 32) = pack (Field.piece l.task (.batched name v)).1 (unpack (Field.piece l.task (.batched name v)).1 b) := by
        rw [d2, show (Field.piece l.task (.batched name v)).2 = 32 from rfl, Nat.add_sub_cancel]
        nth_rewrite 1 [d3]; exact List.take_left' (pack_len ..)
      have := tag_found ok F ne S D ef m p (y := b.take (b.length - 32)) (by rw [e1]; exact pack_len ..) hp (C _ mz rfl nb c p hid)
      rw [e1, show formOf l.task j' (.batched name v) = (Field.piece l.task (.batched name v)).1 from rfl, ← unpack_append _ _ (b.drop _), ← d3] at this
      exact this
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
