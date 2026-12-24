import MoulinHelped.Proof.CallFormCut
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Byte
variable {G : Setup} {g : Fix'} {s : HiddenStore G} {l l' o : Link G} {i j : Party G} {f : Field G} {m : Party G → Parts G} {word y : Bytes}
  {n : ℕ} {b : Message G} {ps : List ((Field G × Party G) × Bytes)} {given : Bool → Party G → Vals}

theorem listed_spec (h : (⟨csOf' l m word, ps⟩ : Cut G).listed j = some (f, y)) :
    ∃ n, (f, n) ∈ l.fields.zipIdx ∧ Pure.Lists f ∧ j ∈ f.senders l.task ∧ y = (atN m j n).headD [] := by
  simp only [Cut.listed, Option.map_eq_some_iff] at h
  obtain ⟨x, e, e'⟩ := h
  have p := List.find?_some e
  replace p := of_decide_eq_true p
  obtain ⟨z, u, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  obtain ⟨⟨F, n⟩, a, u⟩ := List.mem_flatMap.1 u
  cases F <;> simp only [csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at u
  case sum | word | image | clear => subst u; simp at p
  all_goals obtain ⟨i, c, rfl⟩ := u; cases e'; cases p.1; exact ⟨n, a, trivial, c, rfl⟩
theorem listed_some (h : f ∈ l.fields) (u : Pure.Lists f) (c : j ∈ f.senders l.task) :
    ∃ y, (⟨csOf' l m word, ps⟩ : Cut G).listed j = some (f, y) := by
  rcases e : (⟨csOf' l m word, ps⟩ : Cut G).listed j with _ | ⟨F, y⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
    simp only [Cut.listed, Option.map_eq_none_iff, List.find?_eq_none] at e
    have at' (w) (v : ((f, some j, w), (atN m j n).headD []) ∈ csAt l m word (f, n)) :=
      e _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, List.mk_mem_zipIdx_iff_getElem?.2 hn, v⟩))
    cases f <;> first | exact u.elim | exact (at' _ (List.mem_map_of_mem c) (decide_eq_true ⟨rfl, nofun⟩)).elim
  · obtain ⟨n, a, v, -⟩ := listed_spec e
    obtain rfl : F = f := one_list (List.fst_mem_of_mem_zipIdx a) h v u
    exact ⟨y, rfl⟩
theorem Wrote.head (h : Wrote g s o b (m o.party)) (F : o.fields = l.fields) (t : o.task = l.task) (e : (f, n) ∈ l.fields.zipIdx)
    (c : o.party ∈ f.senders l.task) (u : Pure.Lists f) : (atN m o.party n).headD [] = ownEntry { o with last := b } f := by
  have v := h.piece (h.formed.at (F ▸ e)) (t ▸ c)
  cases f <;> first | exact u.elim | skip
  · rw [v.1]; rfl
  · rw [show atN m o.party n = _ from v]; rfl
  · obtain ⟨τ, v, -⟩ := v; rw [v]; rfl
theorem list_eq (x : Cut G) (c : Bytes) (w : Wires G) :
    (heardAs g l x c w).list j = (x.listed j).elim 0 fun y => unpack (y.1.entry l.task j) y.2 := rfl

theorem passes (t' : l'.task = l.task) (e : (f, n) ∈ l.fields.zipIdx) (c : o.party ∈ f.senders l.task)
    (a : l'.party ∈ f.targets l.task o.party) (tg : Field.Tags f) (t : o.task = l.task) (F : o.fields = l.fields) (dg : o.digest = l'.digest ∧ o.picks = l'.picks)
    (h : Wrote g s o b (m o.party)) (key : pairOf s l' o.party = pairOf s o l'.party) (hon : l'.party ∉ G.corrupt)
    (sp : (∃ name y, f = .batched name y) → b.entry l'.party = codeword l.task.f (m o.party).toCoordinator (G.point l'.party)) :
    Passes g s l' ⟨csOf' l m word, ps⟩ ((f, o.party), pieceAt l m given l'.party f n o.party) := by
  have v := h.piece (h.formed.at (F ▸ e)) (t ▸ c)
  have turn {name z τ} (u : Sealed g s o l'.party (o.tagged name o.party l'.party z) τ) : Sealed g s l' o.party (l'.tagged name o.party l'.party z) τ := by
    unfold Sealed Link.tagged at u ⊢; rwa [key, t', ← t, ← dg.1, ← dg.2]
  cases f <;> cases tg
  · obtain ⟨τ, v, w⟩ := v
    obtain ⟨y, hy⟩ := listed_some (m := m) (word := word) (ps := ps) (List.fst_mem_of_mem_zipIdx e) trivial c
    obtain ⟨n', e', -, -, rfl⟩ := listed_spec hy
    have := turn ((fits_getD w (t ▸ a)).2 hon)
    simp only [Passes, Cut.bytes, hy, Option.elim, h.head F t e' c trivial, pieceAt, v, ← t]
    exact this
  · obtain ⟨τ, v, w⟩ := v
    have u := fits_getD w (t ▸ a)
    have := turn (u.2 hon)
    beta_reduce at this
    rw [sp ⟨_, _, rfl⟩, ← t] at this
    simp only [Passes, pieceAt, v, ← t, List.getD_cons_succ, List.length_append, u.1, Nat.add_sub_cancel, List.take_left',
      List.drop_left', if_true]
    exact this

theorem unpack_nil : ∀ f : Form, unpack f [] = 0
  | [] => rfl
  | x :: f => by
    rw [unpack, List.drop_nil, unpack_nil f, List.take_nil]
    funext k; simp [cat, integer]
theorem symbols_zero (f e : ℕ) : codeword f 0 e = 0 := by funext k; simp [codeword, curve, Finset.sum_apply]
theorem groups_span (t : Task G) (y : Bool × ℕ) : Form.span [(y.1, t.groups y.2)] =
    (ceilDiv (span y).1 (t.f + 1), ceilDiv (span y).2 (t.f + 1)) := by
  obtain ⟨_ | _, c⟩ := y <;> simp [span_one, span, Task.groups, ceilDiv, Nat.div_eq_of_lt]
theorem handed_spread (hb : Batch l.task) (k0 : l.task.slots = 0) (h : Fitted l m) (t : l'.task = l.task) (old : l'.party ∈ l.task.parties) {name y cs}
    (F : l.fields = [.batched name y]) (ne : j ≠ l'.party) :
    l'.received ⟨cs, psOf l m given l'.party⟩ false j = codeword l.task.f (m j).toCoordinator (G.point l'.party) := by
  rw [Link.received, if_neg (not_not.2 (t ▸ k0)), if_neg ne]
  have z : (.batched name y, 0) ∈ l.fields.zipIdx := by simp [F]
  generalize e : List.find? _ _ = r
  rcases r with _ | ⟨⟨f, i⟩, x⟩
  · have out : j ∉ l.task.parties := fun c => by
      simpa using List.find?_eq_none.1 e ((.batched name y, j), pieceAt l m given l'.party (.batched name y) 0 j) (mem_psOf.2 ⟨0, z,
        (mem_sources fun _ e => by cases e).2 ⟨mem_olds.2 c, (List.mem_erase_of_ne ne.symm).2 (mem_olds.2 old)⟩, rfl⟩)
    have : (m j).toCoordinator = 0 := by
      rcases h j with ⟨d, u⟩ | ⟨-, u⟩
      · have v := formed_of_parts u
        obtain ⟨x, u⟩ := one_part (v.1.trans F)
        have := v.2 _ (u ▸ List.mem_singleton_self _)
        rw [show sentForm l j (Field.batched name y, x).1 = [] from if_pos (mt mem_olds.1 out)] at this
        cases this; rw [u]; exact unpack_nil _
      · rw [u]; rfl
    rw [this, symbols_zero]; rfl
  · obtain ⟨n, a, c, u⟩ := mem_psOf.1 (List.mem_of_find?_eq_some e)
    have p := List.find?_some e
    obtain rfl : i = j := (of_decide_eq_true p).1
    dsimp only at a c u
    obtain ⟨rfl, rfl⟩ : f = .batched name y ∧ n = 0 := by simpa [F] using a
    replace c := ((mem_sources fun _ e => by cases e).1 c).1
    have v := at_fits hb h a c
    obtain ⟨x', w⟩ := one_part ((h.formed (mem_olds.1 c)).1.trans F)
    have at' : atN m i 0 = x' := by rw [atN, w]; rfl
    rw [show sentForm l i _ = _ :: _ from if_neg (not_not.2 c), at'] at v
    cases v; rename_i v _
    obtain ⟨v', rfl⟩ := v.values
    have told : (m i).toCoordinator = cut (span y) v' := by rw [w, ← span_one]; exact unpack_pack ..
    subst u
    simp only [Option.elim, pieceAt, Field.piece, t, unpack_append, unpack_pack _, told, groups_span]
    exact symbols_short ..

theorem cuts : Cuts := fun G g l m word given _ hb h w => ⟨csOf' l m word, fun l' t _ F old => ⟨psOf l m given l'.party, cut_formed hb h w t F,
  fun s u ⟨f, y⟩ e => by
    obtain ⟨n, a, v, c, rfl⟩ := listed_spec e
    have := u.head F t a c v
    refine ⟨this, fun w => ?_⟩
    rw [list_eq, Option.mem_def.1 e, Option.elim, this, t]
    cases f <;> first | exact v.elim | exact unpack_pack [] _ | (rw [← t]; exact unpack_pack ..),
  fun f a u c => listed_some a u c,
  fun ⟨⟨f, i⟩, y⟩ e => by
    obtain ⟨n, a, c, u⟩ := mem_psOf.1 e
    dsimp only at a c u; subst u
    have a' := List.fst_mem_of_mem_zipIdx a
    refine ⟨a', fun tg => ?_⟩
    obtain ⟨c, d⟩ := (mem_sources fun _ e => by subst e; cases tg).1 c
    refine ⟨mem_erase.2 ⟨fun e => not_target hb a' (e ▸ d), senders_old hb a' c⟩, ?_⟩
    rintro s o b rfl - t' - F' dg v key hon sp
    exact passes t a c d tg t' F' dg v key hon fun ⟨_, _, e⟩ => sp (by subst e; rfl),
  fun name by' to' f e o w => funext fun j => by
    subst o
    rw [list_eq]
    split_ifs with c
    · obtain ⟨y, hy⟩ := listed_some (m := m) (word := word) (ps := psOf l m given l'.party) (f := .echo name l.task.partyList to' f [])
        (e ▸ List.mem_singleton_self _) trivial (mem_olds.2 c)
      obtain ⟨n, a, -, -, rfl⟩ := listed_spec hy
      obtain rfl : n = 0 := by simpa [e] using a
      obtain ⟨x, u⟩ := one_part ((h.formed c).1.trans e)
      rw [hy, pointsOf, if_neg id, atN, u, t]; rfl
    · rcases u : (⟨csOf' l m word, psOf l m given l'.party⟩ : Cut G).listed j with _ | ⟨F, y⟩
      · rfl
      · obtain ⟨n, a, -, v, -⟩ := listed_spec u
        exact (c (senders_old hb (List.fst_mem_of_mem_zipIdx a) v)).elim,
  fun _ _ k0 e _ ne => handed_spread hb k0 h t old e ne⟩⟩
end MoulinHelped.ByteBlame.Road
