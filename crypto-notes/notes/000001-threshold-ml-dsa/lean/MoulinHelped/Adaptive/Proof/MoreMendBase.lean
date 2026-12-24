import MoulinHelped.Adaptive.Proof.MoreLane
/-! # Pads under a moved stream, and the places of rounds -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {π π' : Table G} {H : Finset (Party G)} {h : Party G} {k k' : ℕ} {p p' : Fin 32 × Fin 4} {c : Vals}

namespace Mend
/-! ## Pads -/
theorem pad_eq (hi : i ∈ H) : padAmong π H i = ∑ a ∈ H.erase i, if i < a then nth (π i a .online) else -nth (π a i .online) := if_pos hi
theorem pad_add : padAmong (π + π') H i = padAmong π H i + padAmong π' H i := by
  let _ := Bad.of (G := G) ∅
  by_cases hi : i ∈ H
  · rw [pad_eq hi, pad_eq hi, pad_eq hi, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, nth_add_fun]
    split_ifs <;> abel
  · simp only [padAmong, padOver, if_neg hi, add_zero]
theorem cut_nth (x : Fin (2 ^ 21) → Twin) : cut (2 ^ 21, 2 ^ 21) (nth x) = nth x := by
  let _ : Bad := ⟨fun _ => False⟩
  rw [← nth_toArc_fun]
  congr 1
  funext a
  simp [toArc, nth]
theorem pad_short : cut (2 ^ 21, 2 ^ 21) (padAmong π H i) = padAmong π H i := by
  by_cases hi : i ∈ H
  · rw [pad_eq hi, ← cutL_apply, map_sum]
    refine sum_congr rfl fun a _ => ?_
    split_ifs
    · exact cut_nth _
    · rw [map_neg, cutL_apply, cut_nth]
  · simp only [padAmong, padOver, if_neg hi]
    rw [← cutL_apply, map_zero]
/-- The move of the stream between j and h. -/
def tug (P : Finset (Party G)) (j h : Party G) (c : Vals) : Table G := @movePads (Bad.of P) G {j, h} .online h (Pi.single j c)
theorem tug_apply (hj : j ∉ P) (ne : j ≠ h) (a b : Party G) : tug P j h c a b .online =
    if a = j ∧ b = h ∧ j < h then toArc c else if a = h ∧ b = j ∧ h < j then -toArc c else 0 := by
  let _ := Bad.of P
  have m (x : Party G) : x ∈ (({j, h} : Finset (Party G)) \ G.corrupt).erase h ↔ x = j := by
    rw [corrupt_of]; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun e => e.2.1.resolve_right e.1, fun e => by rw [e]; exact ⟨ne, .inl rfl, hj⟩⟩
  rw [tug, movePads_apply, moveArc_self]
  simp only [m]
  refine if_ctx_congr ⟨fun e => ⟨e.2.1, e.1, e.2.1 ▸ e.2.2⟩, fun e => ⟨e.2.1, e.1, e.1 ▸ e.2.2⟩⟩ (fun e => by rw [e.1, Pi.single_eq_same]) fun _ =>
    if_ctx_congr ⟨fun e => ⟨e.1, e.2.1, e.2.1 ▸ e.2.2⟩, fun e => ⟨e.1, e.2.1, e.2.1 ▸ e.2.2⟩⟩ (fun e => by rw [e.2.1, Pi.single_eq_same]) fun _ => rfl
theorem tug_away (hh : h ∉ P) {a b : Party G} (e : a ∈ P ∨ b ∈ P) : tug P j h c a b = 0 := by
  let _ := Bad.of P
  funext x
  have m {x : Party G} (e : x ∈ (({j, h} : Finset (Party G)) \ G.corrupt).erase h) : x ∉ P := by
    have := (mem_sdiff.1 (mem_of_mem_erase e)).2
    rwa [corrupt_of] at this
  rw [tug, movePads_apply, moveArc]
  split_ifs with _ q q
  · exact absurd e (not_or.2 ⟨m q.2.1, q.1 ▸ hh⟩)
  · exact absurd e (not_or.2 ⟨q.1 ▸ hh, m q.2.1⟩)
  · rfl
  · rfl
theorem pad_tug (hj : j ∉ P) (hh : h ∈ H) (out : j ∉ H) : padAmong (tug P j h c) (insert j H) j = cut (2 ^ 21, 2 ^ 21) c := by
  let _ := Bad.of P
  have ne : j ≠ h := fun e => out (e ▸ hh)
  rw [pad_eq (mem_insert_self _ _), erase_insert out, sum_eq_single_of_mem h hh fun a _ ah => ?_]
  · rw [tug_apply hj ne, tug_apply hj ne]
    rcases lt_or_gt_of_ne ne with lt | lt
    · rw [if_pos lt, if_pos ⟨rfl, rfl, lt⟩, nth_toArc_fun]
    · rw [if_neg lt.not_gt, if_neg fun e => ne e.1.symm, if_pos ⟨rfl, rfl, lt⟩, nth_neg_fun, neg_neg, nth_toArc_fun]
  · rw [tug_apply hj ne, tug_apply hj ne, if_neg (c := j = j ∧ _) fun e => ah e.2.1, if_neg (c := j = h ∧ _) fun e => ne e.1,
      if_neg (c := a = j ∧ _) fun e => ne e.2.1, if_neg (c := a = h ∧ _) fun e => ah e.1, nth_zero_fun, neg_zero, ite_self]
theorem tug_add (c c' : Vals) : tug P j h c + tug P j h c' = tug P j h (c + c') := by
  rw [tug, tug, tug, ← map_add, ← Pi.single_add]
theorem tug_short (e : cut (2 ^ 21, 2 ^ 21) c = 0) : tug P j h c = 0 := by
  let _ := Bad.of P
  have z : toArc c = 0 := funext fun a => by
    have := congrFun ((nth_toArc_fun c).trans e) a
    simpa [nth] using this
  have z' (a : Party G) : toArc ((Pi.single j c : Party G → Vals) a) = 0 := by
    by_cases q : a = j
    · rw [q, Pi.single_eq_same, z]
    · rw [Pi.single_eq_of_ne q]; rfl
  funext a b x
  simp only [tug, movePads_apply, moveArc, z', neg_zero, ite_self, Pi.zero_apply]
/-- The patch takes the moved stream back. -/
theorem tug_back (hj : j ∉ P) (hh : h ∈ H) (out : j ∉ H) : π + tug P j h c +
    tug P j h (padAmong π (insert j H) j - padAmong (π + tug P j h c) (insert j H) j) = π := by
  have fin : π + (0 : Table G) = π := by funext a b x; simp
  rw [show ∀ a b c : Table G, a + b + c = a + (b + c) from fun a b c => by funext x y u; simp only [Pi.add_apply, add_assoc],
    tug_add, pad_add, pad_tug hj hh out, tug_short, fin]
  rw [sub_add_cancel_left, ← sub_eq_add_neg, ← cutL_apply, map_sub, cutL_apply, cutL_apply]
  funext a
  simp only [cut, Pi.sub_apply, Pi.zero_apply]
  split_ifs <;> simp
theorem pad_pair (ne : i ≠ j) : padAmong π {i, j} i = if i < j then nth (π i j .online) else -nth (π j i .online) := by
  rw [pad_eq (mem_insert_self _ _), erase_insert (by simpa using ne), sum_singleton]
theorem pad_anti (out : j ∉ H) : padAmong π (insert j H) j = -∑ i ∈ H, padAmong π {i, j} i := by
  rw [pad_eq (mem_insert_self _ _), erase_insert out, ← sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  have ne : a ≠ j := fun e => out (e ▸ ha)
  rw [pad_pair ne]
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [if_neg lt.not_gt, if_pos lt]
  · rw [if_pos lt, if_neg lt.not_gt, neg_neg]
theorem nth_inj {x y : Fin (2 ^ 21) → Twin} (e : nth x = nth y) : x = y := funext fun a => by simpa [nth] using congrFun e a

/-! ## Places -/
theorem roster_at (ro : Roster w) (hC : C ∈ crowds w) : (crowds w)[C.no]? = some C := by
  obtain ⟨no, e⟩ := List.getElem?_of_mem hC
  rw [(ro.one no C e).1, e]
/-- Party i has made its step on d. -/
def Trod (z : Stand G) (i : Party G) (d : Transcript G) : Prop := ∃ C ∈ crowds z.w, Stepped z.s C i d
theorem Trod.at (h : Neat g z) (st : Trod z i d) (hC : C ∈ crowds z.w) (under : C.Under d) : Stepped z.s C i d := by
  obtain ⟨C', hC', st⟩ := st
  rwa [h.roster.apart C hC C' hC' d under (st.round h hC').1.under] at st
theorem Trod.link (h : Neat g z) (st : Trod z i d) : d ∈ z.links.map (·.1) := let ⟨_, hC, st⟩ := st; (st.round h hC).2.2.1
theorem at_inj (h : Lane g Sx Sp ω D z n who l) (a : At z n k p d) (a' : At z n k p d') (st : Trod z i d) (st' : Trod z i d') : d' = d := by
  obtain ⟨C, hC, r, e, y, hy, yk⟩ := a
  obtain ⟨C', hC', r', e', y', hy', yk'⟩ := a'
  have no := (h.recs.2 _ y hy).2 _ y' hy' (yk'.trans yk.symm)
  obtain rfl : C' = C := Option.some.inj ((roster_at h.neat.roster hC').symm.trans (no ▸ roster_at h.neat.roster hC))
  exact h.neat.place_inj hC (st.at h.neat hC r.under) (st'.at h.neat hC r'.under) (e'.trans e.symm)
theorem at_unique (ro : Roster z.w) (a : At z n k p d) (a' : At z n k' p' d) : k' = k ∧ p' = p := by
  obtain ⟨C, hC, r, e, y, hy, yk⟩ := a
  obtain ⟨C', hC', r', e', y', hy', yk'⟩ := a'
  obtain rfl := ro.apart C hC C' hC' d r.under r'.under
  cases hy.symm.trans hy'
  exact ⟨yk'.symm.trans yk, e'.symm.trans e⟩
theorem record_of (h : Lane g Sx Sp ω D z n who l) (hC : C ∈ crowds z.w) : ∃ y, n.moved[C.no]? = some y := by
  have lt := (List.getElem?_eq_some_iff.1 (roster_at h.neat.roster hC)).1
  rw [crowds, List.length_mapIdx, ← h.recs.1] at lt
  exact ⟨_, List.getElem?_eq_getElem lt⟩
theorem find_crowd (ro : Roster w) (hC : C ∈ crowds w) (under : C.Under d) : (crowds w).find? (·.Under d) = some C := by
  obtain ⟨C', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun C : Crowd G => decide (C.Under d)) |>.2 ⟨C, hC, decide_eq_true under⟩)
  rw [e, ro.apart C hC C' (List.mem_of_find?_eq_some e) d under (by simpa using List.find?_some e)]
theorem linkAt_eq (h : Neat g z) (m : (d, π) ∈ z.links) : linkAt z d = π := by
  have key (L : Links G) (nd : (L.map (·.1)).Nodup) (m : (d, π) ∈ L) : L.lookup d = some π := by
    induction L with
    | nil => cases m
    | cons y L ih =>
      obtain ⟨e, x⟩ := y
      rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.1 m with q | q
      · cases q; simp
      · have ne : d ≠ e := fun r => nd.1 (r ▸ List.mem_map_of_mem (f := (·.1)) q)
        rw [List.lookup_cons, beq_false_of_ne ne]; exact ih nd.2 q
  rw [linkAt, key _ h.links.1 m]; rfl
theorem closer_all (h : Closer D s i d) : ∀ a ∈ d.task.signers \ D, s.Marked a d := fun a ha => (List.dropWhile_sublist _).subset (h.2 a ha)
theorem closer_mono (h : Closer D s i d) (sub : D ⊆ D') : Closer D' s i d := ⟨h.1, fun a ha => h.2 a (sdiff_subset_sdiff subset_rfl sub ha)⟩
theorem shut_mono (h : Shut D z d) (sub : D ⊆ D') : Shut D' z d := ⟨h.1, fun a ha => h.2 a (sdiff_subset_sdiff subset_rfl sub ha)⟩
theorem sdiff_out {S : Finset (Party G)} (out : j ∉ S) : S \ insert j P = S \ P := by
  ext a; simp only [mem_sdiff, mem_insert, not_or]
  exact ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, fun q => out (q ▸ e.1), e.2⟩⟩
theorem mem_split {S : Finset (Party G)} (h : i ∈ S \ P) : i = j ∨ i ∈ S \ insert j P := by
  by_cases e : i = j
  · exact .inl e
  · exact .inr (mem_sdiff.2 ⟨(mem_sdiff.1 h).1, fun q => (mem_insert.1 q).elim e (mem_sdiff.1 h).2⟩)
theorem round_left (r : Round C d) (fit : G.Fit) (bears : G.Bears D) (ro : Roster w) (hC : C ∈ crowds w) : (d.task.signers \ D).Nonempty :=
  letI := Bad.of D; r.under.t ▸ signers_left fit bears ro hC r.short.1.1
theorem bend_eq : bend P j zf nf ω d = if j ∈ d.task.signers ∧ (zf.s.Marked j d ∨ Shut (insert j P) zf d) then
    (d.task.signers \ insert j P).min.elim 0 fun h => tug P j h (free P j zf nf ω d - padAmong (linkAt zf d) (insert j (d.task.signers \ insert j P)) j)
    else 0 := rfl
end Mend
end MoulinHelped.Adaptive.More
