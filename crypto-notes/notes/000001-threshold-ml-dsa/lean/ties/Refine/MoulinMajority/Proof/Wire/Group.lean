import Refine.MoulinCore.Proof.Secret
import Refine.MoulinMajority.Proof.Open.Math
import Refine.MoulinMajority.Proof.Wire.Tasks
import Rust.MoulinMajority.Funs.Group
import Rust.Std.SpecLoop
open Common
/-! # group.rs -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : MoulinMajority.Setup} {t : MoulinMajority.Task G} {g : group.Group} {j : MoulinMajority.Party G}

@[step] theorem span_spec (a b : Usize) (h : a.val ≤ b.val) : group.span a b ⦃ r => nats r.val = List.range' a.val (b.val - a.val) ⦄ := by
  unfold group.span group.span_loop
  step as ⟨i, hi⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => a.val ≤ k ∧ nats r.val = List.range' a.val (k - a.val)) _ a b _ h
    ⟨le_rfl, by simp [nats]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have l : s.val.length = i.val - a.val := by simpa using congrArg List.length h2
    simp only [group.span_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ho, nats_append, h2, show i.val + 1 - a.val = (i.val - a.val) + 1 by omega, List.range'_concat]
    simp [nats]; omega
  · rintro it it' s e ⟨-, h2⟩
    simp only [group.span_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
/-- The last position of p in the list, or the length. -/
def lastAt (l : List ℕ) (p : ℕ) : ℕ := (List.range l.length).foldl (fun a i => if l.getD i 0 = p then i else a) l.length
theorem lastAt_aux (l : List ℕ) (p d : ℕ) : ∀ n, let r := (List.range n).foldl (fun a i => if l.getD i 0 = p then i else a) d
    (r = d ∧ ∀ i < n, l.getD i 0 ≠ p) ∨ (r < n ∧ l.getD r 0 = p)
  | 0 => .inl ⟨rfl, by simp⟩
  | n + 1 => by
    have := lastAt_aux l p d n
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢
    split
    · exact .inr ⟨by omega, ‹_›⟩
    · rcases this with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨a, fun i hi => by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl; exacts [b i h, ‹¬ _›]⟩
      · exact .inr ⟨by omega, b⟩
theorem lastAt_eq {l : List ℕ} (h : l.Nodup) (p : ℕ) : lastAt l p = l.idxOf p := by
  rcases lastAt_aux l p l.length l.length with ⟨a, b⟩ | ⟨a, b⟩
  · rw [show lastAt l p = _ from a, List.idxOf_eq_length fun m => ?_]
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
    exact b i hi (by rw [List.getD_eq_getElem _ _ hi, e])
  · change lastAt l p < _ at a; change l.getD (lastAt l p) 0 = p at b
    rw [List.getD_eq_getElem _ _ a] at b
    exact ((congrArg l.idxOf b).symm.trans (h.idxOf_getElem _ a)).symm
theorem lastAt_lt {l : List ℕ} {p : ℕ} : lastAt l p < l.length ↔ p ∈ l := by
  rcases lastAt_aux l p l.length l.length with ⟨a, b⟩ | ⟨a, b⟩
  · rw [show lastAt l p = _ from a]
    refine iff_of_false (lt_irrefl _) fun m => ?_
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
    exact b i hi (by rw [List.getD_eq_getElem _ _ hi, e])
  · change lastAt l p < _ at a; change l.getD (lastAt l p) 0 = p at b
    rw [List.getD_eq_getElem _ _ a] at b
    exact iff_of_true a (b ▸ List.getElem_mem a)
theorem nats_getD {ty} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l).getD i 0 = l[i].val := by
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem nats_take {ty} (l : List (UScalar ty)) (n : ℕ) : nats (l.take n) = (nats l).take n := List.map_take ..
theorem nats_at {ty} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) : (nats l)[i]? = some l[i].val := by simp [nats, h]
theorem position_last (l : Slice Usize) (p : Usize) : group.position l p ⦃ r => r.val = lastAt (nats l.val) p.val ⦄ := by
  unfold group.position group.position_loop
  refine spec_mono (fold_loop _ (fun x : Usize => x.val) (fun a i => if (nats l.val).getD i 0 = p.val then i else a) (fun _ _ => True)
    0#usize l.len l.len (by simp) trivial ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e _
    simp only [group.position_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    rw [nats_getD _ (by simpa using hi), ← show y = l.val[i.val]'(by simpa using hi) by simp [hy]]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (congrArg UScalar.val ‹y = p›)]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun u => ‹¬ _› (UScalar.eq_of_val_eq u)]⟩
  · intro it it' x e
    simp only [group.position_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · simpa [lastAt, List.range_eq_range'] using h.1
@[step] theorem position_spec (l : Slice Usize) (p : Usize) (h : (nats l.val).Nodup) :
    group.position l p ⦃ r => r.val = (nats l.val).idxOf p.val ⦄ := spec_mono (position_last l p) fun _ e => e.trans (lastAt_eq h _)
@[step] theorem has_spec (l : Slice Usize) (p : Usize) : group.has l p ⦃ r => r = true ↔ p.val ∈ nats l.val ⦄ := by
  unfold group.has
  refine spec_bind (position_last l p) fun r e => (spec_ok _).2 ?_
  rw [← lastAt_lt, ← e]; simp
@[step] theorem without_spec (l : Slice Usize) (p : Usize) : group.without l p ⦃ r => nats r.val = (nats l.val).filter (· ≠ p.val) ⦄ := by
  unfold group.without group.without_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = ((nats l.val).take k).filter (· ≠ p.val)) _ 0#usize l.len _ (by simp)
    (by simp [nats]) ?_ ?_
  · intro i it it' s hi e h2
    have hi' : i.val < l.val.length := by simpa using hi
    have n : s.val.length ≤ i.val := by
      have := congrArg List.length h2
      have := List.length_filter_le (fun x => decide (x ≠ p.val)) ((nats l.val).take i.val)
      simp at *; omega
    have t : (nats l.val).take (i.val + 1) = (nats l.val).take i.val ++ [l.val[i.val].val] := by rw [List.take_add_one, nats_at hi']; rfl
    simp only [group.without_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    have ey : y = l.val[i.val] := by simp [hy]
    split
    · step as ⟨z, hz⟩
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      have : y.val ≠ p.val := by scalar_tac
      rw [ho, nats_append, h2, t, List.filter_append, show z = l.val[i.val] by simp [hz], ← ey]; simp [nats, this]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have : y.val = p.val := by scalar_tac
      rw [h2, t, List.filter_append, ← ey]; simp [this]
  · intro it it' s e h2
    simp only [group.without_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp)]⟩
theorem vec_clone' {T : Type} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone c v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun _ _ => h _)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem to_vec' {T : Type} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec c s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec c s fun _ _ => h _)
  simp [e]
theorem group_clone (g : group.Group) : group.Group.Insts.CoreCloneClone.clone g = ok g := by
  simp [group.Group.Insts.CoreCloneClone.clone, group.Kind.Insts.CoreCloneClone.clone, vec_clone, vec_clone' core.clone.CloneUsize fun _ => rfl,
    Std.lift]
theorem kind_eq (a b : group.Kind) : group.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [group.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Discriminant.read_discriminant, group.Kind.read_discriminant]

theorem weight_form (b : Bool) (s : Finset (MoulinMajority.Party G)) (x : MoulinMajority.Party G → ℕ) (a : ℕ) :
    (∏ i ∈ s, (x i : ZMod (MoulinMajority.modulus b))) * (∏ i ∈ s, ((x i : ZMod (MoulinMajority.modulus b)) - a))⁻¹ =
      ∏ i ∈ s, half b ((((0 : ℕ) : MoulinMajority.Twin) - x i) * ((a : MoulinMajority.Twin) - x i)⁻¹) := by
  have key {K : Type} [_root_.Field K] : (∏ i ∈ s, (x i : K)) * (∏ i ∈ s, ((x i : K) - a))⁻¹ =
      ∏ i ∈ s, (((0 : ℕ) : K) - x i) * ((a : K) - x i)⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← neg_sub (x i : K) a, inv_neg]; simp
  cases b
  · exact key (K := Moulin.Fp)
  · exact key (K := Fq)

namespace GroupIs
variable (h : GroupIs g t)
include h
theorem old_length : g.old.val.length = t.partyList.length := by simpa using congrArg List.length h.old
theorem new_length : g.new.val = t.receiverList.length := by rw [h.new, MoulinMajority.Task.receiverList, Finset.length_sort]
theorem joining_length : g.joining.val.length = t.receiverList.length := by simpa using congrArg List.length h.joining
theorem size_spec : g.size ⦃ r => r.val = (partyList t).length ⦄ := by
  have := h.old_length; have := h.new_length; have := h.sound.size_le; have := h.sound.max
  unfold group.Group.size
  simp only [partyList, List.length_append] at *
  step as ⟨r, e⟩
  simp at e; omega
theorem olds_spec : g.olds ⦃ r => nats r.val = placesOf t t.partyList ⦄ := by
  unfold group.Group.olds
  refine spec_mono (span_spec _ _ (by simp)) fun r e => ?_
  rw [e, h.sound.places_olds, List.range_eq_range']; simp [h.old_length]
theorem news_spec : g.news ⦃ r => nats r.val = placesOf t t.receiverList ⦄ := by
  unfold group.Group.news
  refine spec_bind h.size_spec fun n hn => ?_
  have := h.old_length
  simp only [partyList, List.length_append] at hn
  refine spec_mono (span_spec _ _ (by simp; omega)) fun r e => ?_
  rw [e, h.sound.places_news]; simp [*]
theorem rounders_spec : g.rounders ⦃ r => nats r.val = placesOf t (t.rounders.sort (· ≤ ·)) ⦄ := by
  have a := h.sound.olds_pos; have b := h.sound.olds_le; have := h.sound.max; have f := h.f; have k := h.sound.keepers_ge
  have l : g.holders.val.length = #t.signers := by simpa [placesOf] using congrArg List.length h.holders
  unfold group.Group.rounders
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨s, hs, _⟩
  refine spec_mono (to_vec' _ (fun _ => rfl) s) fun r e => ?_
  rw [e, hs, List.slice_zero_j, nats_take, h.holders, keepers_sort, rounders_sort, placesOf, placesOf, ← List.map_take, List.take_take]
  congr 2; omega
theorem dealers_spec : g.dealers ⦃ r => nats r.val = placesOf t t.dealers ⦄ := by
  unfold group.Group.dealers
  have n := h.new
  split
  · refine spec_mono h.olds_spec fun r e => ?_
    have : t.receivers ≠ ∅ := fun u => by rw [u, Finset.card_empty] at n; scalar_tac
    rw [e]; cases t <;> first | rfl | exact absurd rfl this
  · refine spec_mono h.rounders_spec fun r e => ?_
    have : t.receivers = ∅ := Finset.card_eq_zero.1 (by scalar_tac)
    rw [e, rounders_sort]
    cases t with
    | reshare S k ρ => exact absurd rfl ((MoulinMajority.new_eq_empty h.sound.task).1 this S k ρ)
    | _ => rfl
theorem point_spec (p : Usize) : g.point p ⦃ r => r.val = ((partyList t)[p.val]?.map G.point).getD 0 ⦄ := by
  have a := h.old_length; have b := h.joining_length
  unfold group.Group.point
  dsimp only
  split
  · have hp : p.val < g.old.val.length := by scalar_tac
    step as ⟨r, e⟩
    have := congrArg (·[p.val]?) h.old
    simp only [nats_at hp, List.getElem?_map] at this
    rw [partyList, List.getElem?_append_left (by omega), ← this, e]; simp
  · have hp : g.old.val.length ≤ p.val := by scalar_tac
    refine spec_bind h.size_spec fun n hn => ?_
    simp only [partyList, List.length_append] at hn
    split
    · step as ⟨i, hi⟩
      have hq : i.val < g.joining.val.length := by scalar_tac
      step as ⟨r, e⟩
      have := congrArg (·[i.val]?) h.joining
      simp only [nats_at hq, List.getElem?_map] at this
      rw [partyList, List.getElem?_append_right (by omega), ← a, show p.val - g.old.val.length = i.val by scalar_tac, ← this, e]; simp
    · rw [spec_ok, List.getElem?_eq_none (by simp [partyList]; scalar_tac)]; rfl
theorem point_party {p : Usize} (hj : j ∈ partyList t) (e : p.val = placeOf t j) : g.point p ⦃ r => r.val = G.point j ⦄ := spec_mono (h.point_spec p) fun r u => by rw [u, e, party_at hj]; rfl
theorem points_spec {ps : Slice Usize} {l : List (MoulinMajority.Party G)} (hl : l ⊆ partyList t) (e : nats ps.val = placesOf t l) :
    g.points ps ⦃ r => nats r.val = l.map G.point ⦄ := by
  have n : ps.val.length = l.length := by simpa [placesOf] using congrArg List.length e
  unfold group.Group.points group.Group.points_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => nats r.val = (l.take k).map G.point) _ 0#usize ps.len _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' s hi u h2
    have hi' : i.val < ps.val.length := by simpa using hi
    have m : s.val.length ≤ i.val := by have := congrArg List.length h2; simp at this; omega
    have := ps.property
    simp only [group.Group.points_loop.body, u, bind_tc_ok]
    step as ⟨y, hy⟩
    have ey : y.val = placeOf t l[i.val] := by
      have := congrArg (·[i.val]?) e
      simp only [nats_at hi', placesOf, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hi')] at this
      simpa [hy] using this
    refine spec_bind (h.point_party (hl (List.getElem_mem _)) ey) fun z hz => ?_
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, nats_append, h2, List.take_succ_eq_append_getElem (n ▸ hi'), List.map_append]; simp [nats, hz]
  · intro it it' s u h2
    simp only [group.Group.points_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp [n])]⟩
theorem number_val (p : Usize) : g.number p ⦃ r => bytes r.val =
    MoulinMajority.le 2 (((partyList t)[p.val]?.map G.point).getD 0 + if p.val < t.partyList.length then 0 else 128) ⦄ := by
  have a := h.old_length
  unfold group.Group.number
  refine spec_bind (h.point_spec p) fun x hx => ?_
  step as ⟨y, hy⟩
  rw [← hx, ← a]
  by_cases c : p < alloc.vec.Vec.len g.old
  · simp only [c, if_true, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [if_pos (by scalar_tac)]; exact (u16_to_le z).trans (congrArg (Rust.le 2) (by scalar_tac))
  · simp only [c, if_false, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [if_neg (by scalar_tac)]; exact (u16_to_le z).trans (congrArg (Rust.le 2) (by scalar_tac))
theorem number_spec {p : Usize} (hj : j ∈ partyList t) (e : p.val = placeOf t j) :
    g.number p ⦃ r => bytes r.val = MoulinMajority.le 2 (t.number j) ⦄ := by
  refine spec_mono (h.number_val p) fun r u => ?_
  rw [u, e, party_at hj, MoulinMajority.Task.number]
  have d := fun u : j ∈ t.parties => Finset.disjoint_left.1 (MoulinMajority.disjoint_old_new h.sound.task) u
  have := mem_partiesOf.1 hj
  by_cases o : j ∈ t.parties
  · rw [if_pos ((h.sound.place_old hj).2 o), if_neg (d o)]; rfl
  · rw [if_neg (mt (h.sound.place_old hj).1 o), if_pos (this.resolve_left o), add_comm]; rfl
/-- At the place of a follower, number gives two bytes of no meaning. -/
theorem number_any (p : Usize) : g.number p ⦃ _ => True ⦄ := spec_mono (h.number_val p) fun _ _ => trivial
theorem part_spec {p : Usize} (hj : j ∈ partyList t) (e : p.val = placeOf t j) : g.part p ⦃ r => bytes r.val = t.part j ⦄ := by
  unfold group.Group.part
  refine spec_bind (h.number_spec hj e) fun a ha => ?_
  have n := h.new
  by_cases c : g.new > 0#usize
  · simp only [c, if_true, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    rw [hr, MoulinMajority.Task.part, if_neg fun u => by rw [u, Finset.card_empty] at n; scalar_tac, ← ha, hs]; simp
  · simp only [c, if_false, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    rw [hr, MoulinMajority.Task.part, if_pos (Finset.card_eq_zero.1 (by scalar_tac)), hs, List.slice_zero_j, bytes_take, to_slice_val, ha]; rfl
theorem partners_val (p : Usize) : g.partners p ⦃ r => nats r.val = if t.slots ≠ 0 ∨ p.val ∈ placesOf t t.dealers then
    (List.range (partyList t).length).filter (· ≠ p.val) else placesOf t t.dealers ⦄ := by
  have k := h.k
  have all : (do
      let i ← group.Group.size g
      let v ← group.span 0#usize i
      group.without v.deref p) ⦃ r => nats r.val = (List.range (partyList t).length).filter (· ≠ p.val) ⦄ := by
    refine spec_bind h.size_spec fun n hn => spec_bind (span_spec _ _ (by simp)) fun v hv => spec_mono (without_spec _ _) fun r e => ?_
    rw [e, deref_val, hv, List.range_eq_range']; simp [hn]
  unfold group.Group.partners
  refine spec_bind h.dealers_spec fun d hd => ?_
  by_cases c : g.k > 0#usize
  · rw [if_pos c, if_pos (.inl (by scalar_tac))]; exact all
  · rw [if_neg c]
    refine spec_bind (has_spec _ _) fun b hb => ?_
    rw [deref_val, hd] at hb
    split
    · rw [if_pos (.inr (hb.1 ‹_›))]; exact all
    · rw [spec_ok, if_neg (by rintro (u | u); exacts [u (by scalar_tac), ‹¬ _› (hb.2 u)]), hd]
theorem partners_spec {p : Usize} (hj : j ∈ partyList t) (e : p.val = placeOf t j) :
    g.partners p ⦃ r => nats r.val = placesOf t (t.partners j) ⦄ := by
  refine spec_mono (h.partners_val p) fun r u => ?_
  simp only [u, e, placeOf_mem hj, MoulinMajority.Task.partners]
  by_cases c : j ∈ t.dealers ∨ t.slots ≠ 0
  · rw [if_pos c.symm, if_pos c, ← h.sound.places_all, placesOf_erase (fun _ x => x) h.sound.nodup hj]; rfl
  · rw [if_neg (c ∘ Or.symm), if_neg c, List.erase_of_not_mem fun m => c (.inl m)]
theorem partners_any (p : Usize) : g.partners p ⦃ r => ∀ x ∈ nats r.val, x < (partyList t).length ⦄ := by
  refine spec_mono (h.partners_val p) fun r u x hx => ?_
  rw [u] at hx
  split at hx
  · exact List.mem_range.1 (List.mem_filter.1 hx).1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; exact placeOf_lt (dealers_sub hj)
/-- The weight at 0 of party j among the parties ls of one committee. -/
theorem weight_spec {F : Type} {I : field.Scalar F} {b : Bool} (L : Laws I (MoulinMajority.modulus b)) {ps : Slice Usize} {ls : List (MoulinMajority.Party G)}
    (hn : ls.Nodup) (hs : ls ⊆ t.partyList ∨ ls ⊆ t.receiverList) (e : nats ps.val = placesOf t ls) {p : Usize} (hj : j ∈ partyList t)
    (ep : p.val = placeOf t j) : group.Group.weight I g ps p ⦃ r => L.good r ∧ L.val r = half b (MoulinMajority.weightIn ls.toFinset j) ⦄ := by
  have hl : ls ⊆ partyList t := fun x hx => hs.elim (fun u => List.mem_append_left _ (u hx)) fun u => List.mem_append_right _ (u hx)
  have n : ps.val.length = ls.length := by simpa [placesOf] using congrArg List.length e
  have small (x : U8) : (do let i ← Std.lift (UScalar.hcast .I64 x); I.small i) ⦃ r => L.good r ∧ L.val r = (x.val : ZMod (MoulinMajority.modulus b)) ⦄ := by
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)) fun i hi => ?_
    exact spec_mono (L.small i) fun r u => ⟨u.1, by rw [u.2, hi]; simp⟩
  unfold group.Group.weight
  refine spec_bind (has_spec _ _) fun c hc => ?_
  rw [e, ep, placeOf_mem hj] at hc
  split
  · have hm : j ∈ ls := hc.1 ‹_›
    refine spec_bind (h.point_party hj ep) fun x hx => ?_
    rw [← LawfulMonad.bind_assoc]
    refine spec_bind (small x) fun a ⟨ga, ea⟩ => spec_bind L.one fun o ⟨go, eo⟩ => spec_bind L.one fun o' ⟨go', eo'⟩ => ?_
    refine spec_bind (Pₘ := fun s : F × F => L.good s.1 ∧ L.good s.2 ∧
      L.val s.1 = ((ls.filter (· ≠ j)).map fun i => (G.point i : ZMod (MoulinMajority.modulus b))).prod ∧
      L.val s.2 = ((ls.filter (· ≠ j)).map fun i => (G.point i : ZMod (MoulinMajority.modulus b)) - G.point j).prod) ?_ fun s ⟨g1, g2, e1, e2⟩ => ?_
    · unfold group.Group.weight_loop
      refine index_loop _ (fun k (s : F × F) => L.good s.1 ∧ L.good s.2 ∧
        L.val s.1 = (((ls.take k).filter (· ≠ j)).map fun i => (G.point i : ZMod (MoulinMajority.modulus b))).prod ∧
        L.val s.2 = (((ls.take k).filter (· ≠ j)).map fun i => (G.point i : ZMod (MoulinMajority.modulus b)) - G.point j).prod) _ 0#usize ps.len _
        (by simp) ⟨go, go', by simpa, by simpa⟩ ?_ ?_
      · rintro i it it' ⟨u, v⟩ hi w ⟨g1, g2, e1, e2⟩
        have hi' : i.val < ps.val.length := by simpa using hi
        have ey : ps.val[i.val].val = placeOf t ls[i.val] := by
          have := congrArg (·[i.val]?) e
          simpa only [nats_at hi', placesOf, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hi'), Option.map_some, Option.some.injEq] using this
        simp only [group.Group.weight_loop.body, w, bind_tc_ok]
        step as ⟨y, hy⟩
        rw [List.take_succ_eq_append_getElem (n ▸ hi'), List.filter_append]
        split
        · have ne : ls[i.val] ≠ j := fun u => by
            have : y.val = p.val := by rw [hy, ey, ep, u]
            scalar_tac
          step as ⟨z, hz⟩
          refine spec_bind (h.point_party (hl (List.getElem_mem _)) (hz ▸ ey)) fun x' hx' => ?_
          rw [← LawfulMonad.bind_assoc]
          refine spec_bind (small x') fun q ⟨gq, eq⟩ => spec_bind (L.mul _ _ g1 gq) fun a1 ⟨ga1, ea1⟩ =>
            spec_bind (L.sub _ _ gq ga) fun d ⟨gd, ed⟩ => spec_bind (L.mul _ _ g2 gd) fun b1 ⟨gb1, eb1⟩ => (spec_ok _).2 ⟨_, rfl, ga1, gb1, ?_, ?_⟩
          · dsimp only at e1 ⊢; simp [ea1, e1, eq, hx', ne]
          · dsimp only at e2 ⊢; simp [eb1, e2, ed, eq, ea, hx, hx', ne]
        · have eq : ls[i.val] = j := placeOf_inj (hl (List.getElem_mem _)) (by rw [← ey, ← ep, ← hy]; scalar_tac)
          exact (spec_ok _).2 ⟨_, rfl, g1, g2, by simpa [eq] using e1, by simpa [eq] using e2⟩
      · rintro it it' ⟨u, v⟩ w hs
        simp only [group.Group.weight_loop.body, w, bind_tc_ok]
        rw [List.take_of_length_le (by simp [n])] at hs
        exact (spec_ok _).2 ⟨_, rfl, hs⟩
    · refine spec_bind (L.inv _ g2) fun v ⟨testVal, ev⟩ => spec_mono (L.mul _ _ g1 testVal) fun r ⟨gr, er⟩ => ⟨gr, ?_⟩
      rw [er, ev, e1, e2, MoulinMajority.weightIn, if_pos (List.mem_toFinset.2 hm), MoulinMajority.weight, map_prod,
        ← List.prod_toFinset _ (hn.filter _), ← List.prod_toFinset _ (hn.filter _),
        show (ls.filter (· ≠ j)).toFinset = ls.toFinset.erase j by ext; simp [and_comm]]
      convert weight_form b _ G.point (G.point j)
  · rw [MoulinMajority.weightIn, if_neg fun u => ‹¬ _› (hc.2 (List.mem_toFinset.1 u)), map_zero]; exact L.zero
omit h in
theorem weight_out {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {ps : Slice Usize} {p : Usize} (hp : p.val ∉ nats ps.val) :
    group.Group.weight I g ps p ⦃ r => L.good r ∧ L.val r = 0 ⦄ := by
  unfold group.Group.weight
  refine spec_bind (has_spec _ _) fun c hc => ?_
  rw [if_neg fun u => hp (hc.1 u)]; exact L.zero
theorem committed_spec : g.committed ⦃ r => GroupIs r t.afterCommit ⦄ := by
  unfold group.Group.committed
  have k := h.k
  split
  · rw [group_clone, spec_ok]
    have : t.slots = 0 := by scalar_tac
    have : t.afterCommit = t := by
      rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | rfl | cases this
    rwa [this]
  · have k0 : t.slots ≠ 0 := by scalar_tac
    obtain ⟨S, key, K, k', w, rfl⟩ : ∃ S key K k w, t = .batch S key ⟨K, k + 1, w⟩ := by
      rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact ⟨_, _, _, _, _, rfl⟩ | exact absurd rfl k0
    refine spec_bind (h.points_spec (l := (MoulinMajority.Task.signers (.batch S key ⟨K, k' + 1, w⟩)).sort (· ≤ ·)) ?_ (by simpa using h.holders)) fun o ho => ?_
    · rw [keepers_sort]; exact fun x hx => List.mem_append_left _ (List.mem_of_mem_take hx)
    refine spec_bind (span_spec _ _ (by simp)) fun v hv => (spec_ok _).2 ⟨h.sound.after, rfl, ho, rfl, h.f, rfl, rfl, ?_, by simp [nats, MoulinMajority.Task.receiverList, MoulinMajority.Task.afterCommit, MoulinMajority.Task.receivers]⟩
    refine hv.trans (Eq.trans ?_ h.sound.after.places_olds.symm)
    have := congrArg List.length ho
    rw [List.range_eq_range']; simp at this ⊢; simp [this, MoulinMajority.Task.partyList, MoulinMajority.Task.afterCommit, MoulinMajority.Task.parties]
end GroupIs
end Refine.Moulin
