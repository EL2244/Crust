import Refine.SeedEngine.Proof.Draw.TensBase
import Refine.SeedEngine.Proof.Draw.Order
/-! # The held sets by rising weight -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit

/-- The sets with the weight a, and the number of those with a smaller weight. -/
def group (L : List draw.Held) (a : ℕ) : List draw.Held := L.filter (·.short.val = a)
def under (L : List draw.Held) (a : ℕ) : ℕ := ((List.range a).flatMap (group L)).length

variable {L : List draw.Held}
theorem under_succ (a : ℕ) : under L (a + 1) = under L a + (group L a).length := by
  simp [under, List.range_succ]
theorem under_le {a b : ℕ} (h : a ≤ b) : under L a ≤ under L b := by
  induction h with
  | refl => rfl
  | step _ ih => rw [under_succ]; omega
theorem groups_perm (h : ∀ x ∈ L, x.short.val < 1021) : ((List.range 1021).flatMap (group L)).Perm L :=
  perm_groups L (·.short.val) _ List.nodup_range fun x hx => List.mem_range.2 (h x hx)
theorem group_take {i : ℕ} (hi : i < L.length) (a : ℕ) :
    group (L.take (i + 1)) a = group (L.take i) a ++ if L[i].short.val = a then [L[i]] else [] := by
  rw [group, List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append]
  split <;> simp [group, *]
theorem group_split (i a : ℕ) : group L a = group (L.take i) a ++ group (L.drop i) a := by
  rw [group, group, group, ← List.filter_append, List.take_append_drop]
theorem group_le (i a : ℕ) : (group (L.take i) a).length ≤ (group L a).length := by
  rw [group_split (L := L) i a, List.length_append]; omega
theorem group_next {i : ℕ} (hi : i < L.length) : (group (L.take i) L[i].short.val).length < (group L L[i].short.val).length ∧
    (group L L[i].short.val)[(group (L.take i) L[i].short.val).length]! = L[i] := by
  have e := group_split (L := L) (i + 1) L[i].short.val
  rw [group_take hi, if_pos rfl] at e
  generalize group (L.take i) L[i].short.val = x at e ⊢
  rw [e]
  simp
theorem laid_eq (out : List draw.Held) (h : ∀ a < 1021, ∀ t < (group L a).length, out[under L a + t]! = (group L a)[t]!) :
    ∀ m ≤ 1021, ∀ p < under L m, out[p]! = ((List.range m).flatMap (group L))[p]! := by
  intro m
  induction m with
  | zero => intro _ p hp; simp [under] at hp
  | succ m ih =>
    intro hm p hp
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [under_succ] at hp
    by_cases c : p < under L m
    · rw [ih (by omega) p c, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
    · have := h m (by omega) (p - under L m) (by omega)
      rw [show under L m + (p - under L m) = p by omega] at this
      rw [this, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by unfold under at c; omega)]
      rfl
theorem laid_all (out : List draw.Held) (h : ∀ a < 1021, ∀ t < (group L a).length, out[under L a + t]! = (group L a)[t]!)
    {m : ℕ} (hm : m ≤ 1021) (hl : out.length = under L m) : out = (List.range m).flatMap (group L) :=
  List.ext_getElem hl fun j h1 h2 => by
    have := laid_eq out h m hm j h2
    rwa [getElem!_pos out j h1, getElem!_pos _ j h2] at this
theorem set_get {T : Type} [Inhabited T] (l : List T) (i : ℕ) (x : T) (h : i < l.length) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem count_spec (held : Slice draw.Held) (h : ∀ x ∈ held.val, x.short.val < 1021) (next : alloc.vec.Vec Usize)
    (hn : next.val = List.replicate 1022 0#usize) :
    draw.tens.sorted_loop0 ⟨0#usize, Slice.len held⟩ held next ⦃ r => r.val.length = 1022 ∧ (r.val[0]!).val = 0 ∧
      ∀ a < 1021, (r.val[a + 1]!).val = (group held.val a).length ⦄ := by
  unfold draw.tens.sorted_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec Usize) => r.val.length = 1022 ∧ (r.val[0]!).val = 0 ∧
      ∀ a < 1021, (r.val[a + 1]!).val = (group (held.val.take i) a).length) _ _ _ _ (by simp)
    ⟨by rw [hn, List.length_replicate], by rw [hn]; exact Residue.replicate_zero rfl _ _,
      fun a _ => by rw [hn]; exact Residue.replicate_zero rfl _ _⟩ ?_ ?_
  · rintro i it it' r hi e ⟨l, z, p⟩
    have hi : i.val < held.val.length := by simpa using hi
    have big := held.property
    simp only [draw.tens.sorted_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have lt : x.short.val < 1021 := h x (hx ▸ List.getElem_mem hi)
    step as ⟨a, ha⟩
    have ha : a.val = x.short.val := by rw [ha]; scalar_tac
    have := Usize.bounds_eq
    step as ⟨b, hb⟩
    step as ⟨c, back, hc, hback⟩
    have hc : c.val = (group (held.val.take i.val) x.short.val).length := by
      rw [← p _ lt, hc, ← ha, ← hb, getElem!_pos r.val b.val (by omega)]
    have : (group (held.val.take i.val) x.short.val).length ≤ i.val := (List.length_filter_le ..).trans (by simp)
    step as ⟨d, hd⟩
    have hv : (back d).val = r.val.set b.val d := by rw [hback]; simp
    refine ⟨_, rfl, by rw [hv, List.length_set, l], by rw [hv, set_get _ _ _ (by omega), if_neg (by omega), z], fun y hy => ?_⟩
    rw [hv, set_get _ _ _ (by omega), group_take hi, ← hx, List.length_append]
    by_cases g : x.short.val = y
    · subst g; rw [if_pos (by omega), if_pos rfl, hd, hc]; rfl
    · rw [if_neg (by omega), if_neg g, p y hy]; rfl
  · rintro it it' r e I
    simp only [draw.tens.sorted_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show (Slice.len held).val = held.val.length by simp, List.take_length] at I

theorem starts_spec (hL : under L 1021 ≤ Usize.max) (stop : Usize) (hs : stop.val = 1021) (next : alloc.vec.Vec Usize)
    (l : next.val.length = 1022) (z : (next.val[0]!).val = 0) (p : ∀ a < 1021, (next.val[a + 1]!).val = (group L a).length) :
    draw.tens.sorted_loop1 ⟨0#usize, stop⟩ next ⦃ r => r.val.length = 1022 ∧ ∀ a < 1021, (r.val[a]!).val = under L a ⦄ := by
  unfold draw.tens.sorted_loop1
  refine index_loop _ (fun i (r : alloc.vec.Vec Usize) => r.val.length = 1022 ∧ (∀ a ≤ i, (r.val[a]!).val = under L a) ∧
      ∀ a < 1021, i ≤ a → (r.val[a + 1]!).val = (group L a).length) _ _ _ _ (by simp)
    ⟨l, fun a ha => by obtain rfl : a = 0 := by simpa using ha
                       exact z, fun a ha _ => p a ha⟩ ?_ ?_
  · rintro i it it' r hi e ⟨l, q1, q2⟩
    simp only [draw.tens.sorted_loop1.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx : x.val = under L i.val := by rw [← q1 _ le_rfl, hx, getElem!_pos r.val i.val (by omega)]
    have := Usize.bounds_eq
    step as ⟨b, hb⟩
    step as ⟨c, back, hc, hback⟩
    have hc : c.val = (group L i.val).length := by rw [← q2 _ (by omega) le_rfl, hc, ← hb, getElem!_pos r.val b.val (by omega)]
    have e1 := under_succ (L := L) i.val
    have e2 := under_le (L := L) (show i.val + 1 ≤ 1021 by omega)
    step as ⟨d, hd⟩
    have hv : (back d).val = r.val.set b.val d := by rw [hback]; simp
    refine ⟨_, rfl, by rw [hv, List.length_set, l], fun y hy => ?_, fun y hy hy' => ?_⟩
    · rw [hv, set_get _ _ _ (by omega)]
      split
      · rename_i g; rw [g, hb]; omega
      · exact q1 y (by omega)
    · rw [hv, set_get _ _ _ (by omega), if_neg (by omega)]
      exact q2 y hy (by omega)
  · rintro it it' r e ⟨l, q1, -⟩
    simp only [draw.tens.sorted_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun a ha => q1 a (by omega)⟩

theorem place_spec (held : Slice draw.Held) (h : ∀ x ∈ held.val, x.short.val < 1021) (next : alloc.vec.Vec Usize)
    (l : next.val.length = 1022) (p : ∀ a < 1021, (next.val[a]!).val = under held.val a) (out : alloc.vec.Vec draw.Held)
    (lo : out.val.length = held.val.length) :
    draw.tens.sorted_loop2 ⟨0#usize, Slice.len held⟩ held next out ⦃ r => r.val.Perm held.val ⦄ := by
  have all : under held.val 1021 = held.val.length := (groups_perm h).length_eq
  unfold draw.tens.sorted_loop2
  refine index_loop _ (fun i (r : alloc.vec.Vec Usize × alloc.vec.Vec draw.Held) => r.1.val.length = 1022 ∧
      r.2.val.length = held.val.length ∧ ∀ a < 1021, (r.1.val[a]!).val = under held.val a + (group (held.val.take i) a).length ∧
        ∀ t < (group (held.val.take i) a).length, r.2.val[under held.val a + t]! = (group held.val a)[t]!) _ _ _ _ (by simp)
    ⟨l, lo, fun a ha => ⟨p a ha, fun t ht => absurd ht (Nat.not_lt_zero _)⟩⟩ ?_ ?_
  · rintro i it it' ⟨n, o⟩ hi e ⟨l, lo, q⟩
    dsimp only at l lo q
    have hi : i.val < held.val.length := by simpa using hi
    have big := held.property
    simp only [draw.tens.sorted_loop2.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    rw [← hx] at hx1
    subst hx1
    have lt : x1.short.val < 1021 := h x1 (hx ▸ List.getElem_mem hi)
    obtain ⟨g1, g2⟩ := group_next hi
    rw [← hx] at g1 g2
    have e1 := under_succ (L := held.val) x1.short.val
    have e2 := under_le (L := held.val) (show x1.short.val + 1 ≤ 1021 by omega)
    step as ⟨a, ha⟩
    have ha : a.val = x1.short.val := by rw [ha]; scalar_tac
    step as ⟨b, hb⟩
    have hb : b.val = under held.val x1.short.val + (group (held.val.take i.val) x1.short.val).length := by
      rw [← (q _ lt).1, hb, ← ha, getElem!_pos n.val a.val (by omega)]
    step as ⟨y, back, hy, hback⟩
    step as ⟨x2, hx2⟩
    rw [← hx] at hx2
    subst hx2
    step as ⟨a', ha'⟩
    have ha' : a'.val = x2.short.val := by rw [ha']; scalar_tac
    step as ⟨c, back1, hc, hback1⟩
    have hc : c.val = b.val := by rw [hb, ← (q _ lt).1, hc, ← ha', getElem!_pos n.val a'.val (by omega)]
    step as ⟨d, hd⟩
    have hv : (back1 d).val = n.val.set a'.val d := by rw [hback1]; simp
    have ho : (back x2).val = o.val.set b.val x2 := by rw [hback]; simp
    refine ⟨(_, _), rfl, by rw [hv, List.length_set, l], by rw [ho, List.length_set, lo], fun z hz => ?_⟩
    dsimp only
    rw [hv, ho, set_get _ _ _ (by omega), group_take hi, ← hx, List.length_append]
    by_cases g : x2.short.val = z
    · subst g
      rw [if_pos ha'.symm, if_pos rfl, List.length_singleton]
      refine ⟨by omega, fun t ht => ?_⟩
      rw [set_get _ _ _ (by omega)]
      split
      · rw [show t = (group (held.val.take i.val) x2.short.val).length by omega, g2]
      · exact (q _ lt).2 t (by omega)
    · rw [if_neg (by omega), if_neg g, List.length_nil, Nat.add_zero]
      refine ⟨(q z hz).1, fun t ht => ?_⟩
      have e3 := under_succ (L := held.val) z
      have e4 := group_le (L := held.val) i.val z
      rw [set_get _ _ _ (by omega), if_neg]
      · exact (q z hz).2 t ht
      · rcases Nat.lt_or_gt_of_ne g with c | c
        · have := under_le (L := held.val) (show x2.short.val + 1 ≤ z from c); omega
        · have := under_le (L := held.val) (show z + 1 ≤ x2.short.val from c); omega
  · rintro it it' ⟨n, o⟩ e ⟨-, lo, q⟩
    dsimp only at lo q
    simp only [draw.tens.sorted_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show (Slice.len held).val = held.val.length by simp, List.take_length] at q
    rw [laid_all o.val (fun a ha => (q a ha).2) le_rfl (lo.trans all.symm)]
    exact groups_perm h

/-- sorted gives the same sets in another order. -/
theorem sorted_spec (W : Words64) (held : Slice draw.Held) (h : ∀ x ∈ held.val, x.short.val < 1021) :
    draw.tens.sorted held ⦃ r => r.val.Perm held.val ⦄ := by
  have um := umax W
  have hm : fp.MOD.val = 1021 := by simp [fp.MOD]
  have all : under held.val 1021 = held.val.length := (groups_perm h).length_eq
  unfold draw.tens.sorted
  step as ⟨i, hi⟩
  have hi : i.val = 1021 := by rw [hi, ← hm]; scalar_tac
  step as ⟨i1, h1⟩
  refine spec_bind (fromElem_spec _ _ (by exact rfl) _) fun n hn => ?_
  obtain ⟨⟨o⟩, e, ho⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec draw.Held.Insts.CoreCloneClone held fun _ _ => rfl)
  rw [e, bind_tc_ok]
  refine spec_bind (count_spec held h n (by rw [hn, h1, hi])) fun n1 ⟨l, z, p⟩ => ?_
  step as ⟨i3, h3⟩
  have h3 : i3.val = 1021 := by rw [h3, ← hm]; scalar_tac
  refine spec_bind (starts_spec (all ▸ held.property) i3 h3 n1 l z p) fun n2 ⟨l2, p2⟩ => ?_
  exact place_spec held h n2 l2 p2 _ (by subst ho; rfl)

end Refine.SeedEngine.Batch.Proof.Draw.Tens
