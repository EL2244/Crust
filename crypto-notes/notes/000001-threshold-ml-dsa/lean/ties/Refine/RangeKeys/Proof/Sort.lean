import Refine.RangeKeys.Proof.Shape
import Refine.RangeKeys.Proof.Wire
import Refine.RangeKeys.Proof.Share
/-! # The sorting of lots into spare and kept -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

/-- A shuffle permutes. -/
theorem shuffled_perm (P : List ℕ) (d : ℕ → ℕ) {j : ℕ} (h : j ≤ P.length) : (shuffled P d j).Perm P := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have p := ih (by omega)
    have hr : d j % (P.length - j) < P.length - j := Nat.mod_lt _ (by omega)
    simp only [shuffled]
    rw [getElem!_pos (shuffled P d j) j (by rw [p.length_eq]; omega),
      getElem!_pos (shuffled P d j) _ (by rw [p.length_eq]; omega)]
    exact (List.set_set_perm _ _).trans p

/-- The kept key lot, the spare lots and the kept nonce lots part the lots of a dealer. -/
theorem sort_facts (_hg : g.Ok) {sh : Shape} (_hs : sh.Fits g) (deal : Bytes) (i : ℕ) :
    let s := sort O g sh deal i
    s.key < sh.keyLots ∧ s.spare.length = sh.spares ∧ s.spare.Nodup ∧ s.kept.length = sh.kept g ∧
      s.kept.Nodup ∧ (∀ a ∈ s.kept, sh.keyLots ≤ a ∧ a < sh.lots g) ∧
      ∀ a, a ∈ s.spare ↔ a < sh.lots g ∧ a ≠ s.key ∧ a ∉ s.kept := by
  simp only [sort]
  generalize vals O "range-keys/spares" (deal ++ le 1 i) 0 (1 + (sh.kept g + sh.spareNonces)) = d
  have p := (shuffled_perm (List.range (sh.kept g + sh.spareNonces)) (fun j => d[1 + j]!.val)
    (j := sh.kept g + sh.spareNonces) (by simp)).map (sh.keyLots + ·)
  generalize (shuffled (List.range (sh.kept g + sh.spareNonces)) (fun j => d[1 + j]!.val)
    (sh.kept g + sh.spareNonces)).map (sh.keyLots + ·) = S at *
  have hl : S.length = sh.kept g + sh.spareNonces := by simpa using p.length_eq
  have hn : S.Nodup := p.nodup_iff.2 (List.nodup_range.map fun a b => Nat.add_left_cancel)
  have hm : ∀ a, a ∈ S ↔ sh.keyLots ≤ a ∧ a < sh.lots g := fun a => by
    rw [p.mem_iff, List.mem_map, Shape.lots]
    exact ⟨by rintro ⟨c, hc, rfl⟩; have := List.mem_range.1 hc; omega,
      fun h => ⟨a - sh.keyLots, List.mem_range.2 (by omega), by omega⟩⟩
  have hk : d[0]!.val % sh.keyLots < sh.keyLots := Nat.mod_lt _ (by unfold Shape.keyLots; omega)
  generalize d[0]!.val % sh.keyLots = k at *
  have e3 : ((List.range sh.keyLots).filter (· ≠ k)).length = sh.keyLots - 1 := by
    have := List.length_erase_of_mem (List.mem_range.2 hk)
    rw [List.nodup_range.erase_eq_filter, List.length_range] at this
    rw [← this]; congr 2; ext x; by_cases c : x = k <;> simp [c]
  have sp := List.take_append_drop sh.spareNonces S
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 (show (S.take sh.spareNonces ++ S.drop sh.spareNonces).Nodup by rwa [sp])
  refine ⟨hk, ?_, List.nodup_append.2 ⟨List.nodup_range.filter _, n1, fun a ha b hb => ?_⟩, by simp [hl], n2,
    fun a ha => (hm a).1 (List.mem_of_mem_drop ha), fun a => ?_⟩
  · rw [List.length_append, e3, List.length_take, hl]; unfold Shape.keyLots Shape.spares; omega
  · have := (hm b).1 (List.mem_of_mem_take hb)
    have := List.mem_range.1 (List.mem_filter.1 ha).1
    omega
  · simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro (⟨a1, a2⟩ | c)
      · exact ⟨by unfold Shape.lots; omega, a2, fun c => by have := (hm a).1 (List.mem_of_mem_drop c); omega⟩
      · have := (hm a).1 (List.mem_of_mem_take c)
        exact ⟨this.2, by omega, fun c' => n3 a c a c' rfl⟩
    · rintro ⟨a1, a2, a3⟩
      by_cases c : a < sh.keyLots
      · exact .inl ⟨c, a2⟩
      · exact .inr ((List.mem_append.1 (by rw [sp]; exact (hm a).2 ⟨by omega, a1⟩)).resolve_right a3)

theorem get_set! {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (y : α) (h : i < l.length) :
    (l.set i y)[j]! = if j = i then y else l[j]! := by
  by_cases c : j = i
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, c]

@[step] theorem shuffle_spec (draws : Slice U32) (all : Usize) (d : ℕ → ℕ) (hl : 1 + all.val ≤ draws.val.length)
    (hd : ∀ j < all.val, (draws.val[1 + j]!).val = d j) :
    lot.shuffle draws all ⦃ r => nats r.val = shuffled (List.range all.val) d all.val ⦄ := by
  unfold lot.shuffle lot.shuffle_loop
  step as ⟨order, ho⟩
  have hdl : draws.val.length ≤ Usize.max := draws.property
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val = shuffled (List.range all.val) d k) _ 0#usize all order
    (by simp) ho ?_ ?_
  · intro j it it' o hj hn h1
    have l1 : o.val.length = all.val := by
      rw [← nats_length, h1, (shuffled_perm _ d (by simp; omega)).length_eq, List.length_range]
    unfold lot.shuffle_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨u, hu⟩
    have eu : u.val = d j.val := by rw [← hd _ hj, hu, getElem!_pos draws.val _ (by omega)]; simp [hi]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨e, he⟩
    step as ⟨w, hw⟩
    have ew : w.val = d j.val % (all.val - j.val) := by rw [hw, he, ← eu]; simp
    have lw : w.val < all.val - j.val := ew ▸ Nat.mod_lt _ (by omega)
    step as ⟨r, hr⟩
    have sv : o.slice.val = o.val := rfl
    apply spec_bind (core.slice.Slice.swap_spec o.slice j r (by rw [Slice.length, sv]; omega) (by rw [Slice.length, sv]; omega))
    rintro s ⟨s1, s2, s3, s4⟩
    rw [sv] at s2 s3 s4
    have ls : s.val.length = all.val := s1.trans l1
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [shuffled, ← h1, List.length_range, ← ew, ← hr, vec_mk_val]
    refine list_ext! (by simp [ls, l1]) fun x _ => ?_
    rw [get_set! _ _ _ _ (by simp; omega), get_set! _ _ _ _ (by simp; omega), nats_get, nats_get, nats_get, nats_get]
    split_ifs with c1 c2
    · rw [c1, s2]
    · rw [c2, s3]
    · rw [s4 x c1 c2]
  · intro it it' o hn h
    unfold lot.shuffle_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem filter_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).filter p = (List.range k).filter p ++ if p k then [k] else [] := by
  rw [List.range_succ, List.filter_append]; split <;> simp [*]
theorem filter_range_le (p : ℕ → Bool) (k : ℕ) : ((List.range k).filter p).length ≤ k := by
  simpa using List.length_filter_le p (List.range k)

@[step] theorem sort_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (deal : A64) (i : U8) :
    lot.sort grp sh deal i ⦃ r =>
      (⟨r.key.val, nats r.spare.val, nats r.kept.val⟩ : Sorted) = sort O g (shapeOf sh) (bytes deal.val) i.val ⦄ := by
  unfold lot.sort lot.sort_loop0 lot.sort_loop1
  obtain ⟨-, -, -, -, -, -, -, -, k2, -⟩ := sizes U.group.ok hs
  have s1 : sh.spare_nonces.val < 1024 := hs.2.2.1
  have s2 : sh.spare_keys.val < 1024 := hs.2.2.2
  have big := usize_big
  have hX := U.runs
  have hG := U.group
  step as ⟨kp, hkp⟩
  step as ⟨m, hm⟩
  step as ⟨n, hn0⟩
  step as ⟨draws, d1, d2, d3⟩
  step as ⟨u, hu⟩
  simp only [lift, bind_tc_ok]
  step as ⟨ks, hks⟩
  have ks1 : ks.val = 1 + sh.spare_keys.val := hks
  step as ⟨key, hkey⟩
  have dv : ∀ j : ℕ, ((vals O "range-keys/spares" (bytes deal.val ++ le 1 i.val) 0 n.val)[j]!).val = (draws.val[j]!).val :=
    fun j => by rw [← d3, fq_get, val_cast (d1.get j)]
  apply spec_bind (shuffle_spec draws.deref m
    (fun j => ((vals O "range-keys/spares" (bytes deal.val ++ le 1 i.val) 0 n.val)[1 + j]!).val)
    (by simp; omega) (fun j _ => by rw [dv, deref_val]))
  intro order ho
  have po := ho ▸ shuffled_perm (List.range m.val) _ (j := m.val) (by simp)
  have lo : order.val.length = m.val := by simpa using po.length_eq
  step as ⟨ks', hks'⟩
  apply spec_bind (index_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val = (List.range k).filter (· ≠ key.val))
    (fun s : alloc.vec.Vec Usize => nats s.val = (List.range ks'.val).filter (· ≠ key.val)) 0#usize ks' _ (by simp) (by simp [nats]) ?_ ?_)
  rotate_left
  · intro a it it' s ha hn hs
    have : s.val.length ≤ a.val := by rw [← nats_length, hs]; exact filter_range_le _ _
    unfold lot.sort_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    show WP.spec (ite _ _ _) _
    split
    · have c : a.val ≠ key.val := by scalar_tac
      step as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [filter_range_succ, ← hs, hs']; simp [c, nats]⟩
    · have c : a.val = key.val := by scalar_tac
      exact (WP.spec_ok _).2 ⟨_, rfl, by rw [filter_range_succ, ← hs]; simp [c]⟩
  · intro it it' s hn hs
    unfold lot.sort_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩
  intro sp hsp
  have lsp : sp.val.length ≤ ks'.val := by rw [← nats_length, hsp]; exact filter_range_le _ _
  let S := (nats order.val).map (ks.val + ·)
  let I (k : ℕ) (s : alloc.vec.Vec Usize × alloc.vec.Vec Usize) : Prop :=
    nats s.1.val = nats sp.val ++ (S.take k).take sh.spare_nonces.val ∧ nats s.2.val = (S.take k).drop sh.spare_nonces.val
  apply spec_bind (index_loop _ I (I m.val) 0#usize m (sp, alloc.vec.Vec.new Usize) (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_)
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine (WP.spec_ok _).2 ?_
    dsimp only at ha hb
    rw [List.take_of_length_le (l := S) (by simp [S, lo])] at ha hb
    have ek : key.val = (draws.val[0]!).val % ks.val := by
      rw [hkey, hu, getElem!_pos draws.val 0 (by omega)]; simp
    simp only [sort, ha, hb, hsp, S, ho]
    rw [show (shapeOf sh).spareNonces = sh.spare_nonces.val from rfl, ← hks, ← hkp, ← hm, ← hn0, dv, ← ek, hks', ← hks]
  · rintro j it it' ⟨a, b⟩ hj hn ⟨ha, hb⟩
    dsimp only at ha hb
    have hks2 : ks'.val = 1 + sh.spare_keys.val := hks'
    have lt : (S.take j.val).length = j.val := by simp [S, lo]; omega
    have la : a.val.length ≤ ks'.val + j.val := by
      rw [← nats_length, ha, List.length_append, nats_length, List.length_take, lt]; omega
    have lb : b.val.length ≤ j.val := by rw [← nats_length, hb, List.length_drop, lt]; omega
    have bj : (order.val[j.val]'(by omega)).val < m.val :=
      List.mem_range.1 (po.subset (List.mem_map_of_mem (List.getElem_mem _)))
    have et : S.take (j.val + 1) = S.take j.val ++ [ks.val + (order.val[j.val]'(by omega)).val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [S, lo]; omega)]; simp [S, nats]
    unfold lot.sort_loop1.body
    dsimp only
    simp only [hn, bind_tc_ok]
    show WP.spec (ite _ _ _) _
    split
    all_goals
      rename_i c
      step as ⟨k3, hk3⟩
      have hk3' : k3.val = ks.val := hk3.trans hks.symm
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      simp only [I, et, hs', nats_append, ha, hb]
      rw [List.take_append, List.drop_append, lt]
    · have c' : j.val < sh.spare_nonces.val := by scalar_tac
      obtain ⟨e, he⟩ : ∃ e, sh.spare_nonces.val - j.val = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      simp [he, nats, hz, hk3', hy]
    · have c' : sh.spare_nonces.val - j.val = 0 := by scalar_tac
      simp [c', nats, hz, hk3', hy]
  · rintro it it' ⟨a, b⟩ hn hs
    unfold lot.sort_loop1.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.RangeKeys
