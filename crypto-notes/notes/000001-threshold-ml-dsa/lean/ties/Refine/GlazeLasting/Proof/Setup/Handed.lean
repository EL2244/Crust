import Refine.GlazeLasting.Proof.Setup.Shared
/-! # The sums of hand over -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Shared
open Classical Finset
open Common (Bytes)
open Glaze (F Flow)
open MoulinUnaided.Wire (packMod readMod)

theorem lenP {f n x} (h : drawsP f n = some x) : x.length = n := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact Glaze.draws_length e
theorem getD_eq (l : List F) (x) : l.getD x 0 = l[x]! := by simp only [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
variable {a : Ask} {π : ℕ → Pairs} {key : ℕ → Bytes} {dg : Bytes}
def held (a : Ask) (h : ℕ) : List ℕ := (a.others h).filter (¬ Grows h ·)
def pad (a : Ask) (π : ℕ → Pairs) (dg : Bytes) (i h : ℕ) : Option (List F) :=
  (π i).padP "glaze-lasting/hand-pad" [dg, Rust.le 1 h] (.replicate ((held a h).length * 1080) 0)
def Inside (h j t : ℕ) : Prop := offset h j + 216 ≤ t ∧ t < offset h j + 216 + 1080
theorem padded {i h x y} (pl : (π i).place = i) (e : padFor a (π i) (key i) dg h x = some y) : ∃ p ∈ pad a π dg i h, y.length = x.length ∧ ∀ t < x.length,
    y[t]! = x[t]! + ((held a h).zipIdx.map fun q => if Inside h q.1 t then p[1080 * q.2 + (t - (offset h q.1 + 216))]! +
      if q.1 = i then ((keyFor (key i) h).getD [])[t - (offset h q.1 + 216)]! else 0 else 0).sum := by
  unfold padFor at e
  rw [pl] at e
  replace e := Option.bind_eq_some_iff.1 e
  obtain ⟨p, ep, e⟩ := e
  refine ⟨p, ep, ?_⟩
  change List.foldlM _ x (held a h).zipIdx = _ at e
  generalize (held a h).zipIdx = l at e ⊢
  induction l generalizing x with
  | nil => cases e; simp
  | cons q l ih =>
    obtain ⟨j, n⟩ := q
    rw [List.foldlM_cons] at e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨K, rfl, eK⟩ : ∃ K : List F, z = x.mapIdx (fun t v => if offset h j + 216 ≤ t ∧ t < offset h j + 216 + 1080 then
        v + p[1080 * n + (t - (offset h j + 216))]! + K[t - (offset h j + 216)]! else v) ∧ ∀ s : ℕ, K[s]! = if j = i then ((keyFor (key i) h).getD [])[s]! else 0 := by
      dsimp only at ez
      split at ez
      · next c =>
        obtain ⟨K, e1, e2⟩ := Option.bind_eq_some_iff.1 ez
        exact ⟨K, (Option.some.inj e2).symm, fun s => by rw [if_pos c, e1]; rfl⟩
      · next c =>
        refine ⟨_, (Option.some.inj ez).symm, fun s => ?_⟩
        rw [if_neg c, ← getD_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    obtain ⟨i1, i2⟩ := ih e
    rw [List.length_mapIdx] at i1 i2
    refine ⟨i1, fun t ht => ?_⟩
    rw [i2 t ht, List.map_cons, List.sum_cons, ← add_assoc, getElem!_pos (List.mapIdx _ _) t (by simpa using ht), List.getElem_mapIdx, getElem!_pos x t ht, eK]
    congr 1
    unfold Inside
    split <;> simp [add_assoc]
def cover (a : Ask) (π : ℕ → Pairs) (dg : Bytes) (i s h : ℕ) : List F := (drawsP (between (π i) dg "glaze-lasting/hand-cover" s h) (a.handed h)).getD []
theorem covered_by {i} (X : List (List F)) (l : List ℕ) (lx : ∀ h ∈ l, (X[h]!).length = a.handed h) {o r out rest} (lr : r.length = a.handed i)
    (e : l.foldlM (fun (x : Bytes × List F) h => match x with
      | (out, rest) => do
        let u ← drawsP (between (π i) dg "glaze-lasting/hand-cover" i h) X[h]!.length
        let v ← drawsP (between (π i) dg "glaze-lasting/hand-cover" h i) rest.length
        pure (out ++ packMod (List.zipWith (· + ·) X[h]! u), List.zipWith (· - ·) rest v)) (o, r) = some (out, rest)) :
    out = o ++ l.flatMap (fun h => packMod (List.zipWith (· + ·) X[h]! (cover a π dg i i h))) ∧ (∀ h ∈ l, (cover a π dg i i h).length = a.handed h) ∧
      ∀ t < a.handed i, rest[t]! = r[t]! - (l.map fun h => (cover a π dg i h i)[t]!).sum := by
  induction l generalizing o r with
  | nil => cases e; simp
  | cons h l ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u, eu, ez⟩ := Option.bind_eq_some_iff.1 ez
    obtain ⟨v, ev, ez⟩ := Option.bind_eq_some_iff.1 ez
    rw [lx h (.head _)] at eu; rw [lr] at ev
    have cu : cover a π dg i i h = u := by rw [cover, eu]; rfl
    have cv : cover a π dg i h i = v := by rw [cover, ev]; rfl
    have lv := lenP ev
    rw [← Option.some.inj ez] at e
    obtain ⟨i1, i2, i3⟩ := ih (fun k hk => lx k (.tail _ hk)) (by simp [lr, lv]) e
    refine ⟨by rw [i1, List.flatMap_cons, cu, List.append_assoc], List.forall_mem_cons.2 ⟨cu ▸ lenP eu, i2⟩, fun t ht => ?_⟩
    rw [i3 t ht, List.map_cons, List.sum_cons, cv, getElem!_pos (List.zipWith _ _ _) t (by simp; omega), List.getElem_zipWith, getElem!_pos r t (by omega),
      getElem!_pos v t (by omega), sub_sub]
theorem mapM_some {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _ => nofun
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, e', -⟩ := Option.bind_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨⟨y, e⟩, mapM_some e'⟩
theorem erase_split {N i h : ℕ} (hh : h < N) (ne : i ≠ h) : ∃ r, (List.range N).erase i = (List.range h).erase i ++ h :: r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hh
  rw [Nat.add_assoc, List.range_add, Nat.add_comm k, List.range_add]
  by_cases c : i ∈ List.range h
  · exact ⟨_, by rw [List.erase_append_left _ c]; rfl⟩
  · exact ⟨_, by rw [List.erase_append_right _ c, List.erase_of_not_mem c]; exact congrArg _ (List.erase_cons_tail (by simpa using ne.symm))⟩
theorem handed : Handed := by
  intro a π key dg x out rest J hx h hh t ht
  have place (i) (hi : i < a.N) : (π i).place = i := (J i (by simpa using hi)).2.1
  have lx (i) (hi : i < a.N) (k) (hk : k < a.N) : ((x i)[k]!).length = a.handed k := by
    have l := congrArg List.length (hx i hi).1
    simp only [List.length_map, List.length_range] at l
    have := List.getElem_of_eq (hx i hi).1 (i := k) (by simpa [l] using hk)
    rw [getElem!_pos (x i) k (by omega)]; simpa using this
  have each (i) (hi : i < a.N) : ∃ X : List (List F), (∀ k < a.N, padFor a (π i) (key i) dg k (x i)[k]! = some X[k]!) ∧
      out i = (a.others i).flatMap (fun k => packMod (List.zipWith (· + ·) X[k]! (cover a π dg i i k))) ∧ (∀ k ∈ a.others i, (cover a π dg i i k).length = a.handed k) ∧
      ∀ t < a.handed i, (rest i)[t]! = (X[i]!)[t]! - ((a.others i).map fun k => (cover a π dg i k i)[t]!).sum := by
    have e := (hx i hi).2
    unfold handOver at e
    rw [place i hi] at e
    obtain ⟨X, eX, e⟩ := Option.bind_eq_some_iff.1 e
    have one (k) (hk : k < a.N) : padFor a (π i) (key i) dg k (x i)[k]! = some X[k]! := by
      obtain ⟨y, ey⟩ := mapM_some eX k (List.mem_range.2 hk)
      rw [mapM_getD [] eX, getElem!_pos (List.map _ _) k (by simpa using hk), List.getElem_map, List.getElem_range, ey]; rfl
    have len (k) (hk : k < a.N) : (X[k]!).length = a.handed k := by
      obtain ⟨_, -, l, -⟩ := padded (place i hi) (one k hk); rw [l, lx i hi k hk]
    have := covered_by X _ (fun k hk => len k (List.mem_range.1 (List.mem_of_mem_erase hk))) (len i hi) e
    exact ⟨X, one, this.1, this.2⟩
  choose! X hX using each
  have len (i) (hi : i < a.N) (k) (hk : k < a.N) : ((X i)[k]!).length = a.handed k := by
    obtain ⟨_, -, l, -⟩ := padded (place i hi) ((hX i hi).1 k hk); rw [l, lx i hi k hk]
  have piece (i) (hi : i ∈ (range a.N).erase h) : (readMod Moulin.P (a.piece i h (out i)))[t]! = ((X i)[h]!)[t]! + (cover a π dg h i h)[t]! := by
    obtain ⟨ne, hi⟩ := mem_erase.1 hi
    rw [mem_range] at hi
    obtain ⟨r, e⟩ := erase_split hh ne
    have size (k) (hk : k ∈ a.others i) : (packMod (List.zipWith (· + ·) (X i)[k]! (cover a π dg i i k))).length = a.summed 10 k := by
      have l1 := len i hi k (List.mem_range.1 (List.mem_of_mem_erase hk))
      generalize (X i)[k]! = z at l1
      simp [packMod, MoulinUnaided.Wire.pack, MoulinUnaided.Wire.bitsOf_P, Ask.summed, l1, (hX i hi).2.2.1 k hk, Nat.mul_comm]
    have lc := (hX i hi).2.2.1 h (by rw [Ask.others, e]; simp)
    have same : cover a π dg h i h = cover a π dg i i h := by
      simp only [cover, between, place i hi, place h hh, if_true, if_neg ne, Pairs.stream, (J i (by simpa using hi)).2.2 h (by simpa using hh) ne.symm]
    rw [Ask.piece, (hX i hi).2.1, Ask.others, e, List.flatMap_append, List.drop_left' (by
        rw [List.length_flatMap]; exact congrArg _ (List.map_congr_left fun k hk => size k (by rw [Ask.others, e]; simp [hk]))),
      List.flatMap_cons, List.take_left' (size h (by rw [Ask.others, e]; simp)), MoulinUnaided.Wire.read_pack MoulinUnaided.Wire.count_P, same]
    have := len i hi h hh
    rw [getElem!_pos (List.zipWith _ _ _) t (by rw [List.length_zipWith]; omega), List.getElem_zipWith, getElem!_pos ((X i)[h]!) t (by omega), getElem!_pos (cover ..) t (by omega)]
  have others (f : ℕ → F) : ((a.others h).map f).sum = ∑ i ∈ (range a.N).erase h, f i := by
    rw [Ask.others, ← List.sum_toFinset _ (List.nodup_range.erase h)]; exact sum_congr (by ext; simp [List.nodup_range.mem_erase_iff]) fun _ _ => rfl
  rw [sum_congr rfl piece, (hX h hh).2.2.2 t ht, others, sum_add_distrib, add_assoc, add_sub_cancel, sum_erase_add _ _ (mem_range.2 hh)]
  have pads (i) (hi : i < a.N) := padded (place i hi) ((hX i hi).1 h hh)
  choose! p hp using pads
  have zero (s : ℕ) : ∑ i ∈ range a.N, (p i)[s]! = 0 := by
    have := (Streams.meaning.2.1 "glaze-lasting/hand-pad" [dg, Rust.le 1 h]).1 π _ _ (fun _ => .replicate ((held a h).length * 1080) 0) p J
      (fun i hi => ⟨List.length_replicate, (hp i (by simpa using hi)).1⟩) s
    simp only [getD_eq, List.length_range] at this
    rw [this, sum_eq_zero fun _ _ => ?_]
    rw [← getD_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  rw [sum_congr rfl fun i hi => (hp i (mem_range.1 hi)).2.2 t (by rw [lx i (mem_range.1 hi) h hh]; exact ht), sum_add_distrib, add_right_inj]
  have swap (l : List (ℕ × ℕ)) (g : ℕ → ℕ × ℕ → F) : ∑ i ∈ range a.N, (l.map (g i)).sum = (l.map fun q => ∑ i ∈ range a.N, g i q).sum := by
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
  rw [swap, List.map_congr_left (g := (fun j => if Inside h j t then ((keyFor (key j) h).getD [])[t - (offset h j + 216)]! else 0) ∘ Prod.fst) fun q hq => ?_,
    ← List.map_map, List.zipIdx_map_fst, ← List.sum_toFinset _ (show (held a h).Nodup from (List.nodup_range.erase h).filter _), Ask.given, ← sum_filter]
  · exact sum_congr (by ext; simp [held, Ask.others, Inside, List.nodup_range.mem_erase_iff, and_assoc, and_left_comm]) fun _ _ => rfl
  · have : q.1 < a.N := List.mem_range.1 (List.mem_of_mem_erase (List.mem_of_mem_filter (List.fst_mem_of_mem_zipIdx hq)))
    dsimp only [Function.comp]
    split
    · rw [sum_add_distrib, zero, zero_add, sum_eq_single q.1 (fun b _ ne => if_neg ne.symm) (fun n => absurd (mem_range.2 this) n), if_pos rfl]
    · simp
theorem claim : Shared.Claim := ⟨handed, lifted, dealt_all⟩
end Refine.GlazeLasting.Setup.Shared
