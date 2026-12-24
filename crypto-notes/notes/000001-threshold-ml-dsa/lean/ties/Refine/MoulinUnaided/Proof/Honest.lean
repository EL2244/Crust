import Refine.MoulinUnaided.Statement.Honest
import Refine.MoulinUnaided.Proof.GatherReply
/-! # An honest reply passes -/
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin Classical

theorem cut_map {α} (l : List α) (y : α → Bytes) (n : α → ℕ) (h : ∀ a ∈ l, (y a).length = n a) (z) :
    cut (l.map n) (l.flatMap y ++ z) = l.map y := by
  rw [← cut_flatten (l.map y) z, List.map_map, List.flatMap, List.map_congr_left (f := List.length ∘ y) (g := n) h]
theorem cut_map' {α} (l : List α) (y : α → Bytes) (n : α → ℕ) (h : ∀ a ∈ l, (y a).length = n a) : cut (l.map n) (l.flatMap y) = l.map y := by
  simpa using cut_map l y n h []
theorem flat_at {α} [DecidableEq α] {l : List α} (y : α → Bytes) (n) (h : ∀ a, (y a).length = n) {a} (ha : a ∈ l) :
    ((l.flatMap y).drop (n * l.idxOf a)).take n = y a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    by_cases e : b = a
    · subst e; simp [h]
    · rw [List.idxOf_cons_ne _ e, List.flatMap_cons, Nat.succ_eq_add_one, mul_add, mul_one, add_comm, ← List.drop_drop, ← h b,
        List.drop_left, h b, ih ((List.mem_cons.1 ha).resolve_left (Ne.symm e))]
theorem fits_bytes {y : Bytes} {n} (h : y.length = n) : Fits [.bytes n] y := by
  subst h
  have lt : ∀ x ∈ y.map Fin.val, x < 256 := by simp
  have e : unpack 8 y.length y = y.map Fin.val := List.ext_getElem (by simp [unpack]) fun i h1 h2 => by
    simp only [unpack, List.getElem_ofFn, pow_mul]; exact ofDigits_at lt i h2
  refine fits_one.2 ⟨?_, fun _ _ => .inl rfl⟩
  rw [show (Form.bytes y.length).read y = _ from e]
  refine List.ext_getElem (by simp [pack, Form.bytes]; omega) fun i h1 h2 => Fin.ext ?_
  have := ofDigits_at lt i (by simpa using h1)
  simp only [pack, Form.bytes, List.getElem_ofFn]
  simpa using this.symm
theorem mem_others' {ps : Parties} {s j k} : k ∈ ps.others s j ↔ k ≠ j ∧ k ∈ ps.places s := by
  cases s <;> simp [Parties.others, Parties.places, List.Nodup.mem_erase_iff, List.nodup_range, List.nodup_range']
theorem honest : Honest := by
  intro O ch data g handed dg j same fine fields hh all came hj
  have whole : g.Whole := ⟨fine, fields, fun i y h => (came i y h).2.1, all⟩
  have old : ¬ g.parties.IsNew j := by simpa [Parties.places, Parties.IsNew] using hj
  have piece i (hi : i < g.fields.length) k (hk : k ∈ g.parties.places g.fields[i].src) : ∃ x, (data k).getD i [] = x ∧
      (g.fields[i].Lists → x.length = len (g.fields[i].entryOf g.parties k)) ∧ g.piece i k = x ++ match g.fields[i].route with
        | .echo t => (g.parties.others g.fields[i].dst k).flatMap fun a => (ch k).tag O t k a x | _ => [] := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun e : g.came k = none => by
      have : k ∈ g.owing := List.mem_filter.2 ⟨sender_of (List.getElem_mem hi) hk, by simpa⟩
      simp [all] at this
    obtain ⟨rfl, -, sized⟩ := came k y hy
    obtain ⟨e1, e2, e3, -⟩ := same k
    have n := sized.length_eq
    have at' := sized.get hi (n ▸ hi) e3 (by rw [e1, e2]; exact hk)
    simp only [List.get_eq_getElem, e1, e2] at at'
    refine ⟨_, List.getD_eq_getElem _ _ (n ▸ hi), fun c => ?_, ?_⟩
    · rw [at']; unfold Field.Lists at c; unfold Field.sent; rw [if_pos hk]; cases e : g.fields[i].route <;> simp_all
    have : g.fields.map (fun f => len (f.sent g.parties k)) = (g.fields.zip (data k)).map fun x => len (x.1.sent g.parties k) := by
      conv_lhs => rw [← List.map_fst_zip (l₂ := data k) n.le, List.map_map]
      rfl
    rw [Gather.piece, hy, Option.getD_some, Chan.message, this, cut_map', List.getD_eq_getElem _ _ (by simp; omega)]
    · simp only [List.getElem_map, List.getElem_zip, e1, e2, if_pos hk]; rfl
    rintro ⟨f, x⟩ h
    have := (List.forall₂_zip sized h) e3
    simp only [e1, e2] at this ⊢
    unfold Field.sent at this ⊢
    split_ifs with c
    · have := this c
      cases e : f.route <;> simp only [e, if_pos c] at this ⊢ <;> simp [this, List.length_flatMap, Chan.tag, Stream.first, mul_comm]
    · rfl
  have own i (hi : i < g.fields.length) : Fits (g.fields[i].own g.parties j) (g.own handed j i g.fields[i]) := by
    have fits := fun k => whole.fits (k := k) hi
    have ok := fields _ (List.getElem_mem hi); have hand := hh _ (List.getElem_mem hi); have piece := piece i hi
    generalize g.fields[i] = f at *
    unfold Field.own Gather.own
    cases e : f.route with
    | listed => split_ifs <;> exact ⟨rfl, .nil⟩
    | summed => split_ifs <;> exact ⟨rfl, .nil⟩
    | products a b =>
      obtain ⟨d, l, -⟩ := ok.2.2.2.2 a b e
      have lj : j < b.length := by rw [l]; simpa [Parties.places] using hj
      have := hand a b e
      have n : handed.length = b.length + 1 := by simpa using congrArg List.length this
      simp only [d, if_pos hj, if_pos (show j + 1 < handed.length by omega)]
      rw [show b.getD j 0 = (handed.getD (j + 1) []).length by
        rw [← List.getD_cons_succ (x := a), ← this, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]; simp]
      exact fits_pack _
    | echo t =>
      dsimp only
      split_ifs with c
      · refine fits_bytes ?_
        rw [List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun k hk => ?_]
        · simp [mul_comm]
        · obtain ⟨x, -, lx, ex⟩ := piece k (mem_others'.1 hk).2
          rw [ex, ← lx (by simp [Field.Lists, e]), ← List.drop_drop, List.drop_left]
          simp only [e]
          rw [flat_at _ 32 (by simp [Chan.tag, Stream.first]) (mem_others'.2 ⟨(mem_others'.1 hk).1.symm, c⟩)]
          simp [Chan.tag, Stream.first]
      · exact ⟨rfl, .nil⟩
    | handed =>
      dsimp only
      split_ifs with c
      · have one k : f.entryOf g.parties k = f.entry := by unfold Field.entryOf; rw [ok.2.2.2.1 (by simp [Field.Lists, e]), ite_self]
        rw [← List.map_const', ← List.flatMap]
        refine fits_flatMap fun k hk => ?_
        have := fits k (mem_others'.1 hk).2
        simp only [Field.sent, if_pos (mem_others'.1 hk).2, e, one] at this ⊢
        rw [← List.map_const', ← List.flatMap] at this
        have lt := List.idxOf_lt_length_of_mem (mem_others'.2 ⟨(mem_others'.1 hk).1.symm, c⟩ : j ∈ g.parties.others f.dst k)
        have := fits_piece _ _ this _ lt
        rwa [cut_getD, List.map_const', List.take_replicate, List.sum_replicate, min_eq_left lt.le, smul_eq_mul, mul_comm,
          List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_replicate, ← zero_add (len f.entry * _)] at this
      · exact ⟨rfl, .nil⟩
  have idx {β} (F : Field → β) : g.fields.map F = g.fields.zipIdx.map fun x => F x.1 := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 g.fields, List.map_map]
    rfl
  have mem {P : Field → ℕ → Prop} (h : ∀ i (hi : i < g.fields.length), P g.fields[i] i) : ∀ x ∈ g.fields.zipIdx, P x.1 x.2 :=
    fun x hx => by have := List.mem_zipIdx hx; rw [this.2.2]; exact h x.2 (by omega)
  have c1 := mem (P := fun f i => Fits (f.common g.parties) (g.common handed i f)) fun i hi => whole.common_fits hh hi
  have c2 := mem (P := fun f i => Fits (f.own g.parties j) (g.own handed j i f)) own
  have f1 := fits_flatMap c1; have f2 := fits_flatMap c2
  obtain ⟨e1, e2, -, e4, keys⟩ := same j
  let l : Landed := ⟨g.fields, g.parties, (g.landed handed).common, g.fields.zipIdx.map fun x => g.own handed j x.2 x.1, none⟩
  have landed : land g.fields g.parties j (g.reply handed O j) = some l := by
    have a1 : g.fields.flatMap (·.common g.parties) = g.fields.zipIdx.flatMap fun x => x.1.common g.parties := by
      rw [List.flatMap, idx]; rfl
    have a2 : g.fields.flatMap (·.own g.parties j) = g.fields.zipIdx.flatMap fun x => x.1.own g.parties j := by rw [List.flatMap, idx]; rfl
    have y : g.reply handed O j = (g.fields.zipIdx.flatMap fun x => g.common handed x.2 x.1) ++
        g.fields.zipIdx.flatMap fun x => g.own handed j x.2 x.1 := by rw [Gather.reply, if_pos old]; rfl
    simp only [land, Field.ReadBy, old, not_false_eq_true, true_or, if_true, if_false, List.append_nil, a1, a2, y, ← f1.1, List.take_left,
      List.drop_left]
    rw [if_pos ⟨by simp, f1, f2⟩, idx, idx, cut_map _ _ _ fun x hx => (c1 x hx).1, cut_map' _ _ _ fun x hx => (c2 x hx).1]
    rfl
  have entry i f (hf : g.fields[i]? = some f) (hl : f.Lists) k (hk : k ∈ g.parties.places f.src) : l.entry i k = (data k).getD i [] := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    have cut' a (ha : a ∈ g.parties.places g.fields[i].src) : (g.piece i a).take (g.fields[i].listed g.parties a) = (data a).getD i [] ∧
        ((data a).getD i []).length = len (g.fields[i].entryOf g.parties a) := by
      obtain ⟨x, e, lx, ex⟩ := piece i hi a ha
      rw [ex, e, Field.listed, if_pos hl, ← lx hl, List.take_left]; exact ⟨rfl, rfl⟩
    have lt := List.idxOf_lt_length_of_mem hk
    simp only [Landed.entry, l, hf, Gather.landed]
    rw [List.getD_eq_getElem (l := List.map _ g.fields.zipIdx) _ (by simpa using hi), List.getElem_map, List.getElem_zipIdx]
    simp only [zero_add]
    rw [Gather.common_eq (by unfold Field.Sums; unfold Field.Lists at hl; cases e : g.fields[i].route <;> simp_all),
      List.flatMap_congr fun a ha => (cut' a ha).1, cut_map' _ _ _ fun a ha => (cut' a ha).2,
      List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  refine ⟨l, ?_, rfl⟩
  simp only [Chan.receive, e1, e2, landed, check]
  rw [if_pos fun i f hf hl hs _ => entry i f hf hl j hs, if_pos fun i f t hf e c => ?_]
  · rfl
  have hl : f.Lists := by simp [Field.Lists, e]
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  rw [show l.own.getD i [] = g.own handed j i g.fields[i] by simp [l, List.getD_eq_getElem?_getD, hi]]
  simp only [Gather.own, e, if_pos c]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨ne, hk⟩ := mem_others'.1 hk
  obtain ⟨x, ex, lx, ep⟩ := piece i hi k hk
  obtain ⟨b1, b2, -, b4, -⟩ := same k
  rw [ep, ← lx hl, ← List.drop_drop, List.drop_left]
  simp only [e]
  rw [flat_at _ 32 (by simp [Chan.tag, Stream.first]) (mem_others'.2 ⟨ne.symm, c⟩), entry i _ hf hl k hk, ex]
  simp only [Chan.tag, e1, e2, e4, b1, b2, b4, if_true, if_neg ne, keys k]
end Refine.MoulinUnaided.Wire
