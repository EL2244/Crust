import Refine.MoulinUnaided.Statement.HonestRun
import Refine.MoulinUnaided.Proof.Honest
/-! # Each party takes an honest reply -/
namespace Refine.MoulinUnaided.Wire.Run
open Common _root_.Moulin Classical

theorem in_all {ps : Parties} {s k} (h : k ∈ ps.places s) : k ∈ ps.places .all := by
  cases s <;> simp [Parties.places, List.mem_range'_1] at h ⊢ <;> omega
theorem piece_of {O ch data} {g : Gather} {dg} (same : Alike g.parties dg ch) (sent : g.Sent O ch data)
    i (hi : i < g.fields.length) k (hk : k ∈ g.parties.places g.fields[i].src) : ∃ x, (data k).getD i [] = x ∧
      (g.fields[i].Lists → x.length = len (g.fields[i].entryOf g.parties k)) ∧ g.piece i k = x ++ match g.fields[i].route with
        | .echo t => (g.parties.others g.fields[i].dst k).flatMap fun a => (ch k).tag O t k a x | _ => [] := by
    obtain ⟨all, came⟩ := sent
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun e : g.came k = none => by
      have : k ∈ g.owing := List.mem_filter.2 ⟨sender_of (List.getElem_mem hi) hk, by simpa⟩
      simp [all] at this
    obtain ⟨rfl, -, sized⟩ := came k y hy
    obtain ⟨e1, e2, e3, -⟩ := same k (in_all hk)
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
theorem routed : Routed := by
  intro O ch data g handed dg i f x same sent hf e size wrote j hj
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  simp only [Gather.own, e, if_pos hj]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨ne, hk⟩ := mem_others'.1 hk
  obtain ⟨y, ey, -, ep⟩ := piece_of same sent i hi k hk
  simp only [e, List.append_nil] at ep
  rw [ep, ← ey, wrote k hk, zero_add, flat_at _ _ (size k) (mem_others'.2 ⟨ne.symm, hj⟩)]
set_option maxHeartbeats 800000 in
theorem takes : Takes := by
  rintro O ch data g handed dg same fine fields hh ⟨all, came⟩ j hj
  have whole : g.Whole := ⟨fine, fields, fun i y h => (came i y h).2.1, all⟩
  have piece := piece_of same ⟨all, came⟩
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
      have := hand a b e
      have n : handed.length = b.length + 1 := by simpa using congrArg List.length this
      by_cases hs : j ∈ g.parties.places .signers
      swap
      · simp only [d, if_neg hs, if_neg (show ¬ j + 1 < handed.length by simp [Parties.places] at hs; omega)]; exact ⟨rfl, .nil⟩
      have lj : j < b.length := by rw [l]; simpa [Parties.places] using hs
      simp only [d, if_pos hs, if_pos (show j + 1 < handed.length by omega)]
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
  let read (x : Field × ℕ) : Bytes := if x.1.ReadBy g.parties j then g.common handed x.2 x.1 else []
  have c0 : ∀ x ∈ g.fields.zipIdx, Fits (if x.1.ReadBy g.parties j then x.1.common g.parties else []) (read x) := fun x hx => by
    simp only [read]; split_ifs; exacts [c1 x hx, ⟨rfl, .nil⟩]
  have f0 := fits_flatMap c0; have f2 := fits_flatMap c2
  obtain ⟨e1, e2, -, e4, keys⟩ := same j hj
  let rest : Option Bytes := if g.parties.IsNew j then some ((g.landed handed).restHash O) else none
  let l : Landed := ⟨g.fields, g.parties, g.fields.zipIdx.map read, g.fields.zipIdx.map fun x => g.own handed j x.2 x.1, rest⟩
  have toward (c : Field × ℕ → Bytes) (s) : (⟨g.fields, g.parties, g.fields.zipIdx.map c, [], none⟩ : Landed).toward s =
      g.fields.zipIdx.flatMap fun x => if (x.1.dst = .signers) = s then c x else [] := by
    rw [Landed.toward]
    conv_lhs => rw [← List.zipIdx_map_fst 0 g.fields]
    rw [List.zipIdx_map_fst, show g.fields.zip (g.fields.zipIdx.map c) = g.fields.zipIdx.map fun x => (x.1, c x) by
      conv_lhs => rw [← List.zipIdx_map_fst 0 g.fields]
      rw [List.zipIdx_map_fst, ← List.zip_map', List.zipIdx_map_fst]]
    induction g.fields.zipIdx with
    | nil => rfl
    | cons x t ih => rw [List.map_cons, List.filter_cons, List.flatMap_cons, ← ih]; split_ifs <;> simp_all
  have thin (new : g.parties.IsNew j) : (g.landed handed).toward false = g.fields.zipIdx.flatMap read ∧
      l.toward false = g.fields.zipIdx.flatMap read :=
    ⟨(toward (fun x => g.common handed x.2 x.1) false).trans (List.flatMap_congr fun x _ => by simp [read, Field.ReadBy, new]),
      (toward read false).trans (List.flatMap_congr fun x _ => by by_cases d : x.1.dst = .signers <;> simp [read, Field.ReadBy, new, d])⟩
  have full (old : ¬ g.parties.IsNew j) : read = fun x => g.common handed x.2 x.1 := funext fun x => if_pos (.inl old)
  have some' (new : g.parties.IsNew j) : 0 < g.parties.new := by simp [Parties.places, Parties.IsNew] at hj new; omega
  have y : g.reply handed O j = (g.fields.zipIdx.flatMap read ++ rest.getD []) ++ g.fields.zipIdx.flatMap fun x => g.own handed j x.2 x.1 := by
    rw [Gather.reply]
    by_cases new : g.parties.IsNew j
    · rw [if_neg (not_not.2 new), if_pos (some' new), Landed.thinned, (thin new).1]; simp only [rest, if_pos new]; rfl
    · rw [if_pos new, full new]; simp only [rest, if_neg new, Option.getD_none, List.append_nil]; rfl
  have f1 : Fits ((g.fields.zipIdx.flatMap fun x => if x.1.ReadBy g.parties j then x.1.common g.parties else []) ++
      if g.parties.IsNew j then [.bytes 64] else []) (g.fields.zipIdx.flatMap read ++ rest.getD []) := by
    rw [fits_append, ← f0.1, List.take_left, List.drop_left]
    refine ⟨f0, ?_⟩
    simp only [rest]; split_ifs
    exacts [fits_bytes (by simp [Landed.restHash, Gather.landed, Calls.digest]), ⟨rfl, .nil⟩]
  have landed : land g.fields g.parties j (g.reply handed O j) = some l := by
    have a1 : g.fields.flatMap (fun f => if f.ReadBy g.parties j then f.common g.parties else []) =
        g.fields.zipIdx.flatMap fun x => if x.1.ReadBy g.parties j then x.1.common g.parties else [] := by rw [List.flatMap, idx]; rfl
    have a2 : g.fields.flatMap (·.own g.parties j) = g.fields.zipIdx.flatMap fun x => x.1.own g.parties j := by rw [List.flatMap, idx]; rfl
    simp only [land, a1, a2, y, ← f1.1, List.take_left, List.drop_left]
    rw [if_pos ⟨by simp, f1, f2⟩, idx, idx, List.append_assoc, cut_map _ _ _ fun x hx => (c0 x hx).1, cut_map' _ _ _ fun x hx => (c2 x hx).1]
    simp only [l, rest]
    split_ifs
    · rw [Option.getD_some, List.length_append, show ((g.landed handed).restHash O).length = 64 by
        simp [Landed.restHash, Gather.landed, Calls.digest], Nat.add_sub_cancel, List.drop_left]
    · rfl
  have common i f (hf : g.fields[i]? = some f) (hr : f.ReadBy g.parties j) : l.common.getD i [] = g.common handed i f := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    rw [List.getD_eq_getElem _ _ (by simpa [l] using hi)]; simp [l, read, hr]
  have entry i f (hf : g.fields[i]? = some f) (hl : f.Lists) (hr : f.ReadBy g.parties j) k (hk : k ∈ g.parties.places f.src) :
      l.entry i k = (data k).getD i [] := by
    have common := common i f hf hr
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    have cut' a (ha : a ∈ g.parties.places g.fields[i].src) : (g.piece i a).take (g.fields[i].listed g.parties a) = (data a).getD i [] ∧
        ((data a).getD i []).length = len (g.fields[i].entryOf g.parties a) := by
      obtain ⟨x, e, lx, ex⟩ := piece i hi a ha
      rw [ex, e, Field.listed, if_pos hl, ← lx hl, List.take_left]; exact ⟨rfl, rfl⟩
    have lt := List.idxOf_lt_length_of_mem hk
    rw [Landed.entry, show l.fields[i]? = _ from hf]
    dsimp only
    rw [common, show l.parties = g.parties from rfl, Gather.common_eq (by unfold Field.Sums; unfold Field.Lists at hl; cases e : g.fields[i].route <;> simp_all),
      List.flatMap_congr fun a ha => (cut' a ha).1, cut_map' _ _ _ fun a ha => (cut' a ha).2,
      List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  refine ⟨l, ?_, ?_, rfl, common⟩
  swap
  · by_cases new : g.parties.IsNew j
    · have re : g.parties.reshare := by by_contra no; have := fine.2.2 no; have := some' new; omega
      simp only [Landed.digest, show l.parties = g.parties from rfl, show (g.landed handed).parties = g.parties from rfl, if_pos re,
        (thin new).1, (thin new).2]
      rw [show l.restHash O = (g.landed handed).restHash O by simp [Landed.restHash, l, rest, new]]
    · simp only [l, rest, if_neg new, full new]; rfl
  simp only [Chan.receive, e1, e2, landed, check]
  rw [if_pos fun i f hf hl hs hr => entry i f hf hl hr j hs, if_pos fun i f t hf e c => ?_]
  · rfl
  have hl : f.Lists := by simp [Field.Lists, e]
  have hr : f.ReadBy g.parties j := by
    by_contra no
    simp only [Field.ReadBy, not_or, not_not] at no
    rw [no.2] at c; simp [Parties.places, Parties.IsNew] at c no; omega
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  rw [show l.own.getD i [] = g.own handed j i g.fields[i] by simp [l, List.getD_eq_getElem?_getD, hi]]
  simp only [Gather.own, e, if_pos c]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨ne, hk⟩ := mem_others'.1 hk
  obtain ⟨x, ex, lx, ep⟩ := piece i hi k hk
  obtain ⟨b1, b2, -, b4, -⟩ := same k (in_all hk)
  rw [ep, ← lx hl, ← List.drop_drop, List.drop_left]
  simp only [e]
  rw [flat_at _ 32 (by simp [Chan.tag, Stream.first]) (mem_others'.2 ⟨ne.symm, c⟩), entry i _ hf hl hr k hk, ex]
  simp only [Chan.tag, e1, e2, e4, b1, b2, b4, if_true, if_neg ne, keys k (in_all hk)]
end Refine.MoulinUnaided.Wire.Run
