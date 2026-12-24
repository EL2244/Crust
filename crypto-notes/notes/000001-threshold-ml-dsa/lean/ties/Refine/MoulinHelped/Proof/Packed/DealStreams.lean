import Refine.MoulinHelped.Proof.Deal.Points
import Refine.MoulinHelped.Proof.Packed.CoordinatorBase
import Refine.MoulinHelped.Proof.Rounding.Test
import Rust.MoulinMajority.Funs.PackedDealing
open Refine.Moulin MoulinHelped MoulinHelped.Packed
/-! # dealing.rs: the streams of a side, and a party's own points -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Aeneas.Std.ControlFlow
open Moulin.Engine (nth)
open Refine.Helped.Audit (Tab Is tab_slice tab_vec)
variable {G : Setup} {X : Tables} {role : Role} {skew : ℕ} {ch : channel.Channel} {H : Here G} {l : packed.layout.Layout}
  {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)}

/-- Value n of the rows that a party draws on a side: row j holds count values of its stream with the party at position j of
the side, to it (out) or from it. The party's own row is 0. -/
def drawnAt (H : Here G) (u : Use) (out : Bool) (side : List (Party G)) (count : ℕ) (h : Bool) (n : ℕ) : ZMod (modulus h) :=
  if n / count < side.length ∧ side.getD (n / count) H.l.party ≠ H.l.party then
    half h (nth ((if out then (H.own.streams (side.getD (n / count) H.l.party)).1 else (H.own.streams (side.getD (n / count) H.l.party)).2) u) (n % count))
  else 0

/-- streams: count draws on the stream with each other party of the side, row by row. -/
theorem streams_spec (S : Side L h) (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (hk : H.l.task.slots ≠ 0)
    {label : Str} {kept : Bool} {u : Use} (hu : u = .point kept ∧ Labels label "point" ∨ u = .deal kept ∧ Labels label "deal")
    {side : Slice Usize} {sd : List (Party G)} (hs : nats side.val = placesOf H.l.task sd) (hsd : sd ⊆ partyList H.l.task) (nd : sd.Nodup)
    (count : Usize) (hcnt : count.val ≤ 2 ^ 21) (out : Bool) :
    packed.dealing.streams (X := X.ext) I ch label kept side count out ⦃ r =>
      Tab (Is L) (show alloc.vec.Vec F from r).val (count.val * sd.length) (drawnAt H u out sd count.val h) ⦄ := by
  have hg := hc.group; have s := hg.sound; have m := s.max; have me := hc.me_eq hr; have mem := hc.member
  have ls : side.val.length = sd.length := by simpa [placesOf] using congrArg List.length hs
  have sz : sd.length ≤ 256 := (nd.subperm hsd).length_le.trans s.size_le
  have big : count.val * sd.length ≤ 2 ^ 21 * 256 := Nat.mul_le_mul hcnt sz
  let pr (j : Party G) : Party G × Party G := if out then (H.l.party, j) else (j, H.l.party)
  let Rows (A : List (Party G)) (pairs : alloc.vec.Vec (Array Usize 2#usize)) (starts : alloc.vec.Vec Usize) : Prop :=
    List.Forall₂ (fun (a : Array Usize 2#usize) (p : Party G × Party G) => nats a.val = [placeOf H.l.task p.1, placeOf H.l.task p.2]) pairs.val (A.map pr) ∧
    List.Forall₂ (fun (x : Usize) j => x.val = count.val * sd.idxOf j) starts.val A
  unfold packed.dealing.streams packed.dealing.streams_loop
  refine spec_bind (Circ.span_loop _ (fun k (z : Bool × alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize) =>
      z.1 = out ∧ Rows ((sd.take k).filter (· ≠ H.l.party)) z.2.1 z.2.2)
    (fun z : channel.Channel × alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize => z.1 = ch ∧ Rows (sd.filter (· ≠ H.l.party)) z.2.1 z.2.2)
    _ _ _ (by simp) ⟨rfl, .nil, .nil⟩ (fun j it it' ⟨o, ps, st⟩ _ hj e ⟨i1, I, J⟩ => ?_) fun it it' ⟨o, ps, st⟩ e ⟨_, I⟩ => ?_) fun ⟨ch', ps, st⟩ ⟨e1, I, J⟩ => ?_
  · obtain rfl : o = out := i1
    have hj : j.val < sd.length := by simpa [ls] using hj
    have pj : (side.val[j.val]'(by omega)).val = placeOf H.l.task sd[j.val] := by
      have := congrArg (·[j.val]?) hs
      rwa [nats_at (by omega), placesOf, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at this
    have l1 := I.length_eq; have l2 := J.length_eq
    have l3 : ((sd.take j.val).filter (· ≠ H.l.party)).length ≤ 256 := (List.length_filter_le ..).trans (by simp; omega)
    rw [List.length_map] at l1
    have : count.val * j.val ≤ count.val * sd.length := Nat.mul_le_mul_left _ hj.le
    unfold packed.dealing.streams_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_succ_eq_append_getElem hj, List.filter_append]
    step as ⟨x, hx⟩
    have same : x = ch.me ↔ sd[j.val] = H.l.party := by
      rw [UScalar.eq_equiv, hx, pj, me]
      exact ⟨placeOf_inj (hsd (List.getElem_mem hj)), fun a => by rw [a]⟩
    by_cases c : sd[j.val] = H.l.party
    · rw [if_neg (by simp [same.2 c]), List.filter_singleton, decide_eq_false (not_not.2 c)]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using I, by simpa using J⟩
    · rw [if_pos (by simpa using same.not.2 c), List.filter_singleton, decide_eq_true c]
      cases o <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      · step as ⟨y, hy⟩; step as ⟨p2, h2⟩; step as ⟨a, ha⟩; step as ⟨s2, h3⟩
        refine ⟨_, rfl, rfl, ?_, ?_⟩
        · rw [h2, List.map_append]; exact List.rel_append I (.cons (by simp [pr, nats, hy, pj, me]) .nil)
        · rw [h3]; exact List.rel_append J (.cons (by rw [ha, nd.idxOf_getElem]) .nil)
  · unfold packed.dealing.streams_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [ls])] at I⟩
  obtain rfl : ch' = ch := e1
  set A := sd.filter (· ≠ H.l.party) with hA
  have inA {j} (hj : j ∈ A) : j ∈ sd ∧ j ≠ H.l.party := by simpa [hA] using hj
  have ndA : A.Nodup := nd.filter _
  have other (j) (hj : j ∈ A) : otherOf H (pr j) = j := by
    cases out
    exacts [if_neg (inA hj).2, if_pos rfl]
  have sl := J.length_eq
  have st' : ∀ k (hk : k < A.length), st.val[k]!.val = count.val * sd.idxOf A[k] := fun k hk => by
    rw [getElem!_pos st.val k (sl ▸ hk)]; exact J.get (sl ▸ hk) hk
  step as ⟨n, hn⟩
  rw [← bind_assoc_eq]
  refine spec_bind (zeros_tab L n) fun z hz => ?_
  simp only [secret_new, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  have lz : z.slice.val.length = count.val * sd.length := by rw [show z.slice.val.length = _ from hz.1, hn]; simp [ls]
  refine spec_bind (deal_name_spec kept) fun nm hnm => ?_
  refine spec_bind (hc.draw_spec (X := X) hr S hu (called := nm.deref) (by rwa [deref_val]) (pairs := ps.deref) (ps := A.map pr) (by rwa [deref_val])
    (fun p hp => ?_) (by rw [List.length_map]; exact (List.length_filter_le ..).trans (by omega)) true hcnt
    (into := z.slice) (tab_goods hz) (starts := st.deref) (by simp [deref_val, sl]) fun k hk => ?_) fun r ⟨r1, r2, r3⟩ =>
    (spec_ok _).2 (tab_of r2 (r1.trans lz) fun i hi => ?_)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    refine ⟨by cases out <;> simp [pr], ?_⟩
    rw [other j hj, Task.partners, if_pos (.inr hk)]
    exact (List.mem_erase_of_ne (inA hj).2).2 (hsd (inA hj).1)
  · have hk : k < A.length := by simpa using hk
    have := Nat.mul_le_mul_left count.val (show sd.idxOf A[k] + 1 ≤ sd.length from List.idxOf_lt_length_of_mem (inA (List.getElem_mem hk)).1)
    rw [deref_val, st' k hk, lz]; exact this
  · have c0 : 0 < count.val := Nat.pos_of_ne_zero fun a => by rw [a] at hi; omega
    have he := Nat.mod_lt i c0; have hk : i / count.val < sd.length := Nat.div_lt_of_lt_mul hi
    show (r.val.map L.val).getD i 0 = _
    rw [r3 i (lz ▸ hi), show (z.slice.val.map L.val).getD i 0 = 0 by rw [show z.slice.val.map L.val = _ from tab_map hz, List.getD_eq_getElem _ _ (by simpa [hn, ls] using hi)]; simp,
      zero_add, List.length_map, deref_val, drawnAt, List.getD_eq_getElem _ _ hk]
    conv_lhs => rw [← Nat.div_add_mod i count.val]
    rw [blocks_sum he (fun k => st.val[k]!.val) (fun k => sd.idxOf (A.getD k H.l.party)) (fun k hk => by rw [st' k hk, List.getD_eq_getElem _ _ hk])
      fun k e => (if true = true then 1 else -1) * (A.map pr)[k]?.elim 0 fun p => half h (nth (H.arcAt X (otherOf H p) p.1 p.2 u) e)]
    have key : ∀ n (hn : n < A.length), sd.idxOf (A.getD n H.l.party) = i / count.val ↔ A[n] = sd[i / count.val] := fun n hn => by
      rw [List.getD_eq_getElem _ _ hn]
      exact ⟨fun a => by simp only [← a, List.getElem_idxOf], fun a => by rw [a, nd.idxOf_getElem]⟩
    by_cases a : sd[i / count.val] = H.l.party
    · rw [if_neg (show ¬ (i / count.val < sd.length ∧ sd[i / count.val] ≠ H.l.party) from fun c => c.2 a)]
      exact sum_eq_zero fun n hn => if_neg fun v => (inA (List.getElem_mem (mem_range.1 hn))).2 (((key n (mem_range.1 hn)).1 v).trans a)
    · have a' : sd[i / count.val] ∈ A := by simp [hA, a]
      obtain ⟨n, hn, en⟩ := List.getElem_of_mem a'
      have N := hN.out (hsd (List.getElem_mem hk)) a u
      rw [if_pos (show i / count.val < sd.length ∧ sd[i / count.val] ≠ H.l.party from ⟨hk, a⟩), sum_eq_single n (fun m hm ne => if_neg fun v => ne (ndA.getElem_inj_iff.1 (((key m (mem_range.1 hm)).1 v).trans en.symm)))
        (fun v => absurd (mem_range.2 hn) v), if_pos ((key n hn).2 en)]
      simp only [List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some, Option.elim_some, en, other _ a', if_true, one_mul]
      cases out
      · simp only [pr, Bool.false_eq_true, if_false, N.2]
      · simp only [pr, if_true, N.1]

/-- The rows of a side, with the party's own row y in place. -/
theorem own_rows {sd : List (Party G)} (nd : sd.Nodup) (hi : H.l.party ∈ sd) {u out D} {v y : List F} {f : ℕ → ZMod (modulus h)}
    (hv : Tab (Is L) v (D * sd.length) (drawnAt H u out sd D h)) (hy : Tab (Is L) y D f) :
    Tab (Is L) (v.setSlice! (D * sd.idxOf H.l.party) y) (D * sd.length) (rowsOf sd D fun j g => if j = H.l.party then f g else
      half h (nth ((if out then (H.own.streams j).1 else (H.own.streams j).2) u) g)) := by
  have p := List.idxOf_lt_length_of_mem hi
  refine hv.setSlice (hy.congr fun g hg => by rw [rowsOf_at p hg, List.getElem_idxOf, if_pos rfl]) fun j hj c => ?_
  have c0 : 0 < D := Nat.pos_of_ne_zero fun a => by rw [a] at hj; omega
  have hk : j / D < sd.length := Nat.div_lt_of_lt_mul hj
  have ne : sd[j / D] ≠ H.l.party := fun a => by
    have e : sd.idxOf H.l.party = j / D := by rw [← a, nd.idxOf_getElem]
    have := Nat.div_add_mod j D; have := Nat.mod_lt j c0
    rw [e] at c; omega
  rw [drawnAt, List.getD_eq_getElem _ _ hk, if_pos ⟨hk, ne⟩, rowsOf, List.getElem?_eq_getElem hk, Option.elim_some, if_neg ne]
omit [Fact (modulus h).Prime] in
theorem row_put (v : alloc.vec.Vec F) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F) v ⟨a, b⟩ ⦃ s back => s.val.length = b.val - a.val ∧
      ∀ y : Slice F, (back y).val = v.val.setSlice! a.val y.val ⦄ := by
  step as ⟨s, back, h1, h2, h3⟩
  exact ⟨h2, fun y => by rw [h3]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val]⟩
/-- outputs: the party's points of a deal, from its own row f and the streams from the other parties of S. -/
theorem outputs_spec (S : Side L h) (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X) (hl : LayoutIs l H.l.task)
    {label : Str} {kept : Bool} {u : Use} (hu : u = .point kept ∧ Labels label "point" ∨ u = .deal kept ∧ Labels label "deal")
    (hi : H.l.party ∈ H.l.task.parties) {own : Slice F} {cnt : ℕ} {f : ℕ → ZMod (modulus h)} (ho : Tab (Is L) own.val cnt f) (hcnt : cnt ≤ 2 ^ 21)
    (count : Usize) (hcount : count.val ≤ Packed.width H.l.task * cnt) :
    packed.dealing.outputs (X := X.ext) I ch l label kept own count ⦃ r =>
      Tab (Is L) (show alloc.vec.Vec F from r).val count.val (fun n => ∑ j ∈ H.l.task.parties, (G.point j : ZMod (modulus h)) ^ (n % Packed.width H.l.task) *
        (if j = H.l.party then f (n / Packed.width H.l.task) else half h (nth ((H.own.streams j).2 u) (n / Packed.width H.l.task)))) ⦄ := by
  have hg := hc.group; have s := hg.sound; have m := s.max; have F' := hl.facts; have w := F'.width_le; have ew := hl.width
  have so := parties_eq F'; have lo := s.olds_le; have mi := mem_olds.2 hi
  have me : ch.me.val = H.l.task.partyList.idxOf H.l.party := by rw [hc.me_eq hr, placeOf, so]
  have p := List.idxOf_lt_length_of_mem mi
  have lw : own.len.val = cnt := by simpa using ho.1
  have b1 : cnt * (ch.me.val + 1) ≤ cnt * H.l.task.partyList.length := Nat.mul_le_mul_left _ (by omega)
  have b2 : cnt * H.l.task.partyList.length ≤ 2 ^ 21 * 128 := Nat.mul_le_mul hcnt lo
  unfold packed.dealing.outputs
  refine spec_bind hg.olds_spec fun ol hol => spec_bind (streams_spec S hc hr hN hl.ok.packed hu (side := ol.deref) (sd := H.l.task.partyList) (by rwa [deref_val])
    (List.subset_append_left _ _) (sort_nodup _ _) own.len (by omega) false) fun rows hrows => ?_
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  rw [lw] at hrows
  rw [← lw, Nat.mul_succ] at b1
  step as ⟨i2, h2⟩; step as ⟨i4, h4⟩
  have : own.len.val * i4.val = own.len.val * ch.me.val + own.len.val := by rw [h4, Nat.mul_succ]
  step as ⟨i5, h5⟩
  refine spec_bind (row_put rows i2 i5 (by omega) (by rw [show rows.val.length = _ from hrows.1, ← lw]; omega)) fun ⟨s1, back⟩ ⟨l1, hb⟩ => ?_
  refine spec_bind (Pₘ := fun y : Slice F => y = own) ?_ fun s2 e2 => ?_
  · simp only [core.slice.Slice.copy_from_slice]
    rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 rfl
  subst e2
  rw [← bind_assoc_eq]
  refine spec_bind (zeros_tab L count) fun z hz => spec_bind (vandermonde_spec L _ l.width) fun vm ⟨g1, g2⟩ => ?_
  refine spec_bind (mix_tab m (ls := H.l.task.partyList) (sort_nodup _ _) (by omega) (s := H.l.task.parties) (fun j => mem_olds.symm) (rows := (back s2).deref) (D := s2.len)
    (W := l.width) (by rw [deref_val, hb, h2, lw, me]; exact own_rows (sort_nodup _ _) mi hrows ho) (ws := vm.deref)
    (w := fun r j => (G.point j : ZMod (modulus h)) ^ r) (by rwa [deref_val]) (by rw [deref_val, g2, deref_val, hg.old]; simp only [List.map_map]; rfl)
    (out := z.slice) (tab_goods hz) (by rw [show z.slice.val.length = _ from hz.1, ew, lw]; exact hcount) (by omega) (by omega)) fun r hr' => (spec_ok _).2 ?_
  rw [show z.slice.val.length = _ from hz.1, ew] at hr'
  exact hr'
end Refine.Helped.Packed
