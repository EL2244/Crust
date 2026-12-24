import Refine.FrazilLarge.Statement.Messages
import Refine.FrazilLarge.Proof.Model.Terms
import Refine.FrazilLarge.Proof.Rules.Moves
/-! # The messages of a list hold the terms of the model -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Refine.LargeEngine.Proof Classical
open frazil_large.list (Signer)
open Common (Bytes)
open _root_.LargeTables.Wire (Rings Mine position keepers)
open Holder.Rule (bind_ok need_ok pure_ok orElse_ok)

variable {π : LargeTables.Profile} {R : Rings π} {ρ : Reading R} {m : Mine R} {j : π.Party} {v : LargeTables.View π} {s : Signer} {o : Opened}
theorem terms_sealed (h : Mirrors ρ m j v s o) {i x} (hx : o.positions[i]? = some x) (use : ℕ) (φ : K) (t : π.Party → R.K)
    (ht : ∀ l ∈ v.list.signers, ρ.k (t l) = (if h : (listed v.list.signers).idxOf l.val < π.T then
      ρ.k ((m.attempt (position v i).attempt).blind ⟨_, h⟩) else 0) * (φ * o.weight)) : o.terms s use i φ = sealed ρ j v s o use i t := by
  obtain ⟨-, h2, h3, h4⟩ := h.signers
  unfold Opened.terms sealed
  congr 1
  rw [hx, Option.map_some, Option.getD_some, (h.items i x hx).1]
  have len : (v.list.signers.sort (· ≤ ·)).length = π.T := by rw [Finset.length_sort, h3]
  refine List.ext_getElem (by simp [h3]) fun k a b => ?_
  have hk : k < π.T := by simpa using a
  have hk' : k < (listed v.list.signers).length := by simpa [listed, h3] using hk
  have nd : (listed v.list.signers).Nodup := (listed_rising _).imp ne_of_lt
  have at' : ((v.list.signers.sort (· ≤ ·))[k]'(by omega)).val = (listed v.list.signers)[k] := by simp [listed]
  have idx : (listed v.list.signers).idxOf ((v.list.signers.sort (· ≤ ·))[k]'(by omega)).val = k := by rw [at']; exact nd.idxOf_getElem k hk'
  have mem : (v.list.signers.sort (· ≤ ·))[k]'(by omega) ∈ v.list.signers := (Finset.mem_sort _).1 (List.getElem_mem _)
  simp only [List.getElem_mapIdx, List.getElem_ofFn, List.getElem_map]
  rw [ht _ mem]
  simp only [idx, dif_pos hk]
  congr 1
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · rw [h.weight.1, h4] at e
    refine Fin.ext (at'.trans ?_)
    subst e
    exact List.getElem_idxOf _
  · rw [h.weight.1, h4, ← e, idx]

theorem messages : Messages := by
  intro π R ρ m j v s A y p O hp hr
  obtain ⟨t1, t2⟩ := terms p π R ρ hp hr m j A y
  refine ⟨fun μ coin l me hj => ?_, fun o h => ⟨fun κ z t ht hκ ne e => ?_, fun i z hi hn e => ?_⟩⟩
  · simp only [starts, me]; rw [t1 _ _ hj]
  · unfold Opened.number at e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨picks, -, e⟩ := bind_ok e
    obtain ⟨x, hx⟩ : ∃ x, o.positions[0]? = some x := by cases q : o.positions <;> simp_all
    rw [pure_ok e]
    refine ⟨⟨h.signers, h.weight, h.coin, h.items⟩, rfl, ?_⟩
    dsimp only
    rw [h.signers.1]
    congr 1
    refine terms_sealed (m := m) (o := { o with picks := picks, points := _, d := _ }) ⟨h.signers, h.weight, h.coin, h.items⟩ hx 1 _ _ fun l hl => ?_
    rw [(t2 v O h.signers.2.1 l hl).1 t ht, h.weight.2, h.signers.2.2.2, h.coin, hκ]
  · unfold Opened.body at e
    obtain ⟨x, hx, e⟩ := bind_ok e
    obtain ⟨load, hl, e⟩ := bind_ok e
    have hx : o.positions[i.val]? = some x := hi ▸ orElse_ok (Option.some.inj hx)
    have hl := orElse_ok (Option.some.inj hl)
    have bit : verdict x.kit (firstCell (Rust.number ((o.told.drop (8 * i)).take 8))) = ρ.k ((m.kit (position v i).kit).bit (LargeTables.Wire.cellOf v i)) := by
      rw [hn, ← numbers.2.2.2 π v i]; exact (h.items i x hx).2 _
    have a := terms_sealed h hx 2 (1 + _) (m.term j A y (.release v) O i).1 fun l hl => by
      rw [((t2 v O h.signers.2.1 l hl).2 i).1, h.weight.2, h.signers.2.2.2]
    have b := terms_sealed h hx 3 _ (m.term j A y (.release v) O i).2 fun l hl => by
      rw [((t2 v O h.signers.2.1 l hl).2 i).2, h.weight.2, h.signers.2.2.2]
    rw [pure_ok e]
    refine ⟨by split <;> exact ⟨h.signers, h.weight, h.coin, h.items⟩, x, hx, load, hl, ?_⟩
    rw [hi, bit, a, b, h.signers.1]
    split <;> rfl

theorem mirrorsMet : MirrorsMet := by
  intro π R ρ j O s μ coin κ l onto me hj card len
  choose back hb using onto
  refine ⟨{ attempt := fun a => { blind := fun b => back ((l[a]?.elim [] (elsK ·.attempt.blinds.val)).getD b 0) }
            kit := fun a => { bit := fun c => back (l[a]?.elim 0 (verdict ·.kit c)) }, coin := fun _ => back κ },
    { list := ⟨O, [], 0, (List.range l.length).map fun i => ⟨i, 0, i⟩⟩ }, rfl, by simp, ⟨me, hj, card, rfl⟩, by simp [starts, me], (hb _).symm, fun i x hx => ?_⟩
  have hx : l[i]? = some x := hx
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have n := len x (List.mem_of_getElem? hx)
  simp only [position, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some, hx, Option.elim_some, hb]
  refine ⟨List.ext_getElem (by simp [elsK, n]) fun k a b => ?_, fun _ => trivial⟩
  simp [List.getElem?_eq_getElem a]

theorem through_eq {p : profile.Profile} (hp : Listed p) (hr : Reads ρ p) (n : ℕ) (g : ℕ → π.Party) (inj : Set.InjOn g (Finset.range n))
    (nodes ys : List (Pt .Wide)) (len : nodes.length = n) (hn : ∀ k < n, nodes.getD k 0 = pointAt p.terms .Wide (g k)) (y : π.Party → R.long.P)
    (hy : ∀ k < n, ρ.long (ys.getD k 0) = y (g k)) (z : Pt .Wide) : ρ.long (through nodes ys z) = R.long.extend ((Finset.range n).image g) y (ρ.long z) := by
  unfold through LargeTables.Ring.extend
  rw [len, map_sum, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [map_mul, hy i hi', weightAt, len, map_prod]
  congr 1
  unfold SeedEngine.Points.weight
  refine Finset.prod_nbij g (fun k hk => ?_) (inj.mono fun k hk => Finset.mem_of_mem_erase hk) (fun l hl => ?_) fun k hk => ?_
  · obtain ⟨a, c⟩ := Finset.mem_erase.1 hk
    simp only [Finset.mem_erase]
    exact ⟨fun e => a (inj c hi e), Finset.mem_image_of_mem _ c⟩
  · simp only [Finset.mem_coe, Finset.mem_erase] at hl
    obtain ⟨a, c⟩ := hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 c
    exact ⟨k, Finset.mem_erase.2 ⟨fun e => a (e ▸ rfl), hk⟩, rfl⟩
  · obtain ⟨a, c⟩ := Finset.mem_erase.1 hk
    have ne : g i ≠ g k := fun e => a (inj hi c e).symm
    rw [hn i hi', hn k (Finset.mem_range.1 c), map_mul, map_sub,
      map_inverse ρ.long (unit_points .Wide hp.valid (hr.sizes.1 ▸ (g i).2) (hr.sizes.1 ▸ (g k).2) (Fin.val_ne_of_ne ne)), map_sub,
      (hr.points _).2.1, (hr.points _).2.1]

theorem keeper : Keeper := by
  intro π R ρ m j v s o told b p f n at' hp hr h hf rk n16 ⟨e1, e2⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.signers
  set L := v.list.signers.sort (· ≤ ·) with hL
  have len : L.length = π.T := by rw [hL, Finset.length_sort, h3]
  have nd : o.signers.Nodup := h4 ▸ (listed_rising _).imp ne_of_lt
  have sl : o.signers.length = π.T := by rw [h4, listed, List.length_map, len]
  have val (r : ℕ) (c : r < π.T) : o.signers[r]! = (L.getD r j).val := by
    rw [h4, listed, getElem!_pos _ r (by rw [List.length_map, len]; exact c), List.getElem_map, List.getD_eq_getElem _ _ (len ▸ c)]
  have idx (r : ℕ) (c : r < π.T) : o.signers.idxOf (L.getD r j).val = r := by
    rw [← val r c, getElem!_pos _ r (sl ▸ c)]; exact nd.idxOf_getElem r _
  have own : L.getD o.rank j = j := Fin.ext <| by
    rw [← val _ (by omega), h.weight.1, getElem!_pos o.signers _ (List.idxOf_lt_length_of_mem (h4 ▸ mem_listed.2 h2))]; exact List.getElem_idxOf _
  set G := givenTo p o.rank with hG
  have gnd : G.Nodup := List.nodup_range.filter _
  have gmem (r : ℕ) : r ∈ G ↔ r < f + 1 ∧ r ≠ o.rank := by simp [hG, givenTo, f]
  have glen : G.length = f := by
    have := (List.perm_cons_erase (List.mem_range.2 (show o.rank < f + 1 by omega))).length_eq
    rw [List.nodup_range.erase_eq_filter] at this
    have e : G = (List.range (f + 1)).filter (· != o.rank) := List.filter_congr fun x _ => by by_cases q : x = o.rank <;> simp [q]
    rw [e]; simp only [List.length_range, List.length_cons] at this; omega
  have gat (k : ℕ) (c : k < f) : G.getD k 0 ∈ G := by rw [List.getD_eq_getElem _ _ (glen ▸ c)]; exact List.getElem_mem _
  let I (k : ℕ) := (o.rank :: G).getD k 0
  have Ilt (k : ℕ) (c : k < f + 1) : I k < f + 1 := by
    cases k with
    | zero => exact Nat.lt_succ_of_le rk
    | succ k => exact ((gmem _).1 (gat k (by omega))).1
  have Ind : (o.rank :: G).Nodup := List.nodup_cons.2 ⟨fun c => ((gmem _).1 c).2 rfl, gnd⟩
  let g (k : ℕ) := L.getD (I k) j
  have inj : Set.InjOn g (Finset.range (f + 1)) := fun a ha c hc e => by
    have ha : a < f + 1 := by simpa using ha
    have hc : c < f + 1 := by simpa using hc
    have q : I a = I c := by rw [← idx _ ((Ilt a ha).trans_le hf), ← idx _ ((Ilt c hc).trans_le hf)]; exact congrArg (fun x : π.Party => o.signers.idxOf x.val) e
    simp only [I] at q
    rw [List.getD_eq_getElem _ _ (by simpa [glen] using ha), List.getD_eq_getElem _ _ (by simpa [glen] using hc)] at q
    exact (Ind.getElem_inj_iff).1 q
  have img : (Finset.range (f + 1)).image g = insert j ((keepers v.list.signers).erase j) := by
    have hj : j ∈ keepers v.list.signers := by
      rw [keepers_iff, List.mem_take_iff_idxOf_lt (mem_listed.2 h2), ← h4, ← h.weight.1, hr.sizes.2.1]; omega
    rw [Finset.insert_erase hj]
    ext l
    rw [Finset.mem_image, keepers_iff, hr.sizes.2.1, ← h4]
    refine ⟨fun ⟨k, hk, e⟩ => ?_, fun c => ?_⟩
    · have lt := Ilt k (Finset.mem_range.1 hk)
      rw [← e, List.mem_take_iff_idxOf_lt (by rw [← val _ (lt.trans_le hf), getElem!_pos _ _ (sl ▸ lt.trans_le hf)]; exact List.getElem_mem _), idx _ (lt.trans_le hf)]
      exact lt
    · have mem := List.mem_of_mem_take c
      rw [List.mem_take_iff_idxOf_lt mem] at c
      have r : o.signers.idxOf l.val ∈ o.rank :: G := by
        rw [List.mem_cons, gmem]; by_cases q : o.signers.idxOf l.val = o.rank <;> simp [q]; omega
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem r
      refine ⟨k, Finset.mem_range.2 (by simpa [glen] using hk), Fin.ext ?_⟩
      simp only [g, I]
      rw [List.getD_eq_getElem _ _ hk, e, ← val _ (c.trans_le hf), getElem!_pos o.signers _ (List.idxOf_lt_length_of_mem mem)]
      exact List.getElem_idxOf _
  have main (i : ℕ) (hi : i < n) (z : Pt .Wide) : ρ.long (through ((s.share.me.val :: G.map (o.signers[·]!)).map (pointAt p.terms .Wide))
      (pointNo o.points i :: (List.range f).map fun k => pointNo ((b.drop (64 * n * k)).take (64 * n)) i) z) = at' (ρ.long z) i := by
    have i16 : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt (by omega)
    refine (through_eq hp hr (f + 1) g inj _ _ (by simp [glen]) (fun k c => ?_) _ (fun k c => ?_) z).trans (by rw [img]; rfl)
    · cases k with
      | zero => simp only [g, I, List.getD_cons_zero, List.map_cons, own, h1]
      | succ k =>
        have c : k < f := by omega
        simp only [g, I, List.map_cons, List.getD_cons_succ]
        rw [← val _ ((((gmem _).1 (gat k c)).1).trans_le hf), List.getD_eq_getElem _ _ (by simpa [glen] using c), List.getD_eq_getElem _ _ (glen ▸ c)]
        simp
    · cases k with
      | zero => simp only [g, I, List.getD_cons_zero, own, Function.update_self, i16]
      | succ k =>
        have c : k < f := by omega
        have q := (gmem _).1 (gat k c)
        have ne : g (k + 1) ≠ j := fun e => q.2 (by rw [h.weight.1, ← e]; exact (idx _ (q.1.trans_le hf)).symm)
        rw [Function.update_of_ne ne]
        simp only [givenIn, g, I, List.getD_cons_succ, i16]
        rw [idx _ (q.1.trans_le hf), ← hG, List.getD_eq_getElem G _ (glen ▸ c), gnd.idxOf_getElem, List.getD_eq_getElem _ _ (by simpa using c)]
        simp [n]
  refine ⟨e2.symm.trans (List.flatMap_congr fun i hi => ?_), fun l i => through ((s.share.me.val :: G.map (o.signers[·]!)).map (pointAt p.terms .Wide))
      (pointNo o.points i :: (List.range f).map fun k => pointNo ((b.drop (64 * n * k)).take (64 * n)) i) (pointAt p.terms .Wide l),
    fun l i hi => by rw [main i hi, (hr.points l).2.1], ?_⟩
  · rw [(hr.slots.2 _).2.1, hr.numbers.2.1, ← main i (List.mem_range.1 hi), hr.values.2.2.2.1]
    have : NeZero R.long.N := ⟨by rw [hr.values.2.1]; positivity⟩
    congr 1
    rw [traceOf, ← Int.toNat_natCast (ZMod.val _), ZMod.val_intCast, hr.values.2.1]; rfl
  · rw [← e1, h1]
    congr 2
    exact List.ext_getElem (by simp [hG, p]) fun k a c => by simp [hG, p, n]

theorem sent_holds : Sent := ⟨messages, mirrorsMet, keeper⟩

end Refine.FrazilLarge.Model
