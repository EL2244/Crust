import MoulinTracked.Proof.Lines35.LibDegB
import MoulinTracked.Proof.Lines35.LibNamesDefs

open Finset
open scoped BigOperators Classical

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {p : Prof} [NeZero p.f]

lemma dir_lt (hp : p.Good) (n : Fin p.H) : (p.dirOf n).1 < p.dirs := by
  have h0 : 0 < p.plane := Nat.mul_pos (Nat.pos_of_neZero _) (Nat.pos_of_neZero _)
  have hn := n.2
  have hH := hp.H
  have ht : p.type2 * p.plane ≤ p.dirs * p.plane := Nat.mul_le_mul_right _ hp.t2
  have hd := hp.drop
  unfold Prof.dirOf
  split_ifs with h
  · exact (Nat.div_lt_iff_lt_mul h0).2 (by omega)
  · exact (Nat.div_lt_iff_lt_mul h0).2 (by omega)

lemma same_dir (hp : p.Good) {n m : Fin p.H} {x : Fin 93} (hx : p.pt n x = p.pt m x)
    (hd : (p.dirOf n).1 = (p.dirOf m).1) : n = m := by
  obtain ⟨-, bn⟩ := dirOf_bd hp n
  obtain ⟨-, bm⟩ := dirOf_bd hp m
  have f0 := hp.prime.pos
  have e1 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hx).2).1
  have e3 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hx).2).2
  simp only [hd] at e1 e3
  have d1 : (p.dirOf n).2 / p.f % p.f = (p.dirOf m).2 / p.f % p.f := Nat.ModEq.add_right_cancel' _ e1
  have d2 : (p.dirOf n).2 % p.f % p.f = (p.dirOf m).2 % p.f % p.f := Nat.ModEq.add_right_cancel' _ e3
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul f0).2 bn), Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul f0).2 bm)] at d1
  rw [Nat.mod_mod, Nat.mod_mod] at d2
  refine Fin.ext (dirOf_inj hp (Prod.ext hd ?_))
  rw [← Nat.div_add_mod (p.dirOf n).2 p.f, ← Nat.div_add_mod (p.dirOf m).2 p.f, d1, d2]

lemma cast_pt {n m : Fin p.H} {x : Fin 93} (hx : p.pt n x = p.pt m x) :
    (((p.dirOf n).2 / p.f : ℕ) : ZMod p.f) + (p.dirOf n).1 * (x : ℕ) = ((p.dirOf m).2 / p.f : ℕ) + (p.dirOf m).1 * (x : ℕ) ∧
    (((p.dirOf n).2 % p.f : ℕ) : ZMod p.f) + (p.dirOf n).1 * (p.dirOf n).1 * (x : ℕ) =
      ((p.dirOf m).2 % p.f : ℕ) + (p.dirOf m).1 * (p.dirOf m).1 * (x : ℕ) := by
  have c1 := (ZMod.natCast_eq_natCast_iff' _ _ p.f).2 (congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hx).2).1)
  have c2 := (ZMod.natCast_eq_natCast_iff' _ _ p.f).2 (congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hx).2).2)
  simp only [Nat.cast_add, Nat.cast_mul] at c1 c2
  exact ⟨c1, c2⟩

lemma cast_inj (hp : p.Good) {u v : ℕ} (hu : u < p.f) (hv : v < p.f) (h : (u : ZMod p.f) - v = 0) : u = v := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ p.f).1 (sub_eq_zero.1 h)
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this

theorem geo8 (hp : p.Good) : Geo8 p.lines p.dirs where
  pos _ _ _ _ h := (Prod.mk.inj h).1
  once _ _ _ _ hxy hx hy := meet_once hp hxy hx hy
  tri a b c x y z hab hbc _ hx hy hz := by
    have : Fact p.f.Prime := ⟨hp.prime⟩
    obtain ⟨x1, x2⟩ := cast_pt hx
    obtain ⟨y1, y2⟩ := cast_pt hy
    obtain ⟨z1, z2⟩ := cast_pt hz
    have key : (((p.dirOf a).1 : ZMod p.f) - (p.dirOf b).1) * ((((p.dirOf b).1 : ZMod p.f) - (p.dirOf c).1) *
        (((x : ℕ) : ZMod p.f) - (y : ℕ))) = 0 := by
      linear_combination (x2 + y2 + z2) - (((p.dirOf c).1 : ZMod p.f) + (p.dirOf a).1) * (x1 + y1 + z1)
    rcases mul_eq_zero.1 key with h | h
    · exact absurd (same_dir hp hx (cast_inj hp (dirOf_bd hp a).1 (dirOf_bd hp b).1 h)) hab
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (same_dir hp hy (cast_inj hp (dirOf_bd hp b).1 (dirOf_bd hp c).1 h)) hbc
    · exact Fin.ext (cast_inj hp (x.2.trans_le hp.big) (y.2.trans_le hp.big) h)
  deg q x := by
    rw [← card_range p.dirs]
    refine card_le_card_of_injOn (fun n => (p.dirOf n).1) (fun n _ => mem_coe.2 (mem_range.2 (dir_lt hp n))) ?_
    intro n hn m hm h
    exact same_dir hp ((mem_filter.1 (mem_coe.1 hn)).2.trans (mem_filter.1 (mem_coe.1 hm)).2.symm) h

end MoulinTracked.Proof.Signs35.Names
