import Moulin.JInj
import Moulin.JBlocksB
/-! From chunks of 64 bytes to answers of type Big. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical

namespace Blk
instance : Nonempty Big := ⟨(fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)⟩
/-- The places of chunk n among N places, for chunks of k values. -/
def at' (N k n : Nat) [NeZero N] (i : Fin k) : Fin N := Fin.ofNat N (k * n + i.val)
theorem at_ne {N k n n' : Nat} [NeZero N] (h : k * n + k ≤ N) (h' : k * n' + k ≤ N) {i i' : Fin k} (e : at' N k n i = at' N k n' i') :
    n = n' ∧ i = i' := by
  have a := congrArg Fin.val e
  have hi := i.isLt; have hi' := i'.isLt
  simp only [at', Fin.val_ofNat, Nat.mod_eq_of_lt (show k * n + i.val < N by omega),
    Nat.mod_eq_of_lt (show k * n' + i'.val < N by omega)] at a
  have b : n = n' := by
    have c := congrArg (· / k) a
    simp only [Nat.mul_add_div (show 0 < k by omega), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi'] at c
    omega
  subst b
  exact ⟨rfl, Fin.ext (by omega)⟩
theorem pad_eq (b : Big) {n : Nat} (h : n < 2 ^ 19) :
    (tab 64 fun i => b.byte (4096 * (n / 64) + 64 * (n % 64) + i)) = bytesOf (b.1 ∘ at' (2 ^ 25) 64 n) := by
  apply List.ext_getElem
  · simp [tab, bytesOf]
  · intro i h1 h2
    have hi : i < 64 := by simpa [tab] using h1
    simp only [tab, bytesOf, List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp, Big.byte,
      dif_pos (show 4096 * (n / 64) + 64 * (n % 64) + i < 2 ^ 25 by omega)]
    refine congrArg (fun x => (b.1 x).val) (Fin.ext ?_)
    simp only [at', Fin.val_ofNat, Fin.val_cast]
    omega
theorem unext_congr {m k z : Nat} {v v' : Nat → Nat} (h : ∀ i, i < k → v i = v' i) : unext m k v z = unext m k v' z := by
  simp only [unext, foldl_congr h]
theorem inR {n m : Nat} (h : n ∈ List.range m) : n < m := List.mem_range.1 h

/-- All chunks of a call of kind u. -/
def Reads (u : Use) : Prop := Skel.Dom (1 + 1 / 2 ^ 125) (iid (unifT Y) (List.range (64 * u.blocks)).length)
  ((unifT Big).map fun b => (List.range (64 * u.blocks)).map fun n => chunkOf u b (n / 64) (n % 64))
theorem reads_of {u : Use} {F : Rat} {f : Big → Nat → Y} (hF : F ≤ 1 + 1 / 2 ^ 125)
    (h : Skel.Dom F (iid (unifT Y) (List.range (64 * u.blocks)).length) ((unifT Big).map fun b => (List.range (64 * u.blocks)).map (f b)))
    (e : ∀ b n, n < 64 * u.blocks → f b n = chunkOf u b (n / 64) (n % 64)) : Reads u :=
  (h.mono hF).congr (Eqv.refl _) fun g => by
    rw [E_map, E_map]; exact E_congr _ fun b => congrArg g (List.map_congr_left fun n hn => e b n (inR hn))
theorem bytes_dom (l : List Nat) (hn : l.Nodup) (hl : ∀ n ∈ l, n < 2 ^ 19) :
    Skel.Dom (1 ^ l.length) (iid (unifT Y) l.length) ((unifT Big).map fun b => l.map fun n => b.1 ∘ at' (2 ^ 25) 64 n) :=
  dom_parts (fun n (b : Big) => b.1 ∘ at' (2 ^ 25) 64 n) (fun n b z => (fput (at' (2 ^ 25) 64 n) b.1 z, b.2)) id (unifT Y) (by decide)
    (Skel.Dom.of_eqv fun g => (E_map ..).symm) l hn (fun _ b z => Prod.ext (fput_put ..) rfl)
    (fun n h b z => fput_get (fun k k' e => (at_ne (by have := hl n h; omega) (by have := hl n h; omega) e).2) _ _)
    fun n h n' h' c b z => fput_other (fun k k' e => c (at_ne (by have := hl n h; omega) (by have := hl n' h'; omega) e).1.symm) _ _
theorem one_le_F : (1 : Rat) ≤ 1 + 1 / 2 ^ 125 := by decide +kernel
theorem reads_bytes : Reads .bytes :=
  reads_of (by rw [one_pow']; exact one_le_F) (bytes_dom _ List.nodup_range fun n h => inR h) fun b n hn => by
    simp only [chunkOf, pad_eq b (show n < 2 ^ 19 from hn), yOf_bytes]
theorem reads_modP : Reads .modP := by
  refine reads_of (F := (1 + 1 / 2 ^ 160) ^ (List.range (64 * Use.modP.blocks)).length) ?_
    (dom_parts (fun n (b : Big) => (b.1 ∘ at' (2 ^ 25) 64 n, b.2.1 ∘ at' (2 ^ 22) 8 n))
      (fun n b z => (fput (at' (2 ^ 25) 64 n) b.1 z.1, fput (at' (2 ^ 22) 8 n) b.2.1 z.2, b.2.2)) (mix P 8) (unifT Y) (by decide +kernel)
      (mix_dom P 8 (2 ^ 512 / (2 ^ 512 / P ^ 8 + 1)) (by decide +kernel) (Nat.div_mul_le_self ..) (by decide +kernel)) _ List.nodup_range
      (fun _ b z => Prod.ext (fput_put ..) (Prod.ext (fput_put ..) rfl)) (fun n h b z => ?_) fun n h n' h' c b z => ?_) fun b n hn => ?_
  · rw [List.length_range]
    exact Rat.le_trans (pow_near (by decide +kernel) _ (by decide +kernel)) (by decide +kernel)
  · have h : n < 2 ^ 19 := inR h
    exact Prod.ext (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _) (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _)
  · have h : n < 2 ^ 19 := inR h
    have h' : n' < 2 ^ 19 := inR h'
    exact Prod.ext (fput_other (fun k k' e => c (at_ne (by omega) (by omega) e).1.symm) _ _)
      (fput_other (fun k k' e => c (at_ne (by omega) (by omega) e).1.symm) _ _)
  · have h : n < 2 ^ 19 := hn
    simp only [chunkOf, pad_eq b h, mix]
    refine congrArg (fun x => yOf (le 64 x)) (unext_congr fun i hi => ?_)
    rw [dif_pos hi, bigP, dif_pos (show 512 * (n / 64) + 8 * (n % 64) + i < 2 ^ 22 by omega)]
    refine congrArg (fun x => (b.2.1 x).val) (Fin.ext ?_)
    simp only [at', Fin.val_ofNat]
    omega
theorem reads_modQ : Reads .modQ := by
  refine reads_of (F := (1 + 1 / 2 ^ 144) ^ (List.range (64 * Use.modQ.blocks)).length) ?_
    (dom_parts (fun n (b : Big) => (b.1 ∘ at' (2 ^ 25) 64 n, b.2.2.1 ∘ at' (2 ^ 22) 16 n))
      (fun n b z => (fput (at' (2 ^ 25) 64 n) b.1 z.1, b.2.1, fput (at' (2 ^ 22) 16 n) b.2.2.1 z.2, b.2.2.2)) (mix q 16) (unifT Y)
      (by decide +kernel)
      (mix_dom q 16 (2 ^ 512 / (2 ^ 512 / q ^ 16 + 1)) (by decide +kernel) (Nat.div_mul_le_self ..) (by decide +kernel)) _ List.nodup_range
      (fun _ b z => Prod.ext (fput_put ..) (Prod.ext rfl (Prod.ext (fput_put ..) rfl))) (fun n h b z => ?_) fun n h n' h' c b z => ?_)
    fun b n hn => ?_
  · rw [List.length_range]
    exact Rat.le_trans (pow_near (by decide +kernel) _ (by decide +kernel)) (by decide +kernel)
  · have h : n < 2 ^ 18 := inR h
    exact Prod.ext (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _) (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _)
  · have h : n < 2 ^ 18 := inR h
    have h' : n' < 2 ^ 18 := inR h'
    exact Prod.ext (fput_other (fun k k' e => c (at_ne (by omega) (by omega) e).1.symm) _ _)
      (fput_other (fun k k' e => c (at_ne (by omega) (by omega) e).1.symm) _ _)
  · have h : n < 2 ^ 18 := hn
    simp only [chunkOf, pad_eq b (show n < 2 ^ 19 by omega), mix]
    refine congrArg (fun x => yOf (le 64 x)) (unext_congr fun i hi => ?_)
    rw [dif_pos hi, bigQ, dif_pos (show 1024 * (n / 64) + 16 * (n % 64) + i < 2 ^ 22 by omega)]
    refine congrArg (fun x => (b.2.2.1 x).val) (Fin.ext ?_)
    simp only [at', Fin.val_ofNat]
    omega
def atG (n : Nat) (i : Fin 4) : Fin 2816 × Fin 21 :=
  (Fin.ofNat 2816 (256 * (n / 64 % 11) + 4 * (n % 64) + i.val), Fin.ofNat 21 (n / 64 / 11))
theorem atG_ne {n n' : Nat} (h : n < 64 * 231) (h' : n' < 64 * 231) {i i' : Fin 4} (e : atG n i = atG n' i') : n = n' ∧ i = i' := by
  have a := congrArg (·.1.val) e
  have b := congrArg (·.2.val) e
  have hi := i.isLt; have hi' := i'.isLt
  simp only [atG, Fin.val_ofNat] at a b
  exact ⟨by omega, Fin.ext (by omega)⟩
theorem reads_gauss : Reads .gauss := by
  refine reads_of (F := 1 ^ (List.range (64 * Use.gauss.blocks)).length) (by rw [one_pow']; exact one_le_F)
    (dom_parts (fun n (b : Big) => b.2.2.2 ∘ atG n) (fun n b z => (b.1, b.2.1, b.2.2.1, fput (atG n) b.2.2.2 z)) four (unifT Y)
      (by decide) four_dom _ List.nodup_range (fun _ b z => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (fput_put ..))))
      (fun n h b z => fput_get (fun k k' e => (atG_ne (inR h) (inR h) e).2) _ _)
      fun n h n' h' c b z => fput_other (fun k k' e => c (atG_ne (inR h) (inR h') e).1.symm) _ _) fun b n hn => ?_
  have h : n < 64 * 231 := hn
  have e : ∀ i (hi : i < 4), ((b.2.2.2 ∘ atG n) ⟨i, hi⟩).val = bigG b (256 * (n / 64 % 11) + 4 * (n % 64) + i) (n / 64 / 11) := fun i hi => by
    rw [bigG, dif_pos ⟨by omega, by omega⟩]
    refine congrArg (fun x => (b.2.2.2 x).val) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp only [atG, Fin.val_ofNat] <;> omega
  simp only [chunkOf, four]
  refine congrArg yOf (congrArg List.flatten (List.map_congr_left fun i hi => ?_))
  rw [dif_pos (inR hi), e i (inR hi)]
theorem reads (u : Use) : Reads u := by
  cases u
  · exact reads_bytes
  · exact reads_modP
  · exact reads_modQ
  · exact reads_gauss
theorem y_eq (b : Big) : b.1 ∘ at' (2 ^ 25) 64 0 = b.y := funext fun i =>
  congrArg b.1 (Fin.ext (by have := i.isLt; simp only [at', Fin.val_ofNat]; omega))
theorem reads_y : Skel.Dom (1 + 1 / 2 ^ 125) (iid (unifT Y) 1) ((unifT Big).map fun b => [b.y]) :=
  ((bytes_dom [0] (by simp) (by simp)).mono (by rw [one_pow']; exact one_le_F)).congr (Eqv.refl _) fun g => by
    simp only [E_map, List.map_cons, List.map_nil, y_eq]
theorem blocks_lt (u : Use) : u.blocks ≤ 2 ^ 13 := by cases u <;> decide

theorem route_cases (p : XQ) : (p = (.shake256, p.2.1, 0) ∧ route p = (.h p.2.1, Big.y)) ∨
    (∃ c t j, Wf c ∧ t < (use c).blocks ∧ j < 64 ∧ p = (.cshake, input c t, j)) ∨ route p = (.ro (junk p), Big.y) := by
  by_cases a : p.1 = .shake256 ∧ p.2.2 = 0
  · exact .inl ⟨Prod.ext a.1 (Prod.ext rfl a.2), if_pos a⟩
  by_cases b : ∃ x, Named p x
  · obtain ⟨x, h1, h2, h3, h4, h5⟩ := b
    exact .inr (.inl ⟨x.1, x.2, p.2.2, h1, h2, h5, Prod.ext h3 (Prod.ext h4 rfl)⟩)
  · exact .inr (.inr (by rw [route, if_neg a, dif_neg b]))
theorem groups (x : XQ) : ∃ l : List XQ, l.Nodup ∧ (∀ z, z ∈ l ↔ (route z).1 = (route x).1) ∧
    Skel.Dom (1 + 1 / 2 ^ 125) (iid (unif (univ Y)) l.length) ((unif (univ Big)).map fun b => l.map fun z => (route z).2 b) := by
  rcases route_cases x with ⟨e, a⟩ | ⟨c, t, j, hc, ht, hj, rfl⟩ | a
  · refine ⟨[x], by simp, fun z => ⟨fun h => by rw [List.mem_singleton.1 h], fun h => List.mem_singleton.2 ?_⟩, by
      simp only [List.map_cons, List.map_nil, a]; exact reads_y⟩
    rw [a] at h
    rcases route_cases z with ⟨e', a'⟩ | ⟨c, t, j, hc, ht, hj, rfl⟩ | a'
    · rw [a'] at h; rw [e, e', Pt.h.inj h]
    · rw [route_named hc ht hj] at h; cases h
    · rw [a'] at h; cases h
  · have k : ∀ n ∈ List.range (64 * (use c).blocks), n / 64 < (use c).blocks ∧ n % 64 < 64 := fun n hn => by
      have := inR hn; omega
    have hb := blocks_lt (use c)
    refine ⟨(List.range (64 * (use c).blocks)).map fun n => (.cshake, input c (n / 64), n % 64),
      nodup_map_of_injOn _ List.nodup_range fun n hn n' hn' e => ?_, fun z => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · have e1 := (input_inj hc hc (by have := k n hn; omega) (by have := k n' hn'; omega) (congrArg (·.2.1) e)).2
      have e2 : n % 64 = n' % 64 := congrArg (·.2.2) e
      omega
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
      rw [route_named hc (k n hn).1 (k n hn).2, route_named hc ht hj]
    · rw [route_named hc ht hj] at h
      rcases route_cases z with ⟨e', a'⟩ | ⟨c', t', j', hc', ht', hj', rfl⟩ | a'
      · rw [a'] at h; cases h
      · rw [route_named hc' ht' hj'] at h
        obtain rfl : c' = c := Pt.ro.inj h
        exact List.mem_map.2 ⟨64 * t' + j', List.mem_range.2 (by omega), by
          rw [show (64 * t' + j') / 64 = t' by omega, show (64 * t' + j') % 64 = j' by omega]⟩
      · rw [a'] at h; exact absurd (Pt.ro.inj h ▸ hc) (junk_not_wf z)
    · rw [List.length_map]
      refine (reads (use c)).congr (Eqv.refl _) fun g => ?_
      rw [E_map, E_map]
      refine E_congr _ fun b => congrArg g ?_
      rw [List.map_map]
      exact List.map_congr_left fun n hn => by simp only [Function.comp, route_named hc (k n hn).1 (k n hn).2]
  · refine ⟨[x], by simp, fun z => ⟨fun h => by rw [List.mem_singleton.1 h], fun h => List.mem_singleton.2 ?_⟩, by
      simp only [List.map_cons, List.map_nil, a]; exact reads_y⟩
    rw [a] at h
    rcases route_cases z with ⟨e', a'⟩ | ⟨c, t, j, hc, ht, hj, rfl⟩ | a'
    · rw [a'] at h; cases h
    · rw [route_named hc ht hj] at h; exact absurd (Pt.ro.inj h ▸ hc) (junk_not_wf x)
    · rw [a'] at h; exact junk_inj (Pt.ro.inj h)
/-- The first 64 bytes of a uniform answer are uniform. -/
theorem E_y (g : Y → Rat) : (unif (univ Big)).E (fun b => g b.y) = (unif (univ Y)).E g := by
  have e : ∀ (b : Big) z, Big.y (fput (at' (2 ^ 25) 64 0) b.1 z, b.2) = z := fun b z =>
    (y_eq _).symm.trans (fput_get (fun k k' e => (at_ne (by decide) (by decide) e).2) _ _)
  refine (resample Big.y (fun b z => (fput (at' (2 ^ 25) 64 0) b.1 z, b.2))
    (fun b z => Prod.ext (by rw [← y_eq]; exact fput_put ..) rfl) e _).trans ?_
  simp only [e]
  exact PF.E_one PF.unifT_mass _
end Blk

theorem blocks_le [DecidableEq XQ] {α : Type} (T : Orc α) (n : Nat) (hT : T.Budget (fun _ => 1) n) (g : α → Rat) (hg : ∀ a, 0 ≤ g a) :
    (T.run (lazy (univ Y)) []).E (fun r => g r.1) ≤ (1 + 1 / 2 ^ 125) ^ n * runP (onto askP T) g :=
  Blk.groups_dom (PF.univ_ne (h := ⟨fun _ => 0⟩)) (fun z => (route z).1) (fun z => (route z).2) Blk.one_le_F Blk.groups T n hT [] [] (fun _ => rfl) g hg
end Threshold.Moulin
