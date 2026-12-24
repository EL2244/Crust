import Frm.MacMut
import Frm.MacLive
namespace Frm.Mac
open Skel Skel.Dist Comp Classical Lean.Grind
variable {Pt K γ : Type}

def words (u : List γ) : Nat → List (List γ)
  | 0 => [[]]
  | n + 1 => (Arith.pairs u (words u n)).map fun x => x.1 :: x.2
theorem words_spec {u : List γ} (hn : u.Nodup) (n : Nat) : (words u n).Nodup ∧ (words u n).length = u.length ^ n ∧
    ∀ a ∈ words u n, a.length = n ∧ ∀ x ∈ a, x ∈ u := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    refine ⟨Arith.nodup_map_of_injOn _ (Arith.nodup_pairs hn ih.1) fun a _ b _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2,
      by rw [words, List.length_map, Arith.length_pairs, ih.2.1, Nat.pow_succ, Nat.mul_comm], fun a m => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    have := Arith.mem_pairs.1 hx
    exact ⟨congrArg (· + 1) (ih.2.2 _ this.2).1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ this.1) ((ih.2.2 _ this.2).2 y)⟩
theorem iid_point {u : List γ} (hn : u.Nodup) : ∀ (a : List γ), (∀ x ∈ a, x ∈ u) →
    (iid (unif u) a.length).E (fun l => ind (decide (l = a))) = ((u.length : Rat)⁻¹) ^ a.length
  | [], _ => by simp [iid]
  | x :: a, h => by
    have ih := iid_point hn a fun y m => h y (List.mem_cons_of_mem _ m)
    simp only [List.length_cons, iid, E_bind, E_map]
    rw [E_congr _ (g := fun s => if x = s then ((u.length : Rat)⁻¹) ^ a.length else 0) fun s => by
      by_cases e : x = s
      · rw [if_pos e, ← ih]; exact E_congr _ fun l => by simp [e]
      · rw [if_neg e]; exact (E_congr _ fun l => by simp [Ne.symm e]).trans (E_zero _), E_unif,
      Skel.lsum_ite_eq hn (h x List.mem_cons_self) fun _ => ((u.length : Rat)⁻¹) ^ a.length, Rat.pow_succ, Rat.mul_comm]
theorem iid_hits {u : List γ} (hn : u.Nodup) {lam : Nat} {As : List (List γ)} (hA : As.Nodup)
    (h : ∀ a ∈ As, a.length = lam ∧ ∀ x ∈ a, x ∈ u) :
    (iid (unif u) lam).E (fun l => ind (decide (l ∈ As))) = As.length * ((u.length : Rat)⁻¹) ^ lam := by
  rw [← Skel.lsum_const, ← Skel.lsum_congr fun a m => (h a m).1 ▸ iid_point hn a (h a m).2, ← E_lsum]
  refine E_congr _ fun l => ?_
  by_cases m : l ∈ As
  · rw [decide_eq_true m, ind_true, ← Skel.lsum_ite_eq hA m fun _ => (1 : Rat)]
    exact Skel.lsum_congr fun a _ => by by_cases e : l = a <;> simp [e]
  · rw [decide_eq_false m, ind_false, ← Skel.lsum_zero As]
    exact Skel.lsum_congr fun a ha => by rw [decide_eq_false fun e : l = a => m (e ▸ ha), ind_false]
theorem mass_setAt {J : Type} {k : J → Dist γ} (h : ∀ j, (k j).mass = 1) (j : J) (x : γ) (j') :
    (setAt k j (Dist.pure x) j').mass = 1 := by unfold setAt; split; exact mass_pure _; exact h _
theorem some_words {u : List γ} (hn : u.Nodup) {lam k : Nat} (hk : k ≤ u.length ^ lam) : ((words u lam).take k).length = k ∧
    (iid (unif u) lam).E (fun l => ind (decide (l ∈ (words u lam).take k))) = k * ((u.length : Rat)⁻¹) ^ lam := by
  have w := words_spec hn lam
  have e : ((words u lam).take k).length = k := by rw [List.length_take, w.2.1]; omega
  exact ⟨e, by rw [iid_hits hn (w.1.sublist (List.take_sublist _ _)) fun a m => w.2.2 a (List.mem_of_mem_take m), e]⟩

variable [CommRing K]
/-- The first k keys with lam coordinates in u. -/
def firstKeys (u : List K) (lam k : Nat) : List (Nat → K) := ((words u lam).take k).map fun a t => a.getD t 0
theorem key_hits {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) {u : List K} (hn : u.Nodup) (hu : u ≠ []) {lam k : Nat}
    (hk : k ≤ u.length ^ lam) (i j : Pt) : k * ((u.length : Rat)⁻¹) ^ lam ≤
      (keyLaw all u lam).Pr fun ω => decide (∃ a ∈ firstKeys u lam k, ∀ t, t < lam → ω i j t = a t) := by
  have m1 := fun _ : Pt => iid_mass (mass_unif hu) lam
  have m2 := fun _ : Pt => prodF_mass (fun _ => []) m1 all
  simp only [keyLaw, Pr, E_map]
  rw [prodF_extract _ _ ha (hm i) fun _ => [], prodF_extract _ _ ha (hm j) [], ← (some_words hn hk).2]
  refine E_mono _ fun x => ?_
  simp only [setAt_self, E_const, prodF_mass _ (mass_setAt m1 j []), prodF_mass _ (mass_setAt m2 i fun _ => []), Rat.one_mul]
  exact ind_imp fun m => ⟨_, List.mem_map_of_mem m, fun _ _ => rfl⟩

end Frm.Mac
