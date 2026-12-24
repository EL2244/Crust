import Faest.QProof.RecGB
namespace Faest
open Prog
theorem recordG {m d : Nat} {tags : List Tag} (hn : tags.Nodup) {P : Fn m → Cache m → Prop} {n nb : Nat} {δ r : Tag → Rat}
    {r0 s : Rat} (hP : RecP tags P n δ) (hδ : ∀ t, 0 ≤ δ t) (hr : ∀ t ∈ tags, 0 < r t ∧ 5 * δ t ≤ r t * r t)
    (hr0 : 0 < r0 ∧ (n : Rat) / 2 ^ m ≤ r0 * r0) (p : QProg (FRO m) m d Bool) (nt gt : Tag → Nat)
    (ht : ∀ t ∈ tags, p.AtMost (fun q : Query × Bool => !q.2 && q.1.tag = t) (·.tag = t) (nt t))
    (hg : ∀ t ∈ tags, p.AtMost (fun q : Query × Bool => q.2 && q.1.tag = t) (fun _ => false) (gt t))
    (hg' : p.AtMost (fun q : Query × Bool => q.2 && !decide (q.1.tag ∈ tags)) (fun _ => false) 0)
    (hsum : (tags.map nt).sum ≤ nb) (hn' : nb + (tags.map gt).sum ≤ n)
    (hs : 0 < s ∧ lsum tags (fun t => gt t * δ t) ≤ s * s)
    (hleaf : ∀ H, p.AllLogG H [] [] fun b c E => b = true → P H (eff E c)) :
    probQROM p.eraseG ≤ (s + (lsum tags (fun t => nt t * r t) + r0)) ^ 2 := by
  obtain ⟨L, hL, _, w, _⟩ := exists_list p.eraseG p.eraseG 0
  have _ := hn
  have h0 : (nb : Rat) / 2 ^ m ≤ r0 * r0 := Rat.le_trans (div_le_div_right' (Rat.pow_nonneg (by decide))
    (Rat.natCast_le_natCast.2 (by omega))) hr0.2
  have k := Rc.mainG hL hP hδ hr ⟨hr0.1, h0⟩ p [] [] nt gt 0 (fun _ => qinit d) w ht hg hg' (by omega) (by simp)
    (by simp only [List.length_nil]; omega)
    (by rw [Rc.pot_init fun H => ind_false (by simp)]; exact Rat.le_refl) (by simp) (by simp)
    fun H _ _ => ⟨by simp, hleaf H⟩
  rw [Rc.pot_init fun H => ind_false (hP.nil H), Rat.zero_add] at k
  have N0 := Rc.NL_nonneg (L := L) (fun _ : Fn m => qinit d)
  have n1 : Rc.NL L (fun _ : Fn m => qinit d) ≤ 1 := Es_le fun _ => by
    rw [Rat.one_mul]; exact qnorm_init_le d
  have G0 : 0 ≤ Rc.gam tags δ gt := lsum_nonneg fun t _ => Rat.mul_nonneg Rat.natCast_nonneg (hδ t)
  have c0 : 0 ≤ Rc.cost tags r r0 nt := Rat.le_trans (Rat.le_of_lt hr0.1) (Rc.cost_pos (fun t h => (hr t h).1) hr0.1 nt)
  have g1 := Rat.mul_le_mul_of_nonneg_left n1 G0
  rw [probQROM_eq w]
  exact (k.mono Rat.le_refl Rat.le_refl ⟨c0, Rat.le_refl⟩ ⟨N0, n1⟩).le_sq (Rat.mul_nonneg G0 N0) hs.1
    (Rat.le_trans g1 (by rw [Rat.mul_one]; exact hs.2)) c0
end Faest
