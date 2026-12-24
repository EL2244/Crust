import HelpedWhiteout.Proof.SealLate
/-! # The bound of the box of commitments with one for each label -/
noncomputable section
namespace HelpedWhiteout
namespace Seal
open Common Common.Hop Classical Function ShortLived
open scoped ENNReal
variable {St Sd D W P : Type} {n : ℕ}
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [Fintype P] [AddCommGroup P]
/-- The two boxes have the same tables. -/
def same : (z : St × Sd ⊕ St × D) → Veiled.Cell Sd D (fun _ : St => P) z → Sealed.Cell D P z | .inl _, v => v | .inr _, v => v
section Fixed
variable (g : (z : St × Sd ⊕ St × D) → Veiled.Cell Sd D (fun _ : St => P) z) (s : Sealed.Late St Sd D W P)
theorem own_ask (x o) : fixed (fun z => same z (g z)) (Sealed.lateHost (.ask x o) s) = .pure (rd g s.cells x o, s) := by
  simp only [Sealed.lateHost, Sealed.Late.read, rd]
  cases s.cells (x, o) <;> rfl
theorem own_look (x o) : fixed (fun z => same z (g z)) (Sealed.lateHost (.look x o) s) =
    .pure (rd g s.cells x o, s.looked x (rd g s.cells x o)) := by
  simp only [Sealed.lateHost, Sealed.Late.read, rd]
  cases s.cells (x, o) <;> rfl
end Fixed
variable {B : Caller (Sealed.Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D)}
/-- With all secrets drawn late, the box under the strict adapter is the late box on labels. -/
theorem strict_le (b : Law.Calls Sealed.Call.isCommit (B ()) n) :
    (Veiled.late Sd D W (fun _ => P) (Set.univ : Set (Fin n))).chance ((layer St Sd D W P n True).run B) ≤
      (Sealed.late St Sd D W P).chance B := by
  rw [Veiled.late, Hop.box, layer, Sealed.chance_plain]
  refine (chance_le_add (ν' := Sealed.Cell.law) same (fun z => by cases z <;> exact PMF.map_id _) (d := n * 0) (by simp) fun g => ?_).trans_eq (by simp; rfl)
  refine val_le_rare (fun m (t : Desk St D n × Box St Sd D W P n) (s : Sealed.Late St Sd D W P) => t.1.Ok m t.2.used ∧
    s.used = t.1.used ∧ s.seen = t.2.noted ∧ s.cells = t.2.cells ∧ (∀ x, t.1.live x = none → s.made x = none) ∧
    (∀ x e, t.1.live x = some e → ∃ y, t.2.made e.1 = some ⟨x, e.2, y⟩ ∧ s.made x = some (e.2, y)) ∧
    (∀ x e, s.known x = some e → ⟨x, e⟩ ∈ t.2.known) ∧ (s.lost → t.1.hit ∨ t.2.lost)) 0 (fun _ _ => PMF.coe_le_one _ _)
    (fun _ b t s r => ?_) (fun m c ⟨a, t⟩ s F F' k ⟨ok, us, se, ce, no, md, kn, lo⟩ _ H => le_add_right ?_) _ n _ _ b
    ⟨⟨by simp, by simp, by simp, by simp⟩, rfl, rfl, rfl, fun _ _ => rfl, by simp, by simp, False.elim⟩
  · by_cases l : s.lost
    · rcases r.2.2.2.2.2.2.2 l with c | c <;> simp [c]
    · by_cases c : t.1.hit <;> by_cases c' : t.2.lost <;> simp [l, c, c']
  dsimp only at ok us se ce no md kn lo
  have one {r s' t'} (e : F (r, s') ≤ F' (r, t') + k) : mean (.pure (r, s')) F ≤ mean (.pure (r, t')) F' + k := by
    simpa only [mean_pure] using e
  rcases c with ⟨x, o⟩ | ⟨x, o⟩ | ⟨x, p, f⟩ | x
  · rw [law_ask, own_ask, ce]; exact one (H _ _ _ ⟨ok, us, se, ce, no, md, kn, lo⟩)
  · rw [law_look, own_look, ce]
    refine one (H _ _ _ ⟨ok.flag _, us, congrArg _ se, ce, no, md, kn, ?_⟩)
    rintro (l | ⟨e, z, q⟩ | ⟨e, z, q, q'⟩)
    · exact (lo l).imp .inl .inl
    · rcases z' : a.live x with _ | e'
      · simp [no x z'] at z
      · obtain ⟨y, -, i⟩ := md x e' z'
        obtain rfl := Option.some.inj (i.symm.trans z)
        exact .inl (.inr ⟨e', rfl, q⟩)
    · exact .inr (.inr ⟨e.2, q ▸ kn x e z, q'⟩)
  · by_cases c : x ∈ a.used
    · simp only [Law.nest, adapt, Sealed.lateHost, us, c, if_true, not_true, false_and, dite_false]
      exact one (H _ _ _ ⟨ok.less, us, se, ce, no, md, kn, lo⟩)
    have h := ok.free
    simp only [Law.nest, adapt, Sealed.lateHost, us, c, h, if_false, not_false_iff, and_self, dite_true, Prog.serve,
      Veiled.lateHost, ok.fresh h, if_true, Set.mem_univ]
    show mean ((unif (D × P)).bind fun v => .pure _) F ≤ mean ((unif (D × P)).bind fun v => .pure _) F' + k
    simp only [mean_bind, mean_pure]
    rw [← mean_const (unif (D × P)) k, ← mean_add]
    refine mean_mono _ fun v _ => H _ _ _ ⟨ok.commit h _ _, rfl, se, ce, fun y z => ?_, fun y e z => ?_, kn, ?_⟩
    · by_cases e : y = x
      · subst e; simp at z
      · simpa [e] using no y (by simpa [e] using z)
    · rcases live_put z with ⟨rfl, rfl⟩ | ⟨c, z⟩
      · exact ⟨(v.2, p, f), by simp, by simp⟩
      · obtain ⟨u, i, j⟩ := md y e z
        exact ⟨u, by simp [ok.other h z, i], by simp [c, j]⟩
    · rintro (l | l)
      exacts [(lo l).imp id .inl, .inr (.inr (se ▸ l))]
  · rcases z : a.live x with _ | e
    · simp only [Law.nest, adapt, Sealed.lateHost, z, no x z]
      exact one (H _ _ _ ⟨ok, us, se, ce, no, md, kn, lo⟩)
    obtain ⟨⟨body, p, f⟩, i, j⟩ := md x e z
    simp only [Law.nest, adapt, Sealed.lateHost, z, Option.elim, Prog.serve, Veiled.lateHost, i, j]
    show mean (p.bind fun w => (unif Sd).bind fun o => .pure _) F ≤ mean (p.bind fun w => (unif Sd).bind fun o => .pure _) F' + k
    simp only [mean_bind, mean_pure]
    rw [← mean_const p k, ← mean_add]
    refine mean_mono _ fun w _ => ?_
    rw [← mean_const (unif Sd) k, ← mean_add]
    refine mean_mono _ fun o _ => H _ _ _ ⟨ok.shut x, us, se, congrArg (update · _ _) ce, fun y z' => ?_, fun y e' z' => ?_,
      fun y e' z' => ?_, lo⟩
    · by_cases c : y = x
      · subst c; simp
      · simpa [c] using no y (by simpa [c] using z')
    · obtain ⟨c, z'⟩ := live_shut z'
      obtain ⟨u, i, j⟩ := md y e' z'
      exact ⟨u, by simp [show e'.1 ≠ e.1 from fun q => c (ok.apart y x e' e z' z q), i], by simp [c, j]⟩
    · by_cases c : y = x
      · subst c; obtain rfl : (e.2, body - f w) = e' := by simpa using z'
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (kn y e' (by simpa [c] using z'))
end Seal
open Common ShortLived Seal in
theorem sealing : Sealing := by
  intro St Sd D W P _ _ _ _ _ _ _ M n l k B v pos le b a hk hv μ root
  obtain ⟨up, zero⟩ := Veiled.veiling (Fin n) St Sd D W (fun _ => P) M (2 * l + n) k ((layer St Sd D W P n False).run B) _ pos le
    (layer_counts a b) hk (layer_bounds b hv)
  simp only [Gains.under, id, Fintype.card_fin, Nat.mul_zero, Nat.add_zero] at up zero
  have late := (loose_le b).trans (add_le_add ((Veiled.deferring _ _ _ _ _ _ Set.univ _).trans (strict_le b)) le_rfl)
  have few : ((2 * l + n : ℕ) : ℝ) * n / M ≤ k * n / M := by
    gcongr; omega
  have r := add_le_add (Real.sqrt_le_sqrt (add_le_add (add_le_add (add_le_add late (le_refl (v.hideE 1 k μ)))
    (le_refl (v.factor 1 k M))) few)) (le_refl (v.hideX 1 k μ))
  have r' := r.trans_eq (show _ = root by simp only [root]; congr 2; ring)
  exact ⟨(early_le b).trans (up.trans (add_le_add le_rfl (pow_le_pow_left₀ zero r' 2))), zero.trans r'⟩
end HelpedWhiteout
