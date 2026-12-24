import HelpedWhiteout.Proof.SealEarly
/-! # The late box through the adapter -/
noncomputable section
namespace HelpedWhiteout.Seal
open Common Common.Hop Classical Function ShortLived
open scoped ENNReal
variable {St Sd D W P : Type} {n : ℕ}
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [Fintype P] [AddCommGroup P]
abbrev Box (St Sd D W P : Type) (n : ℕ) := Veiled.Late (Fin n) Sd D W fun _ : St => P
instance (z : St × Sd ⊕ St × D) : Countable (Veiled.Cell Sd D (fun _ : St => P) z) := by cases z <;> exact Finite.to_countable
section Fixed
variable (g : (z : St × Sd ⊕ St × D) → Veiled.Cell Sd D (fun _ : St => P) z) (J : Set (Fin n)) (a : Desk St D n) (t : Box St Sd D W P n)
/-- The value of a read at a fixed table. -/
def rd (c : St × Sd → Option (D × P)) (x : St) (o : Sd) : D × P := (c (x, o)).getD (g (.inl (x, o)), g (.inr (x, g (.inl (x, o)))))
theorem law_ask (x o) : fixed g (Law.nest adapt (Veiled.lateHost J) (.ask x o) (a, t)) = .pure (rd g t.cells x o, a, t) := by
  simp only [Law.nest, adapt, Prog.serve, Veiled.lateHost, Veiled.Late.read, rd]
  cases t.cells (x, o) <;> rfl
theorem law_look (x o) : fixed g (Law.nest adapt (Veiled.lateHost J) (.look x o) (a, t)) = let v := rd g t.cells x o
    .pure (v, { a with hit := a.hit ∨ ∃ e ∈ a.live x, e.2 = v.1 },
      { t with noted := (x, v.1) :: t.noted, lost := t.lost ∨ ∃ pad, ⟨x, v.1, pad⟩ ∈ t.known ∧ pad ≠ v.2 }) := by
  simp only [Law.nest, adapt, Prog.serve, Veiled.lateHost, Veiled.Late.read, rd]
  cases t.cells (x, o) <;> rfl
end Fixed
theorem verdict_le {b : Bool} {p p' q q' : Prop} {_ : Decidable p} {_ : Decidable p'} {_ : Decidable q} {_ : Decidable q'} (e : p → q → p' ∧ q') :
    PMF.pure (b && decide p && decide q) true ≤ PMF.pure (b && decide p' && decide q') true := by
  by_cases c : p ∧ q
  · simp [c, e c.1 c.2]
  · rcases not_and_or.1 c with c | c <;> simp [c]
omit [Fintype Sd] [Nonempty Sd] in
theorem mean_hit (u : D → P) : mean (unif (D × P)) (fun v => ind (v.2 = u v.1)) ≤ (Fintype.card P : ℝ≥0∞)⁻¹ := by
  rw [mean_unif_prod]
  exact mean_le _ fun d _ => by simpa using mean_unif_set {u d} 1 (by simp)
variable {B : Caller (Sealed.Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D)}
/-- A look that finds the digest of a commitment that is not shown loses the box, unless the table's pad of that digest is the
commitment's own. -/
theorem loose_le (b : Law.Calls Sealed.Call.isCommit (B ()) n) :
    (Veiled.late Sd D W (fun _ => P) (∅ : Set (Fin n))).chance ((layer St Sd D W P n False).run B) ≤
      (Veiled.late Sd D W (fun _ => P) (∅ : Set (Fin n))).chance ((layer St Sd D W P n True).run B) + n / Fintype.card P := by
  rw [Veiled.late, Hop.box, layer, layer, Sealed.chance_plain, Sealed.chance_plain]
  refine (chance_le_add (fun _ v => v) (fun _ => PMF.map_id _) (d := n * (Fintype.card P : ℝ≥0∞)⁻¹) (by finiteness)
    fun g => ?_).trans (add_le_add le_rfl (by simp [div_eq_mul_inv]))
  refine val_le_rare (fun m s (t : Desk St D n × Box St Sd D W P n) => s = t ∧ t.1.Ok m t.2.used ∧
    (∀ x e, t.1.live x = some e → (∃ y, t.2.made e.1 = some ⟨x, y⟩) ∧ ∃ pad, ⟨x, e.2, pad⟩ ∈ t.2.known ∧ pad ≠ g (.inr (x, e.2))) ∧
    (∀ x o, t.2.cells (x, o) ≠ none → x ∈ t.1.used ∧ t.1.live x = none) ∧ (t.1.hit → t.2.lost)) _ (fun _ _ => PMF.coe_le_one _ _)
    (fun _ b _ _ r => by obtain ⟨rfl, r⟩ := r; exact verdict_le fun _ q => ⟨fun _ => mt r.2.2.2 q, q⟩)
    (fun m c s ⟨a, t⟩ F F' k ⟨e, ok, md, ce, ht⟩ F1 H => ?_) _ n _ _ b
    ⟨rfl, ⟨by simp, by simp, by simp, by simp⟩, by simp, by simp, id⟩
  subst e
  dsimp only at ok md ce ht
  have one {r s' d} (e : F (r, s') ≤ F' (r, s') + k) : mean (.pure (r, s')) F ≤ mean (.pure (r, s')) F' + k + d := by
    simpa only [mean_pure] using le_add_right e
  rcases c with ⟨x, o⟩ | ⟨x, o⟩ | ⟨x, p, f⟩ | x
  · rw [law_ask]; exact one (H _ _ _ ⟨rfl, ok, md, ce, ht⟩)
  · rw [law_look]
    refine one (H _ _ _ ⟨rfl, ok.flag _, md, ce, fun q => q.imp ht fun ⟨e, z, q⟩ => ?_⟩)
    have c : t.cells (x, o) = none := by_contra fun c => by simp [(ce x o c).2] at z
    obtain ⟨pad, y, y'⟩ := (md x e z).2
    simp only [rd, c, Option.getD_none] at q ⊢
    exact ⟨pad, q ▸ y, q ▸ y'⟩
  · by_cases c : x ∈ a.used
    · simp only [Law.nest, adapt, c, not_true, false_and, dite_false]
      exact one (H _ _ _ ⟨rfl, ok.less, md, ce, ht⟩)
    have h := ok.free
    simp only [Law.nest, adapt, c, h, not_false_iff, and_self, dite_true, Prog.serve, Veiled.lateHost, ok.fresh h, if_false,
      Set.mem_empty_iff_false]
    show mean (p.bind fun w => (unif (D × P)).bind fun v => .pure _) F ≤
      mean (p.bind fun w => (unif (D × P)).bind fun v => .pure _) F' + k + (1 : ℕ) * _
    simp only [mean_bind, mean_pure, Nat.cast_one, one_mul, add_assoc]
    rw [← mean_const p (k + _), ← mean_add]
    refine mean_mono _ fun w _ => le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (mean_hit fun d => g (.inr (x, d)))))
    rw [← mean_const (unif (D × P)) k, ← mean_add, ← mean_add]
    refine mean_mono _ fun v _ => ?_
    by_cases q : v.2 = g (.inr (x, v.1))
    · exact (F1 _).trans ((ind_pos q).ge.trans (le_add_left (le_add_left le_rfl)))
    refine (H _ _ _ ⟨rfl, ok.commit h _ _, fun y e z => ?_, fun y o z => ?_, fun z => Or.inl (ht z)⟩).trans (add_le_add le_rfl le_self_add)
    · rcases live_put z with ⟨rfl, rfl⟩ | ⟨-, z⟩
      · exact ⟨⟨(v.1, f w + v.2, .pure w, f), by simp⟩, v.2, List.mem_cons_self, q⟩
      · obtain ⟨⟨u, i⟩, pad, j, j'⟩ := md y e z
        exact ⟨⟨u, by simp [ok.other h z, i]⟩, pad, List.mem_cons_of_mem _ j, j'⟩
    · obtain ⟨i, j⟩ := ce y o z
      exact ⟨List.mem_cons_of_mem _ i, by simp [show y ≠ x from fun e => c (e ▸ i), j]⟩
  · rcases z : a.live x with _ | e
    · simp only [Law.nest, adapt, z]
      exact one (H _ _ _ ⟨rfl, ok, md, ce, ht⟩)
    obtain ⟨⟨d, body, p, f⟩, i⟩ := (md x e z).1
    simp only [Law.nest, adapt, z, Option.elim, Prog.serve, Veiled.lateHost, i]
    refine le_add_right ?_
    show mean (p.bind fun w => (unif Sd).bind fun o => .pure _) F ≤ mean (p.bind fun w => (unif Sd).bind fun o => .pure _) F' + k
    simp only [mean_bind, mean_pure]
    rw [← mean_const p k, ← mean_add]
    refine mean_mono _ fun w _ => ?_
    rw [← mean_const (unif Sd) k, ← mean_add]
    refine mean_mono _ fun o _ => H _ _ _ ⟨rfl, ok.shut x, fun y e' z' => ?_, fun y o' z' => ?_, ht⟩
    · obtain ⟨c, z'⟩ := live_shut z'
      obtain ⟨⟨u, i⟩, pad, j, j'⟩ := md y e' z'
      exact ⟨⟨u, by simp [show e'.1 ≠ e.1 from fun q => c (ok.apart y x e' e z' z q), i]⟩, pad, List.mem_cons_of_mem _ j, j'⟩
    · by_cases c : y = x
      · subst c; exact ⟨(ok.low y e z).2, by simp⟩
      · obtain ⟨i, j⟩ := ce y o' (by simpa [c] using z')
        exact ⟨i, by simp [c, j]⟩
end HelpedWhiteout.Seal
