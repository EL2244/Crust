import Adaptive.Tables.Proof.Tie
/-! # The real game as a game on the table, off bad coins -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (ind pr ind_le avg_le_one)
open scoped ENNReal
variable {K G Z α : Type} {RG : G → Type} {M : Box K}

def Clash (s : M.State) : Prop := ∃ e, ∃ e' ≠ e, s.key e' = s.key e
def Fails (s : M.State) (e : M.E) : Prop := s.value (.got e) ≠ s.key e
def Bad (s : M.State) : Prop := Clash s ∨ (∃ e, Fails s e) ∨ ¬ Distinct s.pub
def all (s : M.State) : M.State := { s with seen := Set.univ }
/-- On good coins each secret is read as its symbol, exposed or not. -/
def mixed (s : M.State) (p : Fin M.ν → M.Place) (x : M.X) := if Bad s then s.entry p x else (all s).entry p x
abbrev plain (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (RG : G → Type) :
    (c : M.Call G) → M.State → Prog (G ⊕ Z) (Two RG fun _ => M.Y) (c.Reply M RG × M.State) :=
  host pt (fun b c s => .ret (decaps b c s)) fun y => call (Sum.inl y)
def Hit (s : M.State) (c : M.Call G) : Prop := (¬ Clash s ∧ Distinct s.pub) ∧ ∃ e, s.Holds e c
theorem distinct_of_good {s : M.State} (g : ¬ Bad s) : Distinct s.pub := by_contra fun w => g (.inr (.inr w))
theorem mixed_agrees (s : M.State) (c : M.Call G) (h : ¬ Hit s c) : plain mixed RG c s = table M RG c s := by
  cases c with
  | hash p x =>
    have : mixed s p x = s.entry p x := by
      unfold mixed; split_ifs with b; · rfl
      refine Prod.ext (funext fun j => ?_) rfl
      cases hj : p j <;> simp only [State.entry, State.symbol, hj]
      rw [pick_congr fun e => and_congr_left fun u => ?_]
      · rfl
      refine iff_of_true trivial (by_contra fun w => h ⟨⟨fun a => b (.inl a), distinct_of_good b⟩, e, w, j, ?_, u.1⟩)
      rw [hj]; exact congrArg _ u.2.symm
    simp only [host]; rw [this]
  | _ => rfl
def relabel (s : M.State) (w : (Fin M.ν → K) × M.X) : (Fin M.ν → M.E ⊕ K) × M.X := (all s).entry (fun j => .str (w.1 j)) w.2
theorem relabel_injective (s : M.State) : Injective (relabel s) := by
  rintro ⟨k, x⟩ ⟨k', x'⟩ h
  obtain rfl : x = x' := congrArg Prod.snd h
  refine Prod.ext (funext fun j => ?_) rfl
  have key (k) : Sum.elim s.key id ((all s).symbol x j (.str k)) = k := by
    simp only [State.symbol]
    cases hp : pickOne fun e => e ∈ (all s).seen ∧ M.may (all s).pub x j e ∧ (all s).key e = k with
    | none => rfl
    | some e => exact (pick_some hp).2.2
  exact (key _).symm.trans ((congrArg (Sum.elim s.key id) (congrFun (congrArg Prod.fst h) j)).trans (key _))
theorem relabel_point {s : M.State} (g : ¬ Bad s) {p x} (al : s.Allows p x) : relabel s (s.point p x) = mixed s p x := by
  rw [mixed, if_neg g]
  refine Prod.ext (funext fun j => ?_) rfl
  have key (e) (h : M.may s.pub x j e) : (all s).symbol x j (.str (s.key e)) = .inl e := by
    simp only [State.symbol]
    cases hp : pickOne fun e' => e' ∈ (all s).seen ∧ M.may (all s).pub x j e' ∧ (all s).key e' = s.key e with
    | none => exact (pick_none hp e ⟨trivial, h, rfl⟩).elim
    | some e' => exact congrArg _ (by_contra fun ne => g (.inl ⟨e, e', ne, (pick_some hp).2.2⟩))
  simp only [relabel, State.entry, State.point]
  cases hj : p j with
  | sent e => exact key e (al j e (.inl hj))
  | got e => rw [show s.value (.got e) = s.key e from by_contra fun u => g (.inr (.inl ⟨e, u⟩))]; exact key e (al j e (.inr hj))
  | str k => rfl
theorem bind_leaves {Q β γ : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R β} (hp : Leaves P p) {f f' : β → Prog Q R γ}
    (h : ∀ b, P b → f b = f' b) : p.bind f = p.bind f' := by
  induction p with
  | ret a => exact h a hp
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
theorem serve_mixed {s₀ : M.State} (g : ¬ Bad s₀) (p : Prog (M.Call G) (Call.Reply M RG) α) (s : M.State)
    (h : s.pub = s₀.pub ∧ s.key = s₀.key ∧ s.coins = s₀.coins) :
    p.serve (plain mixed RG) s = thru (toNew (relabel s₀) fun _ v => v) (p.serve (plain State.point RG) s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s h)
  | ask c k ih =>
    have e : all s = all s₀ := by simp only [all, h.1, h.2.1, h.2.2]
    have g' : ¬ Bad s := by simpa only [Bad, Clash, Fails, Distinct, State.value, h.1, h.2.1, h.2.2] using g
    have one : plain mixed RG c s = thru (toNew (relabel s₀) fun _ v => v) (plain State.point RG c s) := by
      cases c with
      | hash p x =>
        simp only [host]; split_ifs with al
        · rw [← relabel_point g' al, show relabel s = relabel s₀ from funext fun w => by rw [relabel, relabel, e]]; rfl
        · rfl
      | «open» b c => simp only [host]; cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c <;> rfl
      | _ => rfl
    rw [Prog.serve, Prog.serve, thru_bind, ← one]
    exact bind_leaves (host_keeps _ _ _ c s) fun r u => ih r.1 r.2 ⟨u.1.trans h.1, u.2.1.trans h.2.1, u.2.2.1.trans h.2.2⟩

variable (E : Env G RG) (A : M.Player RG α) (P : α → Prop)
def piece (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (z : M.Coins) : ℝ≥0∞ := Term.val E (fun _ => unif M.Y)
  ⟨((A.shadow (start z).pub).serve (plain pt RG) (start z)).bind fun r => .ret r.1, ind P⟩
theorem chance_eq (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) :
    ENNReal.ofReal (Box.chance pt E A P) = ∑' z, unif M.Coins z * piece E A P pt z :=
  (val_pr E _ _ P).symm.trans (val_draw E _ _ _ _)
theorem piece_good {z : M.Coins} (g : ¬ Bad (start z)) : piece E A P State.point z = piece E A P mixed z := by
  have := aside_new (G := G) (RG := RG) (ν := fun _ => unif M.Y) (ν' := fun _ => unif M.Y) (m := fun _ v => v)
    (relabel_injective (start z)) (fun _ => PMF.map_id _) (((A.shadow (start z).pub).serve (plain State.point RG) (start z)).bind fun r => .ret r.1)
  rw [thru_bind, ← serve_mixed g _ _ ⟨rfl, rfl, rfl⟩] at this
  simp only [piece, Term.val, Env.law]
  exact congrArg (fun f => avg (E.start.bind f) _) (funext fun e => by rw [← this.lawWith_eq]; rfl)
/-- The chance of bad coins. -/
def badness (M : Box K) : ℝ := pr (unif M.Coins) fun z => Bad (start z)
theorem ofReal_pr {β : Type} (p : PMF β) (P : β → Prop) : ENNReal.ofReal (pr p P) = ∑' b, p b * ind P b := by
  rw [Textbook.pr_eq, ENNReal.ofReal_toReal (Textbook.avg_ne_top _ _)]; rfl
theorem real_near : |Box.chance State.point E A P - Box.chance mixed E A P| ≤ badness M := by
  have one {Z Z' : Type} (pt : _ → _ → _ → Z) (pt' : _ → _ → _ → Z') (h : ∀ z, ¬ Bad (start z) → piece E A P pt z = piece E A P pt' z) :
      Box.chance pt E A P ≤ Box.chance pt' E A P + badness M := by
    have p₁ : 0 ≤ Box.chance pt' E A P := Textbook.pr_nonneg _ _
    have p₂ : 0 ≤ badness M := Textbook.pr_nonneg _ _
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg p₁ p₂), ENNReal.ofReal_add p₁ p₂, chance_eq, chance_eq, badness, ofReal_pr, ← wsum_add]
    refine wsum_le fun z _ => ?_
    by_cases g : Bad (start z)
    · exact (avg_le_one _ (ind_le P)).trans (by simp [ind, g])
    · rw [h z g]; exact le_self_add
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (one _ _ fun _ => piece_good E A P),
    sub_le_iff_le_add'.2 (one _ _ fun _ g => (piece_good E A P g).symm)⟩
theorem badness_le : badness M ≤ pr (unif M.Coins) (fun z => Clash (start z)) + Fintype.card M.E * M.fails + M.twins := by
  have p₁ := Textbook.pr_nonneg (unif M.Coins) fun z => Clash (start z)
  have p₂ : 0 ≤ M.fails := Textbook.pr_nonneg _ _
  have p₃ : 0 ≤ M.twins := Textbook.pr_nonneg _ _
  have f (e : M.E) : ∑' z, unif M.Coins z * ind (fun z => Fails (start z) e) z = .ofReal M.fails := by
    rw [← sum_plant e, Box.fails, ofReal_pr, sum_prod]
    refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ ((tsum_congr fun z => congrArg _ ?_).trans (psum_const _ _)))
    simp [ind, Fails, State.value, start, deal]
  have tw : ENNReal.ofReal M.twins = ∑' z, unif M.Coins z * ind (fun z => ¬ Distinct (start z).pub) z := ofReal_pr _ _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) p₃, ENNReal.ofReal_add p₁ (by positivity),
    badness, ofReal_pr, ofReal_pr, tw, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_congr rfl fun e _ => f e, ← wsum_fin, ← wsum_add, ← wsum_add]
  refine wsum_le fun z _ => ?_
  by_cases g : Bad (start z)
  · rcases g with c | ⟨e, c⟩ | c
    · exact (ind_le _ _).trans (le_add_right (le_add_right (by simp [ind, c])))
    · exact (ind_le _ _).trans (le_add_right (le_add_left ((by simp [ind, c] : 1 ≤ ind (fun z => Fails (start z) e) z).trans
        (Finset.single_le_sum (f := fun e => ind (fun z => Fails (start z) e) z) (fun _ _ => zero_le) (Finset.mem_univ e)))))
    · exact (ind_le _ _).trans (le_add_left (by simp [ind, c]))
  · simp [ind, g]
end Adaptive.Tables
