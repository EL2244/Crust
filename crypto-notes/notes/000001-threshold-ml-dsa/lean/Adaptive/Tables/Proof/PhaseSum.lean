import Adaptive.Tables.Proof.PhaseBase
/-! # The games (P, V) as chances, and the reduction for a cell with any keys -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset Quantum.Phases Box Function
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} (C : M.Cells)

/-- A phased run from the state s, with the event that the bit reads |0> - |1>. -/
abbrev termOf (A : M.Player RG α) (h : ℕ → Bool → (c : M.Call G) → M.State →
    Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (c.Reply M RG × M.State)) (halt : ℕ → M.State → M.Call G → Prop)
    (q : M.Call G → Prop) (P : ℕ) (s : M.State) : Term RG fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y :=
  ⟨(phased h halt Exposure (strings · = true) q P (A.tree s.pub) s 0 false).shadow (pair A.start A.start), Textbook.ind (· = true)⟩
/-- The chance that the game (P, V) from the state s reads |0> - |1>, if it gives up at the calls in q. -/
def valP (E : Env G RG) (A : M.Player RG α) (P : ℕ) (V : Set C.Γ) (q : M.Call G → Prop) (s : M.State) : ℝ≥0∞ :=
  if ¬ Distinct s.pub then 0 else (termOf A (hostsP C P V) (haltP C P V) q P s).val E fun _ => unif M.Y
/-- The same chance over the coins. -/
def reading (E : Env G RG) (A : M.Player RG α) (P : ℕ) (V : Set C.Γ) (q : M.Call G → Prop) : ℝ≥0∞ :=
  ∑' z, unif M.Coins z * valP C E A P V q (start z)
theorem plain_pointwise {a : G → Bool} (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) :
    Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 (plain pt RG) :=
  host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩
theorem sum_ne_top {β : Type} (p : PMF β) {F : β → ℝ≥0∞} (h : ∀ b, F b ≤ 1) : ∑' b, p b * F b ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (Textbook.avg_le_one p h)
theorem ite_le {c : Prop} [Decidable c] {x : ℝ≥0∞} (h : x ≤ 1) : (if c then 0 else x) ≤ 1 := by split_ifs; exacts [zero_le, h]
theorem term_le (E : Env G RG) (A : M.Player RG α) (h halt q P s) : (termOf A h halt q P s).val E (fun _ => unif M.Y) ≤ 1 :=
  Textbook.avg_le_one _ (Textbook.ind_le _)

variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ} (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n)
include hA
theorem at_term (hE : Still a E.answer) {h} (hp : ∀ m b, Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 (h m b)) (halt qt P s g x) :
    (termOf A h halt qt P s).at E g x = fm (S := twin A.S) (tab E g) (sure E g)
      (phased h halt Exposure (strings · = true) qt P (A.tree s.pub) s 0 false) (Textbook.ind (· = true)) (pair A.start A.start) x :=
  at_shadow E hE (caps_phased h halt Exposure _ qt P (hA.2 _) (fun f s m b u => by simpa using plain_served (hp m b) u s) s 0 false)
    (mass_pair _ hA.1) _ g x
variable (hE : Tabled E a)
include hE
theorem reading_next (P : ℕ) : reading C E A P Set.univ (fun _ => False) = reading C E A (P + 1) ∅ (fun _ => False) := by
  refine tsum_congr fun z => congrArg _ (if_congr .rfl rfl ?_)
  have (E' : Env G RG) (hs g x) := (at_term hA (E := E') hs (fun _ _ => plain_pointwise _) _ _ P (start z) g x).trans
    ((next_T C _ _ P (hA.2 _) _ _ _ _).trans (at_term hA hs (fun _ _ => plain_pointwise _) _ _ (P + 1) (start z) g x).symm)
  exact le_antisymm (val_congr hE _ fun E' hs g x => (this E' hs g x).le) (val_congr hE _ fun E' hs g x => (this E' hs g x).ge)
theorem reading_zero : reading C E A 0 ∅ (fun _ => False) = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun z => mul_eq_zero_of_right _ (ite_eq_left_iff.2 fun _ => nonpos_iff_eq_zero.1 ?_)
  let t := termOf A (hostsP C 0 ∅) (haltP C 0 ∅) (fun _ => False) 0 (start z)
  simpa [t] using mix₂ (fun _ => unif M.Y) hE (fun _ : Unit => t) (fun _ => t) 0 0 fun E' hs g x => by
    simpa using (at_term hA hs (fun _ _ => plain_pointwise _) _ _ 0 (start z) g x).trans (zero_T C _ _ (hA.2 _) _ _ _)
theorem reading_swap (γ : C.Γ) (V : Set C.Γ) (P : ℕ) : reading C E A P (insert γ V) (fun _ => False) + reading C E A P V (quits C γ) =
    reading C E A P V (fun _ => False) + reading C E A P (insert γ V) (quits C γ) := by
  simp only [reading, ← wsum_add]
  refine tsum_congr fun z => congrArg _ ?_
  unfold valP; split_ifs; swap; · rfl
  let t (W : Set C.Γ) (q : M.Call G → Prop) := termOf A (hostsP C P W) (haltP C P W) q P (start z)
  let l : Bool → Term RG _ := fun b => if b then t (insert γ V) fun _ => False else t V (quits C γ)
  let r : Bool → Term RG _ := fun b => if b then t V fun _ => False else t (insert γ V) (quits C γ)
  have (E' : Env G RG) (hs : Still a E'.answer) (g x) : ∑ b, (l b).at E' g x = ∑ b, (r b).at E' g x := by
    simp only [Fintype.sum_bool, l, r, t, if_true, Bool.false_eq_true, if_false, at_term hA hs (fun _ _ => plain_pointwise _)]
    exact swap_T C (S := A.S) (tab E' g) (sure E' g) γ V P (A.tree (start z).pub) (start z) (pair A.start A.start) x
  have l1 := mix₂ (fun _ => unif M.Y) hE l r 1 0 fun E' hs g x => by rw [this E' hs, one_mul, add_zero]
  have l2 := mix₂ (fun _ => unif M.Y) hE r l 1 0 fun E' hs g x => by rw [this E' hs, one_mul, add_zero]
  simp only [Fintype.sum_bool, l, r, if_true, Bool.false_eq_true, if_false, one_mul, add_zero] at l1 l2
  exact le_antisymm l1 l2
/-- The run with the bit between the symbol game and the table game reads no more than the game (F, univ). -/
theorem dual_le {F : ℕ} (hc : Cuts A F) : ENNReal.ofReal (Puncture.chance (game (fun s => symbols (C.whole s)) α) E ()
    (dualRun (game (fun s => symbols (C.whole s)) α) A (plain (fun s => (C.whole s).entry) RG) C.covered) (· = true)) ≤
    reading C E A F Set.univ fun _ => False := by
  refine (val_pr _ _ _ _).symm.trans_le ((val_draw E _ _ _ _).trans_le (wsum_le fun z _ => ?_))
  have one (E' : Env G RG) (hs : Still a E'.answer) (g x) := (at_shadow E' hs (k := 1) (caps_dual _ C.covered (hA.2 (start z).pub) (fun f s b u => by
    cases b <;> exact plain_served (plain_pointwise _) u s) _) (mass_pair _ hA.1) _ g x).trans_le (dual_T C _ _ F (hc _) (start z) _ x)
  unfold valP; split_ifs with u
  · exact val_congr hE _ fun E' hs g x => ((one E' hs g x).trans_eq (if_neg (not_not.2 u))).trans_eq
      (at_term hA hs (fun _ _ => plain_pointwise _) _ _ F (start z) g x).symm
  · exact (val_congr hE _ (t' := ⟨.ret (), 0⟩) fun E' hs g x => ((one E' hs g x).trans_eq (if_pos u)).trans zero_le).trans
      (by simp [Term.val, avg])

omit hA hE in
theorem phased_via {Q σ G' : Type} {R : Q → Type} {RG' : G' → Type} {S : Regs} (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ))
    (g : (y : G) → Prog G' RG' (RG y)) (halt cut touch quit P) (t : Tree S Q R α) (s ψ m fr) :
    ((phased ans halt cut touch quit P t s m fr).shadow ψ).via g =
      (phased (fun m b x s => (ans m b x s).via g) halt cut touch quit P t s m fr).shadow ψ := by
  induction t generalizing s ψ m fr with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s ψ m fr)
  | ask x k ih =>
    simp only [phased]; split_ifs
    · rfl
    · rfl
    · rfl
    all_goals simp only [shadow_after, Textbook.via_bind, ih]
  | act k op f ih => exact congrArg (Prog.draw _) (funext fun b => ih b s _ m fr)
  | layer l f k ih => simp only [phased, Tree.shadow, every, via_bind, via_map, via_each, via_serve, ih]
variable [Nonempty K]
theorem phaser_at (P : ℕ) (V : Set C.Γ) (γ) (sd) (ct : C.In γ → M.CT) {u s : M.State} (R : RelC C γ sd ct u s) :
    Term.val E (fun _ => unif M.Y) ⟨((phased (fun m b => host (C.onPoint (if b then ∅ else C.onIn P V m)) (fun b c s => if b = C.home γ then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      (haltP C P V) Exposure (strings · = true) (quits C γ) P (A.tree u.pub) u 0 false).shadow (pair A.start A.start)).via
        (beside' (oracleC (M.gen sd).2 ct)), Textbook.ind (· = true)⟩ =
      (termOf A (hostsP C P V) (haltP C P V) (quits C γ) P s).val E fun _ => unif M.Y := by
  rw [phased_via, funext fun m => funext fun b : Bool => host_via (C.onPoint (if b then ∅ else C.onIn P V m)) _ _ _]
  refine (fun h : ∀ E : Env G RG, Still a E.answer → ∀ g x, _ = _ => le_antisymm (val_congr hE _ fun E s g x => (h E s g x).le)
    (val_congr hE _ fun E s g x => (h E s g x).ge)) fun E hE g x => ?_
  refine (at_term hA hE (fun _ _ => host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ _ _ g x).trans
    (Eq.trans ?_ (at_term hA hE (fun _ _ => plain_pointwise _) _ _ _ _ g x).symm)
  rw [R.pub]
  refine phased_rel _ _ (RelC C γ sd ct) (fun u s r m y => ?_) (fun m b u s y r hy => ?_) (hA.2 _) _ _ _ _ _ R 0 false
  · cases y <;> simp [haltP, Cells.onHidden, Cells.whole, State.Holds, r.pub, r.seen, r.key]
  · cases y with
    | hash p x =>
      have en (W) : C.onPoint W u p x = C.onPoint W s p x := entry_congr fun j k _ e => by simp [Cells.whole, r.pub, r.seen, r.key]
      have al : u.Allows p x ↔ s.Allows p x := by simp only [State.Allows, r.pub]
      generalize (if b = true then ∅ else C.onIn P V m) = W
      refine ⟨if s.Allows p x then .ask (.inr (C.onPoint W s p x)) fun y => .ret (some y, u, s) else .ret (none, u, s), ?_, ?_, ?_⟩
      · split_ifs; exacts [fun _ => r, r]
      · simp only [host, al]; rw [en]; split_ifs <;> rfl
      · simp only [host]; split_ifs <;> rfl
    | «open» b c' =>
      simp only [host, r.pub]
      cases hp : pickOne fun e => M.dest e = b ∧ s.pub.2 e = c' with
      | some e' => exact ⟨.ret (.inl e', u, s), r, rfl, rfl⟩
      | none =>
        refine ⟨.ret (.inr (decaps b c' s), u, s), r, ?_, rfl⟩
        by_cases hb : b = C.home γ
        · have ne : ¬ ∃ i, c' = ct i := fun ⟨i, w⟩ =>
            pick_none hp i ⟨(C.dest_cell i).trans ((congrArg C.home i.2).trans hb.symm), (r.ct i).trans w.symm⟩
          simp only [Option.elim, hb, if_true, Prog.via, beside', oracleC, if_neg ne, decaps, r.sd]; rfl
        · simp only [Option.elim, hb, if_false, decaps, r.sds b hb]; rfl
    | sender e' =>
      have ne : C.cell e' ≠ γ := fun w => (hy.resolve_left (by simp [queried])).1 (.inl ⟨e', w, rfl⟩)
      exact ⟨.ret (s.coins.2 e', { u with seen := insert e' u.seen }, { s with seen := insert e' s.seen }),
        { r with seen := by rw [r.seen] }, by simp only [host, r.cns e' ne]; rfl, rfl⟩
    | receiver b =>
      have ne : b ≠ C.home γ := fun w => (hy.resolve_left (by simp [queried])).1 (.inr (w ▸ rfl))
      exact ⟨.ret (s.coins.1 b, { u with seen := u.seen ∪ {e | M.dest e = b} }, { s with seen := s.seen ∪ {e | M.dest e = b} }),
        { r with seen := by rw [r.seen] }, by simp only [host, r.sds b ne]; rfl, rfl⟩
    | other y => exact ⟨.ask (.inl y) fun v => .ret (v, u, s), fun _ => r, rfl, rfl⟩
variable [Fintype K]
/-- The reduction plays the game (P, V), which gives up when its cell is exposed, with the keys that it is given. -/
theorem phaser_eq (P : ℕ) (V : Set C.Γ) (γ) (real : Bool) : ENNReal.ofReal (M.many (C.In γ) E
    (fun i => (· = true) <$> aside (fun _ => unif M.Y) ((C.phaser A P V γ).shadow i)) real) = ∑' z, unif M.Coins z * ∑' u, funs (C.In γ) K u *
      valP C E A P V (quits C γ) (withKeys C (start z) γ fun i => if real then (start z).key i else u i) := by
  rw [many, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← sum_cell C γ]
  simp only [law_draw, PMF.bind_apply]
  refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ ?_)
  rw [wswap]
  refine tsum_congr fun u => congrArg _ ?_
  have conv {β : Type} (p : Prog G RG β) (P : β → Prop) : E.law (P <$> p) True = avg (E.law p) (Textbook.ind P) := by
    simp only [Env.law, lawWith_map, PMF.map_comp, avg_bind, PMF.bind_apply, Textbook.avg_map]
    refine tsum_congr fun s => congrArg _ ?_
    rw [PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases w : P r.1 <;> simp [Textbook.ind, w]
  change (E.law (Prog.via (oracleC (M.gen sd).2 fun i => (M.enc (M.gen sd).1 (cn i)).1) ((· = true) <$> aside (fun _ => unif M.Y)
    ((C.phaser A P V γ).shadow ((M.gen sd).1, fun i => (M.enc (M.gen sd).1 (cn i)).1,
      fun i => if real = true then (M.enc (M.gen sd).1 (cn i)).2 else u i))))) True = _
  rw [via_map, aside_via, conv]
  refine (val_draw E _ _ _ _).trans (tsum_congr fun z => congrArg _ ?_)
  have ke : (fun i : C.In γ => if real = true then (start (update z.1 (C.home γ) sd, C.patch γ cn z.2)).key i else u i) =
      fun i => if real = true then (M.enc (M.gen sd).1 (cn i)).2 else u i := funext fun i => by
    have : M.dest i = C.home γ := (C.dest_cell i).trans (congrArg C.home i.2)
    simp [start, deal, patch_in, this]
  rw [ke]
  generalize (fun i : C.In γ => if real = true then (M.enc (M.gen sd).1 (cn i)).2 else u i) = k
  have R := relC_start C γ k sd cn z
  simp only [Cells.phaser, valP, ← R.pub]
  split_ifs
  · exact phaser_at C hA hE P V γ sd _ R
  · change avg (E.law (.ret _)) _ = _
    simp only [Env.law, lawWith, PMF.pure_map, PMF.bind_const, avg_pure]
    exact if_neg Bool.false_ne_true
end Adaptive.Tables
