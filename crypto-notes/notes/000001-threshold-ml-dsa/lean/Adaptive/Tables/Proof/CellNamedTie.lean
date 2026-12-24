import Adaptive.Tables.Proof.CellTop
import Adaptive.Tables.Proof.NamedTop
import Adaptive.Tables.Statement.CellsNamed
/-! # The reduction for a cell that reads one query -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} (C : M.Cells) {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ}
  {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {w : ℝ} {b : Bool}

abbrev stopC (γ : C.Γ) (s : M.State) (c : M.Call G) : Prop := C.covered s c ∨ C.exposes γ s c
def picksC {G' : Type} {R' : G' → Type} (h : (c : M.Call G) → M.State → Prog G' R' (c.Reply M RG × M.State)) (A : M.Player RG α)
    (γ : C.Γ) (b : Bool) (N : ℕ) (w : ℝ) (s : M.State) : Tree A.S G' R' (Option (Set (M.Call G) × M.State)) :=
  .draw (unif (Fin (N - 1 + 1))) fun i => pick h b strings C.covered (stopC C γ) w (A.tree s.pub) s i
theorem at_picksC (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Still a E.answer)
    {h : (c : M.Call G) → M.State → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (c.Reply M RG × M.State)}
    (hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 h) (h0 : 0 ≤ w) (h1 : w ≤ 1) (γ N) (s : M.State) (φ g x) :
    Term.at E (V := fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) ⟨(picksC C h A γ b N w s).shadow A.start, φ⟩ g x =
      ∑' i : Fin (N - 1 + 1), unif _ i * fm (tab E g) (sure E g) (pick h b strings C.covered (stopC C γ) w (A.tree s.pub) s i) φ A.start x :=
  at_shadow E hE (T := picksC C h A γ b N w s) (o := fun _ => false) (q := q) (d := d) (n := 0)
    (fun _ _ => caps_pick h h0 h1 (hA.2 _) (fun f s u => by simpa using plain_served hp u s) s _) hA.1 φ g x
variable [Nonempty K]
theorem cnamer_at (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a) (hpt : Regular pt) (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (γ) (sd) (ct : C.In γ → M.CT) {u s : M.State} (R : RelC C γ sd ct u s) (N j : ℕ) :
    Term.val E (fun _ => unif M.Y) ⟨((picksC C (host (fun s => pt (C.whole s)) (fun b c s => if b = C.home γ then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      A γ b N w u).shadow A.start).via (beside' (oracleC (M.gen sd).2 ct)), met (C.Names γ j)⟩ =
    Term.val E (fun _ => unif M.Y) ⟨(picksC C (plain (fun s => pt (C.whole s)) RG) A γ b N w s).shadow A.start, met (C.Names γ j)⟩ := by
  have via (h : (c : M.Call G) → M.State → Prog ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two (Two RG fun _ => Option K) fun _ => M.Y) _) (s) :
      ((picksC C h A γ b N w s).shadow A.start).via (beside' (oracleC (M.gen sd).2 ct)) =
        (picksC C (fun x s => (h x s).via (beside' (oracleC (M.gen sd).2 ct))) A γ b N w s).shadow A.start :=
    congrArg (Prog.draw _) (funext fun i => pick_via h _ _ s i _)
  rw [via, host_via]
  refine (fun h : ∀ E : Env G RG, Still a E.answer → ∀ g x, _ = _ => le_antisymm (val_congr hE _ fun E s g x => (h E s g x).le)
    (val_congr hE _ fun E s g x => (h E s g x).ge)) fun E hE g x => ?_
  rw [at_picksC C hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) h0 h1,
    at_picksC C hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) h0 h1, R.pub]
  refine tsum_congr fun i => congrArg _ (pick_rel _ _ _ (RelC C γ sd ct) (fun u s r y => ?_)
    (fun u s y r hy => ?_) met_none met_none (fun X u s r => ?_) (hA.2 _) _ _ _ _ _ R)
  · have : C.covered u y ↔ C.covered s y := by
      cases y <;> simp [Cells.covered, Cells.whole, hiddenCall, State.Tangled, State.Holds, Distinct, r.pub, r.seen, r.key]
    exact ⟨this, or_congr this .rfl⟩
  · cases y with
    | hash p x =>
      obtain ⟨w1, w2, w3⟩ := whole_congr C r.pub r.key r.seen
      have en : pt (C.whole u) p x = pt (C.whole s) p x := by rw [hpt _ _ w1 w2 w3]
      have al : u.Allows p x ↔ s.Allows p x := by simp only [State.Allows, r.pub]
      refine ⟨if s.Allows p x then .ask (.inr (pt (C.whole s) p x)) fun y => .ret (some y, u, s) else .ret (none, u, s), ?_, ?_, ?_⟩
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
      have ne : C.cell e' ≠ γ := fun w => hy.resolve_left (by simp [queried]) (.inr (.inl ⟨e', w, rfl⟩))
      exact ⟨.ret (s.coins.2 e', { u with seen := insert e' u.seen }, { s with seen := insert e' s.seen }),
        { r with seen := by rw [r.seen] }, by simp only [host, r.cns e' ne]; rfl, rfl⟩
    | receiver b =>
      have ne : b ≠ C.home γ := fun w => hy.resolve_left (by simp [queried]) (.inr (.inr (w ▸ rfl)))
      exact ⟨.ret (s.coins.1 b, { u with seen := u.seen ∪ {e | M.dest e = b} }, { s with seen := s.seen ∪ {e | M.dest e = b} }),
        { r with seen := by rw [r.seen] }, by simp only [host, r.sds b ne]; rfl, rfl⟩
    | other y => exact ⟨.ask (.inl y) fun v => .ret (v, u, s), fun _ => r, rfl, rfl⟩
  · simp only [met, Textbook.ind, Option.mem_def, Option.some.injEq, exists_eq_left', Cells.Names, names_pub _ j r.pub]
def spotsC (γ : C.Γ) (r : Option (Set (M.Call G) × M.State)) : ℝ≥0∞ := ∑ j : Fin M.ν, met (C.Names γ j) r
variable [Fintype K]
theorem creads_eq (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a) (hpt : Regular pt) (h0 : 0 ≤ w)
    (h1 : w ≤ 1) (γ) (N : ℕ) (real : Bool) :
    M.ν * ENNReal.ofReal (C.reads pt E A γ b N w real) = ∑' z, unif M.Coins z * ∑' u, funs (C.In γ) K u *
      let s := withKeys C (start z) γ fun i => if real then (start z).key i else u i
      if s.Tangled then 0 else Term.val E (fun _ => unif M.Y)
        ⟨(picksC C (plain (fun s => pt (C.whole s)) RG) A γ b N w s).shadow A.start, spotsC C γ⟩ := by
  rw [Cells.reads, Box.many, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← sum_cell C γ]
  simp only [law_draw, PMF.bind_apply]
  rw [← wsum_mul]; refine tsum_congr fun sd => congrArg _ ?_
  rw [← wsum_mul]; refine tsum_congr fun cn => congrArg _ ?_
  rw [← wsum_mul, wswap]
  refine tsum_congr fun u => congrArg _ ?_
  have conv {β : Type} (p : Prog G RG β) (P : β → Prop) : E.law (P <$> p) True = avg (E.law p) (Textbook.ind P) := by
    simp only [Env.law, lawWith_map, PMF.map_comp, avg_bind, PMF.bind_apply, Textbook.avg_map]
    refine tsum_congr fun s => congrArg _ ?_
    rw [PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases w : P r.1 <;> simp [Textbook.ind, w]
  have ke (z : M.Coins) : (fun i : C.In γ => if real = true then (start (update z.1 (C.home γ) sd, C.patch γ cn z.2)).key i else u i) =
      fun i => if real = true then (M.enc (M.gen sd).1 (cn i)).2 else u i := funext fun i => by
    have : M.dest i = C.home γ := (C.dest_cell i).trans (congrArg C.home i.2)
    simp [start, deal, patch_in, this]
  simp only [ke]
  generalize (fun i : C.In γ => if real = true then (M.enc (M.gen sd).1 (cn i)).2 else u i) = k
  have one (j : ℕ) : E.law (Prog.via (oracleC (M.gen sd).2 fun i => (M.enc (M.gen sd).1 (cn i)).1) (Weak.Shows (C.Names γ j) <$>
      aside (fun _ => unif M.Y) ((C.namer pt A γ b N w).shadow ((M.gen sd).1, fun i => (M.enc (M.gen sd).1 (cn i)).1, k)))) True =
      ∑' z, unif M.Coins z * let s := withKeys C (start (update z.1 (C.home γ) sd, C.patch γ cn z.2)) γ k
        if s.Tangled then 0 else Term.val E (fun _ => unif M.Y)
          ⟨(picksC C (plain (fun s => pt (C.whole s)) RG) A γ b N w s).shadow A.start, met (C.Names γ j)⟩ := by
    rw [via_map, aside_via, conv]
    refine (val_draw E _ _ _ _).trans (tsum_congr fun z => congrArg _ ?_)
    have R := relC_start C γ k sd cn z
    have tg := show (C.plant γ ((M.gen sd).1, fun i => (M.enc (M.gen sd).1 (cn i)).1, k) z).Tangled ↔
        (withKeys C (start (update z.1 (C.home γ) sd, C.patch γ cn z.2)) γ k).Tangled by simp only [State.Tangled, R.pub, R.key]
    simp only [Cells.namer, tg]
    split_ifs
    · change avg (E.law (.ret _)) _ = _
      simp only [Env.law, lawWith, PMF.pure_map, PMF.bind_const, avg_pure]; exact met_none
    · exact cnamer_at C hA hE hpt h0 h1 γ sd _ R N j
  change (M.ν : ℝ≥0∞) * E.law (.draw (unif (Fin (M.ν - 1 + 1))) fun j =>
    Prog.via (oracleC (M.gen sd).2 fun i => (M.enc (M.gen sd).1 (cn i)).1) _) True = _
  simp only [law_draw, PMF.bind_apply, one]
  rw [draw_sum M.ν fun j => ∑' z, unif M.Coins z * let s := withKeys C (start (update z.1 (C.home γ) sd, C.patch γ cn z.2)) γ k
        if s.Tangled then 0 else Term.val E (fun _ => unif M.Y)
          ⟨(picksC C (plain (fun s => pt (C.whole s)) RG) A γ b N w s).shadow A.start, met (C.Names γ j)⟩,
    Finset.sum_range, ← wsum_fin]
  refine tsum_congr fun z => congrArg _ ?_
  dsimp only; split_ifs
  · simp
  · exact (val_sum _ _ _).symm
end Adaptive.Tables
