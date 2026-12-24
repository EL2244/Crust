import Adaptive.Tables.Statement.Cells
import Adaptive.Tables.Proof.WeakBlind
/-! # The reduction for a cell plays the reporting run of the game, with any keys in the cell -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (pr pr_nonneg)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {cl : Bool} (C : M.Cells)

theorem patch_in {β : Type} (γ) (f : C.In γ → β) (g : M.E → β) (i : C.In γ) : C.patch γ f g i = f i := dif_pos i.2
theorem patch_out {β : Type} {γ} (f : C.In γ → β) (g : M.E → β) {e} (h : C.cell e ≠ γ) : C.patch γ f g e = g e := dif_neg h
theorem patch_self {β : Type} (γ) (g : M.E → β) : C.patch γ (fun i => g i) g = g := funext fun e => by
  unfold Cells.patch; split_ifs <;> rfl
theorem patch_patch {β : Type} (γ) (f f' : C.In γ → β) (g : M.E → β) : C.patch γ f (C.patch γ f' g) = C.patch γ f g := funext fun e => by
  unfold Cells.patch; split_ifs <;> rfl
/-- The uniform law on families, with the instance that the game of many challenges uses. -/
def funs (ι : Type) [Fintype ι] (Y : Type) [Fintype Y] [Nonempty Y] : PMF (ι → Y) := unif (ι → Y)
theorem funs_eq (ι : Type) [Fintype ι] (Y : Type) [Fintype Y] [Nonempty Y] [Fintype (ι → Y)] : funs ι Y = unif (ι → Y) := by
  unfold funs; congr; exact Subsingleton.elim _ _
theorem sum_patch {Y : Type} [Fintype Y] [Nonempty Y] (γ) (φ : (M.E → Y) → ℝ≥0∞) :
    ∑' f, funs (C.In γ) Y f * ∑' g, unif (M.E → Y) g * φ (C.patch γ f g) = ∑' g, unif (M.E → Y) g * φ g := by
  let σ : (C.In γ → Y) × (M.E → Y) → (C.In γ → Y) × (M.E → Y) := fun z => (fun i => z.2 i, C.patch γ z.1 z.2)
  have inv : Involutive σ := fun z => Prod.ext (funext fun i => patch_in C γ _ _ i) ((patch_patch C γ _ _ _).trans (patch_self C γ _))
  have := congrArg (avg · fun z => φ z.2) (Reprogram.unif_equiv inv.toPerm PMF.pure)
  simp only [avg_bind, avg_pure] at this
  rw [sum_prod, sum_prod] at this
  rw [funs_eq]
  exact this.trans (psum_const _ (∑' c, unif (M.E → Y) c * φ c))
theorem sum_cell (γ) (φ : M.Coins → ℝ≥0∞) : ∑' sd, unif M.Sd sd * ∑' cn, funs (C.In γ) M.Cn cn * ∑' z, unif M.Coins z *
    φ (update z.1 (C.home γ) sd, C.patch γ cn z.2) = ∑' z, unif M.Coins z * φ z := by
  simp only [sum_prod (B := M.B → M.Sd)]
  rw [← sum_update (C.home γ)]
  refine tsum_congr fun sd => congrArg _ ?_
  rw [wswap]
  exact tsum_congr fun f => congrArg _ (sum_patch C γ fun g => φ (update f (C.home γ) sd, g))

/-- The state with the keys k in the cell. -/
def withKeys (s : M.State) (γ : C.Γ) (k : C.In γ → K) : M.State := { s with key := C.patch γ k s.key }
def oracleC {ι : Type} [Fintype ι] (dk : M.DK) (ct : ι → M.CT) : (y : G ⊕ M.CT) → Prog G RG (Two RG (fun _ => Option K) y)
  | .inl y => call y
  | .inr y => if ∃ i, y = ct i then pure none else pure (some (M.dec dk y))
structure RelC (γ : C.Γ) (sd : M.Sd) (ct : C.In γ → M.CT) (u s : M.State) : Prop where
  (pub : u.pub = s.pub) (seen : u.seen = s.seen) (key : u.key = s.key)
  (sds : ∀ b ≠ C.home γ, u.coins.1 b = s.coins.1 b) (cns : ∀ e, C.cell e ≠ γ → u.coins.2 e = s.coins.2 e)
  (sd : s.coins.1 (C.home γ) = sd) (ct : ∀ i : C.In γ, s.pub.2 i = ct i)
theorem relC_start (γ) (k : C.In γ → K) (sd) (cn : C.In γ → M.Cn) (z : M.Coins) :
    RelC C γ sd (fun i => (M.enc (M.gen sd).1 (cn i)).1) (C.plant γ ((M.gen sd).1, fun i => (M.enc (M.gen sd).1 (cn i)).1, k) z)
      (withKeys C (start (update z.1 (C.home γ) sd, C.patch γ cn z.2)) γ k) := by
  have ek : update (fun b => (M.gen (z.1 b)).1) (C.home γ) (M.gen sd).1 = fun b => (M.gen (update z.1 (C.home γ) sd b)).1 :=
    funext fun b => by by_cases u : b = C.home γ <;> simp [u]
  have hm (e) (u : C.cell e = γ) : M.dest e = C.home γ := u ▸ C.dest_cell e
  refine ⟨Prod.ext ek (funext fun e => ?_), rfl, funext fun e => ?_, fun b u => by simp [Cells.plant, withKeys, start, deal, u],
    fun e u => by simp [Cells.plant, withKeys, start, deal, patch_out C _ _ u], by simp [withKeys, start, deal], fun i => ?_⟩
  · by_cases u : C.cell e = γ
    · simp [Cells.plant, withKeys, start, deal, Cells.patch, u, hm e u]
    · simp [Cells.plant, withKeys, start, deal, Cells.patch, u, ek]
  · by_cases u : C.cell e = γ
    · simp [Cells.plant, withKeys, start, deal, Cells.patch, u]
    · simp [Cells.plant, withKeys, start, deal, Cells.patch, u, ek]
  · simp [withKeys, start, deal, patch_in, hm i i.2]
theorem whole_congr {u s : M.State} (p : u.pub = s.pub) (k : u.key = s.key) (se : u.seen = s.seen) :
    (C.whole u).pub = (C.whole s).pub ∧ (C.whole u).key = (C.whole s).key ∧ (C.whole u).seen = (C.whole s).seen :=
  ⟨p, k, by simp only [Cells.whole, se]⟩
theorem cwins_iff (γ) (X : Set (M.Call G)) {u s : M.State} (k : u.key = s.key) (p : u.pub = s.pub) (se : u.seen = s.seen) :
    C.wins γ (some (X, u)) ↔ C.wins γ (some (X, s)) := by
  simp only [Cells.wins, Cells.Clashes, Cells.whole, State.Holds, k, p, se]

variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ} [Fintype K] [Nonempty K]
omit [Fintype K] in
theorem csolver_at (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (γ) (sd) (ct : C.In γ → M.CT) {u s : M.State} (R : RelC C γ sd ct u s) :
    Term.val E (fun _ => unif M.Y) ⟨((Weak.wreport (host (fun s => pt (C.whole s)) (fun b c s => if b = C.home γ then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      cl C.covered (C.exposes γ) w (A.tree u.pub) u).shadow A.start).via (beside' (oracleC (M.gen sd).2 ct)), Textbook.ind (C.wins γ)⟩ =
    Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w (A.tree s.pub)
      s).shadow A.start, Textbook.ind (C.wins γ)⟩ := by
  rw [wreport_via, host_via]
  refine (fun h : ∀ E : Env G RG, Still a E.answer → ∀ g x, _ = _ => le_antisymm (val_congr hE _ fun E s g x => (h E s g x).le)
    (val_congr hE _ fun E s g x => (h E s g x).ge)) fun E hE g x => ?_
  refine (at_wreport hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 _ _ _ g x).trans
    (Eq.trans ?_ (at_wreport hA hE (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 _ _ _ g x).symm)
  rw [R.pub]
  refine wreport_rel _ _ (RelC C γ sd ct) (fun u s r y => ?_) (fun u s y r hy => ?_) rfl
    (fun X u s r => by unfold Textbook.ind; rw [propext (cwins_iff C γ X r.key r.pub r.seen)]) (hA.2 _) _ _ _ _ R
  · refine ⟨?_, .rfl⟩
    cases y <;> simp [Cells.covered, Cells.whole, hiddenCall, State.Tangled, State.Holds, Distinct, r.pub, r.seen, r.key]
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
      have ne : C.cell e' ≠ γ := fun w => (hy.resolve_left (by simp [queried])).2 (.inl ⟨e', w, rfl⟩)
      exact ⟨.ret (s.coins.2 e', { u with seen := insert e' u.seen }, { s with seen := insert e' s.seen }),
        { r with seen := by rw [r.seen] }, by simp only [host, r.cns e' ne]; rfl, rfl⟩
    | receiver b =>
      have ne : b ≠ C.home γ := fun w => (hy.resolve_left (by simp [queried])).2 (.inr (w ▸ rfl))
      exact ⟨.ret (s.coins.1 b, { u with seen := u.seen ∪ {e | M.dest e = b} }, { s with seen := s.seen ∪ {e | M.dest e = b} }),
        { r with seen := by rw [r.seen] }, by simp only [host, r.sds b ne]; rfl, rfl⟩
    | other y => exact ⟨.ask (.inl y) fun v => .ret (v, u, s), fun _ => r, rfl, rfl⟩

/-- The value of the reduction's run on the state s. -/
def cval (E : Env G RG) (A : M.Player RG α) (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (γ : C.Γ)
    (cl : Bool) (w : ℝ) (s : M.State) : ℝ≥0∞ :=
  Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain (fun s => pt (C.whole s)) RG) cl C.covered (C.exposes γ) w (A.tree s.pub)
    s).shadow A.start, Textbook.ind (C.wins γ)⟩
theorem caccepts_eq (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (γ) (real : Bool) : ENNReal.ofReal (C.accepts pt E A γ cl w real) = ∑' z, unif M.Coins z * ∑' u, funs (C.In γ) K u *
      let s := withKeys C (start z) γ fun i => if real then (start z).key i else u i
      if C.Clashes γ s then 1 else if Distinct s.pub then cval C E A pt γ cl w s else 0 := by
  rw [Cells.accepts, many, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← sum_cell C γ]
  simp only [law_draw, PMF.bind_apply]
  refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ ?_)
  rw [wswap]
  refine tsum_congr fun u => congrArg _ ?_
  have conv {β : Type} (p : Prog G RG β) (P : β → Prop) : E.law (P <$> p) True = avg (E.law p) (Textbook.ind P) := by
    simp only [Env.law, lawWith_map, PMF.map_comp, avg_bind, PMF.bind_apply, Textbook.avg_map]
    refine tsum_congr fun s => congrArg _ ?_
    rw [PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases w : P r.1 <;> simp [Textbook.ind, w]
  change (E.law (Prog.via (oracleC (M.gen sd).2 fun i => (M.enc (M.gen sd).1 (cn i)).1) (C.wins γ <$> aside (fun _ => unif M.Y)
    ((C.solver pt A γ cl w).shadow ((M.gen sd).1, fun i => (M.enc (M.gen sd).1 (cn i)).1,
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
  generalize withKeys C (start (update z.1 (C.home γ) sd, C.patch γ cn z.2)) γ k = s at R ⊢
  have lawret {β : Type} (x : β) (φ : β → ℝ≥0∞) : avg (E.law (.ret x)) φ = φ x := by
    simp only [Env.law, lawWith, PMF.pure_map, PMF.bind_const, avg_pure]
  simp only [Cells.solver]
  generalize C.plant γ ((M.gen sd).1, fun i => (M.enc (M.gen sd).1 (cn i)).1, k) z = v at R ⊢
  have clk : C.Clashes γ v ↔ C.Clashes γ s := by simp only [Cells.Clashes, R.key]
  by_cases w₁ : C.Clashes γ s
  · rw [if_pos w₁]
    simp only [if_pos (clk.2 w₁)]
    change avg (E.law (.ret _)) _ = _
    rw [lawret]
    exact if_pos (.inl (clk.2 w₁))
  rw [if_neg w₁]
  simp only [if_neg (mt clk.1 w₁)]
  by_cases w₂ : Distinct v.pub
  · rw [if_pos (show Distinct s.pub from R.pub ▸ w₂)]
    simp only [w₂, not_true_eq_false, if_false]
    exact csolver_at C hA hE hpt h0 h1 γ sd _ R
  · rw [if_neg (show ¬ Distinct s.pub from R.pub ▸ w₂)]
    simp only [w₂, not_false_eq_true, if_true]
    change avg (E.law (.ret _)) _ = _
    rw [lawret]
    exact if_neg fun h => h
theorem ccounts : CCounts := by
  intro K G α RG _ _ M E A a q d h hA _ C pt γ cl w h0 h1
  refine ⟨⟨hA.1, fun i z _ => ?_⟩, fun N hN i z _ => ?_⟩
  · dsimp only; split_ifs
    · trivial
    swap; · trivial
    · exact Weak.caps_wreport _ h0 h1 (hA.2 _) (fun f s u =>
        plain_served (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) u s) _
  · dsimp only; split_ifs
    · trivial
    swap; · trivial
    · refine Weak.calls_wreport _ (fun a _ => .ret a) _ _ _ _ _ _ (Law.calls_map.2 (serve_calls (fun c s => ?_) (hN _) _))
      cases c with
      | hash p x => simp only [host]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      | «open» b c =>
        simp only [host]
        cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
        | none => refine Law.calls_map.2 ?_; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
        | some e => trivial
      | other y => exact ⟨le_rfl, fun _ => trivial⟩
      | _ => trivial
end Adaptive.Tables
