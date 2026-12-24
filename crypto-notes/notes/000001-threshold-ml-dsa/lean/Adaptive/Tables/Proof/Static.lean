import Adaptive.Tables.Proof.StaticBase
/-! # The hybrid over a named set, and the search for uniform secrets -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Function Box
open Quantum hiding mean mean_map mean_bind mean_const serve_map
open Quantum.Puncture hiding chance
open Textbook (pr Close)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ}
  {H : Finset M.E} {P : α → Prop}

abbrev won (P : α → Prop) (H : Finset M.E) (a : α) (s : M.State) : Prop := P a ∧ s.Intact H
abbrev rank (e : M.E) : ℕ := Fintype.equivFin M.E e
theorem pr_self (p : PMF Prop) : pr p id = (p True).toReal := by rw [pr, ← mean_ind_true, ← mean_ind]; rfl
theorem intact_eq : intact H E A P =
    (mean (unif M.Coins) fun z => endOf E (plain State.point RG) (A.shadow (start z).pub) (start z) (won P H)).toReal :=
  congrArg ENNReal.toReal (law_drawn ..)
theorem fails_le : mean (unif M.Coins) (fun z => ind (∃ e, Fails (start z) e)) ≤ Fintype.card M.E * .ofReal M.fails := by
  have f (e : M.E) : mean (unif M.Coins) (fun z => ind (Fails (start z) e)) = .ofReal M.fails := by
    refine (sum_plant e fun z => ind (Fails (start z) e)).symm.trans ?_
    rw [Box.fails, ofReal_pr, sum_prod]
    refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ ((tsum_congr fun z => congrArg _ ?_).trans (Reset.psum_const _ _)))
    simp [ind, Textbook.ind, Fails, State.value, start, deal]
  refine (mean_ind_mono _ fun z _ ⟨e, x⟩ => ⟨e, Finset.mem_univ e, x⟩).trans ((mean_ind_exists_le ..).trans ?_)
  simp [f]
variable [Fintype K] [Nonempty K]
/-- The hybrid game with the first j secrets of H uniform. -/
def hyb (E : Env G RG) (A : M.Player RG α) (H : Finset M.E) (P : α → Prop) (j : ℕ) : ℝ≥0∞ := mean (unif M.Coins) fun z =>
  mean (unif (M.E → K)) fun u => endOf E (plain State.agreed RG) (A.shadow (start z).pub) ((start z).blinded H j u) (won P H)
theorem hyb_ne_top (j) : hyb E A H P j ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => endOf_le_one
theorem intact_le : intact H E A P ≤ (hyb E A H P 0).toReal + Fintype.card M.E * M.fails := by
  have p : 0 ≤ M.fails := Textbook.pr_nonneg _ _
  rw [intact_eq]
  refine toReal_le_add_ofReal (hyb_ne_top _) (by positivity) ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (mean_le_add_bad _ (B := fun z => ∃ e, Fails (start z) e) (fun _ => endOf_le_one) fun z _ g => ?_).trans (add_le_add le_rfl fails_le)
  refine le_mean _ fun u _ => ?_
  rw [show (start z).blinded H 0 u = start z by simp [State.blinded]]
  refine endOf_le (W := fun u s => u = s ∧ ∀ e, ¬ Fails u e) (fun _ _ r => r.1 ▸ rfl) (fun _ _ _ r x y => ⟨x, r.1 ▸ y⟩) ?_
    (fun _ _ r _ _ _ => r.1 ▸ rfl) (fun _ _ r _ _ => r.1 ▸ ⟨rfl, rfl, r.2⟩) (fun _ _ r _ _ => r.1 ▸ ⟨rfl, rfl, r.2⟩) _ ⟨rfl, fun e x => g ⟨e, x⟩⟩
  rintro s _ ⟨rfl, f⟩ p x -
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [State.point, State.agreed]
  cases p j
  exacts [rfl, not_not.1 (f _), rfl]

/-! ## One step of the hybrid -/
theorem hyb_skip {e : M.E} (m : e ∉ H) : hyb E A H P (rank e) = hyb E A H P (rank e + 1) := by
  have (s : M.State) (u) : s.blinded H (rank e) u = s.blinded H (rank e + 1) u := by
    simp only [State.blinded]
    congr 1; funext e'
    refine if_congr (and_congr_right fun m' => ⟨Nat.lt_succ_of_lt, fun l => lt_of_le_of_ne (Nat.le_of_lt_succ l) fun x => m ?_⟩) rfl rfl
    rwa [← (Fintype.equivFin M.E).injective (Fin.ext x)]
  simp only [hyb, this]
theorem law_alike {G' Z : Type} {R' : G' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o : (y : G') → Prog G RG (R' y))
    {p p' : Prog (G' ⊕ Z) (Two R' V) Prop} (h : Alike p p') : E.law ((aside ν p).via o) = E.law ((aside ν p').via o) :=
  ext_mean fun φ => by simp only [Env.mean_law, lawWith_via, aside, mean_lawWith_map, mean_lawWith_serve, h.lawWith_eq]
omit [Fintype K] in
theorem hybrid_at (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) {e : M.E} (m : e ∈ H) (k sd cn) (z : M.Coins) (u) :
    let z' : M.Coins := (update z.1 (M.dest e) sd, update z.2 e cn); let c := M.enc (M.gen sd).1 cn
    let s := (plant e ((M.gen sd).1, c.1, k) z).blinded H (rank e) u
    E.law ((aside (fun _ => unif M.Y) (((A.tree s.pub).serve (host State.agreed (fun b c s => if b = M.dest e then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      (fun a s => .ret (won P H a s)) s).shadow A.start)).via (oracle (M.gen sd).2 c.1)) True =
    endOf E (plain State.agreed RG) (A.shadow (start z').pub) { start z' with key := s.key } (won P H) := by
  intro z' c s
  have R := rel_start e k sd cn z
  rw [← law_alike _ _ (shadow_serve _ (hA.2 _) (fun _ u => stays_plain
    (host_pointwise (a' := Sum.elim a fun _ => false) _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) u) _ _), aside_via,
    Textbook.via_bind, via_serve, host_via]
  let W (u s : M.State) : Prop := u.pub = s.pub ∧ u.key = s.key ∧ u.seen = s.seen ∧ (∀ b ≠ M.dest e, u.coins.1 b = s.coins.1 b) ∧
    (∀ e' ≠ e, u.coins.2 e' = s.coins.2 e') ∧ s.coins.1 (M.dest e) = sd ∧ s.pub.2 e = c.1
  have w : W s { start z' with key := s.key } := ⟨R.pub, rfl, R.seen, R.sds, R.cns, R.sd, R.ct⟩
  have pt (u s) (r : W u s) (p x) : u.agreed p x = s.agreed p x := by simp only [State.agreed, r.2.1]
  have dc (u s) (r : W u s) (b y) (h : ∀ e, ¬ (M.dest e = b ∧ s.pub.2 e = y)) : (if b = M.dest e then
      Prog.ask (R := Two (Two RG fun _ => Option K) fun _ : (Fin M.ν → K) × M.X => M.Y) (.inl (.inr y)) fun r => .ret (r.getD (Classical.arbitrary K))
      else .ret (decaps b y u)).via (beside' (oracle (M.gen sd).2 c.1)) = .ret (decaps b y s) := by
    by_cases hb : b = M.dest e
    · have ne : y ≠ c.1 := fun x => h e ⟨hb.symm, r.2.2.2.2.2.2.trans x.symm⟩
      simp only [hb, if_true, Prog.via, beside', oracle, if_neg ne, decaps, r.2.2.2.2.2.1]; rfl
    · simp only [hb, if_false, decaps, r.2.2.2.1 b hb]; rfl
  change endOf E _ (A.shadow s.pub) s (won P H) = _
  rw [show s.pub = (start z').pub from R.pub]
  refine le_antisymm (endOf_le (W := W) (fun _ _ r => r.1) (fun _ _ _ r x y => ⟨x, fun e m => r.2.2.1 ▸ y e m⟩) (fun u s r p x _ => pt u s r p x) dc
      (fun _ _ r e' n => ⟨r.2.2.2.2.1 e' fun x => n (x ▸ m), r.1, r.2.1, congrArg (insert e') r.2.2.1, r.2.2.2⟩)
      (fun _ _ r b n => ⟨r.2.2.2.1 b (n e m).symm, r.1, r.2.1, congrArg (· ∪ _) r.2.2.1, r.2.2.2⟩) _ w)
    (endOf_le (W := fun s u => W u s) (fun _ _ r => r.1.symm) (fun _ _ _ r x y => ⟨x, fun e m => r.2.2.1.symm ▸ y e m⟩)
      (fun s u r p x _ => (pt u s r p x).symm) (fun s u r b y h => (dc u s r b y (r.1 ▸ h)).symm)
      (fun _ _ r e' n => ⟨(r.2.2.2.2.1 e' fun x => n (x ▸ m)).symm, r.1, r.2.1, congrArg (insert e') r.2.2.1, r.2.2.2⟩)
      (fun _ _ r b n => ⟨(r.2.2.2.1 b (n e m).symm).symm, r.1, r.2.1, congrArg (· ∪ _) r.2.2.1, r.2.2.2⟩) _ w)
theorem edge_eq (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) {e : M.E} (m : e ∈ H) :
    edge E A H P e = (hyb E A H P (rank e)).toReal - (hyb E A H P (rank e + 1)).toReal := by
  let at' (z : M.Coins) (key : M.E → K) := endOf E (plain State.agreed RG) (A.shadow (start z).pub) { start z with key := key } (won P H)
  let mix (z : M.Coins) (k : K) (u : M.E → K) (e' : M.E) := if e' ∈ H ∧ rank e' < rank e then u e' else update (start z).key e k e'
  have one (real : Bool) : plays E (fun i => aside (fun _ => unif M.Y) ((hybrid A H P e).shadow i)) real = (mean (unif M.Coins) fun z =>
      mean (unif K) fun v => mean (unif (M.E → K)) fun u => at' z (mix z (if real then (start z).key e else v) u)).toReal := by
    rw [plays, Env.Pr]
    refine congrArg _ (Eq.trans ?_ (sum_plant e _))
    simp only [law_draw, PMF.bind_apply]
    refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ (Eq.trans ?_ (mean_comm _ _ _)))
    refine tsum_congr fun v => congrArg _ ?_
    rw [aside_via]
    refine (law_drawn ..).trans (mean_congr _ fun z _ => (law_drawn ..).trans (mean_congr _ fun u _ => ?_))
    rw [← aside_via]
    refine (hybrid_at hA m _ sd cn z u).trans (congrArg (at' _) (funext fun e' => ?_))
    have ke : (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e = (M.enc (M.gen sd).1 cn).2 := by simp [start, deal]
    simp only [State.blinded, mix, (rel_start e _ sd cn z).key, ke]
  refine (cca_eq _).trans ((congrArg₂ (· - ·) (one true) (one false)).trans ?_)
  refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
  · refine mean_congr _ fun z _ => ?_
    simp only [if_true, mean_const]
    refine mean_congr _ fun u _ => ?_
    have : mix z ((start z).key e) u = ((start z).blinded H (rank e) u).key := by simp only [mix, update_eq_self]; rfl
    rw [this]; rfl
  · refine mean_congr _ fun z _ => Eq.trans ?_ (sum_update e fun u => at' z ((start z).blinded H (rank e + 1) u).key)
    refine mean_congr _ fun v _ => mean_congr _ fun u _ => congrArg (at' z) (funext fun e' => ?_)
    by_cases x : e' = e
    · subst x; simp [mix, State.blinded, m]
    · have : rank e' < rank e + 1 ↔ rank e' < rank e := ⟨fun l => lt_of_le_of_ne (Nat.le_of_lt_succ l) fun y =>
        x ((Fintype.equivFin M.E).injective (Fin.ext y)), Nat.lt_succ_of_lt⟩
      simp only [mix, State.blinded, update_of_ne x, this]
theorem hyb_sum (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) :
    (hyb E A H P 0).toReal = ∑ e ∈ H, edge E A H P e + (hyb E A H P (Fintype.card M.E)).toReal := by
  rw [← sub_eq_iff_eq_add, ← Finset.sum_range_sub' fun j => (hyb E A H P j).toReal,
    ← Fin.sum_univ_eq_sum_range fun j => (hyb E A H P j).toReal - (hyb E A H P (j + 1)).toReal, ← (Fintype.equivFin M.E).sum_comp]
  exact ((Finset.sum_congr rfl fun e m => edge_eq hA m).trans (Finset.sum_subset (Finset.subset_univ H) fun e _ m => by
    rw [hyb_skip m, sub_self])).symm

/-! ## Uniform secrets -/
/-- The table on which strings never count as secrets of H. -/
def off (H : Finset M.E) (s : M.State) := ({ s with seen := {e | e ∉ H} } : M.State).entry
def veiled (H : Finset M.E) (P : α → Prop) : Layer M.Public (Call.Reply M RG) α Unit RG Prop :=
  ⟨M.State, (Fin M.ν → M.E ⊕ K) × M.X, fun _ => M.Y, fun _ => unif M.Y, fun _ => .draw (unif M.Coins) fun z =>
    .draw (unif (M.E → K)) fun u => .ret ((start z).pub, (start z).blinded H (Fintype.card M.E) u),
    plain (off H) RG, fun a s => .ret (won P H a s)⟩
def NamesIn (H : Finset M.E) (s : M.State) : M.Call G → Prop
  | .hash p x => ∃ j, ∃ e ∈ H, p j = .str (s.key e) ∧ M.may s.pub x j e
  | _ => False
omit [Fintype K] [Nonempty K] in
theorem off_agrees (s : M.State) (c : M.Call G) (h : ¬ NamesIn H s c) : plain (fun s => (all s).entry) RG c s = plain (off H) RG c s := by
  cases c with
  | hash p x =>
    have : (all s).entry p x = off H s p x := by
      refine Prod.ext (funext fun j => ?_) rfl
      cases hj : p j <;> simp only [off, State.entry, State.symbol, hj]
      rw [pick_congr fun e => and_congr_left fun u => ?_]
      · rfl
      exact iff_of_true trivial fun m => h ⟨j, e, m, by rw [hj]; exact congrArg _ u.2.symm, u.1⟩
    simp only [host]; rw [this]
  | _ => rfl
omit [Fintype K] [Nonempty K] in
theorem serve_all (hM : M.Apart) {s₀ : M.State} (p : Prog (M.Call G) (Call.Reply M RG) α) (s : M.State)
    (h : s.pub = s₀.pub ∧ s.key = s₀.key ∧ s.coins = s₀.coins) : p.serve (plain (fun s => (all s).entry) RG) s =
      thru (toNew (relabel s₀) fun _ v => v) (p.serve (plain State.agreed RG) s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s h)
  | ask c k ih =>
    have e : all s = all s₀ := by simp only [all, h.1, h.2.1, h.2.2]
    have one : plain (fun s => (all s).entry) RG c s = thru (toNew (relabel s₀) fun _ v => v) (plain State.agreed RG c s) := by
      cases c with
      | hash p x =>
        simp only [host]; split_ifs with al
        · have : (all s).entry p x = relabel s₀ (s.agreed p x) := by
            rw [relabel, ← e]
            refine Prod.ext (funext fun j => ?_) rfl
            have key (e) (h : M.may s.pub x j e) : (all s).symbol x j (.str (s.key e)) = .inl e := by
              simp only [State.symbol]
              cases hp : pickOne fun e' => e' ∈ (all s).seen ∧ M.may (all s).pub x j e' ∧ (all s).key e' = s.key e with
              | none => exact (pick_none hp e ⟨trivial, h, rfl⟩).elim
              | some e' => exact congrArg _ (hM _ _ _ _ _ (pick_some hp).2.1 h)
            simp only [State.entry, State.agreed]
            cases hj : p j with
            | sent e => exact (key e (al j e (.inl hj))).symm
            | got e => exact (key e (al j e (.inr hj))).symm
            | str k => rfl
          rw [this]; rfl
        · rfl
      | «open» b c => simp only [host]; cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c <;> rfl
      | _ => rfl
    rw [Prog.serve, Prog.serve, thru_bind, ← one]
    exact bind_leaves (host_keeps _ _ _ c s) fun r u => ih r.1 r.2 ⟨u.1.trans h.1, u.2.1.trans h.2.1, u.2.2.1.trans h.2.2⟩
theorem all_eq (hM : M.Apart) : pr (E.law ((withHost (veiled H P) (plain (fun s => (all s).entry) RG)).run A.shadow ())) id =
    (hyb E A H P (Fintype.card M.E)).toReal := by
  rw [pr_self]
  refine congrArg _ ((law_drawn ..).trans (mean_congr _ fun z _ => (law_drawn ..).trans (mean_congr _ fun u _ => ?_)))
  let s := (start z).blinded H (Fintype.card M.E) u
  have := aside_new (G := G) (RG := RG) (ν := fun _ => unif M.Y) (ν' := fun _ => unif M.Y) (m := fun _ v => v)
    (relabel_injective s) (fun _ => PMF.map_id _) (((A.shadow (start z).pub).serve (plain State.agreed RG) s).bind fun r => .ret (won P H r.1 r.2))
  rw [thru_bind, ← serve_all hM _ _ ⟨rfl, rfl, rfl⟩] at this
  exact congrArg (fun f => E.start.bind f True) (funext fun e => congrArg (PMF.map Prod.fst) (this.lawWith_eq _ _))
omit [Fintype K] [Nonempty K] in
theorem opened_eq : pr (E.law ((opened H α).run A.shadow ())) P = (mean (unif M.Coins) fun z => endOf E (plain State.entry RG)
    (A.shadow (start z).pub) { start z with seen := {e | e ∉ H} } fun a _ => P a).toReal := by
  rw [pr, ← mean_ind]
  refine congrArg _ ?_
  simp only [endOf_eq]
  rw [mean_comm, Env.mean_law]
  refine mean_congr _ fun e _ => ?_
  have run : (opened H α).run A.shadow () = aside (fun _ => unif M.Y) (sample (unif M.Coins) >>= fun z =>
    (A.shadow (start z).pub).serve (plain State.entry RG) { start z with seen := {e | e ∉ H} } >>= fun r => pure r.1) := rfl
  rw [run, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq]
  simp only [mean_lawWith_seq, mean_lawWith_pure]
theorem veiled_le : pr (E.law ((veiled H P).run A.shadow ())) id ≤ pr (E.law ((opened H α).run A.shadow ())) P := by
  rw [pr_self, opened_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => endOf_le_one) ((law_drawn ..).trans_le (mean_mono _ fun z _ =>
    (law_drawn ..).trans_le (mean_le _ fun u _ => ?_)))
  refine endOf_le (W := fun u s => u.pub = s.pub ∧ u.coins = s.coins ∧ (∀ e ∉ H, u.key e = s.key e) ∧ s.seen = {e | e ∉ H})
    (fun _ _ r => r.1) (fun _ _ _ _ x _ => x) (fun u s r p x _ => ?_) (fun u s r _ _ _ => by simp only [decaps, r.2.1]; rfl)
    (fun _ _ r e n => ⟨by rw [r.2.1], r.1, r.2.1, r.2.2.1, by rw [r.2.2.2]; exact Set.insert_eq_of_mem n⟩)
    (fun _ _ r b n => ⟨by rw [r.2.1], r.1, r.2.1, r.2.2.1, by rw [r.2.2.2]; exact Set.union_eq_left.2 fun e x m => n e m x⟩) _
    ⟨rfl, rfl, fun e n => if_neg fun x => n x.1, rfl⟩
  refine Prod.ext (funext fun j => ?_) rfl
  cases hj : p j <;> simp only [off, State.entry, State.symbol, hj]
  rw [r.2.2.2, r.1, pick_congr fun e => and_congr_right fun n => by rw [r.2.2.1 e n]]
theorem names_rare (hM : M.Apart) (p : M.Public → Prog (M.Call G) (Call.Reply M RG) (Option (M.Call G))) :
    pr (E.law (aside (veiled H P).ν ((veiled H P).first () >>= fun y => (p y.1).serve (veiled H P).host y.2)))
      (fun r => ∃ x ∈ r.1, NamesIn H r.2 x) ≤ M.ν / Fintype.card K := by
  let blind (u : M.E → K) (s : M.State) := s.blinded H (Fintype.card M.E) u
  have one (s : M.State) (c : M.Call G) : mean (unif (M.E → K)) (fun u => ind (NamesIn H (blind u s) c)) ≤ M.ν * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    cases c with
    | hash p x =>
      refine (mean_ind_mono _ fun u _ ⟨j, y⟩ => ⟨j, Finset.mem_univ j, y⟩).trans ((mean_ind_exists_le ..).trans
        ((Finset.sum_le_card_nsmul _ _ (Fintype.card K : ℝ≥0∞)⁻¹ fun j _ => ?_).trans_eq (by simp)))
      by_cases ex : ∃ e ∈ H, ∃ k, p j = .str k ∧ M.may s.pub x j e
      · obtain ⟨e, m, k, hk, my⟩ := ex
        refine (mean_ind_mono (E' := fun u => u e = k) _ fun u _ w => ?_).trans ?_
        · obtain ⟨e', -, y, my'⟩ := w
          obtain rfl := hM _ _ _ _ _ my my'
          rw [hk] at y; cases y
          exact (if_pos ⟨m, (Fintype.equivFin M.E e).2⟩).symm
        · refine (sum_update e fun u => ind (u e = k)).ge.trans (le_of_eq ?_)
          simp only [update_self, Reset.psum_const]
          exact (mean_ind_eq ..).trans (unif_apply _)
      · exact ((mean_ind_eq_zero ..).2 fun u _ ⟨e, m, y, my⟩ => ex ⟨e, m, _, y, my⟩).trans_le zero_le
    | _ => exact ((mean_ind_eq_zero ..).2 fun _ _ => id).trans_le zero_le
  have abs (u) (c : M.Call G) (s : M.State) : (fun r => (r.1, blind u r.2)) <$> plain (off H) RG c s = plain (off H) RG c (blind u s) := by
    cases c with
    | hash p x =>
      have : off H (blind u s) p x = off H s p x := by
        refine Prod.ext (funext fun j => ?_) rfl
        cases hj : p j <;> simp only [off, State.entry, State.symbol, hj]
        rw [pick_congr fun e => and_congr_right fun n => by rw [show (blind u s).key e = s.key e from if_neg fun x => n x.1]]; rfl
      simp only [host, show (blind u s).Allows p x = s.Allows p x from rfl]
      rw [this]; split_ifs <;> rfl
    | «open» b c => simp only [host, show (blind u s).pub = s.pub from rfl]; cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c <;> rfl
    | _ => rfl
  rw [pr, ← mean_ind]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, Env.mean_law]
  refine mean_le _ fun e _ => ?_
  rw [aside, mean_lawWith_map, mean_lawWith_serve]
  refine (mean_bind ..).trans_le (mean_le _ fun z _ => (mean_bind ..).trans_le ?_)
  refine (mean_congr _ fun u _ => (congrArg (fun t => mean (lawWith _ t _) _) (serve_abs (blind u) (abs u) (p (start z).pub) (start z)).symm).trans
    (mean_lawWith_map ..)).trans_le ?_
  rw [mean_comm]
  refine mean_le _ fun r _ => ?_
  rcases hr : r.1.1 with _ | c
  · simp [ind_neg, mean_const]
  · simpa using one r.1.2 c
theorem static : Static := by
  intro K G α RG _ _ M E A a q d h hA hE H P hM μ T
  have fits : Fits (veiled H P) E A (queried a) strings a 1 q d h :=
    ⟨hA, host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩, hE⟩
  have cl := (semiClassical _ _ _ _ _ _ _ _ _ E () A _ _ _ _ _ _ _ fits (plain (fun s => (all s).entry) RG) (NamesIn H) id
    (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) off_agrees).2.1.2.2
  have hid : _ ≤ T := hidden _ _ _ _ _ _ _ _ _ E () A _ _ _ _ _ _ _ fits (NamesIn H) μ (fun s c x => by
    cases c with
    | hash p y => obtain ⟨j, e, -, w, -⟩ := x; simp only [strings, decide_eq_true_eq]; exact ⟨j, _, w⟩
    | _ => exact x.elim) (names_rare hM)
  rw [all_eq hM] at cl
  set F := finds (veiled H P) E () A (NamesIn H) none'
  have f (b) : 0 ≤ F b := Textbook.pr_nonneg _ _
  refine intact_le.trans ?_
  rw [hyb_sum hA, add_right_comm]
  refine add_le_add le_rfl ?_
  rw [← Real.sq_sqrt (ENNReal.toReal_nonneg (a := hyb E A H P _))]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (cl.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add veiled_le (by linarith [f true]))) ?_)) 2
  have := f false; gcongr; linarith
theorem serve_marked {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Q → Bool}
    {o : Q' → Bool} (hh : ∀ x s, Law.Calls o (h x s) (c x).toNat) {p : Prog Q R β} {N} (hp : Law.Calls c p N) (s) :
    Law.Calls o (p.serve h s) N := by
  induction p generalizing N s with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (hp b m) s
  | ask x k ih => exact Law.calls_bind.2 (Law.spends_of_calls (hh x s) hp.1 fun y m l => Law.calls_mono (ih y.1 (hp.2 _) _) l)
theorem plain_unmarked {Q β : Type} {R : Q → Type} {o c : Q → Bool} (h : ∀ x, o x → c x = false) {f : Prog Q R β} {k}
    (u : Law.Plain o f k) : Law.Calls c f 0 := by
  induction f generalizing k with
  | ret a => trivial
  | draw l k ih => exact u.elim
  | ask x f ih => exact ⟨by simp [h x u.1], fun y => by simpa using ih y (u.2.2 y)⟩
theorem staticCounts : StaticCounts := by
  intro K G α RG _ _ M E A a q d h hA _ H P e
  have meets : (hybrid A H P e).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 :=
    ⟨hA.1, fun i z _ u _ => caps_serve _ (hA.2 _) (fun f s w =>
      plain_served (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) w s) _⟩
  have skel {c : M.Call G → Bool} {o : (G ⊕ M.CT) ⊕ (Fin M.ν → K) × M.X → Bool} (h1 : ∀ p x z, o (.inr z) → c (.hash p x))
      (h2 : ∀ b y, c (.open b y)) (h3 : ∀ y, o (.inl (.inl y)) → c (.other y)) (N) (hN : ∀ i, Law.Calls c (A.tree i).skel N) (i) :
      Law.Calls o ((hybrid A H P e).tree i).skel N := fun z _ u _ => by
    have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
    refine (congrArg (Law.Calls o · N) (skel_served ..)).mpr (Law.calls_map.2 (serve_marked (fun c s => ?_) (hN _) _))
    cases c with
    | hash p x => simp only [host]; split_ifs; exacts [⟨le (h1 _ _ _), fun _ => trivial⟩, trivial]
    | «open» b y =>
      simp only [host]
      cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = y with
      | none => refine Law.calls_map.2 ?_; split_ifs; exacts [⟨le fun _ => h2 _ _, fun _ => trivial⟩, trivial]
      | some e => trivial
    | other y => exact ⟨le (h3 y), fun _ => trivial⟩
    | _ => trivial
  exact ⟨meets, skel (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl, fun N hN i => calls_shadow_skel (meets.2 i)
    (fun _ u => plain_unmarked (by rintro ((_ | _) | _) <;> simp) u) (skel (fun _ _ _ => id) (fun _ _ => rfl) (fun _ => id) N hN i) _⟩
end Adaptive.Tables
