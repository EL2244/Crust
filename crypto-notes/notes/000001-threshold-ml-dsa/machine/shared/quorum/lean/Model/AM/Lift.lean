import Model.AM.Now
import Model.AL.Stmt
import Model.PG.E
import Model.PA.Hist
set_option exponentiation.threshold 400
/-! Hop E on the vault, under the guard. -/
namespace E2E.AD.Lift
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AL
attribute [local irreducible] unifT Par.step lazy
variable {α β σ : Type} {nC : Nat}

noncomputable def lowSt (st : Step σ NQ EA) : Step (Table Bytes Y × List σ) LQA LAA := fun s q => match q with
  | .inl x => ((lazy (univ Y) s.1 x).map fun r => ((.inl r.1 : LAA), r.2)).map fun r => (r.1, (r.2, s.2))
  | .inr q => ((vecStep st s.2 q).map fun r => ((.inr r.1 : LAA), r.2)).map fun r => (r.1, (s.1, r.2))
def bare (L : List NS) : List (Option ES) := L.map (·.map Prod.snd)
/-- The call is served by both engines, and K holds after it. -/
def SafeQ (nC : Nat) (L : List NS) (K : LAA → List NS → Prop) : LQA → Prop
  | .inl _ => ∀ y, K (.inl y) L
  | .inr (n, .init R N) => Start nC N R ∧ ∀ ω, K (.inr (.out .quiet)) (L.set n (some (N, R, ω, .init)))
  | .inr (n, .act x) => ∀ N R ω t, L[n]? = some (some (N, R, ω, t)) →
      K (.inr (.out (R.step ω t x).1)) (L.set n (some (N, R, ω, (R.step ω t x).2)))
  | .inr (n, .corruption i) => ∀ N R ω t, L[n]? = some (some (N, R, ω, t)) →
      Can N R i ∧ K (.inr (.opened (shows R i ω))) (L.set n (some (N, R.addC i, ω, release R.C ω t i)))
def Safe (nC : Nat) (P : α → List NS → Prop) : Skel.Prog LQA LAA α → List NS → Prop
  | .ret x, L => P x L
  | .coin _ k, L => ∀ b, Safe nC P (k b) L
  | .ask q k, L => SafeQ nC L (fun a L' => Safe nC P (k a) L') q
theorem Safe.map {P : β → List NS → Prop} {f : α → β} {T : Skel.Prog LQA LAA α} {L} (h : Safe nC (fun x => P (f x)) T L) :
    Safe nC P (T.map f) L := by
  induction T generalizing L with
  | ret x => exact h
  | coin d k ih => exact fun b => ih b (h b)
  | ask q k ih =>
    obtain x | ⟨n, ⟨R, N⟩ | x | i⟩ := q
    · exact fun y => ih _ (h y)
    · exact ⟨h.1, fun ω => ih _ (h.2 ω)⟩
    · exact fun N R ω t e => ih _ (h N R ω t e)
    · exact fun N R ω t e => ⟨(h N R ω t e).1, ih _ (h N R ω t e).2⟩
theorem bare_set (L : List NS) (n : Nat) (N e) : (bare L).set n (some e) = bare (L.set n (some (N, e))) := by
  unfold bare; rw [List.map_set]; rfl
theorem safe_le {P : α → List NS → Prop} {g : α × Table Bytes Y × List (Option ES) → Rat} {g' : α × Table Bytes Y × List NS → Rat}
    (hg : ∀ r, 0 ≤ g' r) (le : ∀ x τ L, P x L → g (x, τ, bare L) ≤ g' (x, τ, L)) (T : Skel.Prog LQA LAA α) (τ) (L) (h : Safe nC P T L) :
    (T.run (lowSt stA) (τ, bare L)).E g ≤ (T.run (lowSt (stN nC)) (τ, L)).E g' := by
  induction T generalizing τ L with
  | ret x => simp only [Prog.run, E_pure]; exact le x τ L h
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono _ fun b => ih b τ L (h b)
  | ask q k ih =>
    obtain x | ⟨n, q⟩ := q
    · simp only [Prog.run, E_bind]
      rw [lowSt, lowSt]
      simp only [E_map]; exact E_mono _ fun r => ih _ _ L (h _)
    have z : vecStep stA (bare L) (n, q) = .zero → (Prog.run (lowSt stA) (.ask (.inr (n, q)) k) (τ, bare L)).E g ≤
        (Prog.run (lowSt (stN nC)) (.ask (.inr (n, q)) k) (τ, L)).E g' := fun e => by
      rw [Prog.run, lowSt, E_bind, E_map, E_map, e, E_zero_dist]; exact E_nonneg _ hg
    have b : (bare L)[n]? = (L[n]?).map (·.map Prod.snd) := List.getElem?_map
    cases e : L[n]? with
    | none => exact z (by simp only [vecStep, b, e, Option.map_none])
    | some s =>
      have u : ∀ {d d'}, stA (s.map Prod.snd) q = d → stN nC s q = d' →
          d.E (fun r => ((k (.inr r.1)).run (lowSt stA) (τ, (bare L).set n r.2)).E g) ≤
            d'.E (fun r => ((k (.inr r.1)).run (lowSt (stN nC)) (τ, L.set n r.2)).E g') →
          (Prog.run (lowSt stA) (.ask (.inr (n, q)) k) (τ, bare L)).E g ≤
            (Prog.run (lowSt (stN nC)) (.ask (.inr (n, q)) k) (τ, L)).E g' := fun e1 e2 x => by
        rw [Prog.run, Prog.run, lowSt, lowSt]
        simp only [vecStep, b, e, Option.map_some, E_bind, E_map, e1, e2]; exact x
      have z0 : stA (s.map Prod.snd) q = .zero → _ := fun x => u x rfl (by
        rw [E_zero_dist]; exact E_nonneg _ fun _ => E_nonneg _ hg)
      obtain _ | ⟨N, R, ω, t⟩ := s <;> obtain ⟨R', N'⟩ | x | i := q
      · by_cases ok : R'.Ok
        · refine u (if_pos ok) (if_pos ⟨ok, h.1⟩) ?_
          simp only [E_map]
          exact E_mono _ fun ω => by rw [bare_set L n N']; exact ih _ τ _ (h.2 ω)
        · exact z0 (if_neg ok)
      iterate 3 exact z0 rfl
      · refine u (d := .pure _) rfl (stepN_act ..) ?_
        rw [E_pure, E_pure, bare_set L n N]; exact ih _ τ _ (h N R ω t e)
      · refine u (d := .pure _) rfl ((stepN_corruption ..).trans (if_pos (h N R ω t e).1)) ?_
        rw [E_pure, E_pure, bare_set L n N]; exact ih _ τ _ (h N R ω t e).2

/-- Engine n holds setting n, with the places of pl corrupted, and the sizes of run n. -/
def Tie (P : List Par) (ns : List (Nat × Nat)) (pl : List (Nat × Id)) (L : List NS) : Prop :=
  ∀ n N e, L[n]? = some (some (N, e)) → (P[n]?).map (more pl n) = some e.1 ∧ ns[n]? = some N
theorem more_congr {a b : List (Nat × Id)} {n : Nat} (e : ∀ j, (n, j) ∈ a ↔ (n, j) ∈ b) : more a n = more b n := by
  funext R; simp only [more, e]
theorem more_nil (n : Nat) : more [] n = id := by funext R; simp [more]
theorem Tie.set {P P' ns ns' a b L n N e} (h : Tie P ns a L) (x : (P'[n]?).map (more b n) = some e.1 ∧ ns'[n]? = some N)
    (y : ∀ m R N, m ≠ n → (P[m]?).map (more a m) = some R ∧ ns[m]? = some N → (P'[m]?).map (more b m) = some R ∧ ns'[m]? = some N) :
    Tie P' ns' b (L.set n (some (N, e))) := fun m N' e' z => by
  by_cases c : n = m
  · subst c
    rw [List.getElem?_set_self'] at z
    obtain ⟨_, _, w⟩ := Option.map_eq_some_iff.1 z
    cases w; exact x
  · rw [List.getElem?_set_ne c] at z; exact y m _ _ (Ne.symm c) (h m N' e' z)
theorem safe_corruption {cap h ns pl ps} (lg : LegalCorruption cap h ns pl ps) (l a : List (Nat × Id)) (nd : l.Nodup) (na : ∀ x ∈ l, x ∉ a)
    (all : ∀ x, x ∈ pl ↔ x ∈ a ∨ x ∈ l) (L) (t : Tie (VH.pars h) ns a L) : Safe nC (fun _ => Tie (VH.pars h) ns pl) (corruptionAll l) L := by
  induction l generalizing a L with
  | nil => exact fun n N e z => more_congr (a := a) (b := pl) (n := n) (fun j => by simp [all]) ▸ t n N e z
  | cons x l ih =>
    obtain ⟨n, i⟩ := x
    intro N R ω u e
    obtain ⟨R₀, N₀, c1, c2, c3, c4, c5⟩ := lg.can (n, i) ((all _).2 (.inr List.mem_cons_self))
    obtain ⟨d1, d2⟩ := t n N _ e
    rw [c1] at d1; rw [c2] at d2
    cases d1; cases d2
    have ad : (more a n R₀).addC i = more ((n, i) :: a) n R₀ := by
      simp only [more, Par.addC]; congr 1; funext j
      by_cases z : j = i <;> simp [upd, z]
    have nd' := List.nodup_cons.1 nd
    refine ⟨⟨⟨by simp [more, c3, na _ List.mem_cons_self], ad ▸ ok_of_wider (C' := (more pl n R₀).C) (fun j z => ?_) c5⟩, c4⟩,
      Safe.map (ih ((n, i) :: a) nd'.2 (fun y hy z => ?_) (fun y => by simp only [all, List.mem_cons]; grind) _
        (t.set ⟨by rw [c1]; exact congrArg some ad.symm, c2⟩ fun m _ _ (ne : m ≠ n) z =>
          more_congr (a := a) (b := (n, i) :: a) (n := m) (fun j => by simp [ne]) ▸ z))⟩
    · simp only [more, Bool.or_eq_true, decide_eq_true_eq, all, List.mem_cons] at z ⊢; grind
    · rcases List.mem_cons.1 z with rfl | z
      · exact nd'.1 hy
      · exact na y (List.mem_cons_of_mem _ hy) z
theorem pars_remark (pl : List (Nat × Id)) (h : VH) : (VH.pars (remark pl h)).length = h.pars.length ∧
    ∀ n, (VH.pars (remark pl h))[n]? = (h.pars[n]?).map (more pl n) := by
  induction h with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons x h ih =>
    obtain ⟨q, a⟩ := x
    by_cases c : ∃ R, q = .new R
    · obtain ⟨R, rfl⟩ := c
      rw [remark, PA.pars_new, PA.pars_new]
      refine ⟨by simp [ih.1], fun n => ?_⟩
      rw [List.getElem?_append, List.getElem?_append, ih.1]
      split
      · exact ih.2 n
      · by_cases z : n = (VH.pars h).length
        · simp [z]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
    · have c' : ∀ R, q ≠ .new R := fun R e => c ⟨R, e⟩
      rw [show remark pl ((q, a) :: h) = (q, a) :: remark pl h by cases q <;> first | rfl | exact absurd rfl (c' _),
        PA.pars_other c', PA.pars_other c']
      exact ih
def Held (h : VHA) (s : VSt) (L : List NS) : Prop :=
  s.kinds.length = (flat h).pars.length ∧ (sizesOf h).length = (flat h).pars.length ∧ Tie (flat h).pars (sizesOf h) [] L
theorem safe_hash {P : β → List NS → Prop} {f : α → β} {L} (N) (T : Skel.Prog Bytes Y α) (h : ∀ x, P (f x) L) :
    Safe nC P (liftE N ((liftL T).map f)) L := by
  induction T with
  | ret x => exact h x
  | coin d k ih => exact ih
  | ask q k ih => rw [liftL, Prog.map, Prog.bind, liftE]; exact ih
theorem safe_vault {G E cap h s L q} (lg : LegalA G E nC cap h q) (i : Held h s L) :
    Safe nC (fun r => Held ((q, r.1) :: h) r.2) (vaultA G E s q) L := by
  obtain ⟨x, N⟩ | ⟨pl, ps⟩ := q
  · refine Safe.map ?_
    have o : (∀ R, x ≠ .new R) → ∀ a (s' : VSt) L', s'.kinds = s.kinds → Tie (flat h).pars (sizesOf h) [] L' →
        Held ((.q x N, .a a) :: h) s' L' := fun c a s' L' e t => by
      have z : sizesOf ((.q x N, .a a) :: h) = sizesOf h := by
        cases x <;> first | exact absurd rfl (c _) | simp [sizesOf]
      unfold Held
      rw [flat, PA.pars_other c, z, e]; exact ⟨i.1, i.2.1, t⟩
    have run : (∀ R, x ≠ .new R) → ∀ (s' : VSt) n j y, s'.kinds = s.kinds →
        Safe nC (fun r => Held ((.q x N, .a r.1) :: h) r.2) (liftE N (callRun s' n j (.act y))) L := fun c s' n j y e => by
      rw [callRun, liftE]; intro N' R ω t z
      have w := fun a s'' (e' : VSt.kinds s'' = _) => o c a s'' _ e'
        (i.2.2.set (n := n) (N := N') (e := (R, ω, (R.step ω t y).2)) (i.2.2 n N' (R, ω, t) z) fun _ _ _ _ v => v)
      generalize (R.step ω t y).1 = a
      cases a <;> exact w _ _ e
    cases x with
    | new R =>
      rw [show vaultN G E s (.new R) = callRun _ _ _ _ from rfl, callRun, liftE]
      refine ⟨lg.2.2, fun ω => ?_⟩
      have z : sizesOf ((.q (.new R) N, .a (.out .quiet)) :: h) = sizesOf h ++ [N] := by simp [sizesOf]
      show Held ((.q (.new R) N, .a (.out .quiet)) :: h) _ _
      unfold Held
      rw [flat, PA.pars_new, z]
      refine ⟨by simp [i.1], by simp [i.2.1], i.2.2.set ⟨by simp [i.1, more_nil], by simp [i.1, ← i.2.1]⟩ fun m R' N' _ v => ?_⟩
      have l := (List.getElem?_eq_some_iff.1 v.2).1
      rw [List.getElem?_append_left l, List.getElem?_append_left (i.2.1 ▸ l)]; exact v
    | hash | encResp | forge => exact safe_hash N _ fun _ => o nofun _ _ _ rfl i.2.2
    | join | reply | fin | peek => exact run nofun _ _ _ _ rfl
    | _ => exact o nofun _ _ _ rfl i.2.2
  · have p := pars_remark pl (flat h)
    have e : (fun (l : List Om) => Held ((.corruption pl ps, .opened l (ps.map s.disk)) :: h) s) = fun _ => Tie (flat h).pars (sizesOf h) pl := by
      funext l L'
      have z : sizesOf ((.corruption pl ps, .opened l (ps.map s.disk)) :: h) = sizesOf h := by simp [sizesOf]
      unfold Held Tie
      simp only [flat, z, p.1, p.2, i.1, i.2.1, true_and, more_nil, Option.map_id_fun, id]
    refine Safe.map ?_
    dsimp only
    rw [e]
    exact safe_corruption lg pl [] lg.nodup (fun _ _ => nofun) (fun _ => by simp) L i.2.2

variable (G : End) (E : Env) (cap : Caps)
noncomputable def guardP (nC : Nat) (h : VHA) (q : VQA) : Skel.Prog VQA VAA (VAA × VHA) :=
  if LegalA G E nC cap h q then .ask q fun a => .ret (a, (q, a) :: h) else Prog.fail
theorem run_guard (S : Sys VQA VAA) (T : Skel.Prog VQA VAA α) (h : VHA) (s : S.σ) (g : VHA → Rat) :
    (T.run (guardA G E nC cap S).step (h, s)).E (fun r => g r.2.1) = ((T.via (guardP G E cap nC) h).run S.step s).E fun r => g r.1.2 := by
  induction T generalizing h s with
  | ret x => simp only [via, Prog.run, E_pure]
  | coin d k ih => simp only [via, Prog.run, E_bind]; exact E_congr _ fun b => ih b h s
  | ask q k ih =>
    simp only [via, Prog.run, E_bind, guardP]
    by_cases c : LegalA G E nC cap h q
    · have e : (guardA G E nC cap S).step (h, s) q = (S.step s q).map fun r => (r.1, ((q, r.1) :: h, r.2)) := if_pos c
      rw [e, if_pos c]
      refine (E_map _ _ _).trans ?_
      simp only [Prog.bind, Prog.run, E_bind]
      exact E_congr _ fun r => ih r.1 _ r.2
    · have e : (guardA G E nC cap S).step (h, s) q = .zero := if_neg c
      rw [e, if_neg c]
      simp only [Prog.fail, Prog.bind, Prog.run, E_bind, E_zero_dist]
theorem val_out (S : Sys VQA VAA) (W : VHA → Prop) (T : Skel.Prog VQA VAA α) :
    valA G E nC cap S W T = ((T.via (guardP G E cap nC) []).out S).E fun r => ind (decide (W r.2)) := by
  simp only [valA, Pr, Prog.out, E_map, E_bind]
  refine (E_map (fun s : S.σ => (([] : VHA), s)) S.init _).trans ?_
  exact E_congr _ fun s => run_guard G E cap S T [] s fun h => ind (decide (W h))
theorem cut_run {g : α × VHA → Rat} (hg : ∀ r, 0 ≤ g r) (T : Skel.Prog VQA VAA α) (h s τ L) (i : Held h s L) :
    ((T.via (guardP G E cap nC) h).run (wrap (vaultA G E) (lowSt stA)) (s, τ, bare L)).E (fun r => g r.1) ≤
      ((T.via (guardP G E cap nC) h).run (wrap (vaultA G E) (lowSt (stN nC))) (s, τ, L)).E fun r => g r.1 := by
  induction T generalizing h s τ L with
  | ret x => simp only [via, Prog.run, E_pure]; exact Rat.le_refl
  | coin d k ih => simp only [via, Prog.run, E_bind]; exact E_mono _ fun b => ih b h s τ L i
  | ask q k ih =>
    rw [via, guardP]
    split
    · simp only [Prog.bind, Prog.run, E_bind]
      rw [wrap, wrap, E_map, E_map]
      refine safe_le (fun _ => E_nonneg _ fun _ => hg _) (fun x τ L j => ?_) _ τ L (safe_vault ‹_› i)
      exact ih x.1 ((q, x.1) :: h) x.2 τ L j
    · simp only [Prog.fail, Prog.bind, Prog.run, E_bind, E_zero_dist]; exact Rat.le_refl
theorem iid_pure (a : σ) (n : Nat) (g : List σ → Rat) : (iid (.pure a) n).E g = g (List.replicate n a) := by
  induction n generalizing g with
  | zero => exact E_pure _ _
  | succ n ih => rw [iid, E_bind, E_pure, E_map, ih]; rfl
theorem out_vault (a : σ) (st : Step σ NQ EA) (n : Nat) (T : Skel.Prog VQA VAA α) (g : α → Rat) : (T.out (vaultSysA G E ⟨σ, .pure a, st⟩ n)).E g =
    (T.run (wrap (vaultA G E) (lowSt st)) (.init, [], List.replicate n a)).E fun r => g r.1 := by
  have e : (lowA ⟨σ, .pure a, st⟩ n).step = lowSt st := funext fun _ => funext fun q => by cases q <;> rfl
  rw [Prog.out, E_map, E_bind, ← e]
  exact (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (iid_pure a n _))))

theorem _root_.E2E.AD.liftEA (S : Sys NQ EA) (h : ∀ nC : Nat, SysClose (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) (engN nC) S) : StmtEA S := fun G E nC cap W _ T => by
  have c := PG.sysClose_over (SysClose.par (PG.sysClose_refl (oracleH EA)) (PG.sysClose_ansR ((h nC).vec cap.run))) (vaultA G E) .init
  rw [Rat.zero_add] at c
  rw [val_out, val_out]
  refine Rat.le_trans ?_ (c _ _ _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩)
  have := cut_run (nC := nC) G E cap (g := fun r => ind (decide (W r.2))) (fun _ => ind_nonneg _) T [] .init [] (List.replicate cap.run none)
    ⟨rfl, rfl, fun n N e z => by cases List.eq_of_mem_replicate (List.mem_of_getElem? z)⟩
  rw [bare, List.map_replicate] at this
  exact Rat.le_trans (le_of_eq' (out_vault G E none stA _ _ _)) (Rat.le_trans this (le_of_eq' (out_vault G E (none : NS) (stN nC) cap.run _
    fun r : _ × VHA => ind (decide (W r.2))).symm))

end E2E.AD.Lift
