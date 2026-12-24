import Sylvanite.Spec.Math.Cost.Law
import Sylvanite.Proof.Math.Cost.Sem
import Sylvanite.Proof.Math.Cost.Tree
import Sylvanite.Proof.Math.Final.AverageRom
/-!
Programs over ideal tables. One that neither marks nor undoes is an average of runs under fixed
functions, so only those runs matter.
-/
open ENNReal
namespace Sylvanite.Cost
open Final _root_.Sylvanite.Comp Privacy
variable {X : Type} {RX : X → Type} {α β : Type} (G : ∀ x, RX x)

/-- The law of the output from the tables `t`. -/
noncomputable def Upper.out (U : Upper X RX α) (t : Tabs) : PMF α := (U.run (semG G) t).map Prod.fst

theorem Upper.ideal_eval (U : Upper X RX α) : U.ideal.eval G = U.out G {} := by
  rw [Upper.ideal, eval_map, eval_sim, Upper.out]
  congr 2; funext q t
  rcases q with q | x
  · exact eval_coin ..
  · simp [semG, PMF.pure_map]

theorem Upper.out_bind (U : Upper X RX α) (k : α → Upper X RX β) (t : Tabs) :
    Upper.out G (U >>= k) t = (U.run (semG G) t).bind fun o => (k o.1).out G o.2 := by
  simp [Upper.out, PMF.map_bind]

/-- The public and the private function. -/
abbrev Fun2 := (Bytes → Block) × (Bytes → Block)

/-- Fixed functions, which `put` updates. -/
noncomputable def semF : ∀ q : TOp ⊕ X, Fun2 → PMF (SumR TOp.Ans RX q × Fun2)
  | .inl .word, H => (PMF.uniformOfFintype Word).map (·, H)
  | .inl (.hash b), H => PMF.pure (H.1 b, H)
  | .inl (.priv b), H => PMF.pure (H.2 b, H)
  | .inl (.put b v), H => PMF.pure ((), Function.update H.1 b v, H.2)
  | .inl (.tick _), H => PMF.pure ((), H)
  | .inl .mark, H => PMF.pure ((), H)
  | .inl .undo, H => PMF.pure ((), H)
  | .inr x, H => PMF.pure (G x, H)

noncomputable def Upper.outF (U : Upper X RX α) (H : Fun2) : PMF α :=
  (U.run (semF G) H).map Prod.fst

def wMark : TOp ⊕ X → ℕ
  | .inl .mark => 1
  | .inl .undo => 1
  | _ => 0

/-- No `mark` and no `undo`. -/
abbrev Upper.Plain (U : Upper X RX α) : Prop := U.Cost wMark 0

abbrev R2 : Bytes ⊕ Bytes → Type := fun _ => Block

/-- The entries known so far are kept aside; the others are asked of one oracle. -/
noncomputable def flatStep : ∀ q : TOp ⊕ X, Table × Table →
    Comp (Bytes ⊕ Bytes) R2 (SumR TOp.Ans RX q × (Table × Table))
  | .inl .word, P => (·, P) <$> coin (PMF.uniformOfFintype Word)
  | .inl (.hash b), P => (·, P) <$> (P.1.get b).elim (ask (.inl b)) .pure
  | .inl (.priv b), P => (·, P) <$> (P.2.get b).elim (ask (.inr b)) .pure
  | .inl (.put b v), P => .pure ((), ⟨b, v⟩ :: P.1, P.2)
  | .inl (.tick _), P => .pure ((), P)
  | .inl .mark, P => .pure ((), P)
  | .inl .undo, P => .pure ((), P)
  | .inr x, P => .pure (G x, P)

noncomputable def Upper.flat (U : Upper X RX α) (t : Tabs) : Comp (Bytes ⊕ Bytes) R2 α :=
  Prod.fst <$> U.sim (flatStep G) (t.pub, t.priv)

theorem run_plain_eq {Q σ : Type} {R : Q → Type} {w : Q → ℕ} {h h' : ∀ q, σ → PMF (R q × σ)}
    (e : ∀ q s, w q = 0 → h q s = h' q s) {c : Comp Q R α} (hc : c.Cost w 0) (s : σ) :
    c.run h s = c.run h' s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    simp only [run_query, e q s (by omega)]
    congr 1; funext o; exact ih _ (by simpa using h2 _) _
  | sample p k ih => simp only [run_sample]; congr 1; funext b; exact ih b (hc.of_sample b) _

theorem ro_lift {P T : Table} {L : Log (Bytes ⊕ Bytes) R2} (ι : Bytes → Bytes ⊕ Bytes)
    (hι : Function.Injective ι) (h : ∀ b, T.get b = (P.get b).or (L.get (ι b))) (b : Bytes) :
    Lift (fun o o' => o.1 = o'.1 ∧ (∀ b, o.2.get b = (P.get b).or (o'.2.get (ι b))) ∧
        ∀ x, x ≠ ι b → o'.2.get x = L.get x) 0
      (ro (unif _) b T) (((P.get b).elim (ask (ι b)) .pure).run (ro (unif R2)) L) := by
  have hb := h b
  cases e : P.get b with
  | some r =>
    rw [e] at hb
    rw [ro_of_some _ (by simpa using hb)]
    exact .pure ⟨rfl, h, fun _ _ => rfl⟩
  | none =>
    rw [e, Option.none_or] at hb
    simp only [Option.elim, run_ask]
    cases e' : L.get (ι b) with
    | some r => rw [ro_of_some _ (hb.trans e'), ro_of_some _ e']; exact .pure ⟨rfl, h, fun _ _ => rfl⟩
    | none =>
      rw [ro_of_none _ (hb.trans e'), ro_of_none _ e']
      refine .of_map _ _ _ fun r _ => ⟨rfl, fun x => ?_, fun x hx => Log.get_cons_ne hx _ _⟩
      by_cases hx : x = b
      · subst hx; simp [e]
      · rw [Log.get_cons_ne hx, Log.get_cons_ne (hι.ne hx), h]

theorem Upper.out_eq_flat {U : Upper X RX α} (hU : U.Plain) (t : Tabs) :
    U.out G t = Sylvanite.out (unif R2) (U.flat G t) [] := by
  let g : ∀ q : TOp ⊕ X, Tabs → PMF (SumR TOp.Ans RX q × Tabs) := fun q t =>
    match q with
    | .inl .mark => PMF.pure ((), t)
    | .inl .undo => PMF.pure ((), t)
    | q => semG G q t
  rw [Upper.out, run_plain_eq (h' := g) (by rintro ((_|_|_|_|_|_|_)|_) s h <;> first | rfl | cases h)
    hU, Sylvanite.out, Upper.flat, run_map, run_sim, PMF.map_comp, PMF.map_comp]
  refine run_fst_eq (fun t (s : (Table × Table) × Log _ R2) =>
    (∀ b, t.pub.get b = (s.1.1.get b).or (s.2.get (.inl b))) ∧
    ∀ b, t.priv.get b = (s.1.2.get b).or (s.2.get (.inr b))) ?_ U (by simp)
  rintro ((_|_|b|b|⟨b, v⟩|_|_)|_) t ⟨P, L⟩ ⟨h1, h2⟩ <;>
    simp only [g, semG, sem, compose, flatStep, run_pure, PMF.pure_map, run_map, run_coin,
      PMF.map_comp]
  · exact .pure ⟨trivial, h1, h2⟩
  · exact .of_map _ _ _ fun _ _ => ⟨rfl, h1, h2⟩
  · exact .map_iff ((ro_lift .inl Sum.inl_injective h1 b).mono
      (fun _ _ h => ⟨h.1, h.2.1, fun x => by rw [h2]; exact congrArg _ (h.2.2 _ (by simp)).symm⟩) le_rfl)
  · exact .map_iff ((ro_lift .inr Sum.inr_injective h2 b).mono
      (fun _ _ h => ⟨h.1, fun x => by rw [h1]; exact congrArg _ (h.2.2 _ (by simp)).symm, h.2.1⟩) le_rfl)
  · refine .pure ⟨trivial, fun x => ?_, h2⟩
    by_cases hx : x = b
    · subst hx; simp
    · simp only [Log.get_cons_ne hx, h1]
  exacts [.pure ⟨trivial, h1, h2⟩, .pure ⟨trivial, h1, h2⟩, .pure ⟨rfl, h1, h2⟩]

/-- The functions that extend the tables. -/
def Tabs.over (t : Tabs) (F : Bytes ⊕ Bytes → Block) : Fun2 :=
  (t.pub.overlay fun b => F (.inl b), t.priv.overlay fun b => F (.inr b))

theorem Upper.eval_flat (U : Upper X RX α) (t : Tabs) (F) :
    (U.flat G t).eval F = U.outF G (t.over F) := by
  rw [Upper.flat, eval_map, eval_sim, Upper.outF]
  refine run_fst_eq (fun P H => H = (P.1.overlay fun b => F (.inl b), P.2.overlay fun b => F (.inr b)))
    ?_ U rfl
  rintro ((_|_|b|b|⟨b, v⟩|_|_)|_) P _ rfl <;>
    simp only [flatStep, semF, eval_pure, eval_map, eval_coin]
  · exact .pure ⟨trivial, rfl⟩
  · exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl⟩
  · cases e : P.1.get b <;> simp only [Option.elim, eval_ask, eval_pure, PMF.pure_map] <;>
      exact .pure ⟨by simp [Log.overlay, e], rfl⟩
  · cases e : P.2.get b <;> simp only [Option.elim, eval_ask, eval_pure, PMF.pure_map] <;>
      exact .pure ⟨by simp [Log.overlay, e], rfl⟩
  · refine .pure ⟨trivial, Prod.ext (funext fun x => ?_) rfl⟩
    by_cases hx : x = b
    · subst hx; simp [Log.overlay]
    · simp [Log.overlay, Log.get_cons_ne hx, Function.update_of_ne hx]
  exacts [.pure ⟨trivial, rfl⟩, .pure ⟨trivial, rfl⟩, .pure ⟨rfl, rfl⟩]

/-- For programs without `mark` and `undo`, a comparison under all fixed functions holds over ideal tables, from
any state. -/
theorem Upper.pr_le {U : Upper X RX α} {U' : Upper X RX β} (hU : U.Plain) (hU' : U'.Plain)
    {E E'} {ε : ℝ≥0∞} (t : Tabs)
    (h : ∀ F, Pr (U.outF G (t.over F)) E ≤ Pr (U'.outF G (t.over F)) E' + ε) :
    Pr (U.out G t) E ≤ Pr (U'.out G t) E' + ε := by
  rw [Upper.out_eq_flat G hU, Upper.out_eq_flat G hU']
  simpa using out_le_add (unif R2) (c'' := .pure ()) (E'' := fun _ => False) (L := [])
    (c := U.flat G t) (c' := U'.flat G t) (E := E) (E' := E') (ε := ε) fun F _ => by
      simpa [Upper.eval_flat] using h F

theorem Upper.close {U U' : Upper X RX α} (hU : U.Plain) (hU' : U'.Plain) {ε : ℝ≥0∞}
    (h : ∀ H, Close ε (U.outF G H) (U'.outF G H)) (t : Tabs) : Close ε (U.out G t) (U'.out G t) :=
  fun E => ⟨pr_le G hU hU' t fun _ => (h _ E).1, pr_le G hU' hU t fun _ => (h _ E).2⟩

theorem Upper.out_congr {U U' : Upper X RX α} (hU : U.Plain) (hU' : U'.Plain)
    (h : ∀ H, U.outF G H = U'.outF G H) (t : Tabs) : U.out G t = U'.out G t :=
  close_zero (close G hU hU' (fun H => Close.of_eq (h H)) t)

/-- After any common first part, which may mark and undo. -/
theorem Upper.out_bind_congr (U : Upper X RX α) {k k' : α → Upper X RX β}
    (hk : ∀ a, (k a).Plain) (hk' : ∀ a, (k' a).Plain)
    (h : ∀ a H, (k a).outF G H = (k' a).outF G H) (t : Tabs) :
    Upper.out G (U >>= k) t = Upper.out G (U >>= k') t := by
  simp only [Upper.out_bind, out_congr G (hk _) (hk' _) (h _)]

/-- Programs with the same value under every function have the same law from every table. -/
theorem out_congr_eval {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Countable (R q)]
    (D : ∀ q, PMF (R q)) {c c' : Comp Q R α} (h : ∀ H, c.eval H = c'.eval H) (L : Log Q R) :
    Sylvanite.out D c L = Sylvanite.out D c' L := by
  have k : ∀ {c c' : Comp Q R α}, (∀ H, c.eval H = c'.eval H) → ∀ E,
      Pr (Sylvanite.out D c L) E ≤ Pr (Sylvanite.out D c' L) E + 0 := fun h E => by
    simpa using out_le_add D (c'' := .pure ()) (E'' := fun _ => False) (ε := 0) (L := L) (E := E)
      (E' := E) fun F _ => by simp [h]
  exact close_zero fun E => ⟨k h E, k (fun H => (h H).symm) E⟩

theorem run_onPub (c : Comp Bytes (fun _ => Block) α) (t : Tabs) :
    (onPub c).run (semG G) t = (c.run (ro (unif _)) t.pub).map fun o => (o.1, { t with pub := o.2 }) := by
  induction c generalizing t with
  | pure a => simp [onPub, PMF.pure_map]
  | query q k ih =>
    simp only [onPub, subst_query, run_bind, run_ask, semG, sem, run_query, PMF.map_bind,
      PMF.bind_map, Function.comp_def] at ih ⊢
    simp only [ih]
  | sample p k ih => simp only [onPub, subst_sample, run_sample, PMF.map_bind] at ih ⊢; simp only [ih]

theorem runF_onPub (c : Comp Bytes (fun _ => Block) α) (H : Fun2) :
    (onPub c).run (semF G) H = (c.eval H.1).map (·, H) := by
  rw [onPub, run_subst, ← eval_eq_run]
  refine run_plain_eq_at c H
where
  run_plain_eq_at (c : Comp Bytes (fun _ => Block) α) (H : Fun2) :
      c.run (fun b t => (ask (Q := TOp ⊕ X) (R := SumR TOp.Ans RX) (.inl (.hash b))).run (semF G) t) H =
        c.run (fun q s => PMF.pure (H.1 q, s)) H := by
    induction c with
    | pure a => rfl
    | query q k ih => simp only [run_query, run_ask, semF, PMF.pure_bind] at ih ⊢; exact ih _
    | sample p k ih => simp only [run_sample, ih]

theorem plain_onPub (c : Comp Bytes (fun _ => Block) α) : (onPub c : Upper X RX α).Plain :=
  Cost.subst (fun _ => Cost.ask _) (Cost.zero c)

end Sylvanite.Cost
