import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Oracle.Sim
/-! An adversary may answer for itself the hash queries that no honest program asks. -/
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Model
variable {Q : Type} {R : Q → Type} (Sp : Q → Prop) [DecidablePred Sp] {G G' σ τ α β : Type}
  {RG : G → Type} {RG' : G' → Type}

/-- Weight one on the queries in `Sp`. -/
def wSet (q : Q) : ℕ := if Sp q then 1 else 0

/-- The program asks nothing in `Sp`. -/
def Off (c : Comp Q R α) : Prop := c.Cost (wSet Sp) 0
/-- The same for a whole game and for a program with game oracles. -/
def OffP {M : Model Q R} (c : M.Prog α) : Prop := c.Cost (Sum.elim (fun _ => 0) (wSet Sp)) 0
def OffA {M : Model Q R} (c : M.Adv G RG α) : Prop :=
  c.Cost (Sum.elim (Sum.elim (fun _ => 0) (wSet Sp)) fun _ => 0) 0

section closure
variable {Sp} {M : Model Q R}
theorem Off.pure' (a : α) : Off Sp (Pure.pure a : Comp Q R α) := Cost.pure ..
theorem Off.coin (p : PMF α) : Off Sp (coin p : Comp Q R α) := Cost.coin ..
theorem Off.bind {c : Comp Q R α} {f : α → Comp Q R β} (h : Off Sp c) (hf : ∀ a, Off Sp (f a)) :
    Off Sp (c >>= f) := Cost.bind h hf
theorem Off.map {c : Comp Q R α} (h : Off Sp c) (f : α → β) : Off Sp (f <$> c) := Cost.map h f
theorem Off.ask {q : Q} (h : ¬ Sp q) : Off Sp (ask q : Comp Q R _) :=
  (Cost.ask q).mono (by simp [wSet, h])
theorem Off.mapM {f : α → Comp Q R β} (h : ∀ a, Off Sp (f a)) (l : List α) : Off Sp (l.mapM f) := by
  induction l with
  | nil => exact .pure' _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure' _
theorem Off.hon {c : Comp Q R α} (h : Off Sp c) : OffP Sp (hon c : M.Prog α) :=
  Cost.subst (fun _ => Cost.ask ..) h

theorem OffP.pure (a : α) : OffP Sp (Pure.pure a : M.Prog α) := Cost.pure ..
theorem OffP.coin (p : PMF α) : OffP Sp (coin p : M.Prog α) := Cost.coin ..
theorem OffP.bind {c : M.Prog α} {f : α → M.Prog β} (h : OffP Sp c) (hf : ∀ a, OffP Sp (f a)) :
    OffP Sp (c >>= f) := Cost.bind h hf
theorem OffP.map {c : M.Prog α} (h : OffP Sp c) (f : α → β) : OffP Sp (f <$> c) := Cost.map h f
theorem OffP.alone {c : M.Prog α} (h : OffP Sp c) : OffA Sp (alone c : M.Adv G RG α) :=
  Cost.subst (fun _ => Cost.ask ..) h

theorem OffA.pure (a : α) : OffA Sp (Pure.pure a : M.Adv G RG α) := Cost.pure ..
theorem OffA.coin (p : PMF α) : OffA Sp (coin p : M.Adv G RG α) := Cost.coin ..
theorem OffA.call (q : G) : OffA Sp (call q : M.Adv G RG _) := Cost.ask ..
theorem OffA.bind {c : M.Adv G RG α} {f : α → M.Adv G RG β} (h : OffA Sp c)
    (hf : ∀ a, OffA Sp (f a)) : OffA Sp (c >>= f) := Cost.bind h hf
theorem OffA.map {c : M.Adv G RG α} (h : OffA Sp c) (f : α → β) : OffA Sp (f <$> c) := Cost.map h f
theorem OffA.every {l : List (M.Adv G RG Bool)} (h : ∀ c ∈ l, OffA Sp c) : OffA Sp (every l) :=
  (cost_every h).mono (by simp)
theorem OffA.drive {c : M.Adv G RG α} (h : OffA Sp c) {g : ∀ q, σ → M.Prog (RG q × σ)}
    (hg : ∀ q s, OffP Sp (g q s)) (s : σ) : OffP Sp (drive g c s) := by
  refine Cost.sim ?_ h s
  rintro (q | q) s
  · exact Cost.map (Cost.ask q) _
  · exact hg q s
theorem OffA.serve {c : M.Adv G RG α} (h : OffA Sp c) {g : ∀ q, σ → Comp Q R (RG q × σ)}
    (hg : ∀ q s, Off Sp (g q s)) (s : σ) : OffP Sp (serve g c s) :=
  serve_eq_drive g c s ▸ h.drive (fun q s => (hg q s).hon) s
end closure

theorem lift_run_bind {X X' : Type} {Y : X → Type} {Y' : X' → Type} {γ γ' : Type}
    {h : ∀ q, σ → PMF (Y q × σ)} {h' : ∀ q, τ → PMF (Y' q × τ)} {c : Comp X Y α} {c' : Comp X' Y' β}
    {f : α → Comp X Y γ} {f' : β → Comp X' Y' γ'} {s t Φ Ψ}
    (h₁ : Lift Φ 0 (c.run h s) (c'.run h' t))
    (h₂ : ∀ o o', Φ o o' → Lift Ψ 0 ((f o.1).run h o.2) ((f' o'.1).run h' o'.2)) :
    Lift Ψ 0 ((c >>= f).run h s) ((c' >>= f').run h' t) := by
  rw [run_bind, run_bind]; simpa using h₁.bind fun o _ o' _ e => h₂ o o' e

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The handler that keeps a table for the queries in `Sp`. -/
noncomputable def ownH : ∀ q : ((rom Q R).E ⊕ Q) ⊕ G, Log Q R →
    (rom Q R).Adv G RG (SumR (SumR (rom Q R).RE R) RG q × Log Q R)
  | .inl (.inr b), L => if Sp b then coin (ro (unif _) b L) else (·, L) <$> alone (hon (ask b))
  | q, L => (·, L) <$> ask q

noncomputable def own (A : (rom Q R).Adv G RG α) : (rom Q R).Adv G RG α :=
  Prod.fst <$> A.sim (ownH Sp) []

/-- The table `L` is `L₀` on `Sp` and `L'` elsewhere. -/
def Glued (L₀ L' L : Log Q R) : Prop := ∀ q, L.get q = if Sp q then L₀.get q else L'.get q

variable {Sp}

theorem Glued.ro_off {L₀ L' L : Log Q R} (h : Glued Sp L₀ L' L) {q} (hq : ¬ Sp q) :
    Lift (fun o o' => o.1 = o'.1 ∧ Glued Sp L₀ o.2 o'.2) 0 (ro (unif R) q L') (ro (unif R) q L) := by
  have e := h q; rw [if_neg hq] at e
  cases e' : L'.get q with
  | some r => rw [ro_of_some _ e', ro_of_some _ (e.trans e')]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ e', ro_of_none _ (e.trans e')]
    refine .of_map _ _ _ fun r _ => ⟨rfl, fun q' => ?_⟩
    by_cases c : q' = q
    · subst c; simp [hq]
    · rw [Log.get_cons_ne c, Log.get_cons_ne c, h]

theorem Glued.ro_in {L₀ L' L : Log Q R} (h : Glued Sp L₀ L' L) {q} (hq : Sp q) :
    Lift (fun o o' => o.1 = o'.1 ∧ Glued Sp o.2 L' o'.2) 0 (ro (unif R) q L₀) (ro (unif R) q L) := by
  have e := h q; rw [if_pos hq] at e
  cases e' : L₀.get q with
  | some r => rw [ro_of_some _ e', ro_of_some _ (e.trans e')]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ e', ro_of_none _ (e.trans e')]
    refine .of_map _ _ _ fun r _ => ⟨rfl, fun q' => ?_⟩
    by_cases c : q' = q
    · subst c; simp [hq]
    · rw [Log.get_cons_ne c, Log.get_cons_ne c, h]

theorem OffP.lift {c : (rom Q R).Prog α} (hc : OffP Sp c) {L₀ L' L : Log Q R}
    (h : Glued Sp L₀ L' L) : Lift (fun o o' => o.1 = o'.1 ∧ Glued Sp L₀ o.2 o'.2) 0
      (c.run (rom Q R).step L') (c.run (rom Q R).step L) := by
  have := run_lift (ε := 1) (h := (rom Q R).step) (h' := (rom Q R).step) (Glued Sp L₀) (by
    rintro (e | q) s t hs
    · exact e.elim
    · by_cases hq : Sp q
      · simp only [Sum.elim_inr, wSet, if_pos hq, Nat.cast_one, mul_one]; exact Lift.one _ _ _
      · simp only [Sum.elim_inr, wSet, if_neg hq, Nat.cast_zero, zero_mul]; exact hs.ro_off hq) hc h
  simpa using this

/-- The handler passes the queries in `Sp` to the oracle and asks nothing else in `Sp`. -/
structure Passes (Sp : Q → Prop) [DecidablePred Sp] (h : ∀ q : ((rom Q R).E ⊕ Q) ⊕ G, σ →
    (rom Q R).Prog (SumR (SumR (rom Q R).RE R) RG q × σ)) : Prop where
  pass : ∀ b s, Sp b → h (.inl (.inr b)) s = (·, s) <$> hon (ask b)
  hash : ∀ b s, ¬ Sp b → OffP Sp (h (.inl (.inr b)) s)
  call : ∀ q s, OffP Sp (h (.inr q) s)

theorem Passes.lift {h : ∀ q : ((rom Q R).E ⊕ Q) ⊕ G, σ →
      (rom Q R).Prog (SumR (SumR (rom Q R).RE R) RG q × σ)} (hh : Passes Sp h)
    (A : (rom Q R).Adv G RG α) (s : σ) {L₀ L' L : Log Q R} (hL : Glued Sp L₀ L' L) :
    Lift (fun o o' => o.1.1.1 = o'.1.1 ∧ o.1.2 = o'.1.2 ∧ Glued Sp o.1.1.2 o.2 o'.2) 0
      (((A.sim (ownH Sp) L₀).sim h s).run (rom Q R).step L') ((A.sim h s).run (rom Q R).step L) := by
  induction A generalizing s L₀ L' L with
  | pure a => exact .pure ⟨rfl, rfl, hL⟩
  | sample p k ih => exact Lift.bind_same p fun b _ => ih b s hL
  | query q k ih =>
    have off : ∀ q, OffP Sp (h q s) → ownH Sp q L₀ = (·, L₀) <$> ask (R := SumR _ RG) q →
        ∀ k : _ → (rom Q R).Adv G RG α, (∀ r s L₀ L' L, Glued Sp L₀ L' L →
          Lift (fun o o' => o.1.1.1 = o'.1.1 ∧ o.1.2 = o'.1.2 ∧ Glued Sp o.1.1.2 o.2 o'.2) 0
            ((((k r).sim (ownH Sp) L₀).sim h s).run (rom Q R).step L')
            (((k r).sim h s).run (rom Q R).step L)) →
        Lift (fun o o' => o.1.1.1 = o'.1.1 ∧ o.1.2 = o'.1.2 ∧ Glued Sp o.1.1.2 o.2 o'.2) 0
          ((((Comp.query q k).sim (ownH Sp) L₀).sim h s).run (rom Q R).step L')
          (((Comp.query q k).sim h s).run (rom Q R).step L) := fun q ho e k ih => by
      rw [sim_query (h := ownH Sp), e, sim_query]
      refine lift_run_bind (c := h q s) (ho.lift hL) ?_
      rintro o o' ⟨e1, e2⟩
      rw [← e1]; exact ih _ _ _ _ _ e2
    rcases q with (e | b) | q
    · exact e.elim
    · by_cases hb : Sp b
      · rw [sim_query (h := ownH Sp), sim_query (h := h), hh.pass b s hb,
          show ownH Sp (.inl (.inr b)) L₀ = coin (ro (unif _) b L₀) from if_pos hb]
        refine ((hL.ro_in hb).bind (δ := 0) ?_).mono (fun _ _ e => e) (by simp)
        rintro o - o' - ⟨e1, e2⟩
        rw [← e1]; exact ih _ _ e2
      · exact off _ (hh.hash b s hb) (by simp only [ownH, if_neg hb]; rfl) k fun r s _ _ _ => ih r s
    · exact off _ (hh.call q s) rfl k fun r s _ _ _ => ih r s

/-- **Local answers change nothing.** -/
theorem Passes.run_own {h : ∀ q : ((rom Q R).E ⊕ Q) ⊕ G, σ →
      (rom Q R).Prog (SumR (SumR (rom Q R).RE R) RG q × σ)} (hh : Passes Sp h)
    (A : (rom Q R).Adv G RG α) (s : σ) {f : α × σ → (rom Q R).Prog β} (hf : ∀ a, OffP Sp (f a)) :
    (rom Q R).run ((own Sp A).sim h s >>= f) = (rom Q R).run (A.sim h s >>= f) := by
  refine close_zero (Lift.close (Φ := Eq) (u := id) (v := id) ?_ fun _ _ e => e) |> fun e => by
    simpa [PMF.map_id] using e
  refine Lift.bind_same _ fun L hL => Lift.map_iff ?_
  obtain rfl : L = [] := (PMF.mem_support_pure_iff _ _).1 hL
  rw [own, sim_map, bind_map_left]
  refine lift_run_bind (hh.lift A s (L₀ := []) (L' := []) (L := []) fun _ => by simp) ?_
  rintro o o' ⟨e1, e2, e3⟩
  rw [show o'.1 = (o.1.1.1, o.1.2) from Prod.ext e1.symm e2.symm]
  exact ((hf _).lift e3).mono (fun _ _ e => e.1) le_rfl

theorem passes_drive {g : ∀ q, σ → (rom Q R).Prog (RG q × σ)} (hg : ∀ q s, OffP Sp (g q s)) :
    Passes Sp (driveH g) where
  pass _ _ _ := rfl
  hash _ _ hb := (Off.ask hb).hon.map _
  call := hg

theorem run_drive_own {g : ∀ q, σ → (rom Q R).Prog (RG q × σ)} (hg : ∀ q s, OffP Sp (g q s))
    (A : (rom Q R).Adv G RG α) (s : σ) {f : α × σ → (rom Q R).Prog β} (hf : ∀ a, OffP Sp (f a)) :
    (rom Q R).run (drive g (own Sp A) s >>= f) = (rom Q R).run (drive g A s >>= f) :=
  (passes_drive hg).run_own A s hf

theorem Model.Hashes.own {A : (rom Q R).Adv G RG α} {n} (h : Hashes A n) : Hashes (own Sp A) n := by
  refine Cost.map (Cost.sim ?_ h _) _
  rintro ((e | b) | q) L
  · exact e.elim
  · unfold ownH; dsimp only; split
    · exact Cost.coin ..
    · exact Cost.map (Cost.ask _) _
  · exact Cost.map (Cost.ask _) _

theorem Model.Calls.own {A : (rom Q R).Adv G RG α} {w n} (h : Calls A w n) :
    Calls (own Sp A) w n := by
  refine Cost.map (Cost.sim ?_ h _) _
  rintro ((e | b) | q) L
  · exact e.elim
  · unfold ownH; dsimp only; split
    · exact Cost.coin ..
    · exact Cost.map (Cost.ask _) _
  · exact Cost.map (Cost.ask _) _

end Sylvanite.Final
