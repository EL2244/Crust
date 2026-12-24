import Frm.ConBadOne
namespace Frm.Con.Bad
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt In N Im Rep Msg S Pb HX HY A : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY) (P : Pol Pt) (uY : List HY)

/-- The secret z under the public key p. -/
def fixed (p : Pb) (sh : A → S → Pt → S) (z : S) : Split Pt A S Pb S := ⟨.pure z, fun _ _ => p, sh⟩
def Quiet (u v : CSt Pt In N Rep A S × LoS Pt In Rep HX HY) : Prop :=
  u.2 = v.2 ∧ u.1.key.isSome = v.1.key.isSome ∧ u.1.given = v.1.given ∧ u.1.appr = [] ∧ v.1.appr = [] ∧ u.1.st = v.1.st ∧
    ∀ i a, (u.1.st i).run a = none
theorem a_net {X : Type} (Y : Split Pt A X Pb S) (c lo q G) : (mA L P Y uY (c, lo) (.inl q)).E G =
    ((mNet L P Y c q).run (loH P uY) lo).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map (fun r : _ × (CSt Pt In N Rep A X × LoS Pt In Rep HX HY) => ((Sum.inl r.1 : MC Pt In Im Msg Pb Rep HY), r.2))
    (wrap (machine L P Y).net (loH P uY) (c, lo) q) G).trans (E_wrap (machine L P Y).net (loH P uY) c lo q _)
theorem a_low {X : Type} (Y : Split Pt A X Pb S) (c lo q G) : (mA L P Y uY (c, lo) (.inr q)).E G =
    (loA P uY lo q).E fun r => G (.inr r.1, (c, r.2)) :=
  E_map (fun r : _ × LoS Pt In Rep HX HY => ((Sum.inr r.1 : MC Pt In Im Msg Pb Rep HY), (c, r.2))) (loA P uY lo q) G
theorem quiet_step (p : Pb) (sh : A → S → Pt → S) (z z' : S) (u v q) (h : Quiet u v) (f f')
    (hf : ∀ a t t', Quiet t t' → f (a, t) ≤ f' (a, t')) :
    (mA L P (fixed p sh z) uY u q).E f ≤ (mA L P (fixed p sh z') uY v q).E f' := by
  obtain ⟨⟨k, g, ap, st⟩, lo⟩ := u
  obtain ⟨⟨k', g', ap', st'⟩, lo'⟩ := v
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h3 h4 h5 h6
  have keep := fun a lo => hf a (⟨k, g, [], st⟩, lo) (⟨k', g, [], st⟩, lo) ⟨rfl, h2, rfl, rfl, rfl, rfl, h7⟩
  rcases q with q | q
  · rw [a_net, a_net]
    cases k <;> cases k' <;> try cases h2
    · cases q with
      | name a =>
        exact le2 ((E_coin _ _ _ _ _).trans ((E_pure _ _).trans (E_ret _ _ _ _))) ((E_coin _ _ _ _ _).trans ((E_pure _ _).trans (E_ret _ _ _ _)))
          (hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, h7⟩)
      | _ => exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (keep _ _)
    · next k k' =>
      cases q with
      | give i => exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, h7⟩)
      | act i x =>
        by_cases c : P.cor i = false ∧ i ∈ g
        · rw [n_act _ _ _ _ i x k c.1 c.2 rfl, n_act _ _ _ _ i x k' c.1 c.2 rfl, E_run_map, E_run_map]
          have same : (⟨some k, g, [], put st i (st i)⟩ : CSt Pt In N Rep A S) = ⟨some k, g, [], st⟩ ∧
              (⟨some k', g, [], put st i (st i)⟩ : CSt Pt In N Rep A S) = ⟨some k', g, [], st⟩ := by simp only [put_id, and_self]
          cases x with
          | draw a =>
            simp only [act]; split
            · simp only [E_coin, E_ret]
              refine E_mono _ fun n => hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j e => ?_⟩
              by_cases d : j = i
              · subst d; simp only [put_self]; exact h7 _ _
              · simp only [put_ne _ _ d]; exact h7 _ _
            · simp only [E_ret, same]; exact keep _ _
          | begin a W m r =>
            simp only [act, h7, Approved, List.not_mem_nil, or_self, and_false, if_false]
            split <;> (simp only [E_ret, same]; exact keep _ _)
          | reply a r =>
            simp only [act, h7]
            split
            · next e => cases e
            · simp only [E_ret, same]; exact keep _ _
        · have n : P.cor i = true ∨ i ∉ g ∨ False := by cases e : P.cor i <;> simp_all
          rw [n_no _ _ _ _ i x (n.imp id (Or.imp id False.elim)), n_no _ _ _ _ i x (n.imp id (Or.imp id False.elim))]
          exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (keep _ _)
      | _ => exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (keep _ _)
  · rw [a_low, a_low]; exact E_mono _ fun r => keep _ _

/-- Start the dealing and read the share of j. -/
def peek (j : Pt) : Prog (SH Pt In HX ⊕ ((Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX)))
    (SB Pb HY ⊕ (LA Im Msg ⊕ (Option (Pb ⊕ S) ⊕ TC Pt In Rep HY))) (Option S) :=
  .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl (.show j)))) fun a =>
    .ret (match a with | .inr (.inr (.inl (some (.inr s)))) => some s | _ => none)

def peekS {τ A' C' : Type} (st : τ → (Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX) →
    Prog A' C' ((LA Im Msg ⊕ (Option (Pb ⊕ S) ⊕ TC Pt In Rep HY)) × τ)) (t : τ) (j : Pt) : Prog A' C' (Option S) :=
  (st t (.inr (.inl .start))).bind fun r => (st r.2 (.inr (.inl (.show j)))).map fun a =>
    match a.1 with | .inr (.inl (some (.inr s))) => some s | _ => none
theorem peek_sim {A' C' : Type} (I : Res (SH Pt In HX) (SB Pb HY) A' C')
    (σ : Simu ((Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX)) (LA Im Msg ⊕ (Option (Pb ⊕ S) ⊕ TC Pt In Rep HY)) A' C') (j g) :
    ((peek j).out (σ.on I).sys).E g = I.init.E fun s => ((peekS σ.step σ.t0 j).run I.adv s).E fun r => g r.1 := by
  refine (E_out _ _ _).trans ((E_map _ _ _).trans (E_congr _ fun s => ?_))
  simp only [peek, peekS, E_ask, E_map, E_wrap, E_run_bind, E_run_map, E_ret]
  refine E_congr _ fun r => E_congr _ fun r => ?_
  rcases r with ⟨⟨_ | (_ | _ | _) | _, _⟩, _⟩ <;> rfl
theorem peek_real {j : Pt} (cj : P.cor j = true) (k : Pb × (Pt → S)) (g) :
    ((peek j).out (real L P (.pure k) uY).sys).E g = g (some (k.2 j)) := by
  refine (E_out _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans
    ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ?_))))))))
  refine (E_ask _ _ _ _ _).trans ((sys_inr (real L P (.pure k) uY) _ _ _).trans ?_)
  refine (r_deal L P _ uY _ (none, []) _ .start _).trans ?_
  refine (E_map (fun k => ((none : Option (Pb ⊕ S)), ((some k, []) : DS Pt Pb S))) (.pure k) _).trans ((E_pure _ _).trans ?_)
  refine (E_ask _ _ _ _ _).trans ((sys_inr (real L P (.pure k) uY) _ _ _).trans ?_)
  refine (r_deal L P _ uY _ (some k, []) _ (.show j) _).trans ?_
  refine (E_pure _ _).trans ((E_ret _ _ _ _).trans ?_)
  simp only [cj, if_true]
theorem exec_init {X : Type} (Y : Split Pt A X Pb S) (G : CSt Pt In N Rep A X × LoS Pt In Rep HX HY → Rat) :
    (execC L P Y uY).init.E G = G ({}, ([], [])) :=
  (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _))))

/-- **The split is needed.** If a corrupt party gets the secret as its share, each simulator that serves two secrets under one
public key errs by at least 1/2, whatever the program and the shares in the machine. -/
theorem split_needed {j : Pt} (cj : P.cor j = true) (p : Pb) (sh : A → S → Pt → S) {z z' : S} (ne : z ≠ z') {δ : Rat} (σ)
    (h : ∀ x, x = z ∨ x = z' → Realizes δ (real L P (.pure (p, fun _ => x)) uY) σ (execC L P (fixed p sh x) uY)) : 1 / 2 ≤ δ := by
  let U := peekS σ.step σ.t0 j
  have k : ∀ x, x = z ∨ x = z' → 1 ≤ ((U.run (mA L P (fixed p sh x) uY) ({}, ([], []))).E fun r => ind (decide (r.1 = some x))) + δ :=
    fun x hx => le2 ((peek_real L P uY cj _ _).trans (ind_of rfl)).symm
      (congrArg (· + δ) ((peek_sim (execC L P (fixed p sh x) uY) σ j fun o => ind (decide (o = some x))).trans
        (exec_init L P uY (fixed p sh x) _)).symm)
      (h x hx _ (peek j) (fun o => ind (decide (o = some x))) (test_ind _))
  have a := run_sim Quiet (fun u v q r f f' hf _ => quiet_step L P uY p sh z' z u v q r f f' hf) U ({}, ([], [])) ({}, ([], []))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ (fun r => ind (decide (r.1 = some z'))) (fun r => ind (decide (r.1 = some z')))
    (fun _ _ _ _ => Rat.le_refl) fun _ => ind_nonneg _
  have b : ((U.run (mA L P (fixed p sh z) uY) ({}, ([], []))).E fun r => ind (decide (r.1 = some z))) +
      ((U.run (mA L P (fixed p sh z) uY) ({}, ([], []))).E fun r => ind (decide (r.1 = some z'))) ≤ 1 := by
    rw [← E_add]
    refine E_le_const _ (by decide) fun r _ => ?_
    by_cases c : r.1 = some z <;> by_cases d : r.1 = some z' <;> simp [ind, c, d, ne] <;> grind
  have k1 := k z (.inl rfl); have k2 := k z' (.inr rfl)
  grind

end Frm.Con.Bad
