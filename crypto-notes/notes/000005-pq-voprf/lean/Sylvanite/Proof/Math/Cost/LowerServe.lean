import Sylvanite.Proof.Math.Cost.LowerKid
/-! The game on a published key, from strings to typed queries. -/
open PMF Function
namespace Sylvanite.Cost
open Suite Seeding Bridge _root_.Sylvanite.Comp Privacy
variable {S : Suite} {Z : Seeding S} {α : Type} (W : S.Codec) (β : Bridge Bytes Block Z.Q Z.R)
  (Y : Parts S) (G : S.SymQ → S.P.F)

abbrev CB (Z : Seeding S) := Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R)

noncomputable def oracleB (k : S.Pub) : ∀ q : Bytes ⊕ (S.OQ ⊕ Z.XQ), StT S →
    CB Z (SumR (RB Bytes Block) (SumR S.OR Z.XR) q × StT S)
  | .inl b, s => (fun a => (a, s.1, s.2.1, view β Y b a ++ s.2.2)) <$>
      ask (Q := Bytes ⊕ Z.Q) (R := SumR (RB Bytes Block) Z.R) (.inl b)
  | .inr q, s => liftR ((oracleC Y.X G k q s).subst Z.lowerK)

noncomputable def gameS (A : ByteOmuAdv Z Bytes Block) (M : S.P.MatA) (pk : PubKey S.H)
    (π : S.pk.Proof) : CB Z Bool :=
  liftR (Z.lift (hash (.kid pk π))) >>= fun kid =>
    (A pk π).sim (oracleB β Y G ⟨pk, π, kid, M⟩) (StT.init S) >>= fun o =>
      liftR (Z.lift (finalG G ⟨pk, π, kid, M⟩ o))

variable {β Y}

theorem view_eq (hF : Fits β Y) (q : S.Q) (i) (w : β.W (.inl q)) :
    view β Y (β.enc ⟨.inl q, i⟩) (w i) = Y.X.note q (β.split _ w).1 := by
  simp only [view, dec_enc]
  rcases q with q | q | q
  · rfl
  · simp only [OwnExt.note]
    split_ifs with h
    · have := hF.single q h
      rw [show (fun _ => w i) = w from funext fun j => congrArg w (Subsingleton.elim _ _)]
    · rfl
  · rfl

theorem oracleB_raise (hF : Fits β Y) (k) (c : Comp (Bytes ⊕ (S.OQ ⊕ Z.XQ))
    (SumR (RB Bytes Block) (SumR S.OR Z.XR)) α) (s : StT S) (t : β.Tab) :
    (c.sim (oracleB β Y G k) s).sim β.raise t = (fun o => ((o.1.1, o.2), o.1.2)) <$>
      ((c.sim (raiseStr β toOmu) t).sim (oracleC Y.X G k) s).subst Z.lowerK := by
  induction c generalizing s t with
  | pure a => rfl
  | query q κ ih =>
    simp only [sim_query, sim_bind, subst_bind, ih, _root_.map_bind]
    rcases q with b | q
    · simp only [oracleB, raiseStr, sim_map, sim_ask, bind_map_left, Bridge.raise]
      cases h : β.dec b with
      | none => simp only [view, h]; rfl
      | some x =>
        obtain ⟨q, i⟩ := x
        obtain rfl := β.dec_eq_some h
        rcases q with q | q
        · simp only [query_bind, sample_bind, pure_bind', view_eq hF, Equiv.apply_symm_apply]
          rfl
        · simp only [view, h]; rfl
    · simp only [oracleB, raiseStr, raise_liftR, sim_map, sim_ask, bind_map_left, subst_map]
  | sample p κ ih => exact congrArg _ (funext fun b => ih b s t)

theorem gameS_raise (hF : Fits β Y) (A : ByteOmuAdv Z Bytes Block) (M pk π) (t : β.Tab) :
    Prod.fst <$> (gameS β Y G A M pk π).sim β.raise t =
      (gameK Y.X G (fun pk π => Prod.fst <$> (A pk π).sim (raiseStr β toOmu) t) M pk π).subst
        Z.lowerK := by
  simp only [gameS, gameK, sim_bind, raise_liftR, oracleB_raise G hF, subst_bind, subst_liftL,
    bind_map_left, _root_.map_bind, Functor.map_map, sim_map, subst_map, id_map']

/-! ### Under a fixed function -/

variable (β)
/-- A typed program under the function `O`. -/
noncomputable abbrev evS (O : Bytes → Block) (c : S.M α) : PMF α := (strs β c).eval O

theorem runF_lower (c : S.OwnM α) (H : Fun2) :
    (lower β c).run (semF G) H = (evS β H.1 (c.at G)).map (·, H) := by
  induction c with
  | pure a => simp [lower, OwnM.at, evS, strs, Seeding.lift, PMF.pure_map]
  | query q k ih =>
    simp only [lower, OwnM.at, evS, strs, Seeding.lift] at ih ⊢
    rcases q with q | q
    · simp only [subst_query, run_bind, runF_onPub, PMF.bind_map, Function.comp_def, ih, subst_bind,
        subst_ask, eval_bind, PMF.map_bind]
    · simp only [subst_query, run_bind, run_ask, semF, PMF.pure_bind, ih, pure_bind']
  | sample p k ih =>
    simp only [lower, OwnM.at, evS, strs, Seeding.lift] at ih ⊢
    simp only [subst_sample, run_sample, eval_sample, PMF.map_bind, ih]

theorem eval_liftR (c : S.M α) (O) :
    ((liftR (Z.lift c) : CB Z α).subst β.lower).eval O = evS β O c := by rw [liftR_lower]; rfl

variable {W}

theorem allC_check (kid) (t : S.H.Tag) (hW : W.Ok) (l : List (S.H.Input × S.H.Out)) (H : Fun2) :
    (allC ((l.map fun io => (W.input io.1, io.2)).map fun io =>
      check W β kid (W.tag t) io.1 io.2)).run (semF G) H =
    (evS β H.1 (allC (l.map fun io => (S.checkM kid t io.1 io.2).at G))).map (·, H) := by
  induction l with
  | nil => simp [allC, evS, strs, Seeding.lift, PMF.pure_map]
  | cons io l ih =>
    simp only [strs, Seeding.lift, evS] at ih
    simp only [List.map_cons, allC, run_bind, check, partialInv_left hW.tag _,
      partialInv_left hW.input _, runF_lower, PMF.bind_map, Function.comp_def, strs, Seeding.lift,
      subst_bind, eval_bind, PMF.map_bind, evS]
    congr 1; funext b
    simp only [check, partialInv_left hW.tag _] at ih
    rw [ih]
    simp [PMF.bind_map, PMF.pure_map, Function.comp_def]

open Classical in
theorem runF_final (hW : W.Ok) (t₀) (k : S.Pub) (fg : WForgery S) (s : St S) (H : Fun2) :
    ((if WOneMore W s.1 fg then allC (fg.2.map fun io => check W β k.kid fg.1 io.1 io.2)
      else Pure.pure false : U S Bool).run (semF G) H).map Prod.fst =
    evS β H.1 (finalG G k (parseFg W t₀ fg, s.1 ∘ W.tag, s.2)) := by
  by_cases h : ∃ g : S.Forgery, fg = (W.tag g.1, g.2.map fun io => (W.input io.1, io.2))
  · rw [parseFg, dif_pos h]
    obtain ⟨g, e⟩ : ∃ g, g = h.choose := ⟨_, rfl⟩
    have hg := e ▸ h.choose_spec
    rw [← e, hg]
    have hm : (g.2.map fun io => (W.input io.1, io.2)).map Prod.fst =
        (g.2.map Prod.fst).map W.input := by simp [comp_def]
    have iff : WOneMore W s.1 (W.tag g.1, g.2.map fun io => (W.input io.1, io.2)) ↔
        S.OneMore (s.1 ∘ W.tag) g :=
      ⟨fun h1 => ⟨by simpa using h1.1, List.Nodup.of_map W.input (hm ▸ h1.2.1)⟩,
      fun h1 => ⟨by simpa using h1.1, hm ▸ h1.2.map hW.input, ⟨_, rfl⟩, fun io hio => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hio
        exact ⟨_, rfl⟩⟩⟩
    simp only [finalG, iff]
    split_ifs
    · rw [allC_check β G _ _ hW, PMF.map_comp]; exact PMF.map_id _
    · exact PMF.pure_map _ _
  · rw [parseFg, dif_neg h, if_neg, finalG, if_neg (fun h3 => absurd h3.1 (by simp))]
    · exact PMF.pure_map _ _
    rintro ⟨-, -, ⟨t, ht⟩, h4⟩
    refine h ⟨(t, fg.2.pmap (fun io (p : io.1 ∈ Set.range W.input) => (p.choose, io.2)) h4),
      Prod.ext ht.symm ?_⟩
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_pmap]
    exact Prod.ext (Exists.choose_spec (h4 _ (List.getElem_mem h1))).symm rfl

variable (W) in
abbrev St.typed (s : St S) : StT S := (s.1 ∘ W.tag, s.2)

theorem runF_step (hW : W.Ok) (k) (q : (timed.E ⊕ Bytes) ⊕ WOQ S) (s : St S) (H : Fun2) :
    (((handler W β Y k q s).run (semF G) H).map fun o => ((o.1.1, o.1.2.typed W), o.2)) =
    (((((erase (G := WOQ S) (RG := WOR) (ask q)).subst (Z.parseO W)).sim (oracleB β Y G k)
      (s.typed W)).subst β.lower).eval H.1).map (·, H) := by
  rw [erase, subst_ask]
  rcases q with (n | b) | ⟨i, b⟩ | ⟨i, b, o⟩ <;> simp only [handler, check, op]
  · erw [run_map, run_ask, semF, PMF.pure_map, PMF.pure_map, eval_pure, PMF.pure_map]
  · erw [run_map, run_ask, subst_ask]
    simp only [semF, PMF.pure_map, parseO, sim_ask, oracleB, subst_map, subst_ask, eval_map,
      Bridge.lower, eval_ask]
  · erw [subst_ask]; simp only [parseO]
    rcases ht : partialInv W.tag i with _ | t
    · simp [PMF.pure_map]
    rcases partialInv W.req b with _ | r
    · simp [PMF.pure_map]
    · obtain rfl := partialInv_some ht
      simp only [askO, sim_map, sim_ask, oracleB, oracleC, subst_liftL, subst_map, eval_map,
        eval_liftR, run_map, runF_lower, PMF.map_comp, Function.comp_def, oracleG,
        OwnExt.oracle, OwnM.at, evS, strs, Seeding.lift, liftR_lower]
      congr 1; funext r
      obtain ⟨_ | r, c⟩ := r
      · rfl
      · exact congrArg (fun n => ((_, n, _), H)) (update_comp_eq_of_injective s.1 hW.tag _ _)
  · erw [subst_ask]; simp only [parseO]
    rcases partialInv W.tag i with _ | t
    · simp [PMF.pure_map]
    rcases partialInv W.input b with _ | x
    · simp [PMF.pure_map]
    · simp only [askO, sim_ask, oracleB, oracleC, subst_liftL, subst_map, eval_map,
        eval_liftR, run_map, runF_lower, PMF.map_comp, Function.comp_def, oracleG,
        OwnExt.oracle, OwnM.at, evS, strs, Seeding.lift, liftR_lower]

theorem runF_adv (hW : W.Ok) (k) (c : timed.Adv (WOQ S) WOR α) (s : St S) (H : Fun2) :
    (((c.sim (handler W β Y k) s).run (semF G) H).map fun o => ((o.1.1, o.1.2.typed W), o.2)) =
    (((((erase c).subst (Z.parseO W)).sim (oracleB β Y G k)
      (s.typed W)).subst β.lower).eval H.1).map (·, H) := by
  induction c generalizing s H with
  | pure a => erw [run_pure, eval_pure, PMF.pure_map, PMF.pure_map]
  | query q κ ih =>
    have e : erase (.query q κ) = erase (ask q) >>= fun r => erase (κ r) := by
      rw [erase, erase, subst_ask]; rfl
    have := congrArg (PMF.bind · fun o => (((((erase (κ o.1.1)).subst (Z.parseO W)).sim
      (oracleB β Y G k) o.1.2).subst β.lower).eval o.2.1).map (·, o.2)) 
      (runF_step (Y := Y) β G hW k q s H)
    simp only [PMF.bind_map, Function.comp_def] at this
    simp only [e, sim_query, run_bind, PMF.map_bind, ih, this, subst_bind, sim_bind, eval_bind]
  | sample p κ ih =>
    simp only [erase] at ih
    simp only [erase, sim_sample, subst_sample, run_sample, eval_sample, PMF.map_bind, ih]

theorem runF_serve (hW : W.Ok) (t₀) (A : Adv S) (M pk π) (H : Fun2) :
    Upper.outF G (lower β (OwnM.hon (hash (.kid pk π))) >>= fun kid =>
      serve W β Y A ⟨pk, π, kid, M⟩) H =
    ((gameS β Y G (Z.parseOmu W t₀ (eraseW A)) M pk π).subst β.lower).eval H.1 := by
  simp only [Upper.outF, gameS, run_bind, runF_lower, msAt_hon, PMF.bind_map, PMF.map_bind,
    subst_bind, eval_bind, eval_liftR, Function.comp_def, serve]
  congr 1; funext kid
  have := congrArg (PMF.bind · fun o => evS β o.2.1 (finalG G ⟨pk, π, kid, M⟩
      (parseFg W t₀ o.1.1, o.1.2)))
    (runF_adv (Y := Y) β G hW ⟨pk, π, kid, M⟩ (A (W.pk (pk, π))) (fun _ => 0, fun _ _ => none, []) H)
  simp only [PMF.bind_map, Function.comp_def] at this
  simp only [parseOmu, eraseW, sim_map, subst_map, eval_map, PMF.bind_map, Function.comp_def]
  refine Eq.trans ?_ this
  congr 1; funext o
  exact runF_final β G hW t₀ ⟨pk, π, kid, M⟩ o.1.1 o.1.2 o.2

end Sylvanite.Cost
