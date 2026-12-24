import Frm.ConAct
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY) (uY : List HY)
variable (P : Pol Pt) (Y : Split Pt A X Pb S) (Z : Pt → Bool) {vis : A → Pt → S}

abbrev MS (Pt In N Rep A X HX HY : Type) := CSt Pt In N Rep A X × LoS Pt In Rep HX HY
inductive RelD : MS Pt In N Rep A X HX HY → DSt Pt In N Rep A × MS Pt In N Rep A X HX HY → Prop
  | mk (k : Option (A × X)) (g ap) (st st' tst : Pt → LSt Pt In N Rep) (rn) (l l' : Log Pt In Rep) (τ : Table HX HY)
    (hz : ∀ i, Z i = true → st i = tst i) (hn : ∀ i, ¬ Z i = true → st i = st' i ∧ rn i = (st i).run)
    (hl : ∀ j x, ¬ Z j = true → ((j, x) ∈ l ↔ (j, x) ∈ l')) :
    RelD (⟨k, g, ap, st⟩, (l, τ)) (⟨k.map (·.1), g, l, tst, rn⟩, (⟨k, g, ap, st'⟩, (l', τ)))

theorem d_adv (t : DSt Pt In N Rep A) (m : MS Pt In N Rep A X HX HY) (q) (F) :
    (((simD L P Z vis).on (execC L (more P Z) Y uY)).adv (t, m) q).E F =
      (((simD L P Z vis).step t q).run (mA L (more P Z) Y uY) m).E fun r => F (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
theorem e_net (c : CSt Pt In N Rep A X) (lo : LoS Pt In Rep HX HY) (q) (F) : (mA L P Y uY (c, lo) (.inl q)).E F =
    ((mNet L P Y c q).run (loH P uY) lo).E fun r => F (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem e_low (c : CSt Pt In N Rep A X) (lo : LoS Pt In Rep HX HY) (z) (F) : ((execC L P Y uY).adv (c, lo) (.inr z)).E F =
    (loA P uY lo z).E fun r => F (.inr r.1, (c, r.2)) :=
  E_map (fun r : TC Pt In Rep HY × LoS Pt In Rep HX HY => ((Sum.inr r.1 : CC Pt In Im Msg Pb ⊕ _), (c, r.2))) (loA P uY lo z) F
theorem mem_ne {i j : Pt} {x y : Ctx Pt In Rep} {l : Log Pt In Rep} (h : j ≠ i) : (j, x) ∈ (i, y) :: l ↔ (j, x) ∈ l := by simp [h]

theorem act_D (hv : ∀ a x j, Z j = true → Y.sh a x j = vis a j) (a b i x) (h : RelD Z a b) (f f')
    (hf : ∀ o t t', RelD Z t t' → f (o, t) ≤ f' (o, t')) :
    (mA L P Y uY a (.inl (.act i x))).E f ≤ (((simD L P Z vis).on (execC L (more P Z) Y uY)).adv b (.inl (.act i x))).E f' := by
  obtain ⟨k, g, ap, st, st', tst, rn, l, l', τ, hz, hn, hl⟩ := h
  have keep := fun o => hf o _ _ (.mk k g ap st st' tst rn l l' τ hz hn hl)
  refine le2 (e_net L uY P Y _ _ _ f) (d_adv L uY P Y Z _ _ _ f') ?_
  by_cases n : P.cor i = true ∨ i ∉ g ∨ k = none
  · rw [n_no L P Y _ i x n, E_ret]
    refine le2 rfl ?_ (keep (.inl (.out .no)))
    by_cases z : Z i = true
    · cases k with
      | none => simp only [simD, z, if_true, Option.map_none, E_ret]; rfl
      | some k =>
        have : ¬ (P.cor i = false ∧ i ∈ g) := fun e => by rcases n with n | n | n <;> simp_all
        simp only [simD, z, if_true, Option.map_some, this, if_false, E_ret]; rfl
    · simp only [simD, z, if_false, Bool.false_eq_true]
      split
      · exact E_ret _ _ _ _
      · refine (E_run_map _ _ _ _ _).trans ((m_call L (more P Z) Y uY _ _ _ _).trans ?_)
        rw [n_no L (more P Z) Y _ i x (n.imp_left fun e => by simp [more, e])]; exact E_ret _ _ _ _
  · have n1 : P.cor i = false := by simpa using fun e => n (.inl e)
    have n2 : i ∈ g := byContradiction fun e => n (.inr (.inl e))
    obtain ⟨k, rfl⟩ : ∃ y, k = some y := by cases k with | none => exact absurd (.inr (.inr rfl)) n | some k => exact ⟨k, rfl⟩
    rw [n_act L P Y _ i x k n1 n2 rfl, E_run_map]
    by_cases z : Z i = true
    · simp only [simD, z, if_true, Option.map_some, n1, n2, and_self]
      refine le2 rfl ((E_run_bind _ _ _ _ _).trans ((m_call L (more P Z) Y uY _ _ _ _).trans ((E_ret _ _ _ _).trans
        ((E_run_bind _ _ _ _ _).trans ((m_call L (more P Z) Y uY _ _ _ _).trans ((E_ret _ _ _ _).trans ((E_run_map _ _ _ _ _).trans
          (own_run L uY P (more P Z) Y _ _ l l' τ _)))))))) ?_
      rw [hv _ _ _ z, hz i z]
      have upd : ∀ s', (∀ j, Z j = true → put st i s' j = put tst i s' j) ∧ ∀ j, ¬ Z j = true → put st i s' j = st' j ∧ rn j = (put st i s' j).run :=
        fun s' => ⟨fun j zj => by
          by_cases e : j = i
          · subst e; rw [put_self, put_self]
          · rw [put_ne _ _ e, put_ne _ _ e]; exact hz j zj,
          fun j zj => by rw [put_ne _ _ fun e : j = i => zj (e ▸ z)]; exact hn j zj⟩
      exact act_two L uY P P _ i _ ap _ x l l τ _ _ (fun _ _ _ _ _ _ => Iff.rfl)
        (fun o s' _ _ => hf _ _ _ (.mk (some k) g ap _ st' _ rn l l' τ (upd s').1 (upd s').2 hl))
        fun _ y τ' _ => hf _ _ _ (.mk (some k) g ap _ st' _ rn _ l' τ' (upd _).1 (upd _).2 fun j x zj =>
          (mem_ne fun e : j = i => zj (e ▸ z)).trans (hl j x zj))
    · obtain ⟨e1, e2⟩ := hn i z
      simp only [simD, z, if_false, Bool.false_eq_true]
      split
      · next lk =>
        cases x with
        | reply a r =>
          obtain ⟨c, hc, he, j, hj, zj, cj, nj⟩ := lk
          refine le2 (act_fail L uY P _ i _ ap _ a r c l τ _ (e2 ▸ hc) he fun p => ?_) (E_ret _ _ _ _) ?_
          · rcases p j hj with p | p
            · simp [cj] at p
            · exact nj p
          · simp only [put_id]; exact keep _
        | _ => exact lk.elim
      · next lk =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans (m_call L (more P Z) Y uY _ _ _ _)) ?_
        rw [n_act L (more P Z) Y _ i x k (by simp [more, n1, z]) n2 rfl, E_run_map]
        dsimp only
        rw [← e1]
        have upd : ∀ (s' : LSt Pt In N Rep) (ρ : Pt → Nat → Option (Ctx Pt In Rep)), ρ i = s'.run → (∀ j, j ≠ i → ρ j = rn j) → (∀ j, Z j = true → put st i s' j = tst j) ∧
            ∀ j, ¬ Z j = true → put st i s' j = put st' i s' j ∧ ρ j = (put st i s' j).run := fun s' ρ h1 h2 =>
          ⟨fun j zj => by rw [put_ne _ _ fun e : j = i => z (e ▸ zj)]; exact hz j zj, fun j zj => by
            by_cases e : j = i
            · subst e; rw [put_self, put_self]; exact ⟨rfl, h1⟩
            · rw [put_ne _ _ e, put_ne _ _ e, h2 j e]; exact hn j zj⟩
        refine act_two L uY P (more P Z) _ i _ ap _ x l l' τ _ _ (fun a r c hx hc he => ⟨fun p j hj => ?_, fun p j hj => ?_⟩)
          (fun o s' ho hs => ?_) fun z' y τ' hy => ?_
        · by_cases zj : Z j = true
          · exact .inl (by simp [more, zj])
          · exact (p j hj).imp (fun e => by simp [more, e]) (hl j c zj).1
        · by_cases cj : P.cor j = true
          · exact .inl cj
          · by_cases zj : Z j = true
            · subst hx
              exact .inr (byContradiction fun nj => lk ⟨c, (congrFun e2 a).trans hc, he, j, hj, zj, by simpa using cj, nj⟩)
            · exact (p j hj).imp (fun e => by simp [more, cj, zj] at e) (hl j c zj).2
        · have u := upd s' rn (e2.trans hs.symm) fun _ _ => rfl
          cases o with
          | msg m => exact absurd rfl (ho m)
          | _ => exact hf _ _ _ (.mk (some k) g ap _ _ tst rn l l' τ u.1 u.2 hl)
        · have u := upd { st i with run := put (st i).run y.1 (some y.2) } (put rn i (put (rn i) y.1 (some y.2)))
            (by rw [put_self, e2]) fun j e => put_ne _ _ e
          simp only [note, e2, hy]
          rw [← e2]
          refine hf _ _ _ (.mk (some k) g ap _ _ tst _ _ _ τ' (e2 ▸ u.1) (e2 ▸ u.2) fun j x zj => ?_)
          simp only [List.mem_cons, hl j x zj]

/-- **Parties whose share does not read the secret are simulated.** What is left is one key and many sessions. -/
theorem drop_known (hv : ∀ a x j, Z j = true → Y.sh a x j = vis a j) :
    Realizes 0 (execC L P Y uY) (simD L P Z vis) (execC L (more P Z) Y uY) := by
  refine Le.of_sim (R := execC L P Y uY) (R' := (simD L P Z vis).on (execC L (more P Z) Y uY)) (RelD Z)
    (fun f f' hf _ => ?_) (fun s s' q r f f' hf _ => ?_) fun s s' q r f f' hf _ => ?_
  · refine le2 ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))
      ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))) ?_
    exact hf _ _ (.mk none [] [] _ _ _ _ [] [] [] (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) fun _ _ _ => Iff.rfl)
  · obtain ⟨k, g, ap, st, st', tst, rn, l, l', τ, hz, hn, hl⟩ := r
    refine le2 rfl (E_map (fun r : SB Pb HY × MS Pt In N Rep A X HX HY => (r.1, ((⟨k.map fun y : A × X => y.1, g, l, tst, rn⟩ : DSt Pt In N Rep A), r.2)))
      (mH L (more P Z) Y uY (⟨k, g, ap, st'⟩, (l', τ)) q) f') ?_
    cases q with
    | hash x =>
      exact le2 ((m_hash L P Y uY _ _ x f).trans (lo_R uY P _ l τ _)) ((m_hash L _ Y uY _ _ x _).trans (lo_R uY _ _ l' τ _))
        (E_mono _ fun r => hf _ _ _ (.mk k g ap st st' tst rn l l' _ hz hn hl))
    | approve a => exact le2 (m_appr L P Y uY _ _ a f) (m_appr L _ Y uY _ _ a _) (hf _ _ _ (.mk k g _ st st' tst rn l l' τ hz hn hl))
    | key i => exact le2 (m_key L P Y uY _ _ i f) (m_key L _ Y uY _ _ i _) (hf _ _ _ (.mk k g ap st st' tst rn l l' τ hz hn hl))
  · rcases q with q | u | x
    · cases q with
      | act i x => exact act_D L uY P Y Z hv s s' i x r f f' hf
      | _ =>
        obtain ⟨k, g, ap, st, st', tst, rn, l, l', τ, hz, hn, hl⟩ := r
        refine le2 (e_net L uY P Y _ _ _ f) ((d_adv L uY P Y Z _ _ _ f').trans ((E_run_map _ _ _ _ _).trans
          (m_call L (more P Z) Y uY _ _ _ _))) ?_
        cases k with
        | none =>
          first
          | exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf _ _ _ (.mk none g ap st st' tst rn l l' τ hz hn hl))
          | exact le2 ((E_coin _ _ _ _ _).trans (E_congr _ fun _ => E_ret _ _ _ _)) ((E_coin _ _ _ _ _).trans (E_congr _ fun _ => E_ret _ _ _ _))
              (E_mono _ fun x => hf _ _ _ (.mk (some (_, x)) g ap st st' tst rn l l' τ hz hn hl))
        | some k => exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf _ _ _ (.mk (some k) _ ap st st' tst rn l l' τ hz hn hl))
    · obtain ⟨k, g, ap, st, st', tst, rn, l, l', τ, hz, hn, hl⟩ := r
      refine le2 (e_low L uY P Y _ _ _ f) ((d_adv L uY P Y Z _ _ _ f').trans (E_ret _ _ _ _)) ?_
      rw [loA_l, E_map, E_pure]
      exact hf _ _ _ (.mk k g ap st st' tst rn l l' τ hz hn hl)
    · obtain ⟨k, g, ap, st, st', tst, rn, l, l', τ, hz, hn, hl⟩ := r
      refine le2 (e_low L uY P Y _ _ _ f) ((d_adv L uY P Y Z _ _ _ f').trans ((E_run_map _ _ _ _ _).trans
          (m_hashA L uY (more P Z) Y x _ l' τ _))) ?_
      rw [loA_r, E_map]
      exact E_mono _ fun r => hf _ _ _ (.mk k g ap st st' tst rn l l' _ hz hn hl)

end Frm.Con
