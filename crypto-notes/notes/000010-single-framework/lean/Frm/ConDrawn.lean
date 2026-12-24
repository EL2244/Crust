import Frm.ConSplitKey
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY) (P : Pol Pt)

/-- A front for the machine. It refuses names, and on request it draws a known part from DA', names it and shows it. -/
def front (DA' : Dist A) : Simu (MQ Pt In Rep A HX ⊕ Unit) (MC Pt In Im Msg Pb Rep HY ⊕ A) (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inr _ => .coin DA' fun a => (call (.inl (.name a))).map fun _ => (.inr a, ())
    | .inl (.inl (.name _)) => .ret (.inl (.inl (.pub none)), ())
    | .inl q => (call q).map fun c => (.inl c, ())
/-- **The machine that draws the known part** and shows it to the adversary. The first draw sets it. -/
noncomputable def execD (Y : Split Pt A X Pb S) (DA' : Dist A) (uY : List HY) := (front DA').on (execC L P Y uY)
/-- The simulator simC, which takes the known part from the machine. -/
noncomputable def simE (cor : Pt → Bool) (vis : A → Pt → S) :
    Simu ((Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX)) (LA Im Msg ⊕ (Option (Pb ⊕ S) ⊕ TC Pt In Rep HY))
      (MQ Pt In Rep A HX ⊕ Unit) (MC Pt In Im Msg Pb Rep HY ⊕ A) where
  τ := Option A
  t0 := none
  step t q := match q, t with
    | .inr (.inl .start), none => (inR (call ())).map fun a => (.inr (.inl none), some a)
    | q, t => inL ((simC cor .zero vis).step t q)
/-- The simulator simD, which takes the known part from the machine. -/
noncomputable def simF (Z : Pt → Bool) (vis : A → Pt → S) :
    Simu (MQ Pt In Rep A HX ⊕ Unit) (MC Pt In Im Msg Pb Rep HY ⊕ A) (MQ Pt In Rep A HX ⊕ Unit) (MC Pt In Im Msg Pb Rep HY ⊕ A) where
  τ := DSt Pt In N Rep A
  t0 := {}
  step t q := match q with
    | .inr _ => (inR (call ())).map fun a => (.inr a, { t with a := some (t.a.getD a) })
    | .inl (.inl (.name _)) => .ret (.inl (.inl (.pub none)), t)
    | .inl q => (inL ((simD L P Z vis).step t q)).map fun r => (.inl r.1, r.2)

section
variable {σ α H B : Type} (DA' : Dist A)
def names : MQ Pt In Rep A HX → Nat | .inl (.name _) => 1 | _ => 0
theorem free (st : Step σ (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY)) {T : Prog _ _ α} (h : Budget names T 0) (s : σ) (G) :
    ((inL T).run (wrap (front DA').step st) ((), s)).E G = (T.run st s).E fun r => G (r.1, ((), r.2)) := by
  induction T generalizing s with
  | ret x => simp only [inL, Comp.E_ret]
  | coin d k ih => simp only [inL, Comp.E_coin]; exact E_congr_supp fun b hb => ih b (h b hb) s
  | ask q k ih =>
    have e : (front (Im := Im) (Msg := Msg) (Pb := Pb) (HY := HY) DA').step () (.inl q) = (call q).map fun c => (.inl c, ()) := by
      rcases q with (_ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd h.1 (Nat.not_succ_le_zero 0)
    rw [inL, Comp.E_ask, Comp.E_ask]
    refine (E_wrap (front DA').step st () s _ _).trans ?_
    rw [e]
    refine (E_run_map st (call q) _ s _).trans ((E_call _ _ _ _).trans ?_)
    exact E_congr (st s q) fun r => ih r.1 ((h.2 r.1).mono (Nat.sub_le _ _)) r.2
theorem draw (st : Step σ (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY)) (s : σ) (G) :
    ((inR (call ())).run (wrap (front DA').step st) ((), s)).E G = DA'.E fun a => (st s (.inl (.name a))).E fun r => G (a, ((), r.2)) := by
  rw [call, inR, Comp.E_ask]
  refine (E_wrap (front DA').step st () s (.inr ()) _).trans ((Comp.E_coin st DA' _ s _).trans (E_congr _ fun a => ?_))
  refine (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_congr _ fun r => ?_))
  simp only [inR, Comp.E_ret]
theorem left_le {Q X Q₂ X₂ : Type} (st : Step σ (Q ⊕ Q₂) (X ⊕ X₂)) (q : Q) (s : σ) {G : X × σ → Rat} {G' : σ → Rat}
    (h : ∀ y s, G (y, s) ≤ G' s) (h0 : ∀ s, 0 ≤ G' s) : ((inL (call q)).run st s).E G ≤ (st s (.inl q)).E fun r => G' r.2 := by
  rw [call, inL, Comp.E_ask]
  refine E_mono _ fun r => ?_
  rcases r with ⟨_ | _, _⟩
  · simp only [inL, Comp.E_ret]; exact h _ _
  · exact le2 (E_run_fail _ _ _) rfl (h0 _)
theorem on_hon {A' C' A C : Type} (W : Simu A' C' A C) (R : Res H B A C) (t s q F) :
    ((W.on R).hon (t, s) q).E F = (R.hon s q).E fun r => F (r.1, (t, r.2)) := E_map _ _ _
theorem simD_free (Z) (vis : A → Pt → S) (t) {q : MQ Pt In Rep A HX} (h : names q = 0) : Budget names ((simD L P Z vis).step t q) 0 := by
  have one : ∀ q : CA Pt In Rep A, names (HX := HX) (.inl q) = 0 →
      Budget names (inL (call q) : Prog (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY) _) 0 :=
    fun q e => budget_inL ((budget_call _ q).mono (Nat.le_of_eq e))
  have two : ∀ x, Budget names (inR (inR (call x)) : Prog (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY) _) 0 :=
    fun x => budget_inR (budget_zero _ _)
  rcases q with (_ | _ | _ | i | ⟨i, x⟩) | _ | x
  · exact budget_map (one _ rfl) _
  · cases h
  · exact budget_map (one _ rfl) _
  · exact budget_map (one _ rfl) _
  · simp only [simD]
    repeat' split
    all_goals first | trivial | exact budget_map (one _ rfl) _ | skip
    refine (one _ rfl).bind fun p => (one _ rfl).bind (m := 0) fun l => ?_
    split
    · refine budget_map (Budget.via (c := fun _ => 0) (fun l q => ?_) (budget_zero _ 0) _) _
      rcases q with (_ | _) | x
      · trivial
      · trivial
      · exact budget_map (two x) _
    · exact budget_fail _ _
  · trivial
  · exact budget_map (two x) _
end

theorem drawn_le (Y : Split Pt A X Pb S) (DA' : Dist A) (vis : A → Pt → S) (uY : List HY) :
    Le 0 ((simC P.cor DA' vis).on (execC L P Y uY)) ((simE P.cor vis).on (execD L P Y DA' uY)) := by
  refine Le.of_sim (R := (simC P.cor DA' vis).on (execC L P Y uY)) (R' := (simE P.cor vis).on (execD L P Y DA' uY))
    (fun s s' => s' = (s.1, ((), s.2))) (fun f f' hf _ => ?_) (fun s s' q r f f' hf _ => ?_) fun s s' q r f f' hf h0 => ?_
  · exact le2 (E_map _ _ _) ((E_map _ _ _).trans (E_map _ _ _)) (E_mono _ fun s => hf _ _ rfl)
  · subst r
    exact le2 (on_hon (simC P.cor DA' vis) _ s.1 s.2 q f) ((on_hon (simE P.cor vis) (execD L P Y DA' uY) s.1 ((), s.2) q f').trans
      (on_hon (front DA') (execC L P Y uY) () s.2 q _)) (E_mono _ fun r => hf _ _ _ rfl)
  · subst r
    obtain ⟨t, u⟩ := s
    refine le2 (E_wrap _ _ _ _ _ _) (E_wrap (simE P.cor vis).step (execD L P Y DA' uY).adv t ((), u) q f') ?_
    have fr : ∀ T : Prog _ _ (_ × Option A), Budget names T 0 → (T.run (execC L P Y uY).adv u).E (fun r => f (r.1.1, (r.1.2, r.2))) ≤
        ((inL T).run (execD L P Y DA' uY).adv ((), u)).E fun r => f' (r.1.1, (r.1.2, r.2)) :=
      fun T h => le2 rfl (free DA' _ h u _) (E_mono _ fun r => hf _ _ _ rfl)
    rcases q with ⟨i, x⟩ | d | z
    · exact fr _ (budget_map (budget_inL (budget_call _ _)) _)
    · cases d <;> cases t
      · refine le2 (Comp.E_coin _ _ _ _ _) ((E_run_map _ _ _ _ _).trans (draw DA' _ u _)) (E_mono _ fun a => ?_)
        exact le2 (E_run_map _ _ _ _ _) rfl (left_le _ _ u (G' := fun s => f' (.inr (.inl none), (some a, ((), s))))
          (fun _ _ => hf _ _ _ rfl) fun _ => h0 _)
      · exact fr (.ret _) trivial
      · exact fr (.ret _) trivial
      · exact fr _ (budget_map (budget_inL (budget_call _ CA.pub)) _)
      · exact fr (.ret _) trivial
      · exact fr _ (budget_map (budget_inL (budget_call _ (CA.give _))) _)
      · exact fr (.ret _) trivial
      · exact fr (.ret _) trivial
    · exact fr _ (budget_map (budget_inR (budget_zero _ _)) _)

/-- **The known part drawn and shown, secret by secret.** -/
theorem drawn_realizes_key (Y : Split Pt A X Pb S) (DA' : Dist A) {vis : A → Pt → S} (uY : List HY)
    (hv : ∀ a x j, P.cor j = true → Y.sh a x j = vis a j) (x : X) :
    Realizes 0 (real L P (DA'.map fun a => (Y.pub a x, Y.sh a x)) uY) (simE P.cor vis) (execD L P (Y.at x) DA' uY) :=
  (con_realizes_key L P uY Y DA' hv x).trans0 (drawn_le L P _ DA' vis uY)
/-- **Parties whose share does not read the secret are simulated**, also if the machine draws the known part. -/
theorem drawn_drop (Y : Split Pt A X Pb S) (DA' : Dist A) (Z : Pt → Bool) {vis : A → Pt → S} (uY : List HY)
    (hv : ∀ a x j, Z j = true → Y.sh a x j = vis a j) :
    Realizes 0 (execD L P Y DA' uY) (simF L P Z vis) (execD L (more P Z) Y DA' uY) := by
  refine (Le.simu (front DA') (drop_known L uY P Y Z hv)).trans0 (Le.of_sim
    (R := (front DA').on ((simD L P Z vis).on (execC L (more P Z) Y uY))) (R' := (simF L P Z vis).on (execD L (more P Z) Y DA' uY))
    (fun s s' => s' = (s.2.1, ((), s.2.2))) (fun f f' hf _ => ?_) (fun s s' q r f f' hf _ => ?_) fun s s' q r f f' hf h0 => ?_)
  · exact le2 ((E_map _ _ _).trans (E_map _ _ _)) ((E_map _ _ _).trans (E_map _ _ _)) (E_mono _ fun s => hf _ _ rfl)
  · subst r
    exact le2 ((on_hon (front DA') _ s.1 s.2 q f).trans (on_hon (simD L P Z vis) (execC L (more P Z) Y uY) s.2.1 s.2.2 q _))
      ((on_hon (simF L P Z vis) (execD L (more P Z) Y DA' uY) s.2.1 ((), s.2.2) q f').trans
        (on_hon (front DA') (execC L (more P Z) Y uY) () s.2.2 q _)) (E_mono _ fun r => hf _ _ _ rfl)
  · subst r
    obtain ⟨_, t, u⟩ := s
    refine le2 (E_wrap _ _ _ _ _ _) (E_wrap (simF L P Z vis).step (execD L (more P Z) Y DA' uY).adv t ((), u) q f') ?_
    have fr : ∀ q, names q = 0 → (((call q).map fun c => (Sum.inl c, ())).run ((simD L P Z vis).on (execC L (more P Z) Y uY)).adv (t, u)).E
        (fun r => f (r.1.1, (r.1.2, r.2))) ≤ (((inL ((simD L P Z vis).step t q)).map fun r => (Sum.inl r.1, r.2)).run
          (execD L (more P Z) Y DA' uY).adv ((), u)).E fun r => f' (r.1.1, (r.1.2, r.2)) := fun q h =>
      le2 ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_wrap _ _ _ _ _ _)))
        ((E_run_map _ _ _ _ _).trans (free DA' _ (simD_free L P Z vis t h) u _)) (E_mono _ fun r => hf _ _ _ rfl)
    rcases q with ((_ | a | _ | i | ⟨i, x⟩) | z) | _
    · exact fr (.inl .appr) rfl
    · exact le2 (Comp.E_ret _ _ _ _) (Comp.E_ret _ _ _ _) (hf _ _ _ rfl)
    · exact fr (.inl .pub) rfl
    · exact fr (.inl (.give i)) rfl
    · exact fr (.inl (.act i x)) rfl
    · exact fr (.inr z) rfl
    · refine le2 (Comp.E_coin _ _ _ _ _) ((E_run_map _ _ _ _ _).trans (draw DA' _ u _)) (E_mono _ fun a => ?_)
      exact le2 ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)))) rfl
        (left_le _ _ u (G' := fun s => f' (.inr a, ({ t with a := some (t.a.getD a) }, ((), s)))) (fun _ _ => hf _ _ _ rfl) fun _ => h0 _)

end Frm.Con
