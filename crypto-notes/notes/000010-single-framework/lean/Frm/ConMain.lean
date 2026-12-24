import Frm.ConStep
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY)
variable (P : Pol Pt) (D : Dist (Pb × (Pt → S))) (Y : Split Pt A X Pb S) (uY : List HY)

abbrev RS (Pt In N Rep S Pb HX HY : Type) := PS Pt In N Rep × (DS Pt Pb S × LoS Pt In Rep HX HY)
abbrev IS (Pt In N Rep A X HX HY : Type) := Option A × (CSt Pt In N Rep A X × LoS Pt In Rep HX HY)
def full (k : A × X) : Pb × (Pt → S) := (Y.pub k.1 k.2, Y.sh k.1 k.2)
inductive Rel : RS Pt In N Rep S Pb HX HY → IS Pt In N Rep A X HX HY → Prop
  | mk (s : PS Pt In N Rep) (c : CSt Pt In N Rep A X) (lo) (ap : ∀ i W m, Approved (s i).1 i W m ↔ Approved c.appr i W m)
    (st : ∀ i, (s i).2 = c.st i) : Rel (s, ((c.key.map (full Y), c.given), lo)) (c.key.map (·.1), (c, lo))

variable {DA' : Dist A} {vis : A → Pt → S}
theorem s_adv (t : Option A) (c : CSt Pt In N Rep A X) (lo : LoS Pt In Rep HX HY) (q) (F) :
    (((simC P.cor DA' vis).on (execC L P Y uY)).adv (t, (c, lo)) q).E F =
      (((simC P.cor DA' vis).step t q).run (mA L P Y uY) (c, lo)).E fun r => F (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
theorem s_hon (t : Option A) (c : CSt Pt In N Rep A X) (lo : LoS Pt In Rep HX HY) (q) (F) :
    (((simC P.cor DA' vis).on (execC L P Y uY)).hon (t, (c, lo)) q).E F =
      (mH L P Y uY (c, lo) q).E fun r => F (r.1, (t, r.2)) :=
  E_map (fun r : SB Pb HY × (CSt Pt In N Rep A X × LoS Pt In Rep HX HY) => (r.1, (t, r.2))) (mH L P Y uY (c, lo) q) F

theorem hon_le (a b q) (h : Rel Y a b) (f f') (hf : ∀ x t t', Rel Y t t' → f (x, t) ≤ f' (x, t')) :
    ((real L P D uY).hon a q).E f ≤ (((simC P.cor DA' vis).on (execC L P Y uY)).hon b q).E f' := by
  obtain ⟨s, c, lo, ap, st⟩ := h
  cases q with
  | hash x =>
    exact le2 (r_hash L P D uY s _ lo x f) ((s_hon L P Y uY _ c lo _ f').trans (m_hash L P Y uY c lo x _))
      (E_mono _ fun r => hf _ _ _ (.mk s c _ ap st))
  | approve a =>
    refine le2 (r_appr L P D uY s _ lo a f) ((s_hon L P Y uY _ c lo _ f').trans (m_appr L P Y uY c lo a _))
      (hf _ _ _ (.mk _ { c with appr := a :: c.appr } lo (fun i W m => ?_) fun i => ?_))
    · by_cases e : i = a.1
      · subst e; simp only [put_self, appr_cons, ap]
      · simp only [put_ne _ _ e, appr_cons, ap]
        exact ⟨.inr, fun x => x.resolve_left fun y => e (by rcases y with y | y <;> rw [y])⟩
    · by_cases e : i = a.1
      · subst e; simp only [put_self, st]
      · simp only [put_ne _ _ e, st]
  | key i =>
    refine le2 (r_key L P D uY s _ lo i f) ((s_hon L P Y uY _ c lo _ f').trans (m_key L P Y uY c lo i _)) ?_
    have : (held (c.key.map (full Y), c.given) i).map (·.1) = if i ∈ c.given then c.key.map fun k => Y.pub k.1 k.2 else none := by
      unfold held; dsimp only; split <;> cases c.key <;> rfl
    rw [this]; exact hf _ _ _ (.mk s c lo ap st)

theorem act_le (a b i x) (h : Rel Y a b) (f f') (hf : ∀ x t t', Rel Y t t' → f (x, t) ≤ f' (x, t')) :
    ((real L P D uY).adv a (.inl (i, x))).E f ≤ (((simC P.cor DA' vis).on (execC L P Y uY)).adv b (.inl (i, x))).E f' := by
  obtain ⟨s, c, lo, ap, st⟩ := h
  refine le2 rfl ((s_adv L P Y uY _ c lo _ f').trans ((E_run_map _ _ _ _ _).trans (m_call L P Y uY c lo _ _))) ?_
  by_cases n : P.cor i = true ∨ i ∉ c.given ∨ c.key = none
  · rw [n_no L P Y c i x n]
    refine le2 (r_no L P D uY s _ lo i x f ?_) (E_ret _ _ _ _) (hf _ _ _ (.mk s c lo ap st))
    rcases n with n | n | n
    · exact .inl n
    · exact .inr (if_neg n)
    · refine .inr ?_; unfold held; rw [n]; exact ite_self _
  · have n1 : ¬ P.cor i = true := fun e => n (.inl e)
    have n2 : i ∈ c.given := byContradiction fun e => n (.inr (.inl e))
    obtain ⟨k, hk⟩ : ∃ k, c.key = some k := by
      cases e : c.key with | none => exact absurd (.inr (.inr e)) n | some k => exact ⟨k, rfl⟩
    rw [n_act L P Y c i x k (by simpa using n1) n2 hk]
    refine le2 (r_act L P D uY s _ lo i x (Y.pub k.1 k.2, Y.sh k.1 k.2 i) f n1 (by unfold held; rw [if_pos n2, hk]; rfl))
      (E_run_map _ _ _ _ _) ?_
    rw [act_congr L P.ok i _ (ap i), st i]
    refine E_mono _ fun r => hf _ _ _ (.mk _ { c with st := put c.st i r.1.2 } _ (fun j W m => ?_) fun j => ?_)
    · by_cases e : j = i
      · subst e; simp only [put_self, ap]
      · simp only [put_ne _ _ e, ap]
    · by_cases e : j = i
      · subst e; simp only [put_self]
      · simp only [put_ne _ _ e, st]

theorem deal_le (hs : Splits P.cor D Y DA' vis) (a b d) (h : Rel Y a b) (f f') (hf : ∀ x t t', Rel Y t t' → f (x, t) ≤ f' (x, t')) :
    ((real L P D uY).adv a (.inr (.inl d))).E f ≤ (((simC P.cor DA' vis).on (execC L P Y uY)).adv b (.inr (.inl d))).E f' := by
  obtain ⟨s, c, lo, ap, st⟩ := h
  have keep := fun x => hf x _ _ (.mk s c lo ap st)
  refine le2 (r_deal L P D uY s _ lo d f) (s_adv L P Y uY _ c lo _ f') ?_
  obtain ⟨ck, cg, ca, cs⟩ := c
  cases ck with
  | none =>
    cases d with
    | start =>
      refine le2 ((E_map (fun k => ((none : Option (Pb ⊕ S)), ((some k, cg) : DS Pt Pb S))) D
        fun r => f (.inr (.inl r.1), (s, (r.2, lo)))).trans ((hs.law _).trans ((E_bind _ _ _).trans (E_congr _ fun a => E_map _ _ _))))
        ((E_coin _ _ _ _ _).trans (E_congr _ fun a => (E_run_map _ _ _ _ _).trans ((m_call L P Y uY _ lo _ _).trans
          ((E_coin _ _ _ _ _).trans (E_congr _ fun x => E_ret _ _ _ _))))) ?_
      exact E_mono _ fun a => E_mono _ fun x => hf _ _ _ (.mk s ⟨some (a, x), cg, ca, cs⟩ lo ap st)
    | _ => exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
  | some k =>
    cases d with
    | start => exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
    | pub => exact le2 (E_pure _ _) ((E_run_map _ _ _ _ _).trans ((m_call L P Y uY _ lo _ _).trans (E_ret _ _ _ _))) (keep _)
    | give i =>
      exact le2 (E_pure _ _) ((E_run_map _ _ _ _ _).trans ((m_call L P Y uY _ lo _ _).trans (E_ret _ _ _ _)))
        (hf _ _ _ (.mk s ⟨some k, i :: cg, ca, cs⟩ lo ap st))
    | «show» j =>
      refine le2 (E_pure _ _) (E_ret _ _ _ _) ?_
      have : (if P.cor j = true then some (Sum.inr ((full Y k).2 j)) else none : Option (Pb ⊕ S)) =
          if P.cor j = true then some (.inr (vis k.1 j)) else none := by
        split
        · next c => exact congrArg (fun z => some (Sum.inr z)) (hs.vis _ _ _ c)
        · rfl
      exact this ▸ keep _

/-- **Contributed values.** For every local program and every dealing that splits into a known part and a secret, the real protocol is realized with error 0 by the simulator run against the ideal execution. -/
theorem con_realizes (hs : Splits P.cor D Y DA' vis) : Realizes 0 (real L P D uY) (simC P.cor DA' vis) (execC L P Y uY) := by
  refine Le.of_sim (R := real L P D uY) (R' := (simC P.cor DA' vis).on (execC L P Y uY)) (Rel Y)
    (fun f f' hf _ => ?_) (fun s s' q r f f' hf _ => hon_le L P D Y uY s s' q r f f' hf) fun s s' q r f f' hf _ => ?_
  · refine le2 ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans
      ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _))))))))
      ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))) ?_
    exact hf _ _ (.mk (fun _ => ([], {})) {} ([], []) (fun _ _ _ => Iff.rfl) fun _ => rfl)
  · rcases q with ⟨i, x⟩ | d | z
    · exact act_le L P D Y uY s s' i x r f f' hf
    · exact deal_le L P D Y uY hs s s' d r f f' hf
    · obtain ⟨s, c, lo, ap, st⟩ := r
      exact le2 (r_low L P D uY s _ lo z f) ((s_adv L P Y uY _ c lo _ f').trans ((E_run_map _ _ _ _ _).trans (m_low L P Y uY c lo z _)))
        (E_mono _ fun r => hf _ _ _ (.mk s c _ ap st))

end Frm.Con
