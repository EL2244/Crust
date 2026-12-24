import Frm.ConRunsBase
import Frm.ConInst
import Frm.ConFinal
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (bind : Y → List Pt → In → (Pt → Y × Y) → Pt → HX) (lam : List Pt → Pt → K) (P : Pol Pt) (W : List Pt) (m : In)

abbrev FQ (Pt In Y HX : Type) := SH Pt In HX ⊕ ((Pt × LAct Pt In (Pt → Y × Y)) ⊕ (DA Pt ⊕ TA HX))
abbrev FB (Pt In X Y HY : Type) := SB Y HY ⊕ (LA (Y × Y) X ⊕ (Option (Y ⊕ X) ⊕ TC Pt In (Pt → Y × Y) HY))
abbrev FP (Pt In X Y HX HY α : Type) := Prog (FQ Pt In Y HX) (FB Pt In X Y HY) α
/-- An honest member approves m and draws a slot. For a corrupt member the adversary reads the share and draws the nonces. -/
noncomputable def join2 (j : Pt) : FP Pt In X Y HX HY ((Y × Y) × (X × X) × X) := .ask (.inr (.inr (.inl (.give j)))) fun _ =>
  if P.cor j then .ask (.inr (.inr (.inl (.show j)))) fun a => .coin (twoNonce S bind lam).law fun n =>
    .ret ((S.φ n.1, S.φ n.2), n, match a with | .inr (.inr (.inl (some (.inr x)))) => x | _ => 0)
  else .ask (.inl (.approve (j, m, some W))) fun _ => .ask (.inr (.inl (j, .draw 0))) fun a =>
    .ret (match a with | .inr (.inl (.img r)) => r | _ => (0, 0), (0, 0), 0)
noncomputable def answer2 (y : Y) (g : Pt → (Y × Y) × (X × X) × X) (j : Pt) : FP Pt In X Y HX HY (Option X) :=
  if P.cor j then viaHash ((twoNonce S bind lam).step y j W m (g j).2.1 (g j).2.2 [fun i => (g i).1]).prog
  else .ask (.inr (.inl (j, .begin 0 W m fun i => (g i).1))) fun a => .ret (match a with | .inr (.inl (.msg z)) => z | _ => none)
/-- R plus the sum of R_j + ρ_j R_j'. -/
def joint (y : Y) (B : Pt → Y × Y) : List Pt → Y → HP HX HY Y
  | [], R => .ret R
  | j :: l, R => .ask (bind y W m B j) fun h => joint y B l (R + ((B j).1 + smul (S.chal h) (B j).2))
/-- **A session of W on m.** It collects images and answers, adds them up and verifies the signature. -/
noncomputable def run2 : FP Pt In X Y HX HY Bool := .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl .pub))) fun a =>
  match a with
  | .inr (.inr (.inl (some (.inl y)))) => (gather (join2 S bind lam P W m) ((0, 0), (0, 0), 0) W).bind fun g =>
      (gather (answer2 S bind lam P W m y g) none W).bind fun z => (viaHash (joint S bind W m y (fun i => (g i).1) W 0).prog).bind fun R =>
        viaHash (S.vf (Pt := Pt) (.key y) m (R, msum K W fun j => (z j).getD 0))
  | _ => .ret false

def term (h : HX → HY) (y : Y) (B : Pt → Y × Y) (j : Pt) : Y := (B j).1 + smul (S.chal (h (bind y W m B j))) (B j).2
theorem joint_det (h y B) (l : List Pt) (R : Y) : (joint S bind W m y B l R).det h = R + msum K l (term S bind W m h y B) := by
  induction l generalizing R with
  | nil => exact (madd_zero (K := K) _).symm
  | cons j l ih => exact (ih _).trans (Mod.add_assoc (K := K) _ _ _)
theorem sum_det (h y i n x B) (l : List Pt) (R : Y) (ρ : K) : (twoNonce.sum S bind lam y i W m n x B l R ρ).det h =
    some (n.1 + smul (if i ∈ l then S.chal (h (bind y W m B i)) else ρ) n.2 +
      smul (S.chal (h (S.enc y (R + msum K l (term S bind W m h y B)) m)) * lam W i) x) := by
  induction l generalizing R ρ with
  | nil => simp only [twoNonce.sum, HP.det, List.not_mem_nil, if_false, msum, List.foldr_nil, madd_zero (K := K)]
  | cons j l ih =>
    simp only [twoNonce.sum, HP.det, ih, msum_cons, ← Mod.add_assoc (K := K) R, term, List.mem_cons]
    by_cases a : i ∈ l <;> by_cases b : j = i <;> simp [a, b, Ne.symm, eq_comm]
theorem two_valid (h : HX → HY) (y : Y) (B : Pt → Y × Y) (sh : Pt → X) (z : Pt → Option X)
    (hk : S.φ (msum K W fun i => smul (lam W i) (sh i)) = y)
    (hz : ∀ j ∈ W, ∃ n : X × X, B j = (S.φ n.1, S.φ n.2) ∧ ((twoNonce S bind lam).step y j W m n (sh j) [B]).det h = z j) :
    S.φ (msum K W fun j => (z j).getD 0) = (joint S bind W m y B W 0).det h +
      smul (S.chal (h (S.enc y ((joint S bind W m y B W 0).det h) m))) y := by
  have : ∀ j, ∃ k : X, j ∈ W → S.φ k = term S bind W m h y B j ∧
      (z j).getD 0 = k + smul (S.chal (h (S.enc y (0 + msum K W (term S bind W m h y B)) m)) * lam W j) (sh j) := fun j => by
    by_cases c : j ∈ W
    · obtain ⟨n, e, d⟩ := hz j c
      simp only [twoNonce, if_pos e, sum_det, if_pos c] at d
      exact ⟨n.1 + smul (S.chal (h (bind y W m B j))) n.2, fun _ => ⟨by rw [S.lin, term, e], by rw [← d]; rfl⟩⟩
    · exact ⟨0, fun x => absurd x c⟩
  obtain ⟨k, hk'⟩ := Classical.axiomOfChoice this
  rw [joint_det, msum_congr fun j c => (hk' j c).2, cr_correct W k sh _ _ _ rfl, hk, msum_congr fun j c => (hk' j c).1,
    Mod.zero_add (K := K)]

section steps
variable {N Im Rep Msg Sh Pb : Type} (L : LPrg Pt In N Im Rep Msg Sh Pb HX HY) (D : Dist (Pb × (Pt → Sh))) (uY : List HY)
noncomputable def rS : Step (RS Pt In N Rep Sh Pb HX HY) (SH Pt In HX ⊕ ((Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX)))
    (SB Pb HY ⊕ (LA Im Msg ⊕ (Option (Pb ⊕ Sh) ⊕ TC Pt In Rep HY))) := (real L P D uY).sys.step
variable (s : PS Pt In N Rep) (dl : DS Pt Pb Sh) (lo : LoS Pt In Rep HX HY)
theorem rS_deal (d) (F) : (rS P L D uY (s, (dl, lo)) (.inr (.inr (.inl d)))).E F =
    ((dealer D P.cor).adv dl d).E fun r => F (.inr (.inr (.inl r.1)), (s, (r.2, lo))) :=
  (E_map _ _ _).trans (r_deal L P D uY s dl lo d fun r => F (.inr r.1, r.2))
theorem rS_appr (a) (F) : (rS P L D uY (s, (dl, lo)) (.inl (.approve a))).E F =
    F (.inl .unit, (put s a.1 (a :: (s a.1).1, (s a.1).2), (dl, lo))) :=
  (E_map _ _ _).trans (r_appr L P D uY s dl lo a fun r => F (.inl r.1, r.2))
theorem rS_act (i x k) (F) (c : ¬ P.cor i = true) (h : held dl i = some k) :
    (rS P L D uY (s, (dl, lo)) (.inr (.inl (i, x)))).E F = ((act L P.ok i k (s i).1 (s i).2 x).run (loH P uY) lo).E fun r =>
      F (.inr (.inl r.1.1), (put s i ((s i).1, r.1.2), (dl, r.2))) :=
  (E_map _ _ _).trans (r_act L P D uY s dl lo i x k (fun r => F (.inr r.1, r.2)) c h)
theorem rS_h (x) (F) : (rS P L D uY (s, (dl, lo)) (.inl (.hash x))).E F =
    (lazy uY lo.2 x).E fun r => F (.inl (.y r.1), (s, (dl, (lo.1, r.2)))) :=
  (E_map _ _ _).trans ((r_hash L P D uY s dl lo x fun r => F (.inl r.1, r.2)).trans (by rw [lo_R uY P (call x) lo.1 lo.2, E_call]; rfl))
theorem rS_hash {α : Type} (T : Prog HX HY α) (F) : ((viaHash T).run (rS P L D uY) (s, (dl, lo))).E F =
    (T.run (lazy uY) lo.2).E fun r => F (r.1, (s, (dl, (lo.1, r.2)))) := by
  obtain ⟨l, τ⟩ := lo
  induction T generalizing τ with
  | ret x => exact (E_ret _ _ _ _).trans (E_ret (lazy uY) x τ fun r => F (r.1, (s, (dl, (l, r.2))))).symm
  | coin d k ih => exact (E_coin _ _ _ _ _).trans ((E_congr _ fun b => ih b τ).trans (E_coin (lazy uY) d _ _ _).symm)
  | ask x k ih =>
    unfold viaHash
    refine (E_ask _ _ _ _ _).trans (Eq.trans ?_ (E_ask (lazy uY) x k τ fun r => F (r.1, (s, (dl, (l, r.2))))).symm)
    rw [rS_h]
    exact E_congr _ fun r => ih _ _
end steps

variable (D : Dist (Y × (Pt → X))) (uY : List HY) (k : Y × (Pt → X))
abbrev TS (Pt In X Y HX HY : Type) := RS Pt In (X × X) (Pt → Y × Y) X Y HX HY
def Joined (j : Pt) (x : (Y × Y) × (X × X) × X) (u : TS Pt In X Y HX HY) : Prop :=
  j ∈ u.2.1.2 ∧ ∃ n : X × X, x.1 = (S.φ n.1, S.φ n.2) ∧ (P.cor j = true → x.2 = (n, k.2 j)) ∧
    (¬ P.cor j = true → (u.1 j).2.slot 0 = some n ∧ (u.1 j).2.run 0 = none ∧ Approved (u.1 j).1 j W m)
theorem law_mass (hX : S.uX ≠ []) : (twoNonce S bind lam).law.mass = 1 :=
  mass_bind_supp (mass_unif hX) fun _ _ => (Unif.map_mass _ _).trans (mass_unif hX)
theorem join2_sure (hX : S.uX ≠ []) (j : Pt) (u : TS Pt In X Y HX HY) (hI : u.2.1.1 = some k) (hp : (u.1 j).2 = {}) :
    Sure ((join2 S bind lam P W m j).run (rS P (twoNonce S bind lam) D uY) u) fun r => r.2.2.1.1 = some k ∧ Joined S P W m k j r.1 r.2 ∧
      ∀ i, i ≠ j → ((u.1 i).2 = {} → (r.2.1 i).2 = {}) ∧ ∀ y, Joined S P W m k i y u → Joined S P W m k i y r.2 := by
  obtain ⟨s, ⟨o, gv⟩, lo⟩ := u
  cases hI
  refine .ask1 (.inr (.inr (.inl none))) (s, ((some k, j :: gv), lo)) (fun g => (rS_deal P _ D uY s _ lo _ g).trans (E_pure _ _)) ?_
  by_cases c : P.cor j = true
  · rw [if_pos c]
    refine .ask1 (.inr (.inr (.inl (some (.inr (k.2 j)))))) (s, ((some k, j :: gv), lo))
      (fun g => (rS_deal P _ D uY s _ lo _ g).trans ((E_pure _ _).trans (by simp only [c, if_true]))) ?_
    exact .coin (law_mass S bind lam hX) fun n => .ret ⟨rfl, ⟨List.mem_cons_self, n, rfl, fun _ => rfl, fun x => absurd c x⟩,
      fun i _ => ⟨id, fun y h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩⟩
  · rw [if_neg c]
    refine .ask1 _ _ (rS_appr P _ D uY s _ lo _) ?_
    refine .ask (R := fun r => ∃ n : X × X, r = (.inr (.inl (.img (S.φ n.1, S.φ n.2))),
      (put s j ((j, m, some W) :: (s j).1, ⟨put (fun _ => none) 0 (some n), fun _ => none⟩), ((some k, j :: gv), lo)))) (fun g hg => ?_) ?_
    · rw [rS_act P _ D uY _ _ lo j _ (k.1, k.2 j) g c (by simp [held])]
      have hp : (s j).2 = {} := hp
      simp only [put_self, hp, act, if_true, E_coin, E_ret, put_twice]
      exact (E_congr _ fun n => hg _ ⟨n, rfl⟩).trans (law_mass S bind lam hX)
    · rintro _ ⟨n, rfl⟩
      refine .ret ⟨rfl, ⟨List.mem_cons_self, n, rfl, fun x => absurd x c, fun _ => ?_⟩, fun i e => ⟨?_, fun y h => ⟨List.mem_cons_of_mem _ h.1, ?_⟩⟩⟩
      · simp only [put_self]; exact ⟨trivial, trivial, .inr List.mem_cons_self⟩
      · simp only [put_ne _ _ e]; exact id
      · simp only [put_ne _ _ e]; exact h.2

def Answered (g : Pt → (Y × Y) × (X × X) × X) (j : Pt) (z : Option X) (u : TS Pt In X Y HX HY) : Prop :=
  ∃ n : X × X, (g j).1 = (S.φ n.1, S.φ n.2) ∧
    ∀ h, Agrees h u.2.2.2 → ((twoNonce S bind lam).step k.1 j W m n (k.2 j) [fun i => (g i).1]).det h = z
theorem answer2_sure (hY : uY ≠ []) (ho : P.ok W) (g) (j : Pt) (hj : j ∈ W) (u : TS Pt In X Y HX HY) (hI : u.2.1.1 = some k)
    (hp : Joined S P W m k j (g j) u) :
    Sure ((answer2 S bind lam P W m k.1 g j).run (rS P (twoNonce S bind lam) D uY) u) fun r => r.2.2.1.1 = some k ∧
      Answered S bind lam W m k g j r.1 r.2 ∧ ∀ i, i ≠ j → (Joined S P W m k i (g i) u → Joined S P W m k i (g i) r.2) ∧
        ∀ y, Answered S bind lam W m k g i y u → Answered S bind lam W m k g i y r.2 := by
  obtain ⟨s, ⟨o, gv⟩, l, τ⟩ := u
  cases hI
  obtain ⟨hg, n, e, a, b⟩ := hp
  unfold answer2
  by_cases c : P.cor j = true
  · rw [if_pos c, a c]
    exact .via _ (rS_hash P _ D uY s _ (l, τ) _) (sure_hp hY _ τ) fun r x => ⟨rfl, ⟨n, e, x.2⟩, fun i _ =>
      ⟨id, fun y ⟨n', e', d⟩ => ⟨n', e', fun h v => d h (x.1 h v)⟩⟩⟩
  · rw [if_neg c]
    obtain ⟨b1, b2, b3⟩ := b c
    refine .ask (R := fun r => ∃ z t l' τ', r = (.inr (.inl (.msg z)), (put s j t, ((some k, gv), (l', τ')))) ∧ Sub τ τ' ∧
      ∀ h, Agrees h τ' → ((twoNonce S bind lam).step k.1 j W m n (k.2 j) [fun i => (g i).1]).det h = z) (fun G hG => ?_) ?_
    · rw [rS_act P _ D uY _ _ (l, τ) j _ (k.1, k.2 j) G c (by simp [held, show j ∈ gv from hg])]
      simp only [act, show (s j).2.slot 0 = _ from b1, show (s j).2.run 0 = _ from b2]
      rw [if_pos ⟨ho, hj, b3⟩, snd]
      exact sure_hp hY _ τ _ fun r x => hG _ ⟨_, _, _, _, rfl, x⟩
    · rintro _ ⟨z, t, l', τ', rfl, x⟩
      refine .ret ⟨rfl, ⟨n, e, x.2⟩, fun i d => ⟨fun h => ⟨h.1, ?_⟩, fun y ⟨n', e', d⟩ => ⟨n', e', fun h v => d h (x.1 h v)⟩⟩⟩
      simp only [put_ne _ _ d]; exact h.2

/-- **Two nonces: correctness.** If the weights recover the key from the dealt shares, a session of any allowed set, in which
corrupt members are absent or follow the program, ends in a valid signature with probability 1. -/
theorem twoNonce_runs (hX : S.uX ≠ []) (hY : uY ≠ []) (ho : P.ok W) (hn : W.Nodup) (hm : D.mass = 1)
    (hD : ∀ k, D.Supp k → S.φ (msum K W fun i => smul (lam W i) (k.2 i)) = k.1) :
    ((run2 S bind lam P W m).out (real (twoNonce S bind lam) P D uY).sys).Pr id = 1 := by
  refine Sure.out (.at (fun _ => ([], {}), ((none, []), ([], []))) (fun g => (E_map _ _ _).trans ((E_bind _ _ _).trans
    ((E_pure _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))))) ?_)
  show Sure ((run2 S bind lam P W m).run (rS P (twoNonce S bind lam) D uY) _) _
  refine .ask (R := fun r => ∃ k, D.Supp k ∧ r.2 = (fun _ => ([], {}), ((some k, []), ([], [])))) ?_ ?_
  · exact .via (fun k => (.inr (.inr (.inl none)), (fun _ => ([], {}), ((some k, []), ([], [])))))
      (fun g => (rS_deal P _ D uY _ _ _ _ g).trans (E_map (fun k => ((none : Option (Y ⊕ X)), ((some k, []) : DS Pt Y X))) D _)) (.of hm fun _ c => c) fun k c => ⟨k, c, rfl⟩
  rintro ⟨a, _⟩ ⟨k, hk, rfl⟩
  refine .ask1 (.inr (.inr (.inl (some (.inl k.1))))) _ (fun g => (rS_deal P _ D uY _ _ _ _ g).trans (E_pure _ _)) ?_
  refine (Sure.gather _ _ (fun u => u.2.1.1 = some k) (fun j u => (u.1 j).2 = {}) (Joined S P W m k) W hn
    (fun j _ u => join2_sure S bind lam P W m D uY k hX j u) _ rfl fun _ _ => rfl).bind fun g hg => ?_
  refine (Sure.gather _ _ (fun u => u.2.1.1 = some k) (fun j => Joined S P W m k j (g.1 j)) (Answered S bind lam W m k g.1) W hn
    (fun j hj u => answer2_sure S bind lam P W m D uY k hY ho g.1 j hj u) _ hg.1 hg.2.1).bind fun ⟨z, s, dl, lo⟩ hz => ?_
  refine Sure.bind (.via _ (rS_hash P _ D uY s dl lo _) (sure_hp hY _ lo.2) (R' := fun r => ∃ τ, r.2 = (s, (dl, (lo.1, τ))) ∧ Sub lo.2 τ ∧
    ∀ h, Agrees h τ → (joint S bind W m k.1 (fun i => (g.1 i).1) W 0).det h = r.1) fun r c => ⟨r.2, rfl, c⟩) ?_
  rintro ⟨R, _⟩ ⟨τ, rfl, c1, c2⟩
  refine .via _ (rS_hash P _ D uY s dl (lo.1, τ) _) (.ask (sure_lazy hY τ _) fun r c => .ret (R := fun r => r.1 = true) ?_) fun _ c => c
  have a := agrees_some r.2 r.1
  have v := two_valid S bind lam W m _ k.1 (fun i => (g.1 i).1) k.2 z (hD k hk) fun j hj =>
    let ⟨n, e, d⟩ := hz.2.1 j hj; ⟨n, e, d _ (c1 _ (c.1 _ a))⟩
  rw [c2 _ (c.1 _ a), c.2 _ a] at v
  exact decide_eq_true v

end Frm.Con
