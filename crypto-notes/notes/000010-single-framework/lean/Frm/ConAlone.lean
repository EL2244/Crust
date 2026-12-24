import Frm.ConSplitKey
import Frm.ConWitWin
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Lss Lean.Grind Frm.Sig
open Frm.Mod (smul)

section alone
variable {Pt In N Im Rep Msg S Pb HX HY A A' X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY) (P : Pol Pt) (uY : List HY)
/-- It names a₀, activates no party and passes all else on. -/
def simIdle (a₀ : A) : Simu (MQ Pt In Rep A' HX) (MC Pt In Im Msg Pb Rep HY) (MQ Pt In Rep A HX) (MC Pt In Im Msg Pb Rep HY) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl (.act _ _) => .ret (.inl (.out .no), ())
    | .inl (.name _) => (inL (call (.name a₀))).map fun c => (.inl c, ())
    | .inl .appr => (inL (call .appr)).map fun c => (.inl c, ())
    | .inl .pub => (inL (call .pub)).map fun c => (.inl c, ())
    | .inl (.give i) => (inL (call (.give i))).map fun c => (.inl c, ())
    | .inr z => (inR (call z)).map fun c => (.inr c, ())
/-- All shares are known, under the public key p. -/
def known (p : Pb) : Split Pt (Pb × (Pt → S)) Unit Pb S := ⟨.pure (), fun _ _ => p, fun a _ => a.2⟩

theorem idle_realizes (Y : Split Pt A X Pb S) {p : Pb} (hY : ∀ a x, Y.pub a x = p) (hg : Y.gen.mass = 1) (a₀ : A) :
    Realizes 0 (execC L (more P fun _ => true) (known p) uY) (simIdle a₀) (execC L P Y uY) := by
  let Q := more P fun _ => true
  refine Le.of_sim (R := execC L Q (known p) uY) (R' := (simIdle a₀).on (execC L P Y uY))
    (fun u v => u.2 = v.2.2 ∧ u.1.key.isSome = v.2.1.key.isSome ∧ u.1.given = v.2.1.given ∧ u.1.appr = v.2.1.appr)
    (fun f f' hf _ => ?_) (fun u v q r f f' hf _ => ?_) fun u v q r f f' hf _ => ?_
  · exact le2 (Bad.exec_init L Q uY _ _) ((E_map _ _ _).trans (Bad.exec_init L P uY _ _)) (hf _ _ ⟨rfl, rfl, rfl, rfl⟩)
  · obtain ⟨⟨k, g, ap, st⟩, ⟨lg, τ⟩⟩ := u
    obtain ⟨_, ⟨k', g', ap', st'⟩, lo'⟩ := v
    obtain ⟨h1, h2, h3, h4⟩ := r
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    refine le2 rfl (E_map (fun r : _ × (CSt Pt In N Rep A X × LoS Pt In Rep HX HY) => (r.1, ((), r.2))) (mH L P Y uY _ q) f') ?_
    cases q with
    | hash x =>
      exact le2 ((m_hash L Q _ uY _ _ x f).trans (lo_R uY Q _ _ _ _)) ((m_hash L P Y uY _ _ x _).trans (lo_R uY P _ _ _ _))
        (E_mono _ fun r => hf _ _ _ ⟨rfl, h2, rfl, rfl⟩)
    | approve a => exact le2 (m_appr L Q _ uY _ _ a f) (m_appr L P Y uY _ _ a _) (hf _ _ _ ⟨rfl, h2, rfl, rfl⟩)
    | key i =>
      refine le2 (m_key L Q _ uY _ _ i f) (m_key L P Y uY _ _ i _) ?_
      cases k <;> cases k' <;> cases h2 <;> simp only [Option.map_some, Option.map_none, hY, known] <;>
        exact hf _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨k, g, ap, st⟩, lo⟩ := u
    obtain ⟨_, ⟨k', g', ap', st'⟩, lo'⟩ := v
    obtain ⟨h1, h2, h3, h4⟩ := r
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    have keep := fun a lo => hf a (⟨k, g, ap, st⟩, lo) ((), ⟨k', g, ap, st'⟩, lo) ⟨rfl, h2, rfl, rfl⟩
    refine le2 rfl (E_wrap (simIdle a₀).step (mA L P Y uY) () _ q f') ?_
    rcases q with q | z
    · refine le2 (Bad.a_net L Q uY _ _ _ q f) rfl ?_
      cases q with
      | act i x => rw [n_no L Q _ _ i x (.inl (by simp [Q, more]))]; exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (keep _ _)
      | name a =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans (m_call L P Y uY _ _ _ _)) ?_
        cases k <;> cases k' <;> cases h2
        · refine le2 ((E_coin _ _ _ _ _).trans ((E_pure _ _).trans (E_ret _ _ _ _)))
            ((E_coin _ _ _ _ _).trans (E_congr _ fun x => E_ret _ _ _ _)) ?_
          refine Rat.le_trans (le_of_eq' ?_) (E_mono Y.gen fun x => hf (.inl (.pub none)) (⟨some (a, ()), g, ap, st⟩, lo) _ ⟨rfl, rfl, rfl, rfl⟩)
          rw [E_const, hg, Rat.one_mul]; rfl
        · exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (keep _ _)
      | appr =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans (m_call L P Y uY _ _ _ _)) ?_
        cases k <;> cases k' <;> cases h2 <;> exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (keep _ _)
      | pub =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans (m_call L P Y uY _ _ _ _)) ?_
        cases k <;> cases k' <;> cases h2 <;> refine le2 (E_ret _ _ _ _) (E_ret _ _ _ _) ?_
        · exact keep _ _
        · simp only [hY]; exact keep _ _
      | give i =>
        refine le2 rfl ((E_run_map _ _ _ _ _).trans (m_call L P Y uY _ _ _ _)) ?_
        cases k <;> cases k' <;> cases h2 <;> exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (hf _ _ _ ⟨rfl, rfl, rfl, rfl⟩)
    · exact le2 (Bad.a_low L Q uY _ _ _ z f) ((E_run_map _ _ _ _ _).trans (m_low L P Y uY _ _ z _)) (E_mono _ fun r => keep _ _)

/-- **With a random secret the realization alone does not ask for a split.** Under a constant public key, parties on any dealing
realize the machine on any split, by a simulator that draws its own dealing and runs all parties itself. -/
theorem con_any_const (D : Dist (Pb × (Pt → S))) (Y : Split Pt A X Pb S) {p : Pb} (hD : ∀ k, D.Supp k → k.1 = p)
    (hY : ∀ a x, Y.pub a x = p) (hg : Y.gen.mass = 1) (a₀ : A) :
    Realizes 0 (real L P D uY)
      (((simC P.cor D fun a => a.2).comp (simD L P (fun _ => true) fun a => a.2)).comp (simIdle a₀)) (execC L P Y uY) :=
  (((con_realizes L P D (known p) uY ⟨fun G => by
      simp only [known, E_bind, E_map, E_pure]; exact E_congr_supp fun k hk => by rw [← hD k hk], fun _ _ _ _ => rfl⟩).trans
    (drop_known L uY P _ _ fun _ _ _ _ => rfl)).trans (idle_realizes L P uY Y hY hg a₀)).mono (by decide +kernel)
end alone

section won
variable {K X Y In HX HY Pt N Im Rep Msg : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (L : LPrg Pt In N Im Rep Msg X Y HX HY) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY)
abbrev WP (Pt In Im Msg Rep X Y HX HY α : Type) := Prog (SH Pt In HX ⊕ LAsk Pt In Rep HX) (SB Y HY ⊕ LAns Pt In Im Msg Rep X Y HY) α
/-- The sum of the shown shares with the weights w. -/
def shownSum (w : Pt → K) : List Pt → WP Pt In Im Msg Rep X Y HX HY X
  | [] => .ret 0
  | j :: l => .ask (.inr (.inr (.inl (.show j)))) fun a => match a with
    | .inr (.inr (.inl (some (.inr z)))) => (shownSum w l).map fun s => smul (w j) z + s | _ => Prog.fail
/-- Start the dealer, deliver the key to i, compute the key from the shares of C and sign. -/
def stealL (w : Pt → K) (C : List Pt) (i : Pt) (m : In) : WP Pt In Im Msg Rep X Y HX HY (Pt × In × Y × X) :=
  .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl (.give i)))) fun _ => (shownSum w C).bind fun x =>
    .ask (.inl (.hash (S.enc (S.φ x) 0 m))) fun a => match a with
      | .inl (.y h) => .ret (i, m, 0, smul (S.chal h) x) | _ => Prog.fail
omit [Mod K Y] in
theorem shownSum_run (w : Pt → K) {C : List Pt} (hC : ∀ j ∈ C, P.cor j = true) (l s k g lo) (G) :
    ((shownSum w C).run (wrap Frm.note (rS P L D uY)) (l, (s, ((some k, g), lo)))).E G =
      G (msum K C fun j => smul (w j) (k.2 j), (l, (s, ((some k, g), lo)))) := by
  induction C generalizing G with
  | nil => exact E_ret _ _ _ _
  | cons j C ih =>
    rw [shownSum, E_ask, Ev.E_note, rS_deal]
    refine (E_pure _ _).trans ?_
    simp only [hC j List.mem_cons_self, if_true, E_run_map, Ev.noted]
    exact ih (fun a h => hC a (List.mem_cons_of_mem _ h)) _
theorem won_hash (s dl lg τ x G) : (rS P L D uY (s, (dl, (lg, τ))) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (s, (dl, (lg, r.2)))) :=
  (E_map _ _ _).trans ((r_hash L P D uY s dl _ x _).trans ((lo_R uY P _ lg τ _).trans (E_call _ _ _ _)))
/-- **Corrupt parties that recover the key forge against every local program**, on each input that needs an approval. -/
theorem real_won (once : Bool) (hY : uY ≠ []) (w : Pt → K) {C : List Pt} (hC : ∀ j ∈ C, P.cor j = true)
    (hD : ∀ k, D.Supp k → k.1 = S.φ (msum K C fun j => smul (w j) (k.2 j))) (i : Pt) (m : In) (hP : ¬ P.Signed once [] m) :
    forge P once (fun y => S.vf (Pt := Pt) (.key y)) (real L P D uY) (stealL S w C i m) = D.mass := by
  rw [forge_run]
  refine (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans
    ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ?_)))))))
  show ((stealL S w C i m).run (wrap Frm.note (rS P L D uY)) ([], (fun _ => ([], {}), ((none, []), ([], []))))).E
    (fun r => ((Ev.last P once (fun y => S.vf (Pt := Pt) (.key y)) (r.1, r.2.1)).run (rS P L D uY) r.2.2).E fun z => ind z.1) = _
  rw [stealL, E_ask, Ev.E_note, rS_deal]
  refine (E_map (fun k => ((none : Option (Y ⊕ X)), ((some k, []) : DS Pt Y X))) D _).trans (E_congr_supp fun k hk => ?_)
  rw [E_ask, Ev.E_note, rS_deal]
  refine (E_pure _ _).trans ?_
  rw [E_run_bind, shownSum_run L P D uY w hC]
  simp only [← hD k hk, E_ask, Ev.E_note, won_hash, E_ret, Ev.noted, Ev.last]
  refine Eq.trans (E_congr _ fun r => ?_) (E_twice hY (S.enc k.1 0 m)
    (fun h h' => ind (decide (S.φ (smul (S.chal h) (msum K C fun j => smul (w j) (k.2 j))) = 0 + smul (S.chal h') k.1)))
    fun h => by rw [phi_scale, ← hD k hk]; simp [ind])
  refine (sys_inl (real L P D uY) (fun _ => ([], {}), ((some k, [i]), ([], r.2))) (.key i) _).trans ((r_key L P D uY _ _ _ i _).trans ?_)
  rw [show held (some k, [i]) i = some (k.1, k.2 i) from if_pos List.mem_cons_self]
  refine (congrArg (fun T => (Prog.run _ T _).E _) (if_neg hP)).trans ?_
  exact Bad.vf_run S uY (fun τ => (_, (_, (_, τ)))) (won_hash L P D uY _ _ _) _ _ _ _
end won
/-- With Shamir sharing at degree d, more than d corrupt parties forge against every local program, on each input that needs
an approval. -/
theorem shamir_real_won {K X Y In HX HY Pt N Im Rep Msg : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
    (L : LPrg Pt In N Im Rep Msg X Y HX HY) (P : Pol Pt) {uY : List HY} (once : Bool) {pt : Pt → K} {d : Nat} {C : List Pt}
    (hC : ∀ j ∈ C, P.cor j = true) (hD : Arith.Distinct pt C) (hd : d < C.length) (hY : uY ≠ []) (i : Pt) (m : In)
    (hP : ¬ P.Signed once [] m) :
    let D := linDeal S.gen S.φ S.uX (powers pt) (List.range d) fun _ => 1
    forge P once (fun y => S.vf (Pt := Pt) (.key y)) (real L P D uY) (stealL S (lagrange pt C) C i m) = D.mass :=
  real_won S L P _ uY once hY _ hC (fun k hk => by
    obtain ⟨x, -, hk⟩ := supp_bind hk
    obtain ⟨c, -, rfl⟩ := supp_map hk
    exact congrArg S.φ (shamir_sum (weights_lagrange hD hd) c x).symm) i m hP
/-- **T of N at degree d**: more than d corrupt parties sign, with probability 1, an input that no honest party approved. At
T = d + 1 they are an allowed set, and this is a forgery under the rule for reusable slots. It is one under the one-time rule if
fewer than T parties are corrupt. -/
theorem shamir_threshold_won {K X Y In HX HY Pt N Im Rep Msg : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
    (L : LPrg Pt In N Im Rep Msg X Y HX HY) (cor : Pt → Bool) {uY : List HY} {pt : Pt → K} (hp : Points pt) {d T : Nat}
    {C : List Pt} (hC : ∀ j, j ∈ C ↔ cor j = true) (hn : C.Nodup) (hd : d < C.length) {once : Bool}
    (hT : once = false ∨ C.length < T) (hg : S.gen.mass = 1) (hX : S.uX ≠ []) (hY : uY ≠ []) (i : Pt) (m : In) :
    let D := linDeal S.gen S.φ S.uX (powers pt) (List.range d) fun _ => 1
    forge (tOf cor T) once (fun y => S.vf (Pt := Pt) (.key y)) (real L (tOf cor T) D uY) (stealL S (lagrange pt C) C i m) = 1 :=
  (shamir_real_won S L (tOf cor T) once (fun j => (hC j).1) (Arith.nodup_map_of_injOn pt hn fun a _ b _ e => hp.inj a b e) hd hY i m
    (hT.elim (fun e s => let ⟨_, _, _, a⟩ := Ev.signed_free _ (e ▸ s); nomatch a) fun l =>
      Ev.not_signed (tOf cor T) once (fun W o => byContradiction fun c => Nat.not_le_of_lt l (Nat.le_trans o.2
        (o.1.length_le_of_subset fun j h => (hC j).2 (byContradiction fun z => c ⟨j, h, Bool.eq_false_iff.2 z⟩)))) m)).trans
    (mass_bind_supp hg fun _ _ => (Unif.map_mass _ _).trans
      (@prodF_mass _ _ (fun _ _ => propDecidable _) _ _ (fun _ => mass_unif hX) _))

end Frm.Con
