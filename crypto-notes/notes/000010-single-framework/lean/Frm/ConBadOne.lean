import Frm.ConBadTwo
namespace Frm.Con.Bad
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Lss Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (uY : List HY)
  (b : Y → List Pt → In → (Pt → Y × Y) → HX) (lam : List Pt → Pt → K)

abbrev GP (Pt In X Y HX HY : Type) := Prog (SH Pt In HX ⊕ MQ Pt In (Pt → Y × Y) (Pt → X) HX)
  (SB Y HY ⊕ MC Pt In (Y × Y) X Y (Pt → Y × Y) HY) (Pt × In × Y × X)
/-- The pair r at i, its multiple by w − 1 at j, and zero elsewhere: for j ≠ i the joint value is w times that of r. -/
noncomputable def scaled (i j : Pt) (w : K) (r : Y × Y) : Pt → Y × Y := fun k =>
  if k = i then r else if k = j then (smul (w - 1) r.1, smul (w - 1) r.2) else (0, 0)
/-- The adversary names the known part 0, has i alone approve m, and multiplies the one answer of i by w. -/
noncomputable def oneAnswer (W : List Pt) (i j : Pt) (m : In) (w : K) : GP Pt In X Y HX HY :=
  .ask (.inr (.inl (.name fun _ => 0))) fun _ => .ask (.inr (.inl (.give i))) fun _ => .ask (.inl (.approve (i, m, some W))) fun _ =>
  .ask (.inr (.inl .pub)) fun y => .ask (.inr (.inl (.act i (.draw 0)))) fun r => match y, r with
    | .inr (.inl (.pub (some y))), .inr (.inl (.out (.img r))) => .ask (.inl (.hash (b y W m (scaled i j w r)))) fun h =>
      .ask (.inr (.inl (.act i (.begin 0 W m (scaled i j w r))))) fun z => match h, z with
        | .inl (.y h), .inr (.inl (.out (.msg (some z)))) => .ret (i, m, joint W (scaled i j w r) (S.chal h), smul w z)
        | _, _ => Prog.fail
    | _, _ => Prog.fail

theorem msum_one {M : Type} [Mod K M] {l : List Pt} (hn : l.Nodup) {i : Pt} (hi : i ∈ l) (a : M) :
    msum K l (fun k => if k = i then a else 0) = a := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    have n := List.nodup_cons.1 hn
    rw [msum_cons]
    by_cases c : k = i
    · subst c
      rw [if_pos rfl, msum_congr (g := fun _ => 0) fun z hz => if_neg fun (e : z = k) => n.1 (e ▸ hz), msum_zero, madd_zero (K := K)]
    · rw [if_neg c, ih n.2 ((List.mem_cons.1 hi).resolve_left fun e => c e.symm), Mod.zero_add (K := K)]
theorem joint_scaled {W : List Pt} (hn : W.Nodup) {i j : Pt} (hi : i ∈ W) (hj : j ∈ W) (ne : j ≠ i) (w ρ : K) (r : Y × Y) :
    joint W (scaled i j w r) ρ = smul w (r.1 + smul ρ r.2) := by
  unfold joint
  rw [msum_congr (g := fun k => (if k = i then r.1 + smul ρ r.2 else 0) + if k = j then smul (w - 1) (r.1 + smul ρ r.2) else 0)
    fun k _ => ?_, msum_add, msum_one hn hi, msum_one hn hj]
  · conv => lhs; lhs; rw [← Mod.one_smul (K := K) (r.1 + smul ρ r.2)]
    rw [← Mod.add_smul, show 1 + (w - 1) = w by grind]
  · unfold scaled
    by_cases c : k = i
    · subst c; rw [if_pos rfl, if_pos rfl, if_neg (Ne.symm ne), madd_zero (K := K)]
    · by_cases d : k = j
      · simp only [if_neg c, if_pos d]
        rw [Mod.zero_add (K := K), Mod.smul_add, ← Mod.mul_smul, ← Mod.mul_smul, show ρ * (w - 1) = (w - 1) * ρ by grind]
      · simp only [if_neg c, if_neg d]; rw [smul_zero]

theorem law_mass (hX : S.uX ≠ []) : (frost2 S b lam).law.E (fun _ => 1) = 1 :=
  mass_bind_supp (mass_unif hX) fun _ _ => (Unif.map_mass _ _).trans (mass_unif hX)
theorem lazy_one (hY : uY ≠ []) (τ : Table HX HY) (x : HX) : (lazy uY τ x).E (fun _ => 1) = 1 := by
  cases e : look τ x with
  | some y => exact E_lazy_some e _
  | none => exact (E_lazy_none e _).trans (mass_unif hY)
def won {σ : Type} (r : Bool × σ) : Rat := ind r.1
theorem ind_of {p : Prop} [Decidable p] (h : p) : ind (decide p) = 1 := by rw [decide_eq_true h]; rfl
theorem vf_run {σ A C Pb : Type} {st : Step σ (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C)} (u : Table HX HY → σ)
    (h : ∀ τ x G, (st (u τ) (.inl (.hash x))).E G = (lazy uY τ x).E fun r => G (.inl (.y r.1), u r.2)) (y m s τ) :
    ((viaHash (S.vf (Pt := Pt) (.key y) m s)).run st (u τ)).E won =
      (lazy uY τ (S.enc y s.1 m)).E fun r => ind (decide (S.φ s.2 = s.1 + smul (S.chal r.1) y)) := by
  simp only [Sigma.vf, viaHash, E_ask, h, E_ret, won]
section
variable {N Im Rep Msg Sh Pb A : Type} (L : LPrg Pt In N Im Rep Msg Sh Pb HX HY) (P : Pol Pt) (Z : Split Pt A X Pb Sh)
noncomputable def gS : Step (CSt Pt In N Rep A X × LoS Pt In Rep HX HY) (SH Pt In HX ⊕ MQ Pt In Rep A HX)
    (SB Pb HY ⊕ MC Pt In Im Msg Pb Rep HY) := (execC L P Z uY).sys.step
theorem g_net (c lo q G) : (gS uY L P Z (c, lo) (.inr (.inl q))).E G =
    ((mNet L P Z c q).run (loH P uY) lo).E fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) :=
  (E_map _ _ _).trans ((E_map (fun r : _ × (CSt Pt In N Rep A X × LoS Pt In Rep HX HY) => ((Sum.inl r.1 : MC Pt In Im Msg Pb Rep HY), r.2))
    (wrap (machine L P Z).net (loH P uY) (c, lo) q)
    fun x => G (.inr x.1, x.2)).trans (E_wrap (machine L P Z).net (loH P uY) c lo q _))
theorem g_hon (c lo q G) : (gS uY L P Z (c, lo) (.inl q)).E G = (mH L P Z uY (c, lo) q).E fun r => G (.inl r.1, r.2) := E_map _ _ _
theorem g_hash (c lg τ x G) : (gS uY L P Z (c, (lg, τ)) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (c, (lg, r.2))) := by rw [g_hon, m_hash, lo_R, E_call]
end

end Frm.Con.Bad
