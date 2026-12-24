import Frm.RunLiveStd
import Frm.SigInst
import Frm.EvJoin
namespace Frm.Live
open Skel Skel.Dist Comp Classical Frm.Std Lean.Grind
variable {K X Y In HX HY Pt A' C' : Type} [CommRing K] [Mod K X] [Mod K Y] {δ : Rat}
  (S : Sig.Sigma K X Y In HX HY) (P : Pol Pt) {Q : List Pt → Prop} {W : List Pt}

theorem late_opens (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i ∈ W, P.cor i = false) (g : Nat) (m : In) (x k : X) :
    Opens (Sig.late S) P (Ev.linBox K P.cor Q 0) g m (recs (S.alg.pub x, x) (Sig.mkSlot W, k)) W (W.filter fun i => !P.cor i) := by
  refine ⟨rfl, fun _ _ h => h.reads, rfl, ok, q, fun i => by simp, nd.filter _, ?_, fun _ => ⟨fun _ _ r => ?_, fun _ _ _ => rfl⟩,
    fun vs => ?_⟩
  · obtain ⟨i, a, b⟩ := hon
    exact List.ne_nil_of_mem (a := i) (by simp [a, b])
  · exact ((Mod.zero_add (K := K) _).trans (Lss.smul_zero (K := K) r)).symm
  · match vs with
    | [] => intro φ h; cases h; exact Sig.lin_com S g
    | [r] => intro y φ h; cases h; exact Sig.lin_resp g _
    | _ :: _ :: _ => intro φ h; cases h
/-- Verify (R, z), as delivered to the first party in rounds 2 and 3, under the public key. -/
noncomputable def verify (m : In) : Sig.Pub Pt Y ⊕ Bool → List (List (Option (Y × X))) → Prog HX HY Bool
  | .inl pk, [_, some r :: _, some z :: _] => S.vf pk m (r.1, z.2)
  | _, _ => .ret false
/-- **Schnorr signatures complete in three rounds**: for each allowed set W with an honest member, on each complete layer for
linear maps, the delivered values are a valid signature, except with the error of the layer. -/
theorem schnorr_complete (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i ∈ W, P.cor i = false) (hg : S.gen.mass = 1) (hX : S.uX ≠ [])
    {uY : List HY} (hY : uY ≠ []) {n g : Nat} (lt : g < n) (m : In)
    {R : Res (BH Pt (Lab Nat In) X (Y × X)) (BB (Sig.Pub Pt Y) (Y × X)) A' C'} {ρ}
    (c : Complete δ (Ev.linBox K P.cor Q 0) (stdSrc S.gen S.alg.pub (fun _ => unif S.uX) Sig.mkSlot n) R ρ) :
    let V := W.filter fun i => !P.cor i
    1 ≤ Ev.pr (scheme (Sig.late S) P uY R)
      (((ρ.left HX HY).right _ _).absorb (honestRun (setup V W (some g)) true V none g m 2 (verify S m))) + δ := by
  intro V
  refine leL ?_ (std_complete (Γ := Sig.late S) c rfl lt (fun x k _ _ => late_opens S P ok q nd hon g m x k)
    ((Sig.late_shape S).depth g · m) (.inl rfl) (verify S m) _ Ev.test_id)
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil (late_opens S P ok q nd hon g m 0 0).ne
  simp only [e, E_bind, E_map, trace, Sig.late, hbind, Sig.Sigma.alg, Sig.mkSlot, HP.prog, two, List.nil_append, List.cons_append,
    Prog.bind, E_ask, E_lazy_none (show look ([] : Table HX HY) _ = none from rfl), delivered, rows, if_true, List.head?, List.tail,
    List.map_cons, verify, Sig.Sigma.vf, E_lazy_some (show look [(_, _)] _ = some _ from if_pos rfl), E_ret, S.lin, decide_true, id,
    ind, E_const, mass_unif hY, mass_unif hX, hg, Rat.one_mul]

end Frm.Live
