import Frm.ArrScript
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type}

/-- As script, followed by V on the public data and the values, with calls of H. -/
def scriptThen (U : Prog A C (List Pb)) (l : List (Appr Pt In)) (q : List Pb → Call Pt Pb In Sl O)
    (V : List Pb → List O → Prog HX HY α) : Prog (AQ Pt Pb In Sl O HX A) (AB Pb O HY C) α :=
  (inR (inR (inL U))).bind fun p => (approveAll l).bind fun _ => .ask (.inr (.inl (q p))) fun b => match b with
    | .inr (.inl vs) => inR (inR (inR (V p vs)))
    | _ => Prog.fail
variable {Γ : Prg Pt Pb In Sl X O HX HY} {cor : Pt → Bool} {ρ : Rule Pt Pb In Sl O} {x0 : X} {uY : List HY} {S : Src Pt Pb X A C}
/-- As sessions_run, with V run on the same H. -/
theorem sessions_then (hΓ : Key.Maps Γ fun G φ => ∀ u v, (∀ g ∈ G, u g = v g) → φ u = φ v) (U : Prog A C (List Pb))
    (l : List (Appr Pt In)) (q : List Pb → Call Pt Pb In Sl O) (V : List Pb → List O → Prog HX HY α)
    (rc : S.σ → Nat → Pb × X)
    (h : ∀ r, (S.init.bind (U.run S.adv)).Supp r → let c := q r.1
      Hold S.hon r.2 (honest cor c.V) (Γ.G c.a) (rc r.2) ∧ c.p = (Γ.G c.a).map (fun g => (rc r.2 g).1) ∧ honest cor c.V ≠ [] ∧
      ρ.may c l.reverse ∧ Within ρ.cap ((honest cor c.V).length * (c.d + 1)) ∧
      Std.All (ρ.ends c) (Std.trace Γ c.a c.p c.m (fun g => (rc r.2 g).2) c.d [])) (F : α → Rat) :
    ((scriptThen U l q V).out (sessions Γ cor ρ x0 uY S).sys).E F = (S.init.bind (U.run S.adv)).E fun r =>
      (((Std.trace Γ (q r.1).a (q r.1).p (q r.1).m (fun g => (rc r.2 g).2) (q r.1).d []).prog.bind (V r.1)).run (lazy uY) []).E
        fun x => F x.1 := by
  have i0 : ∀ G : ASt Pt Pb In Sl X × (S.σ × Table HX HY) → Rat,
      (sessions Γ cor ρ x0 uY S).init.E G = S.init.E fun s => G ({}, (s, [])) := fun G => by
    refine (E_map ..).trans ((E_bind ..).trans (E_congr _ fun s => (E_map ..).trans (E_pure ..)))
  have u : ∀ s (G : List Pb × (ASt Pt Pb In Sl X × (S.σ × Table HX HY)) → Rat),
      ((inR (inR (inL U))).run (sessions Γ cor ρ x0 uY S).sys.step ({}, (s, []))).E G =
        (U.run S.adv s).E fun r => G (r.1, ({}, (r.2, []))) := fun s G =>
    (run_inR ..).trans ((E_inR (st := (sessions Γ cor ρ x0 uY S).adv) (s1 := (S.par (oracle uY)).adv) (fun z => ({}, z))
      (fun _ _ _ => E_map ..) _ (s, []) G).trans
      (E_inL (st := (S.par (oracle uY)).adv) (s1 := S.adv) (fun z => (z, [])) (fun _ _ _ => E_map ..) U s _))
  have hash : ∀ (T : Prog HX HY α) t s τ G, ((inR (inR (inR T))).run (sessions Γ cor ρ x0 uY S).sys.step (t, (s, τ))).E G =
      (T.run (lazy uY) τ).E fun r => G (r.1, (t, (s, r.2))) := fun T t s τ G =>
    (run_inR ..).trans ((E_inR (st := (sessions Γ cor ρ x0 uY S).adv) (s1 := (S.par (oracle uY)).adv) (fun z => (t, z))
      (fun _ _ _ => E_map ..) _ (s, τ) G).trans
      (E_inR (st := (S.par (oracle uY)).adv) (s1 := lazy uY) (fun z => (s, z)) (fun _ _ _ => E_map ..) T τ _))
  refine (E_out ..).trans ((i0 _).trans ?_)
  refine (E_congr _ fun s => (E_run_bind ..).trans (u s _)).trans ((E_bind S.init (U.run S.adv) _).symm.trans ?_)
  refine E_congr_supp fun r hr => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h r hr
  obtain ⟨c, a, -, k, ld⟩ := loadAll_hold _ (fun _ => none) h1 nofun
  have pb := pubs_agree a _ (k h3)
  have tc := trace_congr hΓ (q r.1).a (q r.1).p (q r.1).m (u := c.val x0) (v := fun g => (rc r.2 g).2) (fun g m => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (k h3 g m)
    simp only [Cache.val, hz, Option.map_some, Option.getD_some, a g z hz]) (q r.1).d []
  refine (E_run_bind ..).trans <| (run_approve ..).trans ((E_ask ..).trans ((run_call ..).trans ?_))
  simp only [auto, List.append_nil, Nat.zero_add]
  rw [if_pos ⟨List.not_mem_nil, h3, h4, h5⟩]
  refine (E_run_bind ..).trans <| (E_inL (st := (S.par (oracle uY)).hon) (s1 := S.hon) (fun z => (z, [])) (fun _ _ _ => E_map ..) _ r.2 _).trans ?_
  refine (ld _).trans ?_
  dsimp only
  rw [if_pos ⟨rfl, h2 ▸ pb⟩, tc]
  refine (E_run_bind ..).trans <| (E_inR (st := (S.par (oracle uY)).hon) (s1 := lazy uY) (fun z => (r.2, z)) (fun _ _ _ => E_map ..) _ [] _).trans ?_
  rw [E_run_bind]
  generalize Std.trace Γ _ _ _ _ _ [] = T at h6
  generalize ([] : Table HX HY) = τ
  induction T generalizing τ with
  | ret vs =>
    simp only [HP.prog, E_ret]; rw [if_pos (show ρ.ends (q r.1) vs from h6)]
    exact (E_ret ..).trans (hash _ _ _ _ _)
  | ask x k ih => simp only [HP.prog, E_ask]; exact E_congr _ fun y => ih y.1 (h6 _) _

end Frm.Arr
